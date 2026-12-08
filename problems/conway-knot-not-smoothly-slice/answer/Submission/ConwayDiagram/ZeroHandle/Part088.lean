import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part04

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1tpzve_outside_edge_link_conn : ∀ (W₁₁ : ZHCombMan3)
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
      IsFC1TPZCarrierSpec K X₀ C₁ tris_ori N₂ tris₂ ι_surf →
      IsFC1TPZBaseComplexSpec K C₁ tris_ori N₂ tris₂ ι_surf →
      (let K' := fc1tpzMan K C₁ tris_ori N₂ tris₂ ι_surf
       ∀ x₁ x₂ : {w : Fin K.n // w ∉ C₁},
         x₁ ≠ x₂ →
         let v₁ : Fin K'.n := fc1tpzEmbOut C₁ N₂ x₁
         let v₂ : Fin K'.n := fc1tpzEmbOut C₁ N₂ x₂
         (∃ t' ∈ K'.tets, ({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t') →
         (∀ f' : Finset (Fin K'.n), K'.isBdryFace f' → ¬ (({v₁, v₂} : Finset (Fin K'.n)) ⊆ f')) →
         (let lkEdges := (K'.tets.filter (fun t' =>
            decide (({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t'))).map
            (fun t' => zhTetFinset t' \ {v₁, v₂})
          let lkVerts := Finset.univ.filter (fun q : Fin K'.n => ∃ s ∈ lkEdges, q ∈ s)
          IsSimpleGraphConn lkVerts lkEdges)) :=
by
  intro W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop C₁ tris_ori N₂ tris₂ ι_surf
    hState hSel hRef _hCarr _hBase
  dsimp only
  intro x₁ x₂ hx_ne hEx _hNoBdry
  let N' : ℕ := fc1tpzNOut C₁ + N₂
  let emb_out : {w : Fin K.n // w ∉ C₁} → Fin N' := fc1tpzEmbOut C₁ N₂
  let vMap : Fin N₂ → Fin N' := fc1tpzVMap C₁ N₂
  let vOf : Fin C₁.card → Fin K.n := fun i => (C₁.equivFin.symm i).1
  let w₁ : Fin K.n := x₁.1
  let w₂ : Fin K.n := x₂.1
  let v₁₀ : Fin N' := emb_out x₁
  let v₂₀ : Fin N' := emb_out x₂
  let tets' : List (Fin N' × Fin N' × Fin N' × Fin N') :=
    K.tets.flatMap (fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf)
  let lkEdges₀ : List (Finset (Fin N')) :=
    (tets'.filter (fun t' => decide (({v₁₀, v₂₀} : Finset (Fin N')) ⊆ zhTetFinset t'))).map
      (fun t' => zhTetFinset t' \ {v₁₀, v₂₀})
  let lkVerts₀ : Finset (Fin N') :=
    Finset.univ.filter (fun q : Fin N' => ∃ s ∈ lkEdges₀, q ∈ s)
  have hEx₀ : ∃ t' ∈ tets', ({v₁₀, v₂₀} : Finset (Fin N')) ⊆ zhTetFinset t' := hEx

  have hInstFin : ∀ m : ℕ,
      (fun a b : Fin m => Classical.propDecidable (a = b)) = instDecidableEqFin m :=
    fun _ => Subsingleton.elim _ _
  have hDitePos : ∀ {α : Sort _} {P : Prop} {inst : Decidable P} (hP : P)
      (t : P → α) (e : ¬ P → α), @dite α P inst t e = t hP := by
    intro _ _ inst hP t e
    cases inst with
    | isFalse hn => exact absurd hP hn
    | isTrue _ => rfl
  have hDiteNeg : ∀ {α : Sort _} {P : Prop} {inst : Decidable P} (hnP : ¬ P)
      (t : P → α) (e : ¬ P → α), @dite α P inst t e = e hnP := by
    intro _ _ inst hnP t e
    cases inst with
    | isFalse _ => rfl
    | isTrue h => exact absurd h hnP
  have hItePos : ∀ {α : Sort _} {P : Prop} {inst : Decidable P} (hP : P)
      (a b : α), @ite α P inst a b = a := by
    intro _ _ inst hP a b
    cases inst with
    | isFalse hn => exact absurd hP hn
    | isTrue _ => rfl
  have hIteNeg : ∀ {α : Sort _} {P : Prop} {inst : Decidable P} (hnP : ¬ P)
      (a b : α), @ite α P inst a b = b := by
    intro _ _ inst hnP a b
    cases inst with
    | isFalse _ => rfl
    | isTrue h => exact absurd h hnP
  have hDecTrue : ∀ {P : Prop} {inst : Decidable P}, P → @decide P inst = true :=
    fun {_ inst} hP => @decide_eq_true _ inst hP
  have hOfDecTrue : ∀ {P : Prop} {inst : Decidable P}, @decide P inst = true → P :=
    fun {_ inst} h => @of_decide_eq_true _ inst h

  
  have hw_ne : w₁ ≠ w₂ := fun h => hx_ne (Subtype.ext h)
  have hInj_emb : Function.Injective emb_out := by
    intro y₁ y₂ h
    let s₁ : ↥(fc1tpzOutFinset C₁) :=
      ⟨y₁.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y₁.1, y₁.2⟩⟩
    let s₂ : ↥(fc1tpzOutFinset C₁) :=
      ⟨y₂.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y₂.1, y₂.2⟩⟩
    have hv := congrArg Fin.val h
    have hval : ((fc1tpzOutFinset C₁).equivFin s₁).val =
        ((fc1tpzOutFinset C₁).equivFin s₂).val := hv
    have hs : s₁ = s₂ := (fc1tpzOutFinset C₁).equivFin.injective (Fin.ext hval)
    have hy_val := congrArg Subtype.val hs
    exact Subtype.ext hy_val
  have hInj_vMap : Function.Injective vMap := by
    intro u₁ u₂ h
    have hv : fc1tpzNOut C₁ + u₁.val = fc1tpzNOut C₁ + u₂.val := congrArg Fin.val h
    exact Fin.ext (by omega)
  have hInj_vOf : Function.Injective vOf := by
    intro i₁ i₂ h
    exact C₁.equivFin.symm.injective (Subtype.ext h)
  have hNe_emb_vMap : ∀ (y : {w : Fin K.n // w ∉ C₁}) (u : Fin N₂), emb_out y ≠ vMap u := by
    intro y u h
    let s : ↥(fc1tpzOutFinset C₁) :=
      ⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y.1, y.2⟩⟩
    have hlt : (emb_out y).val < fc1tpzNOut C₁ := ((fc1tpzOutFinset C₁).equivFin s).isLt
    have hge : (vMap u).val = fc1tpzNOut C₁ + u.val := rfl
    have heq : (emb_out y).val = (vMap u).val := congrArg Fin.val h
    omega

  have hCornerEx : ∀ i : Fin C₁.card, ∃! u : Fin N₂, ι_surf (Pi.single u 1) = Pi.single i 1 :=
    hRef.2.2.2.2.1
  let cornerOf : Fin C₁.card → Fin N₂ := fun i => Classical.choose (hCornerEx i)
  have hCorner_spec : ∀ i : Fin C₁.card, ι_surf (Pi.single (cornerOf i) 1) = Pi.single i 1 :=
    fun i => (Classical.choose_spec (hCornerEx i)).1
  have hCorner_uniq : ∀ (i : Fin C₁.card) (u : Fin N₂),
      ι_surf (Pi.single u 1) = Pi.single i 1 → u = cornerOf i :=
    fun i u hu => (Classical.choose_spec (hCornerEx i)).2 u hu
  have hInj_corner : Function.Injective cornerOf := by
    intro i j h
    by_contra hij
    have hEq : (Pi.single i (1 : ℝ) : Fin C₁.card → ℝ) = Pi.single j 1 := by
      rw [← hCorner_spec i, ← hCorner_spec j, h]
    have hEval := congrFun hEq i
    simp only [Pi.single_apply, hij, ↓reduceIte] at hEval
    norm_num at hEval

  let mapV : Fin K.n → Fin N' := fun z =>
    if hz : z ∈ C₁ then vMap (cornerOf (C₁.equivFin ⟨z, hz⟩))
    else emb_out ⟨z, hz⟩
  have hMapV_out : ∀ y : {w : Fin K.n // w ∉ C₁}, mapV y.1 = emb_out y := by
    intro y
    dsimp only [mapV]
    rw [hDiteNeg y.2]
  have hMapV_vOf : ∀ i : Fin C₁.card, mapV (vOf i) = vMap (cornerOf i) := by
    intro i
    have hv : vOf i ∈ C₁ := (C₁.equivFin.symm i).2
    dsimp only [mapV]
    rw [hDitePos hv]
    have hSub : (⟨vOf i, hv⟩ : ↥C₁) = C₁.equivFin.symm i := Subtype.ext rfl
    rw [hSub, C₁.equivFin.apply_symm_apply]
  have hInj_mapV : Function.Injective mapV := by
    intro z₁ z₂ h
    dsimp only [mapV] at h
    by_cases hz₁ : z₁ ∈ C₁ <;> by_cases hz₂ : z₂ ∈ C₁
    · rw [hDitePos hz₁, hDitePos hz₂] at h
      have h1 := C₁.equivFin.injective (hInj_corner (hInj_vMap h))
      exact Subtype.ext_iff.mp h1
    · rw [hDitePos hz₁, hDiteNeg hz₂] at h
      exact False.elim (hNe_emb_vMap ⟨z₂, hz₂⟩ _ h.symm)
    · rw [hDiteNeg hz₁, hDitePos hz₂] at h
      exact False.elim (hNe_emb_vMap ⟨z₁, hz₁⟩ _ h)
    · rw [hDiteNeg hz₁, hDiteNeg hz₂] at h
      exact Subtype.ext_iff.mp (hInj_emb h)
  have hMapVOpt_eq : ∀ z : Fin K.n, fc1tpzMapVOpt C₁ N₂ ι_surf z = some (mapV z) := by
    intro z
    by_cases hz : z ∈ C₁
    · dsimp only [fc1tpzMapVOpt, mapV]
      rw [hDitePos hz, hDitePos hz, hInstFin N₂, hInstFin C₁.card]
      set i := C₁.equivFin ⟨z, hz⟩
      cases hfind : (List.finRange N₂).find? (fun u =>
          @decide (ι_surf (Pi.single u 1) = Pi.single i 1) (Classical.propDecidable _)) with
      | none =>
        exfalso
        have hnone := List.find?_eq_none.mp hfind (cornerOf i) (List.mem_finRange (cornerOf i))
        exact hnone (hDecTrue (hCorner_spec i))
      | some u' =>
        have hsome := List.find?_some hfind
        have hu' : ι_surf (Pi.single u' 1) = Pi.single i 1 := hOfDecTrue hsome
        have heq : u' = cornerOf i := hCorner_uniq i u' hu'
        simp [heq, vMap]
    · dsimp only [fc1tpzMapVOpt, mapV]
      rw [hDiteNeg hz, hDiteNeg hz]

  let inC_of : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) → List (Fin C₁.card) :=
    fun t => (List.finRange C₁.card).filter (fun i => decide (vOf i ∈ zhTetFinset t))
  let outC_of : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) → List {w : Fin K.n // w ∉ C₁} :=
    fun t => (List.finRange K.n).filterMap (fun w =>
      if hw : w ∈ zhTetFinset t ∧ w ∉ C₁ then some ⟨w, hw.2⟩ else none)
  have hInCEq : ∀ t : Fin K.n × Fin K.n × Fin K.n × Fin K.n,
      (List.finRange C₁.card).filter (fun i =>
        @decide ((C₁.equivFin.symm i).1 ∈ zhTetFinset t) (Classical.propDecidable _)) =
        inC_of t := by
    intro t
    dsimp only [inC_of, vOf]
    congr 1
    funext i
    exact congrArg (@decide ((C₁.equivFin.symm i).1 ∈ zhTetFinset t)) (Subsingleton.elim _ _)
  have hOutCEq : ∀ t : Fin K.n × Fin K.n × Fin K.n × Fin K.n,
      (List.finRange K.n).filterMap (fun w =>
        @dite (Option {w : Fin K.n // w ∉ C₁}) (w ∈ zhTetFinset t ∧ w ∉ C₁)
          (Classical.propDecidable _) (fun hw => some ⟨w, hw.2⟩) (fun _ => none)) =
        outC_of t := by
    intro t
    dsimp only [outC_of]
    congr 1
    funext w
    exact congrArg
      (fun inst => @dite (Option {w : Fin K.n // w ∉ C₁}) (w ∈ zhTetFinset t ∧ w ∉ C₁)
        inst (fun hw => some ⟨w, hw.2⟩) (fun _ => none))
      (Subsingleton.elim _ _)
  have hOutMem : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
      (y : {w : Fin K.n // w ∉ C₁}), y ∈ outC_of t ↔ y.1 ∈ zhTetFinset t := by
    intro t y
    simp only [outC_of, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨w, hw_eq⟩
      by_cases hw : w ∈ zhTetFinset t ∧ w ∉ C₁
      · rw [hDitePos hw] at hw_eq
        have hy : (⟨w, hw.2⟩ : {w : Fin K.n // w ∉ C₁}) = y := Option.some.inj hw_eq
        exact hy ▸ hw.1
      · rw [hDiteNeg hw] at hw_eq
        cases hw_eq
    · intro hy_t
      refine ⟨y.1, ?_⟩
      rw [hDitePos ⟨hy_t, y.2⟩]

  
  have hOutSupp : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
      (t' : Fin N' × Fin N' × Fin N' × Fin N')
      (y : {w : Fin K.n // w ∉ C₁}),
      t' ∈ fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t →
      emb_out y ∈ zhTetFinset t' →
      y.1 ∈ zhTetFinset t := by
    intro t t' y ht' hy_mem
    dsimp only [fc1tpzEmitTet] at ht'
    rw [hInCEq t, hOutCEq t] at ht'
    split at ht'
    · rw [hMapVOpt_eq, hMapVOpt_eq, hMapVOpt_eq, hMapVOpt_eq] at ht'
      dsimp only at ht'
      rcases List.mem_singleton.mp ht' with rfl
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy_mem
      rcases hy_mem with h | h | h | h <;> rw [← hMapV_out y] at h <;>
        have heq := hInj_mapV h <;> simp [zhTetFinset, heq]
    · rw [hMapVOpt_eq, hMapVOpt_eq, hMapVOpt_eq, hMapVOpt_eq] at ht'
      dsimp only at ht'
      rcases List.mem_singleton.mp ht' with rfl
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy_mem
      rcases hy_mem with h | h | h | h <;> rw [← hMapV_out y] at h <;>
        have heq := hInj_mapV h <;> simp [zhTetFinset, heq]
    · rename_i a b x_a x_b _ hout
      rcases List.mem_map.mp ht' with ⟨k, _, rfl⟩
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy_mem
      rcases hy_mem with h | h | h | h
      · have hyw := hInj_emb h
        subst hyw
        by_cases hb_ori : zhTetHasOrientedFace t x_b.1 ((C₁.equivFin.symm a).1)
            ((C₁.equivFin.symm b).1) = true
        · rw [hItePos hb_ori]
          exact (hOutMem t x_a).mp (by rw [hout]; simp)
        · rw [hIteNeg hb_ori]
          exact (hOutMem t x_b).mp (by rw [hout]; simp)
      · have hyw := hInj_emb h
        subst hyw
        by_cases hb_ori : zhTetHasOrientedFace t x_b.1 ((C₁.equivFin.symm a).1)
            ((C₁.equivFin.symm b).1) = true
        · rw [hItePos hb_ori]
          exact (hOutMem t x_b).mp (by rw [hout]; simp)
        · rw [hIteNeg hb_ori]
          exact (hOutMem t x_a).mp (by rw [hout]; simp)
      · exact False.elim (hNe_emb_vMap y _ h)
      · exact False.elim (hNe_emb_vMap y _ h)
    · rename_i i₀ i₁ i₂ w_out _ hout
      split at ht'
      · rename_i _ σ _
        rcases List.mem_map.mp ht' with ⟨τ, _, hτ_eq⟩
        by_cases hpos : zhTetHasOrientedFace t
            ((C₁.equivFin.symm σ.1).1) ((C₁.equivFin.symm σ.2.1).1)
            ((C₁.equivFin.symm σ.2.2).1) = true
        · rw [hItePos hpos] at hτ_eq
          subst hτ_eq
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy_mem
          rcases hy_mem with h | h | h | h
          · exact (hInj_emb h) ▸ (hOutMem t w_out).mp (by rw [hout]; simp)
          · exact False.elim (hNe_emb_vMap y _ h)
          · exact False.elim (hNe_emb_vMap y _ h)
          · exact False.elim (hNe_emb_vMap y _ h)
        · rw [hIteNeg hpos] at hτ_eq
          subst hτ_eq
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy_mem
          rcases hy_mem with h | h | h | h
          · exact (hInj_emb h) ▸ (hOutMem t w_out).mp (by rw [hout]; simp)
          · exact False.elim (hNe_emb_vMap y _ h)
          · exact False.elim (hNe_emb_vMap y _ h)
          · exact False.elim (hNe_emb_vMap y _ h)
      · cases ht'
    · cases ht'

  have hBothOutSupp : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
      (t' : Fin N' × Fin N' × Fin N' × Fin N'),
      t' ∈ fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t →
      ({v₁₀, v₂₀} : Finset (Fin N')) ⊆ zhTetFinset t' →
      ({w₁, w₂} : Finset (Fin K.n)) ⊆ zhTetFinset t := by
    intro t t' ht' hv12
    have hv1 : v₁₀ ∈ zhTetFinset t' := hv12 (Finset.mem_insert_self _ _)
    have hv2 : v₂₀ ∈ zhTetFinset t' :=
      hv12 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hw1 : w₁ ∈ zhTetFinset t := hOutSupp t t' x₁ ht' hv1
    have hw2 : w₂ ∈ zhTetFinset t := hOutSupp t t' x₂ ht' hv2
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hw1
    · exact (Finset.mem_singleton.mp hz') ▸ hw2

  
  obtain ⟨t'₀, ht'₀, hv12_₀⟩ := hEx₀
  obtain ⟨t_wit, ht_wit, ht'₀_em⟩ := List.mem_flatMap.mp ht'₀
  have hw12_wit : ({w₁, w₂} : Finset (Fin K.n)) ⊆ zhTetFinset t_wit :=
    hBothOutSupp t_wit t'₀ ht'₀_em hv12_₀
  let lkK_1 : List (Finset (Fin K.n)) :=
    (K.tets.filter (fun t => decide (w₁ ∈ zhTetFinset t))).map (fun t => zhTetFinset t \ {w₁})
  let lkK_12 : List (Finset (Fin K.n)) :=
    (K.tets.filter (fun t => decide (({w₁, w₂} : Finset (Fin K.n)) ⊆ zhTetFinset t))).map
      (fun t => zhTetFinset t \ {w₁, w₂})
  let VK_12 : Finset (Fin K.n) :=
    Finset.univ.filter (fun z : Fin K.n => ∃ s ∈ lkK_12, z ∈ s)
  have hw₂_mem : w₂ ∈ surf2Verts K.n lkK_1 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w₂, zhTetFinset t_wit \ {w₁}, ?_, ?_⟩
    · exact List.mem_map.mpr
        ⟨t_wit, List.mem_filter.mpr ⟨ht_wit, decide_eq_true (hw12_wit (Finset.mem_insert_self _ _))⟩,
          rfl⟩
    · exact Finset.mem_sdiff.mpr
        ⟨hw12_wit (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
          fun h => hw_ne (Finset.mem_singleton.mp h).symm⟩
  have hLkK_eq : (lkK_1.filter (fun g => decide (w₂ ∈ g))).map (fun g => g \ {w₂}) = lkK_12 := by
    dsimp only [lkK_1, lkK_12]
    rw [List.filter_map, List.filter_filter, List.map_map]
    dsimp only [Function.comp_def]
    have hFlt : K.tets.filter (fun t =>
        decide (w₂ ∈ zhTetFinset t \ {w₁}) && decide (w₁ ∈ zhTetFinset t)) =
        K.tets.filter (fun t => decide (({w₁, w₂} : Finset (Fin K.n)) ⊆ zhTetFinset t)) := by
      refine List.filter_congr fun t _ => ?_
      by_cases hSub : ({w₁, w₂} : Finset (Fin K.n)) ⊆ zhTetFinset t
      · have hw1_t : w₁ ∈ zhTetFinset t := hSub (Finset.mem_insert_self _ _)
        have hw2_t : w₂ ∈ zhTetFinset t \ {w₁} :=
          Finset.mem_sdiff.mpr
            ⟨hSub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
              fun h => hw_ne (Finset.mem_singleton.mp h).symm⟩
        simp [hSub, hw1_t, hw2_t]
      · by_cases hw2_t : w₂ ∈ zhTetFinset t \ {w₁}
        · have hw1_nt : w₁ ∉ zhTetFinset t := by
            intro hw1_t
            apply hSub
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hw1_t
            · exact (Finset.mem_singleton.mp hz') ▸ (Finset.mem_sdiff.mp hw2_t).1
          simp [hSub, hw2_t, hw1_nt]
        · simp [hSub, hw2_t]
    rw [hFlt]
    refine List.map_congr_left fun t _ => ?_
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hFC1_K : IsFC1CombMan3 K := hState.1
  have hConnK : IsSimpleGraphConn VK_12 lkK_12 := by
    dsimp only [lkK_1] at hLkK_eq
    by_cases hBdry₁ : ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ w₁ ∈ f
    · have hDisk := ((hFC1_K.2.2.2.2.2.2 w₁).2 hBdry₁).1
      have hSub := (hDisk.2.2.2.2.1 w₂ hw₂_mem).1
      rw [hLkK_eq] at hSub
      exact hSub
    · have hInt₁ : ∀ f : Finset (Fin K.n), K.isBdryFace f → w₁ ∉ f :=
        fun f hf hw₁ => hBdry₁ ⟨f, hf, hw₁⟩
      have hSurf := ((hFC1_K.2.2.2.2.2.2 w₁).1 hInt₁).1
      have hSub := (hSurf.2.2.2.2 w₂ hw₂_mem).1
      rw [hLkK_eq] at hSub
      exact hSub

  
  let R' : Fin N' → Fin N' → Prop := fun a b => ∃ s ∈ lkEdges₀, a ∈ s ∧ b ∈ s
  have hSymmR' : ∀ {p q : Fin N'},
      Relation.ReflTransGen R' p q → Relation.ReflTransGen R' q p := by
    intro p q hpq
    refine @Relation.ReflTransGen.head_induction_on _ R' q
      (fun x _ => Relation.ReflTransGen R' q x) p hpq Relation.ReflTransGen.refl ?_
    intro a c hac _ ih
    rcases hac with ⟨s, hs, ha, hc⟩
    exact Relation.ReflTransGen.tail ih ⟨s, hs, hc, ha⟩

  obtain ⟨_, _, _, _, _, hOri1, _, hF1_iff, _, _, _, hFullE_C1, _, _, _⟩ := hSel
  have hCoarseDir : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
      t ∈ K.tets →
      ∀ a b : Fin C₁.card, a < b →
        vOf a ∈ zhTetFinset t → vOf b ∈ zhTetFinset t →
        (a, b) ∈ combDirEdges tris_ori := by
    intro t ht a b hab hva hvb
    have hab_ne : a ≠ b := ne_of_lt hab
    have hvab_ne : vOf a ≠ vOf b := fun h => hab_ne (hInj_vOf h)
    let e : Finset (Fin K.n) := {vOf a, vOf b}
    have he_card : e.card = 2 := Finset.card_pair hvab_ne
    have he_sub_C1 : e ⊆ C₁ := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact (C₁.equivFin.symm a).2
      · rw [Finset.mem_singleton.mp hz']
        exact (C₁.equivFin.symm b).2
    have he_sub_t : e ⊆ zhTetFinset t := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hva
      · rw [Finset.mem_singleton.mp hz']
        exact hvb
    have he_surf : e ∈ surf2Edges K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₁))) :=
      hFullE_C1 e he_card he_sub_C1 ⟨t, ht, he_sub_t⟩
    obtain ⟨f, hf_F1, he_sub_f⟩ := (Finset.mem_filter.mp he_surf).2.2
    obtain ⟨σ, hσ_mem, rfl⟩ := (hF1_iff f).mp hf_F1
    have hva_f : vOf a ∈ ({vOf σ.1, vOf σ.2.1, vOf σ.2.2} : Finset (Fin K.n)) :=
      he_sub_f (Finset.mem_insert_self _ _)
    have hvb_f : vOf b ∈ ({vOf σ.1, vOf σ.2.1, vOf σ.2.2} : Finset (Fin K.n)) :=
      he_sub_f (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have ha_3 : a = σ.1 ∨ a = σ.2.1 ∨ a = σ.2.2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hva_f
      rcases hva_f with h | h | h
      · exact Or.inl (hInj_vOf h)
      · exact Or.inr (Or.inl (hInj_vOf h))
      · exact Or.inr (Or.inr (hInj_vOf h))
    have hb_3 : b = σ.1 ∨ b = σ.2.1 ∨ b = σ.2.2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvb_f
      rcases hvb_f with h | h | h
      · exact Or.inl (hInj_vOf h)
      · exact Or.inr (Or.inl (hInj_vOf h))
      · exact Or.inr (Or.inr (hInj_vOf h))
    have hDirOrRev : (a, b) ∈ combDirEdges tris_ori ∨ (b, a) ∈ combDirEdges tris_ori := by
      rcases ha_3 with rfl | rfl | rfl <;> rcases hb_3 with rfl | rfl | rfl
      · exact absurd rfl hab_ne
      · exact Or.inl (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
      · exact Or.inr (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
      · exact Or.inr (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
      · exact absurd rfl hab_ne
      · exact Or.inl (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
      · exact Or.inl (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
      · exact Or.inr (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
      · exact absurd rfl hab_ne
    rcases hDirOrRev with hdir | hrev
    · exact hdir
    · exact hOri1.2.2.2.2.2.1 (b, a) hrev

  have hLocalTet : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
      t ∈ K.tets →
      ({w₁, w₂} : Finset (Fin K.n)) ⊆ zhTetFinset t →
      let s_K := zhTetFinset t \ {w₁, w₂}
      (∀ y₁ ∈ s_K, ∀ y₂ ∈ s_K,
        mapV y₁ ∈ lkVerts₀ ∧ Relation.ReflTransGen R' (mapV y₁) (mapV y₂)) ∧
      (∀ t'' ∈ fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t,
        ({v₁₀, v₂₀} : Finset (Fin N')) ⊆ zhTetFinset t'' →
        ∀ q ∈ zhTetFinset t'' \ {v₁₀, v₂₀},
          ∃ y ∈ s_K, Relation.ReflTransGen R' q (mapV y)) := by
    intro t ht hw12
    dsimp only
    let s_K : Finset (Fin K.n) := zhTetFinset t \ {w₁, w₂}
    have hFinishDirect :
        fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t =
          [(mapV t.1, mapV t.2.1, mapV t.2.2.1, mapV t.2.2.2)] →
        (∀ y₁ ∈ s_K, ∀ y₂ ∈ s_K,
          mapV y₁ ∈ lkVerts₀ ∧ Relation.ReflTransGen R' (mapV y₁) (mapV y₂)) ∧
        (∀ t'' ∈ fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t,
          ({v₁₀, v₂₀} : Finset (Fin N')) ⊆ zhTetFinset t'' →
          ∀ q ∈ zhTetFinset t'' \ {v₁₀, v₂₀},
            ∃ y ∈ s_K, Relation.ReflTransGen R' q (mapV y)) := by
      intro hEmitEq
      let t' : Fin N' × Fin N' × Fin N' × Fin N' :=
        (mapV t.1, mapV t.2.1, mapV t.2.2.1, mapV t.2.2.2)
      have ht'_finset : zhTetFinset t' = (zhTetFinset t).image mapV := by
        simp [t', zhTetFinset, Finset.image_insert, Finset.image_singleton]
      have hw12_img : ({w₁, w₂} : Finset (Fin K.n)).image mapV = {v₁₀, v₂₀} := by
        rw [Finset.image_insert, Finset.image_singleton, hMapV_out x₁, hMapV_out x₂]
      have hv12_sub' : ({v₁₀, v₂₀} : Finset (Fin N')) ⊆ zhTetFinset t' := by
        rw [← hw12_img, ht'_finset]
        exact Finset.image_subset_image hw12
      have ht'_sdiff : zhTetFinset t' \ {v₁₀, v₂₀} = s_K.image mapV := by
        rw [ht'_finset, ← hw12_img, ← Finset.image_sdiff _ _ hInj_mapV]
      have ht'_tets : t' ∈ tets' :=
        List.mem_flatMap.mpr ⟨t, ht, by rw [hEmitEq]; exact List.mem_singleton_self _⟩
      have hs_mem_lk : s_K.image mapV ∈ lkEdges₀ :=
        List.mem_map.mpr
          ⟨t', List.mem_filter.mpr ⟨ht'_tets, decide_eq_true hv12_sub'⟩, ht'_sdiff⟩
      constructor
      · intro y₁ hy₁ y₂ hy₂
        refine ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, s_K.image mapV, hs_mem_lk, Finset.mem_image_of_mem mapV hy₁⟩,
          Relation.ReflTransGen.single
            ⟨s_K.image mapV, hs_mem_lk,
              Finset.mem_image_of_mem mapV hy₁, Finset.mem_image_of_mem mapV hy₂⟩⟩
      · intro t'' ht'' _ q hq
        rw [hEmitEq] at ht''
        rcases List.mem_singleton.mp ht'' with rfl
        rw [ht'_sdiff] at hq
        rcases Finset.mem_image.mp hq with ⟨y, hy, rfl⟩
        exact ⟨y, hy, Relation.ReflTransGen.refl⟩

    let inC := inC_of t
    let outC := outC_of t
    have hinC_nodup : inC.Nodup := (List.nodup_finRange C₁.card).filter _
    have hinC_pw : inC.Pairwise (· < ·) := (List.pairwise_lt_finRange C₁.card).filter _
    have hinC_mem : ∀ i : Fin C₁.card, i ∈ inC ↔ vOf i ∈ zhTetFinset t := by
      intro i
      simp [inC, inC_of, List.mem_finRange]
    have hinC_set : (inC.map vOf).toFinset = zhTetFinset t ∩ C₁ := by
      ext z
      simp only [List.mem_toFinset, List.mem_map, hinC_mem, Finset.mem_inter]
      constructor
      · rintro ⟨i, hi_t, rfl⟩
        exact ⟨hi_t, (C₁.equivFin.symm i).2⟩
      · rintro ⟨hz_t, hz_C1⟩
        refine ⟨C₁.equivFin ⟨z, hz_C1⟩, ?_, ?_⟩
        · dsimp only [vOf]; rw [C₁.equivFin.symm_apply_apply]; exact hz_t
        · dsimp only [vOf]; rw [C₁.equivFin.symm_apply_apply]
    have hinC_len : inC.length = (zhTetFinset t ∩ C₁).card := by
      have h1 : (inC.map vOf).Nodup := hinC_nodup.map hInj_vOf
      have h2 : (inC.map vOf).toFinset.card = (inC.map vOf).length :=
        List.toFinset_card_of_nodup h1
      rw [hinC_set, List.length_map] at h2
      exact h2.symm

    have houtC_nodup : outC.Nodup := by
      refine List.Nodup.filterMap ?_ (List.nodup_finRange K.n)
      intro a a' b hb hb'
      rw [Option.mem_def] at hb hb'
      by_cases ha : a ∈ zhTetFinset t ∧ a ∉ C₁
      · rw [hDitePos ha] at hb
        have hba : (⟨a, ha.2⟩ : {w : Fin K.n // w ∉ C₁}) = b := Option.some.inj hb
        by_cases ha' : a' ∈ zhTetFinset t ∧ a' ∉ C₁
        · rw [hDitePos ha'] at hb'
          have hba' : (⟨a', ha'.2⟩ : {w : Fin K.n // w ∉ C₁}) = b := Option.some.inj hb'
          exact congrArg Subtype.val (hba.trans hba'.symm)
        · rw [hDiteNeg ha'] at hb'; cases hb'
      · rw [hDiteNeg ha] at hb; cases hb
    have houtC_set : (outC.map Subtype.val).toFinset = zhTetFinset t \ C₁ := by
      ext z
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_sdiff]
      constructor
      · rintro ⟨y, hy_out, rfl⟩
        exact ⟨(hOutMem t y).mp hy_out, y.2⟩
      · rintro ⟨hz_t, hz_not⟩
        exact ⟨⟨z, hz_not⟩, (hOutMem t ⟨z, hz_not⟩).mpr hz_t, rfl⟩
    have houtC_len : outC.length = (zhTetFinset t \ C₁).card := by
      have h1 : (outC.map Subtype.val).Nodup := houtC_nodup.map Subtype.val_injective
      have h2 : (outC.map Subtype.val).toFinset.card = (outC.map Subtype.val).length :=
        List.toFinset_card_of_nodup h1
      rw [houtC_set, List.length_map] at h2
      exact h2.symm
    have hlen_sum : inC.length + outC.length = 4 := by
      rw [hinC_len, houtC_len, Finset.card_inter_add_card_sdiff, hFC1_K.2.2.1 t ht]
    have hw12_sdiff : ({w₁, w₂} : Finset (Fin K.n)) ⊆ zhTetFinset t \ C₁ := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_sdiff.mpr ⟨hw12 (Finset.mem_insert_self _ _), x₁.2⟩
      · rw [Finset.mem_singleton.mp hz']
        exact Finset.mem_sdiff.mpr
          ⟨hw12 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), x₂.2⟩
    have hout_ge2 : 2 ≤ outC.length := by
      rw [houtC_len, ← Finset.card_pair hw_ne]
      exact Finset.card_le_card hw12_sdiff
    have hin_le2 : inC.length ≤ 2 := by omega

    rcases hin_eq : inC with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · 
      have hout4 : outC.length = 4 := by
        rw [hin_eq] at hlen_sum
        simp only [List.length_nil, zero_add] at hlen_sum
        exact hlen_sum
      rcases hout_eq : outC with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, _ | ⟨y₃, _ | ⟨y₄, ys⟩⟩⟩⟩⟩
      · simp only [hout_eq, List.length_nil] at hout4; omega
      · simp only [hout_eq, List.length_cons, List.length_nil] at hout4; omega
      · simp only [hout_eq, List.length_cons, List.length_nil] at hout4; omega
      · simp only [hout_eq, List.length_cons, List.length_nil] at hout4; omega
      · apply hFinishDirect
        dsimp only [fc1tpzEmitTet]
        rw [hInCEq t, hOutCEq t]
        have hin_eq' : inC_of t = [] := hin_eq
        have hout_eq' : outC_of t = [y₀, y₁, y₂, y₃] := hout_eq
        rw [hin_eq', hout_eq']
        dsimp only
        rw [hMapVOpt_eq, hMapVOpt_eq, hMapVOpt_eq, hMapVOpt_eq]
      · simp only [hout_eq, List.length_cons] at hout4; omega
    · 
      have hout3 : outC.length = 3 := by
        rw [hin_eq] at hlen_sum
        simp only [List.length_cons, List.length_nil] at hlen_sum
        omega
      rcases hout_eq : outC with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, _ | ⟨y₃, ys⟩⟩⟩⟩
      · simp only [hout_eq, List.length_nil] at hout3; omega
      · simp only [hout_eq, List.length_cons, List.length_nil] at hout3; omega
      · simp only [hout_eq, List.length_cons, List.length_nil] at hout3; omega
      · apply hFinishDirect
        dsimp only [fc1tpzEmitTet]
        rw [hInCEq t, hOutCEq t]
        have hin_eq' : inC_of t = [a] := hin_eq
        have hout_eq' : outC_of t = [y₀, y₁, y₂] := hout_eq
        rw [hin_eq', hout_eq']
        dsimp only
        rw [hMapVOpt_eq, hMapVOpt_eq, hMapVOpt_eq, hMapVOpt_eq]
      · simp only [hout_eq, List.length_cons] at hout3; omega
    · 
      have hout2 : outC.length = 2 := by
        rw [hin_eq] at hlen_sum
        simp only [List.length_cons, List.length_nil] at hlen_sum
        omega
      rcases hout_eq : outC with _ | ⟨x_a, _ | ⟨x_b, _ | ⟨x_c, ys⟩⟩⟩
      · simp only [hout_eq, List.length_nil] at hout2; omega
      · simp only [hout_eq, List.length_cons, List.length_nil] at hout2; omega
      · have hab : a < b := by
          rw [hin_eq] at hinC_pw
          exact (List.pairwise_cons.mp hinC_pw).1 b (List.mem_singleton_self b)
        have hab_ne : a ≠ b := ne_of_lt hab
        have hvab_ne : vOf a ≠ vOf b := fun h => hab_ne (hInj_vOf h)
        have hva_t : vOf a ∈ zhTetFinset t :=
          (hinC_mem a).mp (by rw [hin_eq]; simp)
        have hvb_t : vOf b ∈ zhTetFinset t :=
          (hinC_mem b).mp (by rw [hin_eq]; simp)
        have hDisj_w_v : Disjoint ({w₁, w₂} : Finset (Fin K.n)) {vOf a, vOf b} := by
          rw [Finset.disjoint_left]
          intro z hzw hzv
          have hz_not : z ∉ C₁ := by
            rcases Finset.mem_insert.mp hzw with rfl | hz'
            · exact x₁.2
            · rw [Finset.mem_singleton.mp hz']; exact x₂.2
          have hz_in : z ∈ C₁ := by
            rcases Finset.mem_insert.mp hzv with rfl | hz'
            · exact (C₁.equivFin.symm a).2
            · rw [Finset.mem_singleton.mp hz']; exact (C₁.equivFin.symm b).2
          exact hz_not hz_in
        have hSub_union : ({w₁, w₂} ∪ {vOf a, vOf b} : Finset (Fin K.n)) ⊆ zhTetFinset t := by
          refine Finset.union_subset hw12 ?_
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hva_t
          · rw [Finset.mem_singleton.mp hz']; exact hvb_t
        have hCard_union : ({w₁, w₂} ∪ {vOf a, vOf b} : Finset (Fin K.n)).card = 4 := by
          rw [Finset.card_union_of_disjoint hDisj_w_v, Finset.card_pair hw_ne,
            Finset.card_pair hvab_ne]
        have ht_eq_union : zhTetFinset t = {w₁, w₂} ∪ {vOf a, vOf b} :=
          (Finset.eq_of_subset_of_card_le hSub_union
            (by rw [hCard_union, hFC1_K.2.2.1 t ht])).symm
        have hsK_eq : s_K = {vOf a, vOf b} := by
          dsimp only [s_K]
          rw [ht_eq_union]
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hzw | hzv, hnw⟩
            · exact False.elim (hnw hzw)
            · exact hzv
          · intro hzv
            exact ⟨Or.inr hzv, fun hzw => Finset.disjoint_left.mp hDisj_w_v hzw hzv⟩

        have hxab_ne : x_a ≠ x_b := by
          rw [hout_eq] at houtC_nodup
          exact fun h => (List.nodup_cons.mp houtC_nodup).1 (List.mem_singleton.mpr h)
        have hx1_mem : x₁ ∈ ([x_a, x_b] : List {w : Fin K.n // w ∉ C₁}) := by
          rw [← hout_eq]
          exact (hOutMem t x₁).mpr (hw12 (Finset.mem_insert_self _ _))
        have hx2_mem : x₂ ∈ ([x_a, x_b] : List {w : Fin K.n // w ∉ C₁}) := by
          rw [← hout_eq]
          exact (hOutMem t x₂).mpr
            (hw12 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        have hSub_x : ({x₁, x₂} : Finset {w : Fin K.n // w ∉ C₁}) ⊆ {x_a, x_b} := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · simp only [List.mem_cons] at hx1_mem
            rcases hx1_mem with rfl | rfl | hnil
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            · cases hnil
          · rw [Finset.mem_singleton.mp hy']
            simp only [List.mem_cons] at hx2_mem
            rcases hx2_mem with rfl | rfl | hnil
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            · cases hnil
        have hSet_x : ({x_a, x_b} : Finset {w : Fin K.n // w ∉ C₁}) = {x₁, x₂} :=
          (Finset.eq_of_subset_of_card_le hSub_x
            (by rw [Finset.card_pair hxab_ne, Finset.card_pair hx_ne])).symm
        have hEmb_xab : ({emb_out x_a, emb_out x_b} : Finset (Fin N')) = {v₁₀, v₂₀} := by
          have hImg := congrArg (Finset.image emb_out) hSet_x
          simpa only [Finset.image_insert, Finset.image_singleton] using hImg

        let b_ori : Bool := zhTetHasOrientedFace t x_b.1 (vOf a) (vOf b)
        let w₀ : {w : Fin K.n // w ∉ C₁} :=
          @ite _ (b_ori = true) (Classical.propDecidable _) x_a x_b
        let w₁' : {w : Fin K.n // w ∉ C₁} :=
          @ite _ (b_ori = true) (Classical.propDecidable _) x_b x_a
        have hw01_pair : ({emb_out w₀, emb_out w₁'} : Finset (Fin N')) = {v₁₀, v₂₀} := by
          dsimp only [w₀, w₁']
          by_cases hb_ori : b_ori = true
          · rw [hItePos hb_ori, hItePos hb_ori]
            exact hEmb_xab
          · rw [hIteNeg hb_ori, hIteNeg hb_ori, Finset.pair_comm]
            exact hEmb_xab

        set ch := fc1tpzChCan tris₂ ι_surf a b
        have hEmit2 : fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t =
            (List.finRange (ch.length - 1)).map (fun k =>
              let u₀ := ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
              let u₁ := ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
              (emb_out w₀, emb_out w₁', vMap u₀, vMap u₁)) := by
          dsimp only [fc1tpzEmitTet]
          rw [hInCEq t, hOutCEq t]
          have hin_eq' : inC_of t = [a, b] := hin_eq
          have hout_eq' : outC_of t = [x_a, x_b] := hout_eq
          rw [hin_eq', hout_eq']

        have hab_dir : (a, b) ∈ combDirEdges tris_ori :=
          hCoarseDir t ht a b hab hva_t hvb_t
        have hChEx := hRef.2.2.2.2.2.2 a b hab_dir
        have hChEx_cl :
            letI := Classical.propDecidable
            let F₂_std := tris₂.map dTriFinset
            ∃ ch' : List (Fin N₂),
              2 ≤ ch'.length ∧
              ch'.Nodup ∧
              (∀ h0 : 0 < ch'.length, ι_surf (Pi.single (ch'[0]'h0) 1) = Pi.single a 1) ∧
              (∀ hL : ch'.length - 1 < ch'.length,
                ι_surf (Pi.single (ch'[ch'.length - 1]'hL) 1) = Pi.single b 1) ∧
              (∀ k : ℕ, ∀ hk : k + 1 < ch'.length,
                let u₀ := ch'[k]'(Nat.lt_of_succ_lt hk)
                let u₁ := ch'[k + 1]'hk
                ι_surf (Pi.single u₀ 1) b < ι_surf (Pi.single u₁ 1) b ∧
                (u₀, u₁) ∈ combDirEdges tris₂) ∧
              (∀ u : Fin N₂, ι_surf (Pi.single u 1) ∈ simplexCarrier C₁.card {a, b} ↔ u ∈ ch') ∧
              (∀ e ∈ surf2Edges N₂ F₂_std,
                (∀ u ∈ e, ι_surf (Pi.single u 1) ∈ simplexCarrier C₁.card {a, b}) →
                ∃ k : ℕ, ∃ hk : k + 1 < ch'.length,
                  e = {ch'[k]'(Nat.lt_of_succ_lt hk), ch'[k + 1]'hk}) := by
          dsimp only
          rw [hInstFin N₂, hInstFin C₁.card]
          exact hChEx
        have hCh_eq : ch = Classical.choose hChEx_cl := by
          dsimp only [ch, fc1tpzChCan]
          rw [hDitePos hChEx_cl]
        have hCh_spec := Classical.choose_spec hChEx_cl
        dsimp only at hCh_spec
        rw [← hCh_eq, hInstFin N₂, hInstFin C₁.card] at hCh_spec
        have hChLen : 2 ≤ ch.length := hCh_spec.1
        have hCh0_eq : ch[0]'(by omega) = cornerOf a :=
          hCorner_uniq a _ (hCh_spec.2.2.1 (by omega))
        have hChLast_eq : ch[ch.length - 1]'(by omega) = cornerOf b :=
          hCorner_uniq b _ (hCh_spec.2.2.2.1 (by omega))
        have hvCh0 : vMap (ch[0]'(by omega)) = mapV (vOf a) := by
          rw [hCh0_eq, hMapV_vOf a]
        have hvChLast : vMap (ch[ch.length - 1]'(by omega)) = mapV (vOf b) := by
          rw [hChLast_eq, hMapV_vOf b]

        have hChEdge : ∀ (k : ℕ) (hk : k + 1 < ch.length),
            ({vMap (ch[k]'(Nat.lt_of_succ_lt hk)), vMap (ch[k + 1]'hk)} : Finset (Fin N')) ∈
              lkEdges₀ := by
          intro k hk
          let kf : Fin (ch.length - 1) := ⟨k, by omega⟩
          let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
          let u₁ := ch[k + 1]'hk
          let t'_k : Fin N' × Fin N' × Fin N' × Fin N' :=
            (emb_out w₀, emb_out w₁', vMap u₀, vMap u₁)
          have ht'_em : t'_k ∈ fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t := by
            rw [hEmit2]
            exact List.mem_map.mpr ⟨kf, List.mem_finRange kf, rfl⟩
          have ht'_tets : t'_k ∈ tets' := List.mem_flatMap.mpr ⟨t, ht, ht'_em⟩
          have ht'_set : zhTetFinset t'_k = {v₁₀, v₂₀} ∪ {vMap u₀, vMap u₁} := by
            calc zhTetFinset t'_k
                = ({emb_out w₀, emb_out w₁'} : Finset (Fin N')) ∪ {vMap u₀, vMap u₁} := by
                    ext z; simp [t'_k, zhTetFinset]; tauto
              _ = {v₁₀, v₂₀} ∪ {vMap u₀, vMap u₁} := by rw [hw01_pair]
          have hv12_k : ({v₁₀, v₂₀} : Finset (Fin N')) ⊆ zhTetFinset t'_k := by
            rw [ht'_set]
            exact Finset.subset_union_left
          have ht'_sdiff : zhTetFinset t'_k \ {v₁₀, v₂₀} = {vMap u₀, vMap u₁} := by
            rw [ht'_set]
            ext z
            simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · rintro ⟨hz12 | hzu, hn12⟩
              · exact False.elim (hn12 hz12)
              · exact hzu
            · intro hzu
              refine ⟨Or.inr hzu, ?_⟩
              rcases hzu with rfl | rfl <;> rintro (h | h)
              · exact hNe_emb_vMap x₁ u₀ h.symm
              · exact hNe_emb_vMap x₂ u₀ h.symm
              · exact hNe_emb_vMap x₁ u₁ h.symm
              · exact hNe_emb_vMap x₂ u₁ h.symm
          exact List.mem_map.mpr
            ⟨t'_k, List.mem_filter.mpr ⟨ht'_tets, decide_eq_true hv12_k⟩, ht'_sdiff⟩

        have hChVert : ∀ (m : ℕ) (hm : m < ch.length), vMap (ch[m]'hm) ∈ lkVerts₀ := by
          intro m hm
          by_cases hm0 : m = 0
          · subst hm0
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, _, hChEdge 0 (by omega), Finset.mem_insert_self _ _⟩
          · have hm_pred : (m - 1) + 1 < ch.length := by omega
            have he := hChEdge (m - 1) hm_pred
            have hidx : ch[(m - 1) + 1]'hm_pred = ch[m]'hm := by congr 1; omega
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, he, ?_⟩
            rw [hidx]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

        have hChWalk : ∀ (m : ℕ) (hm : m < ch.length),
            Relation.ReflTransGen R' (vMap (ch[0]'(by omega))) (vMap (ch[m]'hm)) := by
          intro m
          induction m with
          | zero =>
            intro _
            exact Relation.ReflTransGen.refl
          | succ m ih =>
            intro hm
            have hm' : m < ch.length := Nat.lt_of_succ_lt hm
            exact Relation.ReflTransGen.tail (ih hm')
              ⟨{vMap (ch[m]'hm'), vMap (ch[m + 1]'hm)}, hChEdge m hm,
                Finset.mem_insert_self _ _,
                Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

        have hWalk_ab : Relation.ReflTransGen R' (mapV (vOf a)) (mapV (vOf b)) := by
          have hw := hChWalk (ch.length - 1) (by omega)
          rwa [hvCh0, hvChLast] at hw
        have hVert_a : mapV (vOf a) ∈ lkVerts₀ := by
          rw [← hvCh0]
          exact hChVert 0 (by omega)
        have hVert_b : mapV (vOf b) ∈ lkVerts₀ := by
          rw [← hvChLast]
          exact hChVert (ch.length - 1) (by omega)

        constructor
        · intro y₁ hy₁ y₂ hy₂
          change y₁ ∈ s_K at hy₁
          change y₂ ∈ s_K at hy₂
          rw [hsK_eq] at hy₁ hy₂
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy₁ hy₂
          rcases hy₁ with rfl | rfl <;> rcases hy₂ with rfl | rfl
          · exact ⟨hVert_a, Relation.ReflTransGen.refl⟩
          · exact ⟨hVert_a, hWalk_ab⟩
          · exact ⟨hVert_b, hSymmR' hWalk_ab⟩
          · exact ⟨hVert_b, Relation.ReflTransGen.refl⟩
        · intro t'' ht'' _ q hq
          rw [hEmit2] at ht''
          rcases List.mem_map.mp ht'' with ⟨kf, _, rfl⟩
          have hk0 : kf.val < ch.length := Nat.lt_of_lt_of_le kf.isLt (Nat.sub_le _ _)
          have hk1 : kf.val + 1 < ch.length := Nat.add_lt_of_lt_sub kf.isLt
          have hq_mem : q = vMap (ch[kf.val]'hk0) ∨ q = vMap (ch[kf.val + 1]'hk1) := by
            obtain ⟨hq_in, hq_not⟩ := Finset.mem_sdiff.mp hq
            have hq_un : q ∈ ({v₁₀, v₂₀} : Finset (Fin N')) ∪
                {vMap (ch[kf.val]'hk0), vMap (ch[kf.val + 1]'hk1)} := by
              rw [← hw01_pair]
              simp only [zhTetFinset, Finset.mem_union, Finset.mem_insert,
                Finset.mem_singleton] at hq_in ⊢
              tauto
            rcases Finset.mem_union.mp hq_un with h12 | hu
            · exact False.elim (hq_not h12)
            · simpa [Finset.mem_insert, Finset.mem_singleton] using hu
          have hva_sK : vOf a ∈ s_K := by
            rw [hsK_eq]
            exact Finset.mem_insert_self _ _
          rcases hq_mem with rfl | rfl
          · refine ⟨vOf a, hva_sK, ?_⟩
            rw [← hvCh0]
            exact hSymmR' (hChWalk kf.val hk0)
          · refine ⟨vOf a, hva_sK, ?_⟩
            rw [← hvCh0]
            exact hSymmR' (hChWalk (kf.val + 1) hk1)
      · simp only [hout_eq, List.length_cons] at hout2; omega
    · rw [hin_eq] at hin_le2
      simp only [List.length_cons] at hin_le2
      omega

  
  let R_K : Fin K.n → Fin K.n → Prop := fun a b => ∃ s ∈ lkK_12, a ∈ s ∧ b ∈ s
  have hStepLift : ∀ {a b : Fin K.n}, R_K a b → Relation.ReflTransGen R' (mapV a) (mapV b) := by
    rintro a b ⟨s_K, hs_K, ha, hb⟩
    rcases List.mem_map.mp hs_K with ⟨t, ht_flt, rfl⟩
    obtain ⟨ht, hw12_dec⟩ := List.mem_filter.mp ht_flt
    have hw12 : ({w₁, w₂} : Finset (Fin K.n)) ⊆ zhTetFinset t := of_decide_eq_true hw12_dec
    exact ((hLocalTet t ht hw12).1 a ha b hb).2
  have hPushWalk : ∀ {z₁ z₂ : Fin K.n},
      Relation.ReflTransGen R_K z₁ z₂ → Relation.ReflTransGen R' (mapV z₁) (mapV z₂) := by
    intro z₁ z₂ hwalk
    refine @Relation.ReflTransGen.head_induction_on _ R_K z₂
      (fun x _ => Relation.ReflTransGen R' (mapV x) (mapV z₂)) z₁ hwalk
      Relation.ReflTransGen.refl ?_
    intro a c hac _ ih
    exact (hStepLift hac).trans ih

  have hVertsNe : lkVerts₀.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hConnK.1
    obtain ⟨s₀, hs₀, hz₀_s⟩ := (Finset.mem_filter.mp hz₀).2
    rcases List.mem_map.mp hs₀ with ⟨t₀_K, ht₀_flt, rfl⟩
    obtain ⟨ht₀_K, hw12_dec⟩ := List.mem_filter.mp ht₀_flt
    have hw12_0 : ({w₁, w₂} : Finset (Fin K.n)) ⊆ zhTetFinset t₀_K :=
      of_decide_eq_true hw12_dec
    exact ⟨mapV z₀, ((hLocalTet t₀_K ht₀_K hw12_0).1 z₀ hz₀_s z₀ hz₀_s).1⟩

  have hAnchor : ∀ q ∈ lkVerts₀,
      ∃ y ∈ VK_12, Relation.ReflTransGen R' q (mapV y) := by
    intro q hq
    obtain ⟨s', hs', hq_s'⟩ := (Finset.mem_filter.mp hq).2
    rcases List.mem_map.mp hs' with ⟨t', ht'_flt, rfl⟩
    obtain ⟨ht'_tets, hv12_dec⟩ := List.mem_filter.mp ht'_flt
    have hv12 : ({v₁₀, v₂₀} : Finset (Fin N')) ⊆ zhTetFinset t' := of_decide_eq_true hv12_dec
    obtain ⟨t, ht, ht'_em⟩ := List.mem_flatMap.mp ht'_tets
    have hw12 : ({w₁, w₂} : Finset (Fin K.n)) ⊆ zhTetFinset t :=
      hBothOutSupp t t' ht'_em hv12
    obtain ⟨y, hy_sK, hwalk_qy⟩ := (hLocalTet t ht hw12).2 t' ht'_em hv12 q hq_s'
    have hsK_mem : zhTetFinset t \ {w₁, w₂} ∈ lkK_12 :=
      List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hw12⟩, rfl⟩
    have hy_VK : y ∈ VK_12 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, zhTetFinset t \ {w₁, w₂}, hsK_mem, hy_sK⟩
    exact ⟨y, hy_VK, hwalk_qy⟩

  have hGoal₀ : IsSimpleGraphConn lkVerts₀ lkEdges₀ := by
    refine ⟨hVertsNe, ?_⟩
    intro q₁ hq₁ q₂ hq₂
    obtain ⟨y₁, hy₁, hwalk₁⟩ := hAnchor q₁ hq₁
    obtain ⟨y₂, hy₂, hwalk₂⟩ := hAnchor q₂ hq₂
    have hmid : Relation.ReflTransGen R' (mapV y₁) (mapV y₂) :=
      hPushWalk (hConnK.2 y₁ hy₁ y₂ hy₂)
    exact hwalk₁.trans (hmid.trans (hSymmR' hwalk₂))

  exact hGoal₀


theorem fc1tpzve_torus_edge_link_conn : ∀ (W₁₁ : ZHCombMan3)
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
      (let K' := fc1tpzMan K C₁ tris_ori N₂ tris₂ ι_surf
       ∀ u₁ u₂ : Fin N₂,
         u₁ ≠ u₂ →
         let v₁ : Fin K'.n := fc1tpzVMap C₁ N₂ u₁
         let v₂ : Fin K'.n := fc1tpzVMap C₁ N₂ u₂
         (∃ t' ∈ K'.tets, ({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t') →
         (let lkEdges := (K'.tets.filter (fun t' =>
            decide (({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t'))).map
            (fun t' => zhTetFinset t' \ {v₁, v₂})
          let lkVerts := Finset.univ.filter (fun q : Fin K'.n => ∃ s ∈ lkEdges, q ∈ s)
          IsSimpleGraphConn lkVerts lkEdges)) :=
by
  intro W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop C₁ tris_ori N₂ tris₂ ι_surf
    hState hSel hRef hPatch hCarr
  dsimp only [fc1tpzMan]
  intro u₁ u₂ hu_ne hEx
  let N_out : ℕ := fc1tpzNOut C₁
  let N' : ℕ := fc1tpzNOut C₁ + N₂
  let tets' : List (Fin N' × Fin N' × Fin N' × Fin N') :=
    K.tets.flatMap (fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf)
  let emb_out : {w : Fin K.n // w ∉ C₁} → Fin N' := fc1tpzEmbOut C₁ N₂
  let vMap : Fin N₂ → Fin N' := fc1tpzVMap C₁ N₂
  let vOf : Fin C₁.card → Fin K.n := fun i => (C₁.equivFin.symm i).1
  let v₁ : Fin N' := vMap u₁
  let v₂ : Fin N' := vMap u₂
  let p₁ : Fin C₁.card → ℝ := ι_surf (Pi.single u₁ 1)
  let p₂ : Fin C₁.card → ℝ := ι_surf (Pi.single u₂ 1)
  let lkEdges : List (Finset (Fin N')) :=
    (tets'.filter (fun t' =>
      decide (({v₁, v₂} : Finset (Fin N')) ⊆ zhTetFinset t'))).map
      (fun t' => zhTetFinset t' \ {v₁, v₂})
  let lkVerts : Finset (Fin N') :=
    Finset.univ.filter (fun q : Fin N' => ∃ s ∈ lkEdges, q ∈ s)
  change IsSimpleGraphConn lkVerts lkEdges

  rcases (by
    rcases hState with ⟨hManK, _, _, _, _, _, _, _, _, _, _, hNotSubX0, _, hNoBdryX0, _⟩
    exact And.intro hManK.2.2.1 (And.intro hManK.2.2.2.2.2.2 (And.intro hNotSubX0 hNoBdryX0))) with
    ⟨hCard4K, hVertLinkK, hNotSubX0, hNoBdryX0⟩
  clear hState
  let F₁ : List (Finset (Fin K.n)) := (fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₁))
  rcases (by
    rcases hSel with ⟨_, hC1_sub_X0, _, _, _, hOri1, hNodupMap1, hF1_iff, hTPos,
      _, _, _, hFullFaceC1, _, _⟩
    rcases hOri1 with ⟨_, _, _, hDist1, hNodupDir1, hSymmDir1, _, _⟩
    exact And.intro hC1_sub_X0 (And.intro hDist1 (And.intro hNodupDir1 (And.intro hSymmDir1
      (And.intro hNodupMap1 (And.intro hF1_iff (And.intro hTPos hFullFaceC1))))))) with
    ⟨hC1_sub_X0, hDist1, hNodupDir1, hSymmDir1, hNodupMap1, hF1_iff, hTPos, hFullFaceC1⟩
  clear hSel
  rcases (by
    rcases hRef with ⟨hOri2, _, _, _, hCornerUniq, _, hChainEx⟩
    rcases hOri2 with ⟨_, _, _, hDist2, hNodupDir2, hSymmDir2, _, _⟩
    exact And.intro hDist2 (And.intro hNodupDir2 (And.intro hSymmDir2
      (And.intro hCornerUniq hChainEx)))) with
    ⟨hDist2, hNodupDir2, hSymmDir2, hCornerUniq, hChainEx⟩
  clear hRef
  rcases (by
    rcases hPatch with ⟨hPatchOwner, _, hPatchChain⟩
    exact And.intro hPatchOwner hPatchChain) with ⟨hPatchOwner, hPatchChain⟩
  clear hPatch
  have hCarrTet := hCarr.2.2.2
  clear hCarr
  dsimp only [fc1tpzMan] at hCarrTet

  
  have hDecEq : ∀ {P : Prop} (d₁ d₂ : Decidable P), @decide P d₁ = @decide P d₂ :=
    fun d₁ d₂ => congrArg (fun d => @decide _ d) (Subsingleton.elim d₁ d₂)
  have hDecTrue : ∀ {P : Prop} (inst : Decidable P), @decide P inst = true ↔ P :=
    fun inst => by cases inst <;> simp [decide] <;> assumption
  have hPiSingleEq : ∀ {M : ℕ} (u : Fin M),
      @Pi.single (Fin M) (fun _ => ℝ) _ (fun x y => Classical.propDecidable (x = y)) u (1 : ℝ) =
        Pi.single u (1 : ℝ) :=
    fun {M} u => congrArg (fun inst => @Pi.single (Fin M) (fun _ => ℝ) _ inst u (1 : ℝ))
      (Subsingleton.elim _ _)
  have hInsEq : ∀ {M : ℕ} (a : Fin M) (s : Finset (Fin M)),
      @insert (Fin M) (Finset (Fin M))
        (@Finset.instInsert (Fin M) (fun x y => Classical.propDecidable (x = y))) a s =
        insert a s :=
    fun {M} a s => congrArg (fun inst => @insert (Fin M) (Finset (Fin M)) (@Finset.instInsert (Fin M) inst) a s)
      (Subsingleton.elim _ _)

  have hPatchMem_iff : ∀ (σ : CombTri C₁.card) (τ : CombTri N₂),
      τ ∈ fc1tpPatchTris σ tris₂ ι_surf ↔
        τ ∈ tris₂ ∧ ∀ u ∈ dTriFinset τ,
          ι_surf (Pi.single u 1) ∈ simplexCarrier C₁.card (dTriFinset σ) := by
    intro σ τ
    dsimp only [fc1tpPatchTris]
    rw [List.mem_filter]
    constructor
    · rintro ⟨hτ, hd⟩
      have hp := (hDecTrue _).mp hd
      simp only [hPiSingleEq] at hp
      exact ⟨hτ, hp⟩
    · rintro ⟨hτ, hp⟩
      refine ⟨hτ, (hDecTrue _).mpr ?_⟩
      simpa only [hPiSingleEq] using hp

  
  let inCOf : Fin K.n × Fin K.n × Fin K.n × Fin K.n → List (Fin C₁.card) :=
    fun t => (List.finRange C₁.card).filter (fun i => decide (vOf i ∈ zhTetFinset t))
  let outCOf : Fin K.n × Fin K.n × Fin K.n × Fin K.n → List {w : Fin K.n // w ∉ C₁} :=
    fun t => (List.finRange K.n).filterMap (fun w =>
      if hw : w ∈ zhTetFinset t ∧ w ∉ C₁ then some ⟨w, hw.2⟩ else none)
  let emitStd : Fin K.n × Fin K.n × Fin K.n × Fin K.n →
      List (Fin N' × Fin N' × Fin N' × Fin N') :=
    fun t =>
      match inCOf t, outCOf t with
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
          let va := vOf a
          let vb := vOf b
          let w₀ := if zhTetHasOrientedFace t x_b.1 va vb then x_a else x_b
          let w₁ := if zhTetHasOrientedFace t x_b.1 va vb then x_b else x_a
          let ch := fc1tpzChCan tris₂ ι_surf a b
          (List.finRange (ch.length - 1)).map (fun k =>
            let u₀ := ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
            let u₁ := ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
            (emb_out w₀, emb_out w₁, vMap u₀, vMap u₁))
      | [i₀, i₁, i₂], [w] =>
          match tris_ori.find? (fun σ =>
            decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C₁.card)))) with
          | some σ =>
              let posOri := zhTetHasOrientedFace t (vOf σ.1) (vOf σ.2.1) (vOf σ.2.2)
              (fc1tpPatchTris σ tris₂ ι_surf).map (fun τ =>
                if posOri then
                  (emb_out w, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
                else
                  (emb_out w, vMap τ.1, vMap τ.2.2, vMap τ.2.1))
          | none => []
      | _, _ => []

  have hEmitEq : ∀ t, fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t = emitStd t := by
    intro t
    have hIn : (List.finRange C₁.card).filter (fun i =>
        @decide ((C₁.equivFin.symm i).1 ∈ zhTetFinset t) (Classical.propDecidable _)) = inCOf t :=
      List.filter_congr fun i _ => hDecEq _ _
    have hOut : (List.finRange K.n).filterMap (fun w =>
        @dite (Option {u : Fin K.n // u ∉ C₁}) (w ∈ zhTetFinset t ∧ w ∉ C₁) (Classical.propDecidable _)
          (fun hw => some ⟨w, hw.2⟩) (fun _ => none)) = outCOf t := by
      refine congrArg (fun f => (List.finRange K.n).filterMap f) (funext fun w => ?_)
      exact congrArg (fun d => @dite (Option {u : Fin K.n // u ∉ C₁}) (w ∈ zhTetFinset t ∧ w ∉ C₁) d
        (fun hw => some ⟨w, hw.2⟩) (fun _ => none)) (Subsingleton.elim _ _)
    dsimp only [fc1tpzEmitTet, emitStd, emb_out, vMap, vOf]
    rw [hIn, hOut]
    rcases inCOf t with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | _⟩⟩⟩ <;>
      rcases outCOf t with _ | ⟨w₀, _ | ⟨w₁, _ | ⟨w₂, _ | ⟨w₃, _ | _⟩⟩⟩⟩
    all_goals try rfl
    · dsimp only
      rcases fc1tpzMapVOpt C₁ N₂ ι_surf t.1 with _ | _ <;>
        rcases fc1tpzMapVOpt C₁ N₂ ι_surf t.2.1 with _ | _ <;>
        rcases fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.1 with _ | _ <;>
        rcases fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.2 with _ | _ <;> rfl
    · dsimp only
      rcases fc1tpzMapVOpt C₁ N₂ ι_surf t.1 with _ | _ <;>
        rcases fc1tpzMapVOpt C₁ N₂ ι_surf t.2.1 with _ | _ <;>
        rcases fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.1 with _ | _ <;>
        rcases fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.2 with _ | _ <;> rfl
    · dsimp only
      refine List.map_congr_left fun k _ => ?_
      cases zhTetHasOrientedFace t w₁.1 (C₁.equivFin.symm i₀).1 (C₁.equivFin.symm i₁).1 <;>
        simp only [ite_true, ite_false, Bool.false_eq_true]
    · dsimp only
      have hFindEq : tris_ori.find? (fun σ =>
          @decide (dTriFinset σ =
            @insert _ _ (@Finset.instInsert _ (fun x y => Classical.propDecidable (x = y))) i₀
              (@insert _ _ (@Finset.instInsert _ (fun x y => Classical.propDecidable (x = y))) i₁ {i₂}))
            (Classical.propDecidable _)) =
          tris_ori.find? (fun σ => decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C₁.card)))) := by
        refine congrArg (tris_ori.find? ·) (funext fun σ => ?_)
        simp only [hInsEq]
      rw [hFindEq]
      rcases tris_ori.find? (fun σ => decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C₁.card)))) with _ | σ
      · rfl
      · dsimp only
        refine List.map_congr_left fun τ _ => ?_
        cases zhTetHasOrientedFace t (C₁.equivFin.symm σ.1).1 (C₁.equivFin.symm σ.2.1).1
          (C₁.equivFin.symm σ.2.2).1 <;> simp only [ite_true, ite_false, Bool.false_eq_true]

  have hK'tets_eq : tets' = K.tets.flatMap emitStd :=
    congrArg (K.tets.flatMap ·) (funext hEmitEq)

  
  have hvMap_inj : Function.Injective vMap := Fin.natAdd_injective N₂ N_out
  have hv_ne : v₁ ≠ v₂ := fun h => hu_ne (hvMap_inj h)
  have hemb_lt : ∀ x : {w : Fin K.n // w ∉ C₁}, (emb_out x).val < N_out :=
    fun _ => Fin.castAdd_lt N₂ _
  have hvMap_ge : ∀ u : Fin N₂, N_out ≤ (vMap u).val := by
    intro u
    change N_out ≤ (Fin.natAdd N_out u).val
    rw [Fin.val_natAdd]
    omega
  have hemb_ne_vMap : ∀ (x : {w : Fin K.n // w ∉ C₁}) (u : Fin N₂), emb_out x ≠ vMap u := by
    intro x u h
    have h1 := hemb_lt x
    have h2 := hvMap_ge u
    rw [h] at h1
    omega
  have hvOf_inj : Function.Injective vOf :=
    fun _ _ h => C₁.equivFin.symm.injective (Subtype.ext h)
  have hvOf_mem : ∀ i : Fin C₁.card, vOf i ∈ C₁ :=
    fun i => (C₁.equivFin.symm i).2
  have hvOf_equiv : ∀ (w : Fin K.n) (hw : w ∈ C₁), vOf (C₁.equivFin ⟨w, hw⟩) = w :=
    fun w hw => congrArg Subtype.val (C₁.equivFin.symm_apply_apply ⟨w, hw⟩)

  
  let triDir {M : ℕ} (τ : CombTri M) : List (Fin M × Fin M) :=
    [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]
  have hDirUniq : ∀ {M : ℕ} {tris : List (CombTri M)},
      (combDirEdges tris).Nodup →
      ∀ {x y : CombTri M}, x ∈ tris → y ∈ tris →
      ∀ {e : Fin M × Fin M}, e ∈ triDir x → e ∈ triDir y → x = y := by
    intro M tris hNodup x y hx hy e hex hey
    have hPair : tris.Pairwise (Function.onFun List.Disjoint triDir) :=
      (List.nodup_flatMap.mp hNodup).2
    rcases List.mem_iff_get.mp hx with ⟨ix, rfl⟩
    rcases List.mem_iff_get.mp hy with ⟨iy, rfl⟩
    rcases lt_trichotomy ix iy with hlt | rfl | hgt
    · exfalso; exact hPair.rel_get_of_lt hlt hex hey
    · rfl
    · exfalso; exact hPair.rel_get_of_lt hgt hey hex
  have hDirSub : ∀ {M : ℕ} {τ : CombTri M} {x y : Fin M},
      (x, y) ∈ triDir τ → ({x, y} : Finset (Fin M)) ⊆ dTriFinset τ := by
    intro M τ x y hmem z hz
    simp only [triDir, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hz with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
  have hPairToDir : ∀ {M : ℕ} {τ : CombTri M} {x y : Fin M},
      x ≠ y → ({x, y} : Finset (Fin M)) ⊆ dTriFinset τ →
      (x, y) ∈ triDir τ ∨ (y, x) ∈ triDir τ := by
    intro M τ x y hxy hsub
    have hx : x ∈ dTriFinset τ := hsub (Finset.mem_insert_self x {y})
    have hy : y ∈ dTriFinset τ := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact False.elim (hxy rfl)
    · left; simp [triDir]
    · right; simp [triDir]
    · right; simp [triDir]
    · exact False.elim (hxy rfl)
    · left; simp [triDir]
    · left; simp [triDir]
    · right; simp [triDir]
    · exact False.elim (hxy rfl)
  have hTriPermBCA : ∀ {α : Type} [DecidableEq α] (a b c : α),
      ({a, b, c} : Finset α) = {b, c, a} := by
    intro α _ a b c
    exact (Finset.insert_comm a b {c}).trans (congrArg (insert b) (Finset.pair_comm a c))
  have hTriPermCAB : ∀ {α : Type} [DecidableEq α] (a b c : α),
      ({a, b, c} : Finset α) = {c, a, b} := by
    intro α _ a b c
    exact (congrArg (insert a) (Finset.pair_comm b c)).trans (Finset.insert_comm a c {b})
  have hThirdVert : ∀ {M : ℕ} {τ : CombTri M} {x y : Fin M},
      (τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1) →
      x ≠ y → ({x, y} : Finset (Fin M)) ⊆ dTriFinset τ →
      ∃ z : Fin M, z ∉ ({x, y} : Finset (Fin M)) ∧ dTriFinset τ = {x, y, z} := by
    intro M τ x y ⟨h12, h23, h31⟩ hxy hsub
    rcases hPairToDir hxy hsub with hdir | hdir
    · simp only [triDir, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hdir
      rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨τ.2.2, ?_, rfl⟩
        simp [h31, h23.symm]
      · refine ⟨τ.1, ?_, hTriPermBCA τ.1 τ.2.1 τ.2.2⟩
        simp [h12, h31.symm]
      · refine ⟨τ.2.1, ?_, hTriPermCAB τ.1 τ.2.1 τ.2.2⟩
        simp [h23, h12.symm]
    · simp only [triDir, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hdir
      rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨τ.2.2, ?_, Finset.insert_comm τ.1 τ.2.1 {τ.2.2}⟩
        simp [h23.symm, h31]
      · refine ⟨τ.1, ?_, (hTriPermBCA τ.1 τ.2.1 τ.2.2).trans (Finset.insert_comm τ.2.1 τ.2.2 {τ.1})⟩
        simp [h31.symm, h12]
      · refine ⟨τ.2.1, ?_, (hTriPermCAB τ.1 τ.2.1 τ.2.2).trans (Finset.insert_comm τ.2.2 τ.1 {τ.2.1})⟩
        simp [h12.symm, h23]
  have hTriCard3 : ∀ {M : ℕ} {τ : CombTri M},
      (τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1) → (dTriFinset τ).card = 3 := by
    intro M τ ⟨h12, h23, h31⟩
    dsimp only [dTriFinset]
    rw [Finset.card_insert_of_notMem (by simp [h12, h31.symm]), Finset.card_pair h23]
  have hQuadSwap : ∀ {α : Type} [DecidableEq α] (a b c d : α),
      ({a, b, d, c} : Finset α) = {a, b, c, d} := by
    intro α _ a b c d
    exact congrArg (insert a) (congrArg (insert b) (Finset.pair_comm d c))
  have hQuadPerm : ∀ {α : Type} [DecidableEq α] (a b c d : α),
      ({a, b, c, d} : Finset α) = {d, a, b, c} := by
    intro α _ a b c d
    exact (congrArg (insert a) ((congrArg (insert b) (Finset.pair_comm c d)).trans
      (Finset.insert_comm b d {c}))).trans (Finset.insert_comm a d {b, c})
  have hTriUnionSingle : ∀ {α : Type} [DecidableEq α] (a b c d y : α),
      (y ∈ ({a, b, c} : Finset α) ∨ y ∈ ({d} : Finset α)) ↔ y ∈ ({a, b, c, d} : Finset α) := by
    intro α _ a b c d y
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((h | h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rintro (h | h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr h
  have hSdiffPair : ∀ {α : Type} [DecidableEq α] (s : Finset α) (a b : α),
      (s \ {a}) \ {b} = s \ {a, b} := by
    intro α _ s a b
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hys, hna⟩, hnb⟩
      exact ⟨hys, fun hab => hab.elim hna hnb⟩
    · rintro ⟨hys, hnab⟩
      exact ⟨⟨hys, fun ha => hnab (Or.inl ha)⟩, fun hb => hnab (Or.inr hb)⟩
  have hQuadSdiff : ∀ {α : Type} [DecidableEq α] {a x y z : α},
      a ≠ x → a ≠ y → z ≠ x → z ≠ y →
      ({x, y} : Finset α) ⊆ ({a, x, y, z} : Finset α) ∧
      ({a, x, y, z} : Finset α) \ {x, y} = {a, z} := by
    intro α _ a x y z hax hay hzx hzy
    refine ⟨?_, ?_⟩
    · intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
      rcases hq with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · ext q
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
        · exact Or.inl rfl
        · exact False.elim (hnot (Or.inl rfl))
        · exact False.elim (hnot (Or.inr rfl))
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, fun h => h.elim hax hay⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), fun h => h.elim hzx hzy⟩
  have hPair22Sdiff : ∀ {α : Type} [DecidableEq α] {w₀ w₁ xa xb ua ub x y : α},
      ({w₀, w₁} : Finset α) = {xa, xb} →
      ({ua, ub} : Finset α) = {x, y} →
      xa ≠ x → xa ≠ y → xb ≠ x → xb ≠ y →
      ({x, y} : Finset α) ⊆ ({w₀, w₁, ua, ub} : Finset α) ∧
      ({w₀, w₁, ua, ub} : Finset α) \ {x, y} = {xa, xb} := by
    intro α _ w₀ w₁ xa xb ua ub x y hw hu hxax hxay hxbx hxby
    have hSetEq : ({w₀, w₁, ua, ub} : Finset α) = ({xa, xb} : Finset α) ∪ {x, y} := by
      ext q
      have h1 : q ∈ ({w₀, w₁} : Finset α) ↔ q ∈ ({xa, xb} : Finset α) := by rw [hw]
      have h2 : q ∈ ({ua, ub} : Finset α) ↔ q ∈ ({x, y} : Finset α) := by rw [hu]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
      constructor
      · rintro (h | h | h | h)
        · exact Or.inl (h1.mp (Or.inl h))
        · exact Or.inl (h1.mp (Or.inr h))
        · exact Or.inr (h2.mp (Or.inl h))
        · exact Or.inr (h2.mp (Or.inr h))
      · rintro (h | h)
        · rcases h1.mpr h with h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inl h')
        · rcases h2.mpr h with h' | h'
          · exact Or.inr (Or.inr (Or.inl h'))
          · exact Or.inr (Or.inr (Or.inr h'))
    rw [hSetEq]
    refine ⟨Finset.subset_union_right, ?_⟩
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨(rfl | rfl) | (rfl | rfl), hnot⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (hnot (Or.inl rfl))
      · exact False.elim (hnot (Or.inr rfl))
    · rintro (rfl | rfl)
      · exact ⟨Or.inl (Or.inl rfl), fun h => h.elim hxax hxay⟩
      · exact ⟨Or.inl (Or.inr rfl), fun h => h.elim hxbx hxby⟩
  have hTetMinusEdge : ∀ (x : {w : Fin K.n // w ∉ C₁}) (τ : CombTri N₂) (z : Fin N₂)
      (S : Finset (Fin N')),
      z ∉ ({u₁, u₂} : Finset (Fin N₂)) →
      dTriFinset τ = {u₁, u₂, z} →
      S = {emb_out x, vMap τ.1, vMap τ.2.1, vMap τ.2.2} →
      ({v₁, v₂} : Finset (Fin N')) ⊆ S ∧ S \ {v₁, v₂} = {emb_out x, vMap z} := by
    intro x τ z S hz_not hτ_eq hS_eq
    have hImg : ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin N')) = {v₁, v₂, vMap z} := by
      have h1 : (dTriFinset τ).image vMap = ({u₁, u₂, z} : Finset (Fin N₂)).image vMap :=
        congrArg (·.image vMap) hτ_eq
      simpa only [dTriFinset, Finset.image_insert, Finset.image_singleton, v₁, v₂] using h1
    have hS' : S = {emb_out x, v₁, v₂, vMap z} := by
      rw [hS_eq]
      change S = insert (emb_out x) {vMap τ.1, vMap τ.2.1, vMap τ.2.2} at hS_eq
      exact hImg ▸ rfl
    have hx1 : emb_out x ≠ v₁ := hemb_ne_vMap x u₁
    have hx2 : emb_out x ≠ v₂ := hemb_ne_vMap x u₂
    have hz1 : vMap z ≠ v₁ := fun h => hz_not (by simp [hvMap_inj h])
    have hz2 : vMap z ≠ v₂ := fun h => hz_not (by simp [hvMap_inj h])
    rw [hS']
    exact hQuadSdiff hx1 hx2 hz1 hz2
  have hFindTri : ∀ (i₀ i₁ i₂ : Fin C₁.card) (σ₀ : CombTri C₁.card),
      σ₀ ∈ tris_ori →
      dTriFinset σ₀ = ({i₀, i₁, i₂} : Finset (Fin C₁.card)) →
      tris_ori.find? (fun σ => decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C₁.card)))) =
        some σ₀ := by
    intro i₀ i₁ i₂ σ₀ hσ₀ hd
    have hSome : (tris_ori.find? (fun σ =>
        decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C₁.card))))).isSome :=
      List.find?_isSome.mpr ⟨σ₀, hσ₀, decide_eq_true hd⟩
    rcases Option.isSome_iff_exists.mp hSome with ⟨y, hy_eq⟩
    rw [hy_eq, Option.some.injEq]
    have hpy := List.find?_some hy_eq
    exact List.inj_on_of_nodup_map hNodupMap1 (List.mem_of_find?_eq_some hy_eq) hσ₀
      ((of_decide_eq_true hpy).trans hd.symm)

  
  have hInC_nodup : ∀ t, (inCOf t).Nodup := fun _ => (List.nodup_finRange C₁.card).filter _
  have hInC_lt : ∀ t, List.Pairwise (· < ·) (inCOf t) :=
    fun _ => (List.pairwise_lt_finRange C₁.card).filter _
  have hInC_mem : ∀ t i, i ∈ inCOf t ↔ vOf i ∈ zhTetFinset t := by
    intro t i
    dsimp only [inCOf]
    rw [List.mem_filter]
    simp [List.mem_finRange]
  have hInC_image : ∀ t, (inCOf t).toFinset.image vOf = zhTetFinset t ∩ C₁ := by
    intro t
    ext w
    simp only [Finset.mem_image, List.mem_toFinset, hInC_mem, Finset.mem_inter]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, hvOf_mem i⟩
    · rintro ⟨hwT, hwC⟩
      refine ⟨C₁.equivFin ⟨w, hwC⟩, ?_, hvOf_equiv w hwC⟩
      rwa [hvOf_equiv w hwC]
  have hInC_len : ∀ t, (inCOf t).length = (zhTetFinset t ∩ C₁).card := by
    intro t
    rw [← hInC_image t, Finset.card_image_of_injective _ hvOf_inj,
      List.toFinset_card_of_nodup (hInC_nodup t)]
  have hOutC_mem : ∀ t (x : {w : Fin K.n // w ∉ C₁}), x ∈ outCOf t ↔ x.1 ∈ zhTetFinset t := by
    intro t x
    dsimp only [outCOf]
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨w, _, hw_eq⟩
      split_ifs at hw_eq with hw
      cases hw_eq
      exact hw.1
    · intro hx
      refine ⟨x.1, List.mem_finRange x.1, ?_⟩
      rw [dif_pos ⟨hx, x.2⟩]
  have hOutC_nodup : ∀ t, (outCOf t).Nodup := by
    intro t
    refine (List.nodup_finRange K.n).filterMap ?_
    intro w₁ w₂ x h₁ h₂
    rw [Option.mem_def] at h₁ h₂
    split_ifs at h₁ with hw₁
    split_ifs at h₂ with hw₂
    have heq1 : w₁ = x.1 := congrArg Subtype.val (Option.some.inj h₁)
    have heq2 : w₂ = x.1 := congrArg Subtype.val (Option.some.inj h₂)
    exact heq1.trans heq2.symm
  have hOutC_image : ∀ t, (outCOf t).toFinset.image Subtype.val = zhTetFinset t \ C₁ := by
    intro t
    ext w
    simp only [Finset.mem_image, List.mem_toFinset, hOutC_mem, Finset.mem_sdiff, Subtype.exists]
    exact ⟨fun ⟨u, huC, huT, hEq⟩ => hEq ▸ ⟨huT, huC⟩, fun ⟨hwT, hwC⟩ => ⟨w, hwC, hwT, rfl⟩⟩
  have hOutC_len : ∀ t, (outCOf t).length = (zhTetFinset t \ C₁).card := by
    intro t
    rw [← hOutC_image t, Finset.card_image_of_injective _ Subtype.val_injective,
      List.toFinset_card_of_nodup (hOutC_nodup t)]
  have hLenSum4 : ∀ t ∈ K.tets, (inCOf t).length + (outCOf t).length = 4 ∧ (inCOf t).length ≤ 3 := by
    intro t ht
    refine ⟨?_, ?_⟩
    · rw [hInC_len t, hOutC_len t, Finset.card_inter_add_card_sdiff, hCard4K t ht]
    · by_contra hgt
      have hge4 : 4 ≤ (zhTetFinset t ∩ C₁).card := by rw [← hInC_len t]; omega
      have hEq : zhTetFinset t ∩ C₁ = zhTetFinset t :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hCard4K t ht]; exact hge4)
      apply hNotSubX0 t ht
      intro w hw
      rw [← hEq] at hw
      exact hC1_sub_X0 (Finset.mem_inter.mp hw).2

  
  have hMapV_notC : ∀ (w : Fin K.n) (hw : w ∉ C₁),
      fc1tpzMapVOpt C₁ N₂ ι_surf w = some (emb_out ⟨w, hw⟩) := by
    intro w hw
    dsimp only [fc1tpzMapVOpt, emb_out]
    exact dif_neg hw

  have hDir_u12 : (u₁, u₂) ∈ combDirEdges tris₂ := by
    rcases hEx with ⟨t'₀, ht'₀_mem, hv12_sub0⟩
    change t'₀ ∈ tets' at ht'₀_mem
    rw [hK'tets_eq] at ht'₀_mem
    rcases List.mem_flatMap.mp ht'₀_mem with ⟨t_e, _, ht'₀_emit⟩
    have hv1_0 : v₁ ∈ zhTetFinset t'₀ := hv12_sub0 (Finset.mem_insert_self v₁ {v₂})
    have hv2_0 : v₂ ∈ zhTetFinset t'₀ :=
      hv12_sub0 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂))
    dsimp only [emitStd] at ht'₀_emit
    rcases hIn_e : inCOf t_e with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | ⟨i₃, tl⟩⟩⟩⟩
    · rw [hIn_e] at ht'₀_emit
      rcases hOut_e : outCOf t_e with _ | ⟨w₀, _ | ⟨w₁, _ | ⟨w₂, _ | ⟨w₃, _ | _⟩⟩⟩⟩ <;>
        rw [hOut_e] at ht'₀_emit
      all_goals try cases ht'₀_emit
      have hAllNotC : ∀ w ∈ zhTetFinset t_e, w ∉ C₁ := by
        intro w hwT hwC
        have hmem : C₁.equivFin ⟨w, hwC⟩ ∈ inCOf t_e := by
          rw [hInC_mem, hvOf_equiv w hwC]
          exact hwT
        rw [hIn_e] at hmem
        cases hmem
      have hm1 := hMapV_notC t_e.1 (hAllNotC t_e.1 (by simp [zhTetFinset]))
      have hm2 := hMapV_notC t_e.2.1 (hAllNotC t_e.2.1 (by simp [zhTetFinset]))
      have hm3 := hMapV_notC t_e.2.2.1 (hAllNotC t_e.2.2.1 (by simp [zhTetFinset]))
      have hm4 := hMapV_notC t_e.2.2.2 (hAllNotC t_e.2.2.2 (by simp [zhTetFinset]))
      dsimp only at ht'₀_emit
      rw [hm1, hm2, hm3, hm4] at ht'₀_emit
      simp only [List.mem_singleton] at ht'₀_emit
      rw [ht'₀_emit] at hv1_0
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv1_0
      rcases hv1_0 with h | h | h | h <;> exact False.elim (hemb_ne_vMap _ u₁ h.symm)
    · rw [hIn_e] at ht'₀_emit
      rcases hOut_e : outCOf t_e with _ | ⟨w₀, _ | ⟨w₁, _ | ⟨w₂, _ | _⟩⟩⟩ <;>
        rw [hOut_e] at ht'₀_emit
      all_goals try cases ht'₀_emit
      dsimp only at ht'₀_emit
      rcases h1 : fc1tpzMapVOpt C₁ N₂ ι_surf t_e.1 with _ | q₀ <;> rw [h1] at ht'₀_emit
      · cases ht'₀_emit
      rcases h2 : fc1tpzMapVOpt C₁ N₂ ι_surf t_e.2.1 with _ | q₁ <;> rw [h2] at ht'₀_emit
      · cases ht'₀_emit
      rcases h3 : fc1tpzMapVOpt C₁ N₂ ι_surf t_e.2.2.1 with _ | q₂ <;> rw [h3] at ht'₀_emit
      · cases ht'₀_emit
      rcases h4 : fc1tpzMapVOpt C₁ N₂ ι_surf t_e.2.2.2 with _ | q₃ <;> rw [h4] at ht'₀_emit
      · cases ht'₀_emit
      simp only [List.mem_singleton] at ht'₀_emit
      have hPin : ∀ (w : Fin K.n) (q : Fin N') (u : Fin N₂),
          w ∈ zhTetFinset t_e → fc1tpzMapVOpt C₁ N₂ ι_surf w = some q → q = vMap u →
          fc1tpzMapVOpt C₁ N₂ ι_surf (vOf i₀) = some (vMap u) := by
        intro w q u hwT hmq hqu
        by_cases hwC : w ∈ C₁
        · have hmem : C₁.equivFin ⟨w, hwC⟩ ∈ inCOf t_e := by
            rw [hInC_mem, hvOf_equiv w hwC]
            exact hwT
          rw [hIn_e, List.mem_singleton] at hmem
          have hw_eq : vOf i₀ = w := by rw [← hmem, hvOf_equiv w hwC]
          rw [hw_eq, hmq, hqu]
        · rw [hMapV_notC w hwC, Option.some.injEq] at hmq
          exact False.elim (hemb_ne_vMap ⟨w, hwC⟩ u (hmq.trans hqu))
      have hq_v1 : fc1tpzMapVOpt C₁ N₂ ι_surf (vOf i₀) = some v₁ := by
        rw [ht'₀_emit] at hv1_0
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv1_0
        rcases hv1_0 with hq | hq | hq | hq
        · exact hPin t_e.1 q₀ u₁ (by simp [zhTetFinset]) h1 hq.symm
        · exact hPin t_e.2.1 q₁ u₁ (by simp [zhTetFinset]) h2 hq.symm
        · exact hPin t_e.2.2.1 q₂ u₁ (by simp [zhTetFinset]) h3 hq.symm
        · exact hPin t_e.2.2.2 q₃ u₁ (by simp [zhTetFinset]) h4 hq.symm
      have hq_v2 : fc1tpzMapVOpt C₁ N₂ ι_surf (vOf i₀) = some v₂ := by
        rw [ht'₀_emit] at hv2_0
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv2_0
        rcases hv2_0 with hq | hq | hq | hq
        · exact hPin t_e.1 q₀ u₂ (by simp [zhTetFinset]) h1 hq.symm
        · exact hPin t_e.2.1 q₁ u₂ (by simp [zhTetFinset]) h2 hq.symm
        · exact hPin t_e.2.2.1 q₂ u₂ (by simp [zhTetFinset]) h3 hq.symm
        · exact hPin t_e.2.2.2 q₃ u₂ (by simp [zhTetFinset]) h4 hq.symm
      exact False.elim (hv_ne (Option.some.inj (hq_v1.symm.trans hq_v2)))
    · rw [hIn_e] at ht'₀_emit
      rcases hOut_e : outCOf t_e with _ | ⟨x_a, _ | ⟨x_b, _ | _⟩⟩ <;>
        rw [hOut_e] at ht'₀_emit
      all_goals try cases ht'₀_emit
      dsimp only at ht'₀_emit
      let ch := fc1tpzChCan tris₂ ι_surf i₀ i₁
      rcases List.mem_map.mp ht'₀_emit with ⟨k, _, ht'₀_eq⟩
      have hch_ne : ch ≠ [] := by
        intro hnil
        have hpos : 0 < ch.length - 1 := Nat.zero_lt_of_lt k.isLt
        rw [hnil] at hpos
        simp at hpos
      let kv : ℕ := k.val
      have hkv_lt : kv < ch.length - 1 := k.isLt
      let c₀ := ch[kv]'(Nat.lt_of_lt_of_le hkv_lt (Nat.sub_le _ _))
      let c₁ := ch[kv + 1]'(Nat.add_lt_of_lt_sub hkv_lt)
      have hStepDir : (c₀, c₁) ∈ combDirEdges tris₂ := by
        dsimp only [c₀, c₁]
        revert hkv_lt
        dsimp only [ch, fc1tpzChCan] at hch_ne ⊢
        split_ifs at hch_ne ⊢ with h_ex
        · intro hlt
          exact ((Classical.choose_spec h_ex).2.2.2.2.1 kv (Nat.add_lt_of_lt_sub hlt)).2
        · intro _
          exact False.elim (hch_ne rfl)
      rw [← ht'₀_eq] at hv1_0 hv2_0
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv1_0 hv2_0
      have hu1_mem : u₁ = c₀ ∨ u₁ = c₁ := by
        rcases hv1_0 with h | h | h | h
        · exact False.elim (hemb_ne_vMap _ u₁ h.symm)
        · exact False.elim (hemb_ne_vMap _ u₁ h.symm)
        · exact Or.inl (hvMap_inj h)
        · exact Or.inr (hvMap_inj h)
      have hu2_mem : u₂ = c₀ ∨ u₂ = c₁ := by
        rcases hv2_0 with h | h | h | h
        · exact False.elim (hemb_ne_vMap _ u₂ h.symm)
        · exact False.elim (hemb_ne_vMap _ u₂ h.symm)
        · exact Or.inl (hvMap_inj h)
        · exact Or.inr (hvMap_inj h)
      rcases hu1_mem with hu1 | hu1 <;> rcases hu2_mem with hu2 | hu2
      · exact False.elim (hu_ne (hu1.trans hu2.symm))
      · rw [hu1, hu2]; exact hStepDir
      · rw [hu1, hu2]; exact hSymmDir2 (c₀, c₁) hStepDir
      · exact False.elim (hu_ne (hu1.trans hu2.symm))
    · rw [hIn_e] at ht'₀_emit
      rcases hOut_e : outCOf t_e with _ | ⟨x_w, _ | _⟩ <;>
        rw [hOut_e] at ht'₀_emit
      all_goals try cases ht'₀_emit
      dsimp only at ht'₀_emit
      rcases hF : tris_ori.find? (fun σ =>
          decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C₁.card)))) with _ | σ <;>
        rw [hF] at ht'₀_emit
      · cases ht'₀_emit
      dsimp only at ht'₀_emit
      rcases List.mem_map.mp ht'₀_emit with ⟨τ, hτ_patch, ht'₀_eq⟩
      have hτ_mem : τ ∈ tris₂ := ((hPatchMem_iff σ τ).mp hτ_patch).1
      have hSub_τ : ({u₁, u₂} : Finset (Fin N₂)) ⊆ dTriFinset τ := by
        intro u hu
        have hv_mem : vMap u ∈ zhTetFinset t'₀ := by
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact hv1_0
          · rw [Finset.mem_singleton.mp hu']
            exact hv2_0
        rw [← ht'₀_eq] at hv_mem
        split_ifs at hv_mem
        · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_mem
          rcases hv_mem with h | h | h | h
          · exact False.elim (hemb_ne_vMap x_w u h.symm)
          · simp [dTriFinset, hvMap_inj h]
          · simp [dTriFinset, hvMap_inj h]
          · simp [dTriFinset, hvMap_inj h]
        · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_mem
          rcases hv_mem with h | h | h | h
          · exact False.elim (hemb_ne_vMap x_w u h.symm)
          · simp [dTriFinset, hvMap_inj h]
          · simp [dTriFinset, hvMap_inj h]
          · simp [dTriFinset, hvMap_inj h]
      rcases hPairToDir hu_ne hSub_τ with hdir | hdir
      · exact List.mem_flatMap.mpr ⟨τ, hτ_mem, hdir⟩
      · exact hSymmDir2 (u₂, u₁) (List.mem_flatMap.mpr ⟨τ, hτ_mem, hdir⟩)
    · rw [hIn_e] at ht'₀_emit
      cases ht'₀_emit

  
  have hPiVMap : ∀ (u : Fin N₂) (i : Fin C₁.card),
      fc1tpzPi C₁ N₂ ι_surf (Pi.single (vMap u) (1 : ℝ)) (vOf i) =
        ι_surf (Pi.single u 1) i := by
    intro u i
    change (Fintype.linearCombination ℝ (fc1tpzVertVec C₁ N₂ ι_surf))
      (Pi.single (Fin.natAdd N_out u) (1 : ℝ)) (vOf i) = ι_surf (Pi.single u 1) i
    rw [Fintype.linearCombination_apply_single, one_smul]
    dsimp only [fc1tpzVertVec, N_out]
    rw [Fin.addCases_right]
    dsimp only [fc1tEmbedSub, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp only [Pi.smul_apply, smul_eq_mul, vOf, Pi.single_eq_same, mul_one]
    · intro j _ hji
      have hne : (C₁.equivFin.symm j).1 ≠ vOf i := fun h => hji (hvOf_inj h)
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne.symm, mul_zero]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))

  have hSingleMemCarr : ∀ (q : Fin N') (S : Finset (Fin N')),
      q ∈ S → Pi.single q (1 : ℝ) ∈ zhSimplexCarrier N' S := by
    intro q S hq
    refine ⟨?_, ?_, ?_⟩
    · intro j
      by_cases hj : j = q
      · subst hj; simp only [Pi.single_eq_same, zero_le_one]
      · rw [Pi.single_eq_of_ne hj]
    · rw [Finset.sum_eq_single q]
      · simp only [Pi.single_eq_same]
      · intro j _ hjq
        rw [Pi.single_eq_of_ne hjq]
      · intro hqu
        exact False.elim (hqu (Finset.mem_univ q))
    · intro j hjS
      have hjq : j ≠ q := fun h => hjS (h ▸ hq)
      rw [Pi.single_eq_of_ne hjq]

  have hParent : ∀ t' ∈ tets', ({v₁, v₂} : Finset (Fin N')) ⊆ zhTetFinset t' →
      ∃ t ∈ K.tets, t' ∈ emitStd t ∧
        ∀ i : Fin C₁.card, (0 < p₁ i ∨ 0 < p₂ i) → vOf i ∈ zhTetFinset t := by
    intro t' ht' hv12
    obtain ⟨t, ht_K, ht'_emit, _, hSub_pi⟩ := hCarrTet t' ht'
    rw [hEmitEq t] at ht'_emit
    refine ⟨t, ht_K, ht'_emit, fun i hi => ?_⟩
    rcases hi with hp1_pos | hp2_pos
    · have hv1_in : v₁ ∈ zhTetFinset t' := hv12 (Finset.mem_insert_self v₁ {v₂})
      have hmem := hSub_pi (Set.mem_image_of_mem _ (hSingleMemCarr v₁ (zhTetFinset t') hv1_in))
      by_contra hnot
      have hzero := hmem.2.2 (vOf i) hnot
      dsimp only [v₁] at hzero
      rw [hPiVMap u₁ i] at hzero
      exact (ne_of_gt hp1_pos) hzero
    · have hv2_in : v₂ ∈ zhTetFinset t' :=
        hv12 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂))
      have hmem := hSub_pi (Set.mem_image_of_mem _ (hSingleMemCarr v₂ (zhTetFinset t') hv2_in))
      by_contra hnot
      have hzero := hmem.2.2 (vOf i) hnot
      dsimp only [v₂] at hzero
      rw [hPiVMap u₂ i] at hzero
      exact (ne_of_gt hp2_pos) hzero

  
  rcases List.mem_flatMap.mp hDir_u12 with ⟨τ₁, hτ₁_mem, hτ₁_dir⟩
  have hτ₁_sub : ({u₁, u₂} : Finset (Fin N₂)) ⊆ dTriFinset τ₁ := hDirSub hτ₁_dir
  obtain ⟨σ₁, ⟨hσ₁_mem, hτ₁_patch⟩, _⟩ := hPatchOwner τ₁ hτ₁_mem
  have hτ₁_carr := ((hPatchMem_iff σ₁ τ₁).mp hτ₁_patch).2
  have hp1_σ₁ : p₁ ∈ simplexCarrier C₁.card (dTriFinset σ₁) :=
    hτ₁_carr u₁ (hτ₁_sub (Finset.mem_insert_self u₁ {u₂}))
  have hp2_σ₁ : p₂ ∈ simplexCarrier C₁.card (dTriFinset σ₁) :=
    hτ₁_carr u₂ (hτ₁_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)))

  by_cases hSpan : ∀ i ∈ dTriFinset σ₁, 0 < p₁ i ∨ 0 < p₂ i
  · 
    
    
    have hDir_u21 : (u₂, u₁) ∈ combDirEdges tris₂ := hSymmDir2 (u₁, u₂) hDir_u12
    rcases List.mem_flatMap.mp hDir_u21 with ⟨τ₂, hτ₂_mem, hτ₂_dir⟩
    have hτ₂_sub : ({u₁, u₂} : Finset (Fin N₂)) ⊆ dTriFinset τ₂ := by
      rw [Finset.pair_comm]
      exact hDirSub hτ₂_dir
    have hTri12 : ∀ τ ∈ tris₂, ({u₁, u₂} : Finset (Fin N₂)) ⊆ dTriFinset τ → τ = τ₁ ∨ τ = τ₂ := by
      intro τ hτ hsub
      rcases hPairToDir hu_ne hsub with hd | hd
      · exact Or.inl (hDirUniq hNodupDir2 hτ hτ₁_mem hd hτ₁_dir)
      · exact Or.inr (hDirUniq hNodupDir2 hτ hτ₂_mem hd hτ₂_dir)
    have hτ₂_patch : τ₂ ∈ fc1tpPatchTris σ₁ tris₂ ι_surf := by
      obtain ⟨σ', ⟨hσ'_mem, hτ₂_σ'⟩, _⟩ := hPatchOwner τ₂ hτ₂_mem
      have hcarr' := ((hPatchMem_iff σ' τ₂).mp hτ₂_σ').2
      have hp1_σ' : p₁ ∈ simplexCarrier C₁.card (dTriFinset σ') :=
        hcarr' u₁ (hτ₂_sub (Finset.mem_insert_self u₁ {u₂}))
      have hp2_σ' : p₂ ∈ simplexCarrier C₁.card (dTriFinset σ') :=
        hcarr' u₂ (hτ₂_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)))
      have hSub_σ : dTriFinset σ₁ ⊆ dTriFinset σ' := by
        intro i hi
        by_contra hnot
        have h0_1 : p₁ i = 0 := hp1_σ'.2.2 i hnot
        have h0_2 : p₂ i = 0 := hp2_σ'.2.2 i hnot
        rcases hSpan i hi with hpos | hpos <;> linarith
      have hCard_σ₁ : (dTriFinset σ₁).card = 3 := hTriCard3 (hDist1 σ₁ hσ₁_mem)
      have hCard_σ' : (dTriFinset σ').card = 3 := hTriCard3 (hDist1 σ' hσ'_mem)
      have hEq_d : dTriFinset σ₁ = dTriFinset σ' :=
        Finset.eq_of_subset_of_card_le hSub_σ (by omega)
      have hEq_σ : σ' = σ₁ := List.inj_on_of_nodup_map hNodupMap1 hσ'_mem hσ₁_mem hEq_d.symm
      exact hEq_σ ▸ hτ₂_σ'

    obtain ⟨z₁, hz₁_not, hτ₁_eq⟩ := hThirdVert (hDist2 τ₁ hτ₁_mem) hu_ne hτ₁_sub
    obtain ⟨z₂, hz₂_not, hτ₂_eq⟩ := hThirdVert (hDist2 τ₂ hτ₂_mem) hu_ne hτ₂_sub

    have hEmitAtParent : ∀ t ∈ K.tets, (∀ i ∈ dTriFinset σ₁, vOf i ∈ zhTetFinset t) →
        (∃ x_t : {w : Fin K.n // w ∉ C₁},
          ({emb_out x_t, vMap z₁} : Finset (Fin N')) ∈ lkEdges ∧
          ({emb_out x_t, vMap z₂} : Finset (Fin N')) ∈ lkEdges ∧
          ∀ t' ∈ emitStd t, ({v₁, v₂} : Finset (Fin N')) ⊆ zhTetFinset t' →
            zhTetFinset t' \ {v₁, v₂} = {emb_out x_t, vMap z₁} ∨
            zhTetFinset t' \ {v₁, v₂} = {emb_out x_t, vMap z₂}) := by
      intro t ht hSub_t
      have hf_sub : (dTriFinset σ₁).image vOf ⊆ zhTetFinset t ∩ C₁ := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨i, hi, rfl⟩
        exact Finset.mem_inter.mpr ⟨hSub_t i hi, hvOf_mem i⟩
      have hf_card : ((dTriFinset σ₁).image vOf).card = 3 := by
        rw [Finset.card_image_of_injective _ hvOf_inj]
        exact hTriCard3 (hDist1 σ₁ hσ₁_mem)
      obtain ⟨hSum4, hLe3⟩ := hLenSum4 t ht
      have hInLen3 : (inCOf t).length = 3 := by
        have hge3 : 3 ≤ (inCOf t).length := by
          rw [hInC_len t, ← hf_card]
          exact Finset.card_le_card hf_sub
        omega
      have hOutLen1 : (outCOf t).length = 1 := by omega
      rcases hIn_l : inCOf t with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | _⟩⟩⟩ <;>
        rw [hIn_l] at hInLen3 <;> simp at hInLen3
      rcases hOut_l : outCOf t with _ | ⟨x_t, _ | _⟩ <;>
        rw [hOut_l] at hOutLen1 <;> simp at hOutLen1
      have hd_eq : dTriFinset σ₁ = ({i₀, i₁, i₂} : Finset (Fin C₁.card)) := by
        have hEqImg : (dTriFinset σ₁).image vOf = zhTetFinset t ∩ C₁ :=
          Finset.eq_of_subset_of_card_le hf_sub (by rw [← hInC_len t, hIn_l, hf_card]; simp)
        rw [← hInC_image t, hIn_l] at hEqImg
        have hFin : (([i₀, i₁, i₂] : List (Fin C₁.card)).toFinset) = {i₀, i₁, i₂} := by
          ext j; simp
        rw [hFin] at hEqImg
        exact Finset.image_injective hvOf_inj hEqImg
      have hFind := hFindTri i₀ i₁ i₂ σ₁ hσ₁_mem hd_eq
      have hEmitForm : emitStd t =
          let posOri := zhTetHasOrientedFace t (vOf σ₁.1) (vOf σ₁.2.1) (vOf σ₁.2.2)
          (fc1tpPatchTris σ₁ tris₂ ι_surf).map (fun τ =>
            if posOri then
              (emb_out x_t, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
            else
              (emb_out x_t, vMap τ.1, vMap τ.2.2, vMap τ.2.1)) := by
        dsimp only [emitStd]
        rw [hIn_l, hOut_l]
        dsimp only
        rw [hFind]
      let mkT : CombTri N₂ → Fin N' × Fin N' × Fin N' × Fin N' := fun τ =>
        if zhTetHasOrientedFace t (vOf σ₁.1) (vOf σ₁.2.1) (vOf σ₁.2.2) then
          (emb_out x_t, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
        else
          (emb_out x_t, vMap τ.1, vMap τ.2.2, vMap τ.2.1)
      have hMkSet : ∀ τ : CombTri N₂,
          zhTetFinset (mkT τ) = {emb_out x_t, vMap τ.1, vMap τ.2.1, vMap τ.2.2} := by
        intro τ
        dsimp only [mkT]
        split_ifs
        · rfl
        · exact hQuadSwap (emb_out x_t) (vMap τ.1) (vMap τ.2.1) (vMap τ.2.2)
      refine ⟨x_t, ?_, ?_, ?_⟩
      · obtain ⟨hsub1, hsdiff1⟩ := hTetMinusEdge x_t τ₁ z₁ (zhTetFinset (mkT τ₁))
          hz₁_not hτ₁_eq (hMkSet τ₁)
        have ht'_mem : mkT τ₁ ∈ tets' := by
          rw [hK'tets_eq]
          exact List.mem_flatMap.mpr ⟨t, ht, by rw [hEmitForm]; exact List.mem_map_of_mem hτ₁_patch⟩
        exact List.mem_map.mpr ⟨mkT τ₁, List.mem_filter.mpr ⟨ht'_mem, decide_eq_true hsub1⟩, hsdiff1⟩
      · obtain ⟨hsub2, hsdiff2⟩ := hTetMinusEdge x_t τ₂ z₂ (zhTetFinset (mkT τ₂))
          hz₂_not hτ₂_eq (hMkSet τ₂)
        have ht'_mem : mkT τ₂ ∈ tets' := by
          rw [hK'tets_eq]
          exact List.mem_flatMap.mpr ⟨t, ht, by rw [hEmitForm]; exact List.mem_map_of_mem hτ₂_patch⟩
        exact List.mem_map.mpr ⟨mkT τ₂, List.mem_filter.mpr ⟨ht'_mem, decide_eq_true hsub2⟩, hsdiff2⟩
      · intro t' ht'_emit hv12_t'
        rw [hEmitForm] at ht'_emit
        rcases List.mem_map.mp ht'_emit with ⟨τ, hτ_p, rfl⟩
        have hτ_in : τ ∈ tris₂ := ((hPatchMem_iff σ₁ τ).mp hτ_p).1
        have hSub_u : ({u₁, u₂} : Finset (Fin N₂)) ⊆ dTriFinset τ := by
          intro u hu
          have hv_u : vMap u ∈ zhTetFinset (mkT τ) := by
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact hv12_t' (Finset.mem_insert_self v₁ {v₂})
            · rw [Finset.mem_singleton.mp hu']
              exact hv12_t' (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂))
          rw [hMkSet τ] at hv_u
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv_u
          rcases hv_u with h | h | h | h
          · exact False.elim (hemb_ne_vMap x_t u h.symm)
          · simp [dTriFinset, hvMap_inj h]
          · simp [dTriFinset, hvMap_inj h]
          · simp [dTriFinset, hvMap_inj h]
        rcases hTri12 τ hτ_in hSub_u with h_eq | h_eq
        · rw [h_eq]; exact Or.inl (hTetMinusEdge x_t τ₁ z₁ _ hz₁_not hτ₁_eq (hMkSet τ₁)).2
        · rw [h_eq]; exact Or.inr (hTetMinusEdge x_t τ₂ z₂ _ hz₂_not hτ₂_eq (hMkSet τ₂)).2

    let R' : Fin N' → Fin N' → Prop := fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s
    have hR'_symm : Symmetric R' := fun _ _ ⟨s, hs, ha, hb⟩ => ⟨s, hs, hb, ha⟩

    obtain ⟨t_pos, ht_pos_mem, ht_pos_sub, _, _⟩ := hTPos σ₁ hσ₁_mem
    have hSub_pos : ∀ i ∈ dTriFinset σ₁, vOf i ∈ zhTetFinset t_pos := by
      intro i hi
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> apply ht_pos_sub <;>
        simp only [vOf, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
    obtain ⟨x_pos, hx_pos_1, hx_pos_2, _⟩ := hEmitAtParent t_pos ht_pos_mem hSub_pos

    have hz₁_lk : vMap z₁ ∈ lkVerts :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ (vMap z₁), {emb_out x_pos, vMap z₁}, hx_pos_1,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    have hz₂_to_z₁ : Relation.ReflTransGen R' (vMap z₂) (vMap z₁) :=
      Relation.ReflTransGen.head (b := emb_out x_pos)
        ⟨{emb_out x_pos, vMap z₂}, hx_pos_2,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          Finset.mem_insert_self _ _⟩
        (Relation.ReflTransGen.single ⟨{emb_out x_pos, vMap z₁}, hx_pos_1,
          Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)

    have hReachZ1 : ∀ q ∈ lkVerts, Relation.ReflTransGen R' q (vMap z₁) := by
      intro q hq
      obtain ⟨s', hs', hq_s'⟩ := (Finset.mem_filter.mp hq).2
      rcases List.mem_map.mp hs' with ⟨t', ht'_flt, rfl⟩
      obtain ⟨ht'_mem, hv12_dec⟩ := List.mem_filter.mp ht'_flt
      have hv12_t' : ({v₁, v₂} : Finset (Fin N')) ⊆ zhTetFinset t' := of_decide_eq_true hv12_dec
      obtain ⟨t, ht_K, ht'_emit, hall_t⟩ := hParent t' ht'_mem hv12_t'
      have hSub_t : ∀ i ∈ dTriFinset σ₁, vOf i ∈ zhTetFinset t :=
        fun i hi => hall_t i (hSpan i hi)
      obtain ⟨x_t, hx_t_1, _, hCases⟩ := hEmitAtParent t ht_K hSub_t
      rcases hCases t' ht'_emit hv12_t' with hs_eq | hs_eq
      · rw [hs_eq] at hq_s'
        rcases Finset.mem_insert.mp hq_s' with rfl | hq'
        · exact Relation.ReflTransGen.single ⟨{emb_out x_t, vMap z₁}, hx_t_1,
            by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true],
            by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]⟩
        · rw [Finset.mem_singleton.mp hq']
      · rw [hs_eq] at hq_s'
        rcases Finset.mem_insert.mp hq_s' with rfl | hq'
        · exact Relation.ReflTransGen.single ⟨{emb_out x_t, vMap z₁}, hx_t_1,
            by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true],
            by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]⟩
        · rw [Finset.mem_singleton.mp hq']
          exact hz₂_to_z₁

    have hRT_symm : ∀ {x y : Fin N'},
        Relation.ReflTransGen R' x y → Relation.ReflTransGen R' y x := by
      intro x y hxy
      induction hxy using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | head hstep _ ih => exact ih.tail (hR'_symm hstep)

    refine ⟨⟨vMap z₁, hz₁_lk⟩, fun q₁ hq₁ q₂ hq₂ => ?_⟩
    exact Relation.ReflTransGen.trans (hReachZ1 q₁ hq₁) (hRT_symm (hReachZ1 q₂ hq₂))

  · 
    
    
    push_neg at hSpan
    rcases hSpan with ⟨c₀, hc₀_mem, hp1_le, hp2_le⟩
    have hp1_c0 : p₁ c₀ = 0 := le_antisymm hp1_le (hp1_σ₁.1 c₀)
    have hp2_c0 : p₂ c₀ = 0 := le_antisymm hp2_le (hp2_σ₁.1 c₀)
    obtain ⟨h12_σ₁, h23_σ₁, h31_σ₁⟩ := hDist1 σ₁ hσ₁_mem

    have hOrderedCoarseEdge : ∃ a b : Fin C₁.card,
        a < b ∧
        (a, b) ∈ combDirEdges tris_ori ∧
        p₁ ∈ simplexCarrier C₁.card {a, b} ∧
        p₂ ∈ simplexCarrier C₁.card {a, b} ∧
        (0 < p₁ a ∨ 0 < p₂ a) ∧
        (0 < p₁ b ∨ 0 < p₂ b) := by
      have hRawEdge : ∃ a₀ b₀ : Fin C₁.card,
          a₀ ≠ b₀ ∧
          (a₀, b₀) ∈ combDirEdges tris_ori ∧
          dTriFinset σ₁ ⊆ insert c₀ ({a₀, b₀} : Finset (Fin C₁.card)) := by
        simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hc₀_mem
        rcases hc₀_mem with rfl | rfl | rfl
        · refine ⟨σ₁.2.1, σ₁.2.2, h23_σ₁, List.mem_flatMap.mpr ⟨σ₁, hσ₁_mem, by simp⟩, ?_⟩
          intro j hj; exact hj
        · refine ⟨σ₁.2.2, σ₁.1, h31_σ₁, List.mem_flatMap.mpr ⟨σ₁, hσ₁_mem, by simp⟩, ?_⟩
          rw [show insert σ₁.2.1 ({σ₁.2.2, σ₁.1} : Finset (Fin C₁.card)) = dTriFinset σ₁ from
            (hTriPermBCA σ₁.1 σ₁.2.1 σ₁.2.2).symm]
        · refine ⟨σ₁.1, σ₁.2.1, h12_σ₁, List.mem_flatMap.mpr ⟨σ₁, hσ₁_mem, by simp⟩, ?_⟩
          rw [show insert σ₁.2.2 ({σ₁.1, σ₁.2.1} : Finset (Fin C₁.card)) = dTriFinset σ₁ from
            (hTriPermCAB σ₁.1 σ₁.2.1 σ₁.2.2).symm]
      rcases hRawEdge with ⟨a₀, b₀, ha₀b₀_ne, ha₀b₀_dir, hσ₁_sub_cab⟩
      have hp1_ab0 : p₁ ∈ simplexCarrier C₁.card {a₀, b₀} := by
        refine ⟨hp1_σ₁.1, hp1_σ₁.2.1, fun j hj => ?_⟩
        by_cases hjc : j = c₀
        · exact hjc ▸ hp1_c0
        · refine hp1_σ₁.2.2 j fun hj_σ => ?_
          rcases Finset.mem_insert.mp (hσ₁_sub_cab hj_σ) with rfl | hj_ab
          · exact hjc rfl
          · exact hj hj_ab
      have hp2_ab0 : p₂ ∈ simplexCarrier C₁.card {a₀, b₀} := by
        refine ⟨hp2_σ₁.1, hp2_σ₁.2.1, fun j hj => ?_⟩
        by_cases hjc : j = c₀
        · exact hjc ▸ hp2_c0
        · refine hp2_σ₁.2.2 j fun hj_σ => ?_
          rcases Finset.mem_insert.mp (hσ₁_sub_cab hj_σ) with rfl | hj_ab
          · exact hjc rfl
          · exact hj hj_ab
      have hSumPair : ∀ p : Fin C₁.card → ℝ, p ∈ simplexCarrier C₁.card {a₀, b₀} →
          p a₀ + p b₀ = 1 := by
        intro p hp
        have hEqSum : (∑ j ∈ ({a₀, b₀} : Finset (Fin C₁.card)), p j) = ∑ j : Fin C₁.card, p j :=
          Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hp.2.2 j hj)
        rw [← Finset.sum_pair ha₀b₀_ne, hEqSum, hp.2.1]
      have hPos_a0 : 0 < p₁ a₀ ∨ 0 < p₂ a₀ := by
        by_contra hnp
        push_neg at hnp
        have ha1 : p₁ a₀ = 0 := le_antisymm hnp.1 (hp1_ab0.1 a₀)
        have ha2 : p₂ a₀ = 0 := le_antisymm hnp.2 (hp2_ab0.1 a₀)
        have hb1 : p₁ b₀ = 1 := by linarith [hSumPair p₁ hp1_ab0]
        have hb2 : p₂ b₀ = 1 := by linarith [hSumPair p₂ hp2_ab0]
        have hp1_eq : p₁ = Pi.single b₀ 1 := by
          funext j
          by_cases hjb : j = b₀
          · subst hjb; simpa using hb1
          · rw [Pi.single_eq_of_ne hjb]
            by_cases hja : j = a₀
            · exact hja ▸ ha1
            · exact hp1_ab0.2.2 j (by simp [hja, hjb])
        have hp2_eq : p₂ = Pi.single b₀ 1 := by
          funext j
          by_cases hjb : j = b₀
          · subst hjb; simpa using hb2
          · rw [Pi.single_eq_of_ne hjb]
            by_cases hja : j = a₀
            · exact hja ▸ ha2
            · exact hp2_ab0.2.2 j (by simp [hja, hjb])
        obtain ⟨u_c, _, hu_c_uniq⟩ := hCornerUniq b₀
        exact hu_ne ((hu_c_uniq u₁ hp1_eq).trans (hu_c_uniq u₂ hp2_eq).symm)
      have hPos_b0 : 0 < p₁ b₀ ∨ 0 < p₂ b₀ := by
        by_contra hnp
        push_neg at hnp
        have hb1 : p₁ b₀ = 0 := le_antisymm hnp.1 (hp1_ab0.1 b₀)
        have hb2 : p₂ b₀ = 0 := le_antisymm hnp.2 (hp2_ab0.1 b₀)
        have ha1 : p₁ a₀ = 1 := by linarith [hSumPair p₁ hp1_ab0]
        have ha2 : p₂ a₀ = 1 := by linarith [hSumPair p₂ hp2_ab0]
        have hp1_eq : p₁ = Pi.single a₀ 1 := by
          funext j
          by_cases hja : j = a₀
          · subst hja; simpa using ha1
          · rw [Pi.single_eq_of_ne hja]
            by_cases hjb : j = b₀
            · exact hjb ▸ hb1
            · exact hp1_ab0.2.2 j (by simp [hja, hjb])
        have hp2_eq : p₂ = Pi.single a₀ 1 := by
          funext j
          by_cases hja : j = a₀
          · subst hja; simpa using ha2
          · rw [Pi.single_eq_of_ne hja]
            by_cases hjb : j = b₀
            · exact hjb ▸ hb2
            · exact hp2_ab0.2.2 j (by simp [hja, hjb])
        obtain ⟨u_c, _, hu_c_uniq⟩ := hCornerUniq a₀
        exact hu_ne ((hu_c_uniq u₁ hp1_eq).trans (hu_c_uniq u₂ hp2_eq).symm)
      rcases lt_trichotomy a₀ b₀ with hlt | rfl | hgt
      · exact ⟨a₀, b₀, hlt, ha₀b₀_dir, hp1_ab0, hp2_ab0, hPos_a0, hPos_b0⟩
      · exact False.elim (ha₀b₀_ne rfl)
      · have hcomm : ({b₀, a₀} : Finset (Fin C₁.card)) = {a₀, b₀} := Finset.pair_comm b₀ a₀
        refine ⟨b₀, a₀, hgt, hSymmDir1 (a₀, b₀) ha₀b₀_dir, ?_, ?_, hPos_b0, hPos_a0⟩
        · rwa [hcomm]
        · rwa [hcomm]

    obtain ⟨a, b, hab_lt, hab_dir, hp1_ab, hp2_ab, hpos_a, hpos_b⟩ := hOrderedCoarseEdge
    have hab_ne : a ≠ b := ne_of_lt hab_lt
    have hba_dir : (b, a) ∈ combDirEdges tris_ori := hSymmDir1 (a, b) hab_dir

    
    have hu12_edge : ({u₁, u₂} : Finset (Fin N₂)) ∈ surf2Edges N₂ (tris₂.map dTriFinset) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hu_ne,
        dTriFinset τ₁, List.mem_map_of_mem hτ₁_mem, hτ₁_sub⟩

    have hPatchEdgeUniq : ∀ (a' b' : Fin C₁.card) (σ : CombTri C₁.card),
        σ ∈ tris_ori →
        (a', b') ∈ triDir σ →
        p₁ ∈ simplexCarrier C₁.card {a', b'} →
        p₂ ∈ simplexCarrier C₁.card {a', b'} →
        ∃ τ_σ ∈ fc1tpPatchTris σ tris₂ ι_surf,
          ({u₁, u₂} : Finset (Fin N₂)) ⊆ dTriFinset τ_σ ∧
          ∀ τ ∈ fc1tpPatchTris σ tris₂ ι_surf,
            ({u₁, u₂} : Finset (Fin N₂)) ⊆ dTriFinset τ → τ = τ_σ := by
      intro a' b' σ hσ hσ_dir hp1' hp2'
      have hab'_dir : (a', b') ∈ combDirEdges tris_ori := List.mem_flatMap.mpr ⟨σ, hσ, hσ_dir⟩
      obtain ⟨ch', hch'_len, hch'_nodup, _, _, hch'_step, hch'_mem, hch'_edge⟩ :=
        hChainEx a' b' hab'_dir
      obtain ⟨k₀, hk₀, hEq_k₀⟩ := hch'_edge {u₁, u₂} hu12_edge (by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hp1'
        · rw [Finset.mem_singleton.mp hu']
          exact hp2')
      obtain ⟨hExUniq_k, hConv⟩ :=
        (hPatchChain a' b' hab'_dir ch' hch'_len hch'_nodup hch'_step hch'_mem).2 σ hσ hσ_dir
      obtain ⟨τ_σ, ⟨hτ_σ_mem, hτ_σ_sub, _⟩, hτ_σ_uniq⟩ := hExUniq_k k₀ hk₀
      refine ⟨τ_σ, hτ_σ_mem, hEq_k₀.symm ▸ hτ_σ_sub, fun τ hτ hτ_sub => ?_⟩
      have hu1_τ : u₁ ∈ dTriFinset τ := hτ_sub (Finset.mem_insert_self u₁ {u₂})
      have hu2_τ : u₂ ∈ dTriFinset τ :=
        hτ_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂))
      obtain ⟨k', hk', hEq_k', hk'_dir⟩ :=
        hConv τ hτ u₁ hu1_τ u₂ hu2_τ hu_ne hp1' hp2'
      have hPairEq_k :
          ({ch'[k']'(Nat.lt_of_succ_lt hk'), ch'[k' + 1]'hk'} : Finset (Fin N₂)) =
            {ch'[k₀]'(Nat.lt_of_succ_lt hk₀), ch'[k₀ + 1]'hk₀} :=
        hEq_k'.symm.trans hEq_k₀
      have hk'_in : ch'[k']'(Nat.lt_of_succ_lt hk') ∈
          ({ch'[k₀]'(Nat.lt_of_succ_lt hk₀), ch'[k₀ + 1]'hk₀} : Finset (Fin N₂)) := by
        rw [← hPairEq_k]; simp
      have hk'1_in : ch'[k' + 1]'hk' ∈
          ({ch'[k₀]'(Nat.lt_of_succ_lt hk₀), ch'[k₀ + 1]'hk₀} : Finset (Fin N₂)) := by
        rw [← hPairEq_k]; simp
      have hk'_cases : k' = k₀ ∨ k' = k₀ + 1 := by
        rcases Finset.mem_insert.mp hk'_in with h | h
        · exact Or.inl ((List.Nodup.getElem_inj_iff hch'_nodup).mp h)
        · exact Or.inr ((List.Nodup.getElem_inj_iff hch'_nodup).mp (Finset.mem_singleton.mp h))
      have hk'1_cases : k' + 1 = k₀ ∨ k' + 1 = k₀ + 1 := by
        rcases Finset.mem_insert.mp hk'1_in with h | h
        · exact Or.inl ((List.Nodup.getElem_inj_iff hch'_nodup).mp h)
        · exact Or.inr ((List.Nodup.getElem_inj_iff hch'_nodup).mp (Finset.mem_singleton.mp h))
      have hk_eq : k' = k₀ := by omega
      subst hk_eq
      exact hτ_σ_uniq τ ⟨hτ, hEq_k₀ ▸ hτ_sub, hk'_dir⟩

    
    rcases List.mem_flatMap.mp hab_dir with ⟨σ_pos, hσ_pos_mem, hσ_pos_dir⟩
    rcases List.mem_flatMap.mp hba_dir with ⟨σ_neg, hσ_neg_mem, hσ_neg_dir⟩
    have hCoarseWing : ∀ σ ∈ tris_ori,
        ({a, b} : Finset (Fin C₁.card)) ⊆ dTriFinset σ → σ = σ_pos ∨ σ = σ_neg := by
      intro σ hσ hsub
      rcases hPairToDir hab_ne hsub with hd | hd
      · exact Or.inl (hDirUniq hNodupDir1 hσ hσ_pos_mem hd hσ_pos_dir)
      · exact Or.inr (hDirUniq hNodupDir1 hσ hσ_neg_mem hd hσ_neg_dir)
    have hσ_pos_ne_neg : σ_pos ≠ σ_neg := by
      intro hEq
      rw [← hEq] at hσ_neg_dir
      obtain ⟨hd12, hd23, hd31⟩ := hDist1 σ_pos hσ_pos_mem
      simp only [triDir, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        at hσ_pos_dir hσ_neg_dir
      rcases hσ_pos_dir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hσ_neg_dir with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hd12 h1.symm
      · exact hd31.symm h2
      · exact hd23 h1
      · exact hd31 h1
      · exact hd23 h1.symm
      · exact hd12.symm h2
      · exact hd23.symm h2
      · exact hd12 h1
      · exact hd31 h1.symm

    obtain ⟨c_pos, hc_pos_not, hσ_pos_eq⟩ :=
      hThirdVert (hDist1 σ_pos hσ_pos_mem) hab_ne (hDirSub hσ_pos_dir)
    obtain ⟨c_neg, hc_neg_not, hσ_neg_eq⟩ :=
      hThirdVert (hDist1 σ_neg hσ_neg_mem) hab_ne
        (by rw [Finset.pair_comm]; exact hDirSub hσ_neg_dir)
    have hc_pos_ne_neg : c_pos ≠ c_neg := by
      intro hEq
      apply hσ_pos_ne_neg
      refine List.inj_on_of_nodup_map hNodupMap1 hσ_pos_mem hσ_neg_mem ?_
      rw [hσ_pos_eq, hσ_neg_eq, hEq]

    obtain ⟨τ_pos, hτ_pos_mem, hτ_pos_sub, hτ_pos_uniq⟩ :=
      hPatchEdgeUniq a b σ_pos hσ_pos_mem hσ_pos_dir hp1_ab hp2_ab
    obtain ⟨τ_neg, hτ_neg_mem, hτ_neg_sub, hτ_neg_uniq⟩ :=
      hPatchEdgeUniq b a σ_neg hσ_neg_mem hσ_neg_dir
        (by rwa [Finset.pair_comm]) (by rwa [Finset.pair_comm])
    obtain ⟨z_pos, hz_pos_not, hτ_pos_eq⟩ :=
      hThirdVert (hDist2 τ_pos ((hPatchMem_iff σ_pos τ_pos).mp hτ_pos_mem).1) hu_ne hτ_pos_sub
    obtain ⟨z_neg, hz_neg_not, hτ_neg_eq⟩ :=
      hThirdVert (hDist2 τ_neg ((hPatchMem_iff σ_neg τ_neg).mp hτ_neg_mem).1) hu_ne hτ_neg_sub

    
    let va : Fin K.n := vOf a
    let vb : Fin K.n := vOf b
    have hva_ne_vb : va ≠ vb := fun h => hab_ne (hvOf_inj h)
    let lkK_ab : List (Finset (Fin K.n)) :=
      (K.tets.filter (fun t => decide (({va, vb} : Finset (Fin K.n)) ⊆ zhTetFinset t))).map
        (fun t => zhTetFinset t \ {va, vb})
    let VK_ab : Finset (Fin K.n) :=
      Finset.univ.filter (fun y : Fin K.n => ∃ s_K ∈ lkK_ab, y ∈ s_K)

    have hConnK_ab : IsSimpleGraphConn VK_ab lkK_ab := by
      have hva_int : ∀ f : Finset (Fin K.n), K.isBdryFace f → va ∉ f := by
        intro f hf hva_f
        have hlen1 : (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 := hf.2
        rcases hFlt : K.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with _ | ⟨t_f, _⟩
        · rw [hFlt] at hlen1; simp at hlen1
        have ht_f_flt : t_f ∈ K.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
          rw [hFlt]; simp
        obtain ⟨ht_f_mem, hf_dec⟩ := List.mem_filter.mp ht_f_flt
        have hva_tf : va ∈ zhTetFinset t_f := (of_decide_eq_true hf_dec) hva_f
        have hNonempty : (zhTetFinset t_f ∩ X₀).Nonempty :=
          ⟨va, Finset.mem_inter.mpr ⟨hva_tf, hC1_sub_X0 (hvOf_mem a)⟩⟩
        exact (hNoBdryX0 t_f ht_f_mem hNonempty).2 va hva_tf f hf hva_f
      let lkTris_va : List (Finset (Fin K.n)) :=
        (K.tets.filter (fun t => decide (va ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {va})
      have hSurf_va : IsClosedCombSurf2 K.n lkTris_va := ((hVertLinkK va).1 hva_int).1
      obtain ⟨t_pos, ht_pos_mem, ht_pos_sub, _, _⟩ := hTPos σ_pos hσ_pos_mem
      have hva_tpos : va ∈ zhTetFinset t_pos := by
        have ha_in : a ∈ dTriFinset σ_pos :=
          (hDirSub hσ_pos_dir) (Finset.mem_insert_self a {b})
        simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at ha_in
        rcases ha_in with rfl | rfl | rfl <;> apply ht_pos_sub <;>
          simp only [va, vOf, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
      have hvb_tpos : vb ∈ zhTetFinset t_pos := by
        have hb_in : b ∈ dTriFinset σ_pos :=
          (hDirSub hσ_pos_dir) (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hb_in
        rcases hb_in with rfl | rfl | rfl <;> apply ht_pos_sub <;>
          simp only [vb, vOf, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
      have hvb_surf : vb ∈ surf2Verts K.n lkTris_va := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ vb, zhTetFinset t_pos \ {va}, ?_, ?_⟩
        · exact List.mem_map.mpr ⟨t_pos, List.mem_filter.mpr ⟨ht_pos_mem, decide_eq_true hva_tpos⟩, rfl⟩
        · exact Finset.mem_sdiff.mpr ⟨hvb_tpos, fun h => hva_ne_vb (Finset.mem_singleton.mp h).symm⟩
      have hEdgesEq : (lkTris_va.filter (fun g => decide (vb ∈ g))).map (fun g => g \ {vb}) = lkK_ab := by
        dsimp only [lkTris_va, lkK_ab]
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
                fun h => hva_ne_vb (Finset.mem_singleton.mp h).symm⟩
            simp only [hSub, hva_t, hvb_t, decide_true, Bool.and_self]
          · by_cases hvb_t : vb ∈ zhTetFinset t \ {va}
            · have hva_nt : va ∉ zhTetFinset t := by
                intro hva_t
                apply hSub
                intro y hy
                rcases Finset.mem_insert.mp hy with rfl | hy'
                · exact hva_t
                · rw [Finset.mem_singleton.mp hy']
                  exact (Finset.mem_sdiff.mp hvb_t).1
              simp only [hSub, hvb_t, hva_nt, decide_true, decide_false, Bool.true_and]
            · simp only [hSub, hvb_t, decide_false, Bool.false_and]
        rw [hFltEq]
        refine List.map_congr_left fun t _ => ?_
        exact hSdiffPair (zhTetFinset t) va vb
      have h1D := (hSurf_va.2.2.2.2 vb hvb_surf).1
      rwa [hEdgesEq] at h1D

    
    let φ : Fin K.n → Fin N' := fun y =>
      if hy : y ∈ C₁ then
        if C₁.equivFin ⟨y, hy⟩ = c_pos then vMap z_pos else vMap z_neg
      else
        emb_out ⟨y, hy⟩

    have hφ_out : ∀ x : {w : Fin K.n // w ∉ C₁}, φ x.1 = emb_out x := by
      intro x
      dsimp only [φ]
      rw [dif_neg x.2]
    have hφ_pos : φ (vOf c_pos) = vMap z_pos := by
      dsimp only [φ]
      rw [dif_pos (hvOf_mem c_pos)]
      have hEq : (⟨vOf c_pos, hvOf_mem c_pos⟩ : ↥C₁) = C₁.equivFin.symm c_pos := Subtype.ext rfl
      rw [hEq, C₁.equivFin.apply_symm_apply, if_pos rfl]
    have hφ_neg : φ (vOf c_neg) = vMap z_neg := by
      dsimp only [φ]
      rw [dif_pos (hvOf_mem c_neg)]
      have hEq : (⟨vOf c_neg, hvOf_mem c_neg⟩ : ↥C₁) = C₁.equivFin.symm c_neg := Subtype.ext rfl
      rw [hEq, C₁.equivFin.apply_symm_apply, if_neg hc_pos_ne_neg.symm]

    have hChCanEdge : ∃ (k₀ : ℕ) (hk₀ : k₀ < (fc1tpzChCan tris₂ ι_surf a b).length - 1),
        ({(fc1tpzChCan tris₂ ι_surf a b)[k₀]'(Nat.lt_of_lt_of_le hk₀ (Nat.sub_le _ _)),
          (fc1tpzChCan tris₂ ι_surf a b)[k₀ + 1]'(Nat.add_lt_of_lt_sub hk₀)} : Finset (Fin N₂)) =
          {u₁, u₂} := by
      dsimp only [fc1tpzChCan]
      split_ifs with h_ex
      · obtain ⟨k₀, hk₀, hEq_k₀⟩ := (Classical.choose_spec h_ex).2.2.2.2.2.2 {u₁, u₂} hu12_edge (by
          simp only [hPiSingleEq, hInsEq]
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact hp1_ab
          · rw [Finset.mem_singleton.mp hu']
            exact hp2_ab)
        rw [hInsEq] at hEq_k₀
        exact ⟨k₀, by omega, hEq_k₀.symm⟩
      · exfalso
        apply h_ex
        simpa only [hPiSingleEq, hInsEq] using hChainEx a b hab_dir

    have hStarCorr : ∀ t ∈ K.tets, ({va, vb} : Finset (Fin K.n)) ⊆ zhTetFinset t →
        (∃ t' ∈ emitStd t, ({v₁, v₂} : Finset (Fin N')) ⊆ zhTetFinset t' ∧
          zhTetFinset t' \ {v₁, v₂} = (zhTetFinset t \ {va, vb}).image φ) ∧
        (∀ t' ∈ emitStd t, ({v₁, v₂} : Finset (Fin N')) ⊆ zhTetFinset t' →
          zhTetFinset t' \ {v₁, v₂} = (zhTetFinset t \ {va, vb}).image φ) := by
      intro t ht hvab_sub
      have hva_t : va ∈ zhTetFinset t := hvab_sub (Finset.mem_insert_self va {vb})
      have hvb_t : vb ∈ zhTetFinset t :=
        hvab_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self vb))
      have hvab_inter : ({va, vb} : Finset (Fin K.n)) ⊆ zhTetFinset t ∩ C₁ := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact Finset.mem_inter.mpr ⟨hva_t, hvOf_mem a⟩
        · rw [Finset.mem_singleton.mp hy']
          exact Finset.mem_inter.mpr ⟨hvb_t, hvOf_mem b⟩
      obtain ⟨hSum4, hLe3⟩ := hLenSum4 t ht
      have hGe2 : 2 ≤ (inCOf t).length := by
        rw [hInC_len t, ← Finset.card_pair hva_ne_vb]
        exact Finset.card_le_card hvab_inter
      have hCasesLen : (inCOf t).length = 2 ∨ (inCOf t).length = 3 := by omega
      rcases hCasesLen with hLen2 | hLen3
      · 
        have hOutLen2 : (outCOf t).length = 2 := by omega
        rcases hIn_l : inCOf t with _ | ⟨i₀, _ | ⟨i₁, _ | _⟩⟩ <;>
          rw [hIn_l] at hLen2 <;> simp at hLen2
        rcases hOut_l : outCOf t with _ | ⟨x_a, _ | ⟨x_b, _ | _⟩⟩ <;>
          rw [hOut_l] at hOutLen2 <;> simp at hOutLen2
        have hPair_lt : List.Pairwise (· < ·) [i₀, i₁] := by
          have hp := hInC_lt t
          rwa [hIn_l] at hp
        have hi0_lt_i1 : i₀ < i₁ := (List.pairwise_cons.mp hPair_lt).1 i₁ (by simp)
        have ha_in : a ∈ ([i₀, i₁] : List (Fin C₁.card)) := by
          rw [← hIn_l, hInC_mem]; exact hva_t
        have hb_in : b ∈ ([i₀, i₁] : List (Fin C₁.card)) := by
          rw [← hIn_l, hInC_mem]; exact hvb_t
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_in hb_in
        have hi_eq : i₀ = a ∧ i₁ = b := by
          rcases ha_in with rfl | rfl <;> rcases hb_in with rfl | rfl
          · exact False.elim (hab_ne rfl)
          · exact ⟨rfl, rfl⟩
          · exact False.elim (lt_asymm hab_lt hi0_lt_i1)
          · exact False.elim (hab_ne rfl)
        rw [hi_eq.1, hi_eq.2] at hIn_l
        have hInterEq : zhTetFinset t ∩ C₁ = {va, vb} :=
          (Finset.eq_of_subset_of_card_le hvab_inter
            (by rw [← hInC_len t, hIn_l, Finset.card_pair hva_ne_vb]; simp)).symm
        have hSdiffC : zhTetFinset t \ C₁ = {x_a.1, x_b.1} := by
          rw [← hOutC_image t, hOut_l]
          ext y; simp
        have hsK_eq : zhTetFinset t \ {va, vb} = {x_a.1, x_b.1} := by
          ext y
          constructor
          · intro hy
            obtain ⟨hyT, hy_n⟩ := Finset.mem_sdiff.mp hy
            have hy_notC : y ∉ C₁ := fun hyC =>
              hy_n (by rw [← hInterEq]; exact Finset.mem_inter.mpr ⟨hyT, hyC⟩)
            rw [← hSdiffC]
            exact Finset.mem_sdiff.mpr ⟨hyT, hy_notC⟩
          · intro hy
            rw [← hSdiffC] at hy
            obtain ⟨hyT, hy_notC⟩ := Finset.mem_sdiff.mp hy
            refine Finset.mem_sdiff.mpr ⟨hyT, fun hy_ab => hy_notC ?_⟩
            rcases Finset.mem_insert.mp hy_ab with rfl | hy'
            · exact hvOf_mem a
            · rw [Finset.mem_singleton.mp hy']
              exact hvOf_mem b
        have hImg_sK : (zhTetFinset t \ {va, vb}).image φ = {emb_out x_a, emb_out x_b} := by
          rw [hsK_eq, Finset.image_insert, Finset.image_singleton, hφ_out x_a, hφ_out x_b]
        let w₀ := if zhTetHasOrientedFace t x_b.1 va vb then x_a else x_b
        let w₁ := if zhTetHasOrientedFace t x_b.1 va vb then x_b else x_a
        have hw_pair : ({emb_out w₀, emb_out w₁} : Finset (Fin N')) = {emb_out x_a, emb_out x_b} := by
          dsimp only [w₀, w₁]
          split_ifs
          · rfl
          · exact Finset.pair_comm _ _
        let ch := fc1tpzChCan tris₂ ι_surf a b
        have hEmit22 : emitStd t = (List.finRange (ch.length - 1)).map (fun k =>
            let u₀ := ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
            let u₁ := ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
            (emb_out w₀, emb_out w₁, vMap u₀, vMap u₁)) := by
          dsimp only [emitStd]
          rw [hIn_l, hOut_l]
        have hTet22Minus : ∀ u_a u_b : Fin N₂,
            ({vMap u_a, vMap u_b} : Finset (Fin N')) = {v₁, v₂} →
            ({v₁, v₂} : Finset (Fin N')) ⊆
              zhTetFinset (emb_out w₀, emb_out w₁, vMap u_a, vMap u_b) ∧
            zhTetFinset (emb_out w₀, emb_out w₁, vMap u_a, vMap u_b) \ {v₁, v₂} =
              {emb_out x_a, emb_out x_b} := by
          intro u_a u_b hvp
          exact hPair22Sdiff hw_pair hvp
            (hemb_ne_vMap x_a u₁) (hemb_ne_vMap x_a u₂)
            (hemb_ne_vMap x_b u₁) (hemb_ne_vMap x_b u₂)
        refine ⟨?_, ?_⟩
        · obtain ⟨k₀, hk₀, hk₀_eq⟩ := hChCanEdge
          let k_fin : Fin (ch.length - 1) := ⟨k₀, hk₀⟩
          let u_a := ch[k_fin.val]'(Nat.lt_of_lt_of_le k_fin.isLt (Nat.sub_le _ _))
          let u_b := ch[k_fin.val + 1]'(Nat.add_lt_of_lt_sub k_fin.isLt)
          have hvp : ({vMap u_a, vMap u_b} : Finset (Fin N')) = {v₁, v₂} := by
            have h := congrArg (·.image vMap) hk₀_eq
            simpa only [Finset.image_insert, Finset.image_singleton, v₁, v₂] using h
          obtain ⟨hsub0, hsdiff0⟩ := hTet22Minus u_a u_b hvp
          refine ⟨(emb_out w₀, emb_out w₁, vMap u_a, vMap u_b), ?_, hsub0, ?_⟩
          · rw [hEmit22]
            exact List.mem_map_of_mem (List.mem_finRange k_fin)
          · rw [hsdiff0, hImg_sK]
        · intro t' ht'_emit hv12_t'
          rw [hEmit22] at ht'_emit
          rcases List.mem_map.mp ht'_emit with ⟨k, _, rfl⟩
          let u_a := ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
          let u_b := ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
          have hSub_vp : ({v₁, v₂} : Finset (Fin N')) ⊆ {vMap u_a, vMap u_b} := by
            intro q hq
            have hq_t' := hv12_t' hq
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq_t' ⊢
            rcases Finset.mem_insert.mp hq with rfl | hq'
            · rcases hq_t' with h | h | h | h
              · exact False.elim (hemb_ne_vMap w₀ u₁ h.symm)
              · exact False.elim (hemb_ne_vMap w₁ u₁ h.symm)
              · exact Or.inl h
              · exact Or.inr h
            · rw [Finset.mem_singleton.mp hq'] at hq_t' ⊢
              rcases hq_t' with h | h | h | h
              · exact False.elim (hemb_ne_vMap w₀ u₂ h.symm)
              · exact False.elim (hemb_ne_vMap w₁ u₂ h.symm)
              · exact Or.inl h
              · exact Or.inr h
          have hvp : ({vMap u_a, vMap u_b} : Finset (Fin N')) = {v₁, v₂} :=
            (Finset.eq_of_subset_of_card_le hSub_vp (by
              rw [Finset.card_pair hv_ne]
              exact le_trans (Finset.card_insert_le _ _)
                (by simp only [Finset.card_singleton, le_refl]))).symm
          rw [(hTet22Minus u_a u_b hvp).2, hImg_sK]

      · 
        have hOutLen1 : (outCOf t).length = 1 := by omega
        rcases hIn_l : inCOf t with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | _⟩⟩⟩ <;>
          rw [hIn_l] at hLen3 <;> simp at hLen3
        rcases hOut_l : outCOf t with _ | ⟨x_w, _ | _⟩ <;>
          rw [hOut_l] at hOutLen1 <;> simp at hOutLen1
        let f_t : Finset (Fin K.n) := zhTetFinset t ∩ C₁
        have hf_card3 : f_t.card = 3 := by
          dsimp only [f_t]
          rw [← hInC_len t, hIn_l]
          rfl
        have hf_mem_F1 : f_t ∈ F₁ :=
          hFullFaceC1 f_t hf_card3 Finset.inter_subset_right ⟨t, ht, Finset.inter_subset_left⟩
        obtain ⟨σ, hσ_mem, hf_eq_σ⟩ := (hF1_iff f_t).mp hf_mem_F1
        have hd_σ : dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C₁.card)) := by
          have hImgEq : (dTriFinset σ).image vOf =
              (({i₀, i₁, i₂} : Finset (Fin C₁.card)).image vOf) := by
            have h1 : (dTriFinset σ).image vOf = {vOf σ.1, vOf σ.2.1, vOf σ.2.2} := by
              simp only [dTriFinset, Finset.image_insert, Finset.image_singleton]
            have h2 : f_t = ({i₀, i₁, i₂} : Finset (Fin C₁.card)).image vOf := by
              dsimp only [f_t]
              rw [← hInC_image t, hIn_l]
              congr 1; ext j; simp
            rw [h1, ← hf_eq_σ, h2]
          exact Finset.image_injective hvOf_inj hImgEq
        have hFind := hFindTri i₀ i₁ i₂ σ hσ_mem hd_σ
        have hab_sub_σ : ({a, b} : Finset (Fin C₁.card)) ⊆ dTriFinset σ := by
          intro j hj
          have hvj : vOf j ∈ f_t := hvab_inter (by
            rcases Finset.mem_insert.mp hj with rfl | hj'
            · exact Finset.mem_insert_self va {vb}
            · rw [Finset.mem_singleton.mp hj']
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self vb))
          rw [hf_eq_σ] at hvj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvj
          simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]
          rcases hvj with h | h | h
          · exact Or.inl (hvOf_inj h)
          · exact Or.inr (Or.inl (hvOf_inj h))
          · exact Or.inr (Or.inr (hvOf_inj h))
        have hSdiffC : zhTetFinset t \ C₁ = {x_w.1} := by
          rw [← hOutC_image t, hOut_l]
          ext y; simp
        have hEmit31 : emitStd t =
            let posOri := zhTetHasOrientedFace t (vOf σ.1) (vOf σ.2.1) (vOf σ.2.2)
            (fc1tpPatchTris σ tris₂ ι_surf).map (fun τ =>
              if posOri then
                (emb_out x_w, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
              else
                (emb_out x_w, vMap τ.1, vMap τ.2.2, vMap τ.2.1)) := by
          dsimp only [emitStd]
          rw [hIn_l, hOut_l]
          dsimp only
          rw [hFind]

        have hWing31 : ∀ (c_w : Fin C₁.card) (τ_w : CombTri N₂) (z_w : Fin N₂),
            c_w ∉ ({a, b} : Finset (Fin C₁.card)) →
            dTriFinset σ = {a, b, c_w} →
            φ (vOf c_w) = vMap z_w →
            τ_w ∈ fc1tpPatchTris σ tris₂ ι_surf →
            (∀ τ ∈ fc1tpPatchTris σ tris₂ ι_surf,
              ({u₁, u₂} : Finset (Fin N₂)) ⊆ dTriFinset τ → τ = τ_w) →
            z_w ∉ ({u₁, u₂} : Finset (Fin N₂)) →
            dTriFinset τ_w = {u₁, u₂, z_w} →
            (∃ t' ∈ emitStd t, ({v₁, v₂} : Finset (Fin N')) ⊆ zhTetFinset t' ∧
              zhTetFinset t' \ {v₁, v₂} = (zhTetFinset t \ {va, vb}).image φ) ∧
            (∀ t' ∈ emitStd t, ({v₁, v₂} : Finset (Fin N')) ⊆ zhTetFinset t' →
              zhTetFinset t' \ {v₁, v₂} = (zhTetFinset t \ {va, vb}).image φ) := by
          intro c_w τ_w z_w hc_not hσ_eq_cw hφ_cw hτ_w_mem hτ_w_uniq hz_w_not hτ_w_eq
          have hf_t_eq : zhTetFinset t ∩ C₁ = {va, vb, vOf c_w} := by
            change f_t = {va, vb, vOf c_w}
            have h1 : f_t = (dTriFinset σ).image vOf := by
              rw [hf_eq_σ]; simp only [dTriFinset, Finset.image_insert, Finset.image_singleton, vOf]
            rw [h1, hσ_eq_cw]
            simp only [Finset.image_insert, Finset.image_singleton, va, vb]
          have hTet_eq : zhTetFinset t = {va, vb, vOf c_w, x_w.1} := by
            ext y
            have hpart : y ∈ zhTetFinset t ↔ y ∈ zhTetFinset t ∩ C₁ ∨ y ∈ zhTetFinset t \ C₁ := by
              by_cases hyC : y ∈ C₁ <;>
                simp only [Finset.mem_inter, Finset.mem_sdiff, hyC,
                  not_true_eq_false, not_false_eq_true, and_true, and_false, or_false, false_or]
            rw [hpart, hf_t_eq, hSdiffC]
            exact hTriUnionSingle va vb (vOf c_w) x_w.1 y
          have hc_ne_va : vOf c_w ≠ va := fun h => hc_not (by simp [hvOf_inj h])
          have hc_ne_vb : vOf c_w ≠ vb := fun h => hc_not (by simp [hvOf_inj h])
          have hxw_ne_va : x_w.1 ≠ va := fun h => x_w.2 (h ▸ hvOf_mem a)
          have hxw_ne_vb : x_w.1 ≠ vb := fun h => x_w.2 (h ▸ hvOf_mem b)
          have hsK_eq : zhTetFinset t \ {va, vb} = {x_w.1, vOf c_w} := by
            rw [hTet_eq, hQuadPerm va vb (vOf c_w) x_w.1]
            exact (hQuadSdiff hxw_ne_va hxw_ne_vb hc_ne_va hc_ne_vb).2
          have hImg_sK : (zhTetFinset t \ {va, vb}).image φ = {emb_out x_w, vMap z_w} := by
            rw [hsK_eq, Finset.image_insert, Finset.image_singleton, hφ_out x_w, hφ_cw]
          let mkT : CombTri N₂ → Fin N' × Fin N' × Fin N' × Fin N' := fun τ =>
            if zhTetHasOrientedFace t (vOf σ.1) (vOf σ.2.1) (vOf σ.2.2) then
              (emb_out x_w, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
            else
              (emb_out x_w, vMap τ.1, vMap τ.2.2, vMap τ.2.1)
          have hMkSet : ∀ τ : CombTri N₂,
              zhTetFinset (mkT τ) = {emb_out x_w, vMap τ.1, vMap τ.2.1, vMap τ.2.2} := by
            intro τ
            dsimp only [mkT]
            split_ifs
            · rfl
            · exact hQuadSwap (emb_out x_w) (vMap τ.1) (vMap τ.2.1) (vMap τ.2.2)
          obtain ⟨hsub_w, hsdiff_w⟩ :=
            hTetMinusEdge x_w τ_w z_w (zhTetFinset (mkT τ_w)) hz_w_not hτ_w_eq (hMkSet τ_w)
          refine ⟨⟨mkT τ_w, ?_, hsub_w, ?_⟩, ?_⟩
          · rw [hEmit31]; exact List.mem_map_of_mem hτ_w_mem
          · rw [hsdiff_w, hImg_sK]
          · intro t' ht'_emit hv12_t'
            rw [hEmit31] at ht'_emit
            rcases List.mem_map.mp ht'_emit with ⟨τ, hτ_p, rfl⟩
            have hSub_u : ({u₁, u₂} : Finset (Fin N₂)) ⊆ dTriFinset τ := by
              intro u hu
              have hv_u : vMap u ∈ zhTetFinset (mkT τ) := by
                rcases Finset.mem_insert.mp hu with rfl | hu'
                · exact hv12_t' (Finset.mem_insert_self v₁ {v₂})
                · rw [Finset.mem_singleton.mp hu']
                  exact hv12_t' (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂))
              rw [hMkSet τ] at hv_u
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv_u
              rcases hv_u with h | h | h | h
              · exact False.elim (hemb_ne_vMap x_w u h.symm)
              · simp [dTriFinset, hvMap_inj h]
              · simp [dTriFinset, hvMap_inj h]
              · simp [dTriFinset, hvMap_inj h]
            have hτ_eq_w : τ = τ_w := hτ_w_uniq τ hτ_p hSub_u
            subst hτ_eq_w
            rw [hsdiff_w, hImg_sK]

        rcases hCoarseWing σ hσ_mem hab_sub_σ with rfl | rfl
        · exact hWing31 c_pos τ_pos z_pos hc_pos_not hσ_pos_eq hφ_pos
            hτ_pos_mem hτ_pos_uniq hz_pos_not hτ_pos_eq
        · exact hWing31 c_neg τ_neg z_neg hc_neg_not hσ_neg_eq hφ_neg
            hτ_neg_mem hτ_neg_uniq hz_neg_not hτ_neg_eq

    
    have hEdges_iff : ∀ s' : Finset (Fin N'),
        s' ∈ lkEdges ↔ ∃ s_K ∈ lkK_ab, s' = s_K.image φ := by
      intro s'
      constructor
      · intro hs'
        rcases List.mem_map.mp hs' with ⟨t', ht'_flt, rfl⟩
        obtain ⟨ht'_mem, hv12_dec⟩ := List.mem_filter.mp ht'_flt
        have hv12_t' : ({v₁, v₂} : Finset (Fin N')) ⊆ zhTetFinset t' := of_decide_eq_true hv12_dec
        obtain ⟨t, ht_K, ht'_emit, hall_t⟩ := hParent t' ht'_mem hv12_t'
        have hvab_t : ({va, vb} : Finset (Fin K.n)) ⊆ zhTetFinset t := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact hall_t a hpos_a
          · rw [Finset.mem_singleton.mp hy']
            exact hall_t b hpos_b
        have hsK_mem : zhTetFinset t \ {va, vb} ∈ lkK_ab :=
          List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht_K, decide_eq_true hvab_t⟩, rfl⟩
        exact ⟨zhTetFinset t \ {va, vb}, hsK_mem, (hStarCorr t ht_K hvab_t).2 t' ht'_emit hv12_t'⟩
      · rintro ⟨s_K, hs_K, rfl⟩
        rcases List.mem_map.mp hs_K with ⟨t, ht_flt, rfl⟩
        obtain ⟨ht_K, hvab_dec⟩ := List.mem_filter.mp ht_flt
        have hvab_t : ({va, vb} : Finset (Fin K.n)) ⊆ zhTetFinset t := of_decide_eq_true hvab_dec
        obtain ⟨t', ht'_emit, hv12_t', hsdiff_eq⟩ := (hStarCorr t ht_K hvab_t).1
        have ht'_mem : t' ∈ tets' := by
          rw [hK'tets_eq]
          exact List.mem_flatMap.mpr ⟨t, ht_K, ht'_emit⟩
        exact List.mem_map.mpr ⟨t', List.mem_filter.mpr ⟨ht'_mem, decide_eq_true hv12_t'⟩,
          hsdiff_eq⟩

    have hVerts_iff : ∀ q : Fin N', q ∈ lkVerts ↔ ∃ y ∈ VK_ab, φ y = q := by
      intro q
      simp only [lkVerts, VK_ab, Finset.mem_filter, Finset.mem_univ, true_and, hEdges_iff]
      constructor
      · rintro ⟨_, ⟨s_K, hs_K, rfl⟩, hq⟩
        rcases Finset.mem_image.mp hq with ⟨y, hy, rfl⟩
        exact ⟨y, ⟨s_K, hs_K, hy⟩, rfl⟩
      · rintro ⟨y, ⟨s_K, hs_K, hy⟩, rfl⟩
        exact ⟨s_K.image φ, ⟨s_K, hs_K, rfl⟩, Finset.mem_image_of_mem φ hy⟩

    obtain ⟨⟨y₀, hy₀⟩, hWalkK⟩ := hConnK_ab
    refine ⟨⟨φ y₀, (hVerts_iff (φ y₀)).mpr ⟨y₀, hy₀, rfl⟩⟩, fun q₁ hq₁ q₂ hq₂ => ?_⟩
    obtain ⟨y₁, hy₁, rfl⟩ := (hVerts_iff q₁).mp hq₁
    obtain ⟨y₂, hy₂, rfl⟩ := (hVerts_iff q₂).mp hq₂
    have hWalk := hWalkK y₁ hy₁ y₂ hy₂
    clear hy₁ hy₂ hq₁ hq₂
    induction hWalk using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | head hstep _ ih =>
        rcases hstep with ⟨s_K, hs_K, hc, hd⟩
        exact Relation.ReflTransGen.head
          ⟨s_K.image φ, (hEdges_iff _).mpr ⟨s_K, hs_K, rfl⟩,
           Finset.mem_image_of_mem φ hc, Finset.mem_image_of_mem φ hd⟩ ih


theorem fc1tpzve_mixed_noncorner_edge_link_conn : ∀ (W₁₁ : ZHCombMan3)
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
      (let K' := fc1tpzMan K C₁ tris_ori N₂ tris₂ ι_surf
       ∀ (x : {w : Fin K.n // w ∉ C₁}) (u : Fin N₂),
         (¬ ∃ a : Fin C₁.card, ι_surf (Pi.single u 1) = Pi.single a 1) →
         let v₁ : Fin K'.n := fc1tpzEmbOut C₁ N₂ x
         let v₂ : Fin K'.n := fc1tpzVMap C₁ N₂ u
         (∃ t' ∈ K'.tets, ({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t') →
         (let lkEdges := (K'.tets.filter (fun t' =>
            decide (({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t'))).map
            (fun t' => zhTetFinset t' \ {v₁, v₂})
          let lkVerts := Finset.univ.filter (fun q : Fin K'.n => ∃ s ∈ lkEdges, q ∈ s)
          IsSimpleGraphConn lkVerts lkEdges)) :=
by
  intro W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop C₁ tris_ori N₂ tris₂ ι_surf
    hState hSel hRef hPatch _hCarrier
  dsimp only [fc1tpzMan]
  intro x u hNonCorner hActive
  let N_out : ℕ := fc1tpzNOut C₁
  let emb_out : {w : Fin K.n // w ∉ C₁} → Fin (N_out + N₂) := fc1tpzEmbOut C₁ N₂
  let vMap : Fin N₂ → Fin (N_out + N₂) := fc1tpzVMap C₁ N₂
  let v₁ : Fin (N_out + N₂) := emb_out x
  let v₂ : Fin (N_out + N₂) := vMap u
  let vOf : Fin C₁.card → Fin K.n := fun i => (C₁.equivFin.symm i).1
  let emitTet := fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf
  let p : Fin C₁.card → ℝ := ι_surf (Pi.single u 1)
  let pred_act :
      (Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂)) → Bool :=
    fun t' => decide (({v₁, v₂} : Finset (Fin (N_out + N₂))) ⊆ zhTetFinset t')
  let f_lk :
      (Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂)) →
        Finset (Fin (N_out + N₂)) :=
    fun t' => zhTetFinset t' \ {v₁, v₂}
  let E_of (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) : List (Finset (Fin (N_out + N₂))) :=
    ((emitTet t).filter pred_act).map f_lk
  let lkEdges : List (Finset (Fin (N_out + N₂))) :=
    ((K.tets.flatMap emitTet).filter pred_act).map f_lk
  let lkVerts : Finset (Fin (N_out + N₂)) :=
    Finset.univ.filter (fun q : Fin (N_out + N₂) => ∃ s ∈ lkEdges, q ∈ s)
  change IsSimpleGraphConn lkVerts lkEdges

  
  have hInstFin : ∀ (m : ℕ),
      (fun a b : Fin m => Classical.propDecidable (a = b)) = instDecidableEqFin m :=
    fun _ => Subsingleton.elim _ _
  have hItePos : ∀ {α : Type} {P : Prop} {inst : Decidable P} (h : P) (a b : α),
      @ite α P inst a b = a := by
    intro α P inst h a b
    cases inst with
    | isFalse hn => exact False.elim (hn h)
    | isTrue _ => rfl
  have hIteNeg : ∀ {α : Type} {P : Prop} {inst : Decidable P} (h : ¬ P) (a b : α),
      @ite α P inst a b = b := by
    intro α P inst h a b
    cases inst with
    | isFalse _ => rfl
    | isTrue hp => exact False.elim (h hp)
  have hGetEq : ∀ {α : Type} (l : List α) (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
      i = j → l[i]'hi = l[j]'hj := by
    intro α l i j hi _ hij
    subst hij
    rfl
  have hInjOfMapNodup : ∀ {α β : Type} {f : α → β} {l : List α},
      (l.map f).Nodup → ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b := by
    intro α β f l hnd a ha b hb hfab
    induction l with
    | nil => nomatch ha
    | cons hd tl ih =>
        rw [List.map_cons, List.nodup_cons] at hnd
        rcases List.mem_cons.mp ha with rfl | ha' <;>
          rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exact False.elim (hnd.1 (hfab ▸ List.mem_map_of_mem hb'))
        · exact False.elim (hnd.1 (hfab.symm ▸ List.mem_map_of_mem ha'))
        · exact ih hnd.2 ha' hb'
  have hRelSymm : ∀ {α : Type} {R : α → α → Prop},
      (∀ a b, R a b → R b a) →
      ∀ {a b}, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
    intro α R hsym a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact (Relation.ReflTransGen.single (hsym _ _ hstep)).trans ih
  have hRelMono : ∀ {α : Type} {R S : α → α → Prop},
      (∀ a b, R a b → S a b) →
      ∀ {a b}, Relation.ReflTransGen R a b → Relation.ReflTransGen S a b := by
    intro α R S hmono a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail (hmono _ _ hstep)

  have hVOfInj : Function.Injective vOf :=
    Subtype.val_injective.comp C₁.equivFin.symm.injective
  have hVOfMem : ∀ i : Fin C₁.card, vOf i ∈ C₁ :=
    fun i => (C₁.equivFin.symm i).2
  have hVOfEquiv : ∀ (v : Fin K.n) (hv : v ∈ C₁), vOf (C₁.equivFin ⟨v, hv⟩) = v := by
    intro v hv
    dsimp only [vOf]
    rw [Equiv.symm_apply_apply]
  have hEmbInj : Function.Injective emb_out := by
    intro x₁ x₂ hEq
    have h1 := Fin.castAdd_injective N_out N₂ hEq
    have h2 := (fc1tpzOutFinset C₁).equivFin.injective h1
    have h3 : x₁.1 = x₂.1 := congrArg (fun z : ↥(fc1tpzOutFinset C₁) => z.1) h2
    exact Subtype.ext h3
  have hVMapInj : Function.Injective vMap :=
    Fin.natAdd_injective N₂ N_out
  have hEmbNeVMap : ∀ (y : {w : Fin K.n // w ∉ C₁}) (z : Fin N₂), emb_out y ≠ vMap z := by
    intro y z hEq
    have hlt : (emb_out y).val < N_out := Fin.castAdd_lt N₂ _
    have hge : N_out ≤ (vMap z).val := by
      dsimp only [vMap, fc1tpzVMap, N_out]
      rw [Fin.val_natAdd]
      omega
    have hval : (emb_out y).val = (vMap z).val := congrArg Fin.val hEq
    omega

  have hMemLkEdges : ∀ s : Finset (Fin (N_out + N₂)),
      s ∈ lkEdges ↔ ∃ t ∈ K.tets, s ∈ E_of t := by
    intro s
    dsimp only [lkEdges, E_of]
    simp only [List.mem_map, List.mem_filter, List.mem_flatMap]
    constructor
    · rintro ⟨t', ⟨⟨t, ht, ht'⟩, hsub⟩, rfl⟩
      exact ⟨t, ht, t', ⟨ht', hsub⟩, rfl⟩
    · rintro ⟨t, ht, t', ⟨ht', hsub⟩, rfl⟩
      exact ⟨t', ⟨⟨t, ht, ht'⟩, hsub⟩, rfl⟩

  
  let p_in (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) : Fin C₁.card → Bool :=
    letI := Classical.propDecidable
    fun i => decide ((C₁.equivFin.symm i).1 ∈ zhTetFinset t)
  let g_out (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) :
      Fin K.n → Option {w : Fin K.n // w ∉ C₁} :=
    letI := Classical.propDecidable
    fun w => if hw : w ∈ zhTetFinset t ∧ w ∉ C₁ then some ⟨w, hw.2⟩ else none

  have hInC_exact : ∀ t : Fin K.n × Fin K.n × Fin K.n × Fin K.n,
      let inC := (List.finRange C₁.card).filter (p_in t)
      inC.Nodup ∧
      List.Pairwise (· < ·) inC ∧
      (∀ i : Fin C₁.card, i ∈ inC ↔ vOf i ∈ zhTetFinset t) ∧
      inC.length = (zhTetFinset t ∩ C₁).card := by
    intro t
    dsimp only
    set inC := (List.finRange C₁.card).filter (p_in t)
    have hNodup : inC.Nodup := (List.nodup_finRange C₁.card).filter (p_in t)
    have hPair : List.Pairwise (· < ·) inC := (List.pairwise_lt_finRange C₁.card).filter (p_in t)
    have hMem : ∀ i : Fin C₁.card, i ∈ inC ↔ vOf i ∈ zhTetFinset t := by
      intro i
      rw [List.mem_filter]
      dsimp only [p_in, vOf]
      simp only [decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange i, h⟩⟩
    have hImg : inC.toFinset.image vOf = zhTetFinset t ∩ C₁ := by
      ext w
      simp only [Finset.mem_image, List.mem_toFinset, hMem, Finset.mem_inter]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨hi, hVOfMem i⟩
      · rintro ⟨hwt, hwc⟩
        exact ⟨C₁.equivFin ⟨w, hwc⟩, by rwa [hVOfEquiv w hwc], hVOfEquiv w hwc⟩
    have hLen : inC.length = (zhTetFinset t ∩ C₁).card := by
      rw [← hImg, Finset.card_image_of_injective _ hVOfInj, List.toFinset_card_of_nodup hNodup]
    exact ⟨hNodup, hPair, hMem, hLen⟩

  have hOutC_exact : ∀ t : Fin K.n × Fin K.n × Fin K.n × Fin K.n,
      let outC := (List.finRange K.n).filterMap (g_out t)
      outC.Nodup ∧
      (∀ y : {w : Fin K.n // w ∉ C₁}, y ∈ outC ↔ y.1 ∈ zhTetFinset t) ∧
      outC.length = (zhTetFinset t \ C₁).card := by
    intro t
    dsimp only
    set outC := (List.finRange K.n).filterMap (g_out t)
    have hg : ∀ (w : Fin K.n) (y : {w : Fin K.n // w ∉ C₁}),
        g_out t w = some y ↔ (w ∈ zhTetFinset t ∧ y.1 = w) := by
      intro w y
      dsimp only [g_out]
      by_cases hw : w ∈ zhTetFinset t ∧ w ∉ C₁
      · rw [dif_pos hw]
        exact ⟨fun h => by injection h with hy; exact ⟨hw.1, (congrArg Subtype.val hy).symm⟩,
               fun ⟨_, hyw⟩ => congrArg some (Subtype.ext hyw.symm)⟩
      · rw [dif_neg hw]
        constructor
        · intro h; nomatch h
        · rintro ⟨hwt, hyw⟩
          exact False.elim (hw ⟨hwt, hyw ▸ y.2⟩)
    have hNodup : outC.Nodup := by
      refine (List.nodup_finRange K.n).filterMap ?_
      intro w₁ w₂ y h₁ h₂
      rw [Option.mem_def, hg] at h₁ h₂
      exact h₁.2.symm.trans h₂.2
    have hMem : ∀ y : {w : Fin K.n // w ∉ C₁}, y ∈ outC ↔ y.1 ∈ zhTetFinset t := by
      intro y
      rw [List.mem_filterMap]
      constructor
      · rintro ⟨w, _, hw⟩
        obtain ⟨hwt, hyw⟩ := (hg w y).mp hw
        rwa [hyw]
      · intro hyt
        exact ⟨y.1, List.mem_finRange y.1, (hg y.1 y).mpr ⟨hyt, rfl⟩⟩
    have hImg : outC.toFinset.image Subtype.val = zhTetFinset t \ C₁ := by
      ext w
      simp only [Finset.mem_image, List.mem_toFinset, hMem, Finset.mem_sdiff]
      constructor
      · rintro ⟨y, hyt, rfl⟩
        exact ⟨hyt, y.2⟩
      · rintro ⟨hwt, hw_not⟩
        exact ⟨⟨w, hw_not⟩, hwt, rfl⟩
    have hLen : outC.length = (zhTetFinset t \ C₁).card := by
      rw [← hImg, Finset.card_image_of_injective _ Subtype.val_injective,
        List.toFinset_card_of_nodup hNodup]
    exact ⟨hNodup, hMem, hLen⟩

  obtain ⟨hFC1_K, _, _, _, _, _, _, _, _, _, _, hNoSubX0, _, _, _, _, _, _, _, _, _⟩ := hState
  obtain ⟨_, hKTetsMapNodup, hKTetCard4, _, _⟩ := hFC1_K
  obtain ⟨_, hC1_sub_X0, _, _, _, hOri1, _, hF1_iff, _, _, _, hFullE, hFullF, _, _⟩ := hSel
  obtain ⟨_, _, _, _, _, _, hRefCh⟩ := hRef
  let F₁ := (fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₁))

  have hCt_le3 : ∀ t ∈ K.tets, (zhTetFinset t ∩ C₁).card ≤ 3 := by
    intro t ht
    have hle4 : (zhTetFinset t ∩ C₁).card ≤ 4 :=
      (hKTetCard4 t ht) ▸ Finset.card_le_card Finset.inter_subset_left
    by_contra hgt
    have heq4 : (zhTetFinset t ∩ C₁).card = 4 := by omega
    have hEqSet : zhTetFinset t ∩ C₁ = zhTetFinset t :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hKTetCard4 t ht, heq4])
    exact hNoSubX0 t ht ((Finset.inter_eq_left.mp hEqSet).trans hC1_sub_X0)

  have hEdgeOri : ∀ t ∈ K.tets, ∀ a b : Fin C₁.card,
      a < b → vOf a ∈ zhTetFinset t → vOf b ∈ zhTetFinset t →
      (a, b) ∈ combDirEdges tris_ori := by
    intro t ht a b hab ha hb
    have hab_ne : a ≠ b := ne_of_lt hab
    have hv_ne : vOf a ≠ vOf b := hVOfInj.ne hab_ne
    let e : Finset (Fin K.n) := {vOf a, vOf b}
    have he_card : e.card = 2 := Finset.card_pair hv_ne
    have he_subC1 : e ⊆ C₁ := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hVOfMem a
      · rw [Finset.mem_singleton.mp hw']; exact hVOfMem b
    have he_subT : e ⊆ zhTetFinset t := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact ha
      · rw [Finset.mem_singleton.mp hw']; exact hb
    have he_edges : e ∈ surf2Edges K.n F₁ := hFullE e he_card he_subC1 ⟨t, ht, he_subT⟩
    rcases (Finset.mem_filter.mp he_edges).2.2 with ⟨f, hf_F1, he_sub_f⟩
    rcases (hF1_iff f).mp hf_F1 with ⟨σ, hσ_mem, hf_eq⟩
    have ha_in : a ∈ ({σ.1, σ.2.1, σ.2.2} : Finset (Fin C₁.card)) := by
      have hva : vOf a ∈ f := he_sub_f (by simp [e])
      rw [hf_eq] at hva
      simp only [Finset.mem_insert, Finset.mem_singleton] at hva ⊢
      rcases hva with h | h | h
      · exact Or.inl (hVOfInj h)
      · exact Or.inr (Or.inl (hVOfInj h))
      · exact Or.inr (Or.inr (hVOfInj h))
    have hb_in : b ∈ ({σ.1, σ.2.1, σ.2.2} : Finset (Fin C₁.card)) := by
      have hvb : vOf b ∈ f := he_sub_f (by simp [e])
      rw [hf_eq] at hvb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvb ⊢
      rcases hvb with h | h | h
      · exact Or.inl (hVOfInj h)
      · exact Or.inr (Or.inl (hVOfInj h))
      · exact Or.inr (Or.inr (hVOfInj h))
    have hSymm : ∀ q ∈ combDirEdges tris_ori, (q.2, q.1) ∈ combDirEdges tris_ori :=
      hOri1.2.2.2.2.2.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in
    rcases ha_in with rfl | rfl | rfl <;> rcases hb_in with rfl | rfl | rfl
    · exact False.elim (hab_ne rfl)
    · exact List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩
    · exact hSymm (σ.2.2, σ.1) (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
    · exact hSymm (σ.1, σ.2.1) (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
    · exact False.elim (hab_ne rfl)
    · exact List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩
    · exact List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩
    · exact hSymm (σ.2.1, σ.2.2) (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
    · exact False.elim (hab_ne rfl)

  have hFaceOri : ∀ t ∈ K.tets, ∀ i₀ i₁ i₂ : Fin C₁.card,
      i₀ < i₁ → i₁ < i₂ →
      vOf i₀ ∈ zhTetFinset t → vOf i₁ ∈ zhTetFinset t → vOf i₂ ∈ zhTetFinset t →
      ∃ σ ∈ tris_ori, dTriFinset σ = {i₀, i₁, i₂} := by
    intro t ht i₀ i₁ i₂ h01 h12 hi0 hi1 hi2
    let s₀ : Finset (Fin C₁.card) := {i₀, i₁, i₂}
    have hs₀_card : s₀.card = 3 := by
      have h0_not : i₀ ∉ ({i₁, i₂} : Finset (Fin C₁.card)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [Finset.card_insert_of_notMem h0_not, Finset.card_pair (ne_of_lt h12)]
    let f : Finset (Fin K.n) := s₀.image vOf
    have hf_card : f.card = 3 := by
      rw [Finset.card_image_of_injective _ hVOfInj, hs₀_card]
    have hf_subC1 : f ⊆ C₁ := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
      exact hVOfMem i
    have hf_subT : f ⊆ zhTetFinset t := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨i, hi_s, rfl⟩
      simp only [s₀, Finset.mem_insert, Finset.mem_singleton] at hi_s
      rcases hi_s with rfl | rfl | rfl
      · exact hi0
      · exact hi1
      · exact hi2
    have hf_F1 : f ∈ F₁ := hFullF f hf_card hf_subC1 ⟨t, ht, hf_subT⟩
    rcases (hF1_iff f).mp hf_F1 with ⟨σ, hσ_mem, hf_eq⟩
    have hf_eq' : s₀.image vOf = (dTriFinset σ).image vOf := by
      change f = (dTriFinset σ).image vOf
      rw [hf_eq]
      simp [dTriFinset, vOf]
    exact ⟨σ, hσ_mem, (Finset.image_injective hVOfInj hf_eq').symm⟩

  have hChCanSpec : ∀ a b : Fin C₁.card, (a, b) ∈ combDirEdges tris_ori →
      let ch := fc1tpzChCan tris₂ ι_surf a b
      2 ≤ ch.length ∧
      ch.Nodup ∧
      (∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) 1) = Pi.single a 1) ∧
      (∀ hL : ch.length - 1 < ch.length,
        ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single b 1) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
        let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
        let u₁ := ch[k + 1]'hk
        ι_surf (Pi.single u₀ 1) b < ι_surf (Pi.single u₁ 1) b ∧
        (u₀, u₁) ∈ combDirEdges tris₂) ∧
      (∀ z : Fin N₂, ι_surf (Pi.single z 1) ∈ simplexCarrier C₁.card {a, b} ↔ z ∈ ch) ∧
      (∀ e ∈ surf2Edges N₂ (tris₂.map dTriFinset),
        (∀ z ∈ e, ι_surf (Pi.single z 1) ∈ simplexCarrier C₁.card {a, b}) →
        ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
          e = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk}) := by
    intro a b hab_dir
    dsimp only
    set ch := fc1tpzChCan tris₂ ι_surf a b
    have hex_cl : (letI := Classical.propDecidable
        ∃ ch' : List (Fin N₂),
          2 ≤ ch'.length ∧
          ch'.Nodup ∧
          (∀ h0 : 0 < ch'.length, ι_surf (Pi.single (ch'[0]'h0) 1) = Pi.single a 1) ∧
          (∀ hL : ch'.length - 1 < ch'.length,
            ι_surf (Pi.single (ch'[ch'.length - 1]'hL) 1) = Pi.single b 1) ∧
          (∀ k : ℕ, ∀ hk : k + 1 < ch'.length,
            let u₀ := ch'[k]'(Nat.lt_of_succ_lt hk)
            let u₁ := ch'[k + 1]'hk
            ι_surf (Pi.single u₀ 1) b < ι_surf (Pi.single u₁ 1) b ∧
            (u₀, u₁) ∈ combDirEdges tris₂) ∧
          (∀ z : Fin N₂, ι_surf (Pi.single z 1) ∈ simplexCarrier C₁.card {a, b} ↔ z ∈ ch') ∧
          (∀ e ∈ surf2Edges N₂ (tris₂.map dTriFinset),
            (∀ z ∈ e, ι_surf (Pi.single z 1) ∈ simplexCarrier C₁.card {a, b}) →
            ∃ k : ℕ, ∃ hk : k + 1 < ch'.length,
              e = {ch'[k]'(Nat.lt_of_succ_lt hk), ch'[k + 1]'hk})) := by
      dsimp only
      rw [hInstFin N₂, hInstFin C₁.card]
      exact hRefCh a b hab_dir
    have hEqCh : ch = Classical.choose hex_cl := by
      dsimp only [ch]
      unfold fc1tpzChCan
      exact dif_pos hex_cl
    have hSpec := Classical.choose_spec hex_cl
    dsimp only at hSpec
    rw [← hEqCh] at hSpec
    rwa [hInstFin N₂, hInstFin C₁.card] at hSpec

  
  have hMapVOpt_ne : ∀ w : Fin K.n, fc1tpzMapVOpt C₁ N₂ ι_surf w ≠ some v₂ := by
    intro w hEq
    unfold fc1tpzMapVOpt at hEq
    by_cases hw : w ∈ C₁
    · rw [dif_pos hw] at hEq
      generalize h_find : List.find? _ (List.finRange N₂) = opt_u at hEq
      cases opt_u with
      | none => simp at hEq
      | some u' =>
          simp only [Option.map_some, Option.some.injEq] at hEq
          have hu'_u : u' = u := hVMapInj hEq
          subst hu'_u
          have h_some := List.find?_some h_find
          simp only [decide_eq_true_eq] at h_some
          rw [hInstFin N₂, hInstFin C₁.card] at h_some
          exact hNonCorner ⟨C₁.equivFin ⟨w, hw⟩, h_some⟩
    · rw [dif_neg hw] at hEq
      injection hEq with hEq'
      exact hEmbNeVMap ⟨w, hw⟩ u hEq'

  have hParent : ∀ t ∈ K.tets, ∀ t' ∈ emitTet t,
      ({v₁, v₂} : Finset (Fin (N_out + N₂))) ⊆ zhTetFinset t' →
      2 ≤ (zhTetFinset t ∩ C₁).card ∧
      x.1 ∈ zhTetFinset t ∧
      (∀ i : Fin C₁.card, 0 < p i → vOf i ∈ zhTetFinset t) ∧
      (∃ σ₀ ∈ tris_ori, p ∈ simplexCarrier C₁.card (dTriFinset σ₀)) := by
    intro t ht t' ht' hsub
    have hv₁_in : v₁ ∈ zhTetFinset t' := hsub (by simp)
    have hv₂_in : v₂ ∈ zhTetFinset t' := hsub (by simp)
    dsimp only [emitTet] at ht'
    unfold fc1tpzEmitTet at ht'
    dsimp only at ht'
    generalize h_in : (List.finRange C₁.card).filter (p_in t) = inC at ht'
    generalize h_out : (List.finRange K.n).filterMap (g_out t) = outC at ht'
    obtain ⟨_, hInPair, hInMem, hInLen⟩ := hInC_exact t
    obtain ⟨_, hOutMem, hOutLen⟩ := hOutC_exact t
    rw [h_in] at hInPair hInMem hInLen
    rw [h_out] at hOutMem hOutLen
    have hSum4 : inC.length + outC.length = 4 := by
      rw [hInLen, hOutLen, Finset.card_inter_add_card_sdiff, hKTetCard4 t ht]
    have hCt3 : inC.length ≤ 3 := hInLen.trans_le (hCt_le3 t ht)
    rcases (by omega : inC.length = 0 ∨ inC.length = 1 ∨ inC.length = 2 ∨ inC.length = 3) with
      h0 | h1 | h2 | h3
    · have hOut4 : outC.length = 4 := by omega
      rcases inC with _ | ⟨_, _⟩
      any_goals simp at h0
      rcases outC with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩
      any_goals simp at hOut4
      dsimp only at ht'
      cases hm1 : fc1tpzMapVOpt C₁ N₂ ι_surf t.1 <;> rw [hm1] at ht'
      · nomatch ht'
      · cases hm2 : fc1tpzMapVOpt C₁ N₂ ι_surf t.2.1 <;> rw [hm2] at ht'
        · nomatch ht'
        · cases hm3 : fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.1 <;> rw [hm3] at ht'
          · nomatch ht'
          · cases hm4 : fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.2 <;> rw [hm4] at ht'
            · nomatch ht'
            · rw [List.mem_singleton] at ht'
              subst ht'
              simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv₂_in
              rcases hv₂_in with rfl | rfl | rfl | rfl
              · exact False.elim (hMapVOpt_ne t.1 hm1)
              · exact False.elim (hMapVOpt_ne t.2.1 hm2)
              · exact False.elim (hMapVOpt_ne t.2.2.1 hm3)
              · exact False.elim (hMapVOpt_ne t.2.2.2 hm4)
    · have hOut3 : outC.length = 3 := by omega
      rcases inC with _ | ⟨_, _ | _⟩
      any_goals simp at h1
      rcases outC with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩
      any_goals simp at hOut3
      dsimp only at ht'
      cases hm1 : fc1tpzMapVOpt C₁ N₂ ι_surf t.1 <;> rw [hm1] at ht'
      · nomatch ht'
      · cases hm2 : fc1tpzMapVOpt C₁ N₂ ι_surf t.2.1 <;> rw [hm2] at ht'
        · nomatch ht'
        · cases hm3 : fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.1 <;> rw [hm3] at ht'
          · nomatch ht'
          · cases hm4 : fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.2 <;> rw [hm4] at ht'
            · nomatch ht'
            · rw [List.mem_singleton] at ht'
              subst ht'
              simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv₂_in
              rcases hv₂_in with rfl | rfl | rfl | rfl
              · exact False.elim (hMapVOpt_ne t.1 hm1)
              · exact False.elim (hMapVOpt_ne t.2.1 hm2)
              · exact False.elim (hMapVOpt_ne t.2.2.1 hm3)
              · exact False.elim (hMapVOpt_ne t.2.2.2 hm4)
    · have hOut2 : outC.length = 2 := by omega
      rcases inC with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      any_goals simp at h2
      rcases outC with _ | ⟨x_a, _ | ⟨x_b, _ | _⟩⟩
      any_goals simp at hOut2
      dsimp only at ht'
      have hab : a < b := (List.pairwise_cons.mp hInPair).1 b (by simp)
      have hva_t : vOf a ∈ zhTetFinset t := (hInMem a).mp (by simp)
      have hvb_t : vOf b ∈ zhTetFinset t := (hInMem b).mp (by simp)
      have hab_dir : (a, b) ∈ combDirEdges tris_ori := hEdgeOri t ht a b hab hva_t hvb_t
      obtain ⟨_, _, _, _, _, hChMem, _⟩ := hChCanSpec a b hab_dir
      let ch := fc1tpzChCan tris₂ ι_surf a b
      let w₀ :=
        letI := Classical.propDecidable
        if zhTetHasOrientedFace t x_b.1 (vOf a) (vOf b) then x_a else x_b
      let w₁ :=
        letI := Classical.propDecidable
        if zhTetHasOrientedFace t x_b.1 (vOf a) (vOf b) then x_b else x_a
      have hw_iff : ∀ y : {w : Fin K.n // w ∉ C₁}, (y = w₀ ∨ y = w₁) ↔ (y = x_a ∨ y = x_b) := by
        intro y
        dsimp only [w₀, w₁]
        by_cases h_ori : zhTetHasOrientedFace t x_b.1 (vOf a) (vOf b) = true
        · rw [hItePos h_ori, hItePos h_ori]
        · rw [hIteNeg h_ori, hIteNeg h_ori]; exact or_comm
      rcases List.mem_map.mp ht' with ⟨k, _, rfl⟩
      set hk0 : k.val < ch.length := Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)
      set hk1 : k.val + 1 < ch.length := Nat.add_lt_of_lt_sub k.isLt
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv₁_in hv₂_in
      have hx_in : x.1 ∈ zhTetFinset t := by
        have hx_w : x = w₀ ∨ x = w₁ := by
          rcases hv₁_in with h | h | h | h
          · exact Or.inl (hEmbInj h)
          · exact Or.inr (hEmbInj h)
          · exact False.elim (hEmbNeVMap x _ h)
          · exact False.elim (hEmbNeVMap x _ h)
        exact (hOutMem x).mp (by simpa using (hw_iff x).mp hx_w)
      have hu_ch : u ∈ ch := by
        rcases hv₂_in with h | h | h | h
        · exact False.elim (hEmbNeVMap w₀ u h.symm)
        · exact False.elim (hEmbNeVMap w₁ u h.symm)
        · rw [hVMapInj h]; exact List.getElem_mem hk0
        · rw [hVMapInj h]; exact List.getElem_mem hk1
      have hp_ab : p ∈ simplexCarrier C₁.card {a, b} := (hChMem u).mpr hu_ch
      rcases List.mem_flatMap.mp hab_dir with ⟨σ₀, hσ₀_mem, hab_σ₀⟩
      have hab_sub : ({a, b} : Finset (Fin C₁.card)) ⊆ dTriFinset σ₀ := by
        intro i hi
        simp only [List.mem_cons, Prod.mk.injEq] at hab_σ₀
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]
        rcases hab_σ₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hnil
        · tauto
        · tauto
        · tauto
        · nomatch hnil
      refine ⟨by simp at hInLen; omega, hx_in, ?_, ⟨σ₀, hσ₀_mem, hp_ab.1, hp_ab.2.1, fun i hi =>
        hp_ab.2.2 i (fun h => hi (hab_sub h))⟩⟩
      intro i hpi
      by_contra h_not
      have h_not_ab : i ∉ ({a, b} : Finset (Fin C₁.card)) := by
        intro hi_ab
        apply h_not
        apply (hInMem i).mp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi_ab
        simpa using hi_ab
      linarith [hp_ab.2.2 i h_not_ab]
    · have hOut1 : outC.length = 1 := by omega
      rcases inC with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | _⟩⟩⟩
      any_goals simp at h3
      rcases outC with _ | ⟨w, _ | _⟩
      any_goals simp at hOut1
      dsimp only at ht'
      generalize h_find : List.find? _ tris_ori = opt_σ at ht'
      cases opt_σ with
      | none => nomatch ht'
      | some σ =>
          dsimp only at ht'
          have hσ_mem : σ ∈ tris_ori := List.mem_of_find?_eq_some h_find
          have h_some := List.find?_some h_find
          have hσ_set : dTriFinset σ = {i₀, i₁, i₂} := by
            simp only [decide_eq_true_eq] at h_some
            rwa [hInstFin C₁.card] at h_some
          rcases List.mem_map.mp ht' with ⟨τ, hτ_P, rfl⟩
          let posOri := zhTetHasOrientedFace t (vOf σ.1) (vOf σ.2.1) (vOf σ.2.2)
          let f_emit : CombTri N₂ →
              Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂) :=
            fun τ' =>
              letI := Classical.propDecidable
              if posOri then (emb_out w, vMap τ'.1, vMap τ'.2.1, vMap τ'.2.2)
              else (emb_out w, vMap τ'.1, vMap τ'.2.2, vMap τ'.2.1)
          have hSetEq : zhTetFinset (f_emit τ) =
              insert (emb_out w) ((dTriFinset τ).image vMap) := by
            dsimp only [f_emit]
            by_cases h_pos : posOri = true
            · rw [hItePos h_pos]
              ext z
              simp only [zhTetFinset, dTriFinset, Finset.image_insert, Finset.image_singleton,
                Finset.mem_insert, Finset.mem_singleton]
            · rw [hIteNeg h_pos]
              ext z
              simp only [zhTetFinset, dTriFinset, Finset.image_insert, Finset.image_singleton,
                Finset.mem_insert, Finset.mem_singleton]
              tauto
          change v₁ ∈ zhTetFinset (f_emit τ) at hv₁_in
          change v₂ ∈ zhTetFinset (f_emit τ) at hv₂_in
          rw [hSetEq, Finset.mem_insert, Finset.mem_image] at hv₁_in hv₂_in
          have hx_in : x.1 ∈ zhTetFinset t := by
            rcases hv₁_in with h | ⟨z, _, hz⟩
            · rw [hEmbInj h]; exact (hOutMem w).mp (by simp)
            · exact False.elim (hEmbNeVMap x z hz.symm)
          have hu_τ : u ∈ dTriFinset τ := by
            rcases hv₂_in with h | ⟨z, hz_τ, hz_eq⟩
            · exact False.elim (hEmbNeVMap w u h.symm)
            · rwa [← hVMapInj hz_eq]
          have hτ_filt : ∀ z ∈ dTriFinset τ,
              ι_surf (Pi.single z 1) ∈ simplexCarrier C₁.card (dTriFinset σ) := by
            unfold fc1tpPatchTris at hτ_P
            have hdec := (List.mem_filter.mp hτ_P).2
            simp only [decide_eq_true_eq] at hdec
            rwa [hInstFin N₂] at hdec
          have hp_σ : p ∈ simplexCarrier C₁.card (dTriFinset σ) := hτ_filt u hu_τ
          refine ⟨by simp at hInLen; omega, hx_in, ?_, ⟨σ, hσ_mem, hp_σ⟩⟩
          intro i hpi
          by_contra h_not
          have hi_not_σ : i ∉ dTriFinset σ := by
            intro hi_σ
            apply h_not
            apply (hInMem i).mp
            rw [hσ_set] at hi_σ
            simpa using hi_σ
          linarith [hp_σ.2.2 i hi_not_σ]

  
  let lkEdges_P (σ : CombTri C₁.card) : List (Finset (Fin N₂)) :=
    (((fc1tpPatchTris σ tris₂ ι_surf).map dTriFinset).filter
      (fun f => decide (u ∈ f))).map (fun f => f \ {u})

  have hArm3_edges : ∀ t ∈ K.tets,
      (zhTetFinset t ∩ C₁).card = 3 → x.1 ∈ zhTetFinset t →
      ∃ σ ∈ tris_ori,
        (∀ i : Fin C₁.card, i ∈ dTriFinset σ ↔ vOf i ∈ zhTetFinset t) ∧
        (∀ s : Finset (Fin (N_out + N₂)),
          s ∈ E_of t ↔ ∃ e ∈ lkEdges_P σ, e.image vMap = s) := by
    intro t ht hct hxt
    have hEmitEq : ∃ σ ∈ tris_ori,
        (∀ i : Fin C₁.card, i ∈ dTriFinset σ ↔ vOf i ∈ zhTetFinset t) ∧
        ∃ f_emit : CombTri N₂ →
            Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂),
          emitTet t = (fc1tpPatchTris σ tris₂ ι_surf).map f_emit ∧
          ∀ τ : CombTri N₂,
            zhTetFinset (f_emit τ) = insert v₁ ((dTriFinset τ).image vMap) := by
      dsimp only [emitTet]
      unfold fc1tpzEmitTet
      dsimp only
      generalize h_in : (List.finRange C₁.card).filter (p_in t) = inC
      generalize h_out : (List.finRange K.n).filterMap (g_out t) = outC
      obtain ⟨_, hInPair, hInMem, hInLen⟩ := hInC_exact t
      obtain ⟨_, hOutMem, hOutLen⟩ := hOutC_exact t
      rw [h_in] at hInPair hInMem hInLen
      rw [h_out] at hOutMem hOutLen
      have hSum4 : inC.length + outC.length = 4 := by
        rw [hInLen, hOutLen, Finset.card_inter_add_card_sdiff, hKTetCard4 t ht]
      have hIn3 : inC.length = 3 := hInLen.trans hct
      have hOut1 : outC.length = 1 := by omega
      rcases inC with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | _⟩⟩⟩
      any_goals simp at hIn3
      rcases outC with _ | ⟨w, _ | _⟩
      any_goals simp at hOut1
      dsimp only
      have hw_eq : w = x := (List.mem_singleton.mp ((hOutMem x).mpr hxt)).symm
      subst w
      have h01 : i₀ < i₁ := (List.pairwise_cons.mp hInPair).1 i₁ (by simp)
      have h12 : i₁ < i₂ := (List.pairwise_cons.mp (List.pairwise_cons.mp hInPair).2).1 i₂ (by simp)
      obtain ⟨σ₀, hσ₀_mem, hσ₀_set⟩ := hFaceOri t ht i₀ i₁ i₂ h01 h12
        ((hInMem i₀).mp (by simp)) ((hInMem i₁).mp (by simp)) ((hInMem i₂).mp (by simp))
      generalize h_find : List.find? _ tris_ori = opt_σ
      cases opt_σ with
      | none =>
          have hnone := List.find?_eq_none.mp h_find σ₀ hσ₀_mem
          simp only [decide_eq_true_eq] at hnone
          rw [hInstFin C₁.card] at hnone
          exact False.elim (hnone hσ₀_set)
      | some σ =>
          dsimp only
          have hσ_mem : σ ∈ tris_ori := List.mem_of_find?_eq_some h_find
          have h_some := List.find?_some h_find
          have hσ_set : dTriFinset σ = {i₀, i₁, i₂} := by
            simp only [decide_eq_true_eq] at h_some
            rwa [hInstFin C₁.card] at h_some
          let posOri := zhTetHasOrientedFace t (vOf σ.1) (vOf σ.2.1) (vOf σ.2.2)
          let f_emit : CombTri N₂ →
              Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂) := fun τ =>
            letI := Classical.propDecidable
            if posOri then (v₁, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
            else (v₁, vMap τ.1, vMap τ.2.2, vMap τ.2.1)
          refine ⟨σ, hσ_mem, ?_, f_emit, rfl, ?_⟩
          · intro i
            rw [← hInMem i, hσ_set]
            simp
          · intro τ
            dsimp only [f_emit]
            by_cases h_pos : posOri = true
            · rw [hItePos h_pos]
              ext z
              simp only [zhTetFinset, dTriFinset, Finset.image_insert, Finset.image_singleton,
                Finset.mem_insert, Finset.mem_singleton]
            · rw [hIteNeg h_pos]
              ext z
              simp only [zhTetFinset, dTriFinset, Finset.image_insert, Finset.image_singleton,
                Finset.mem_insert, Finset.mem_singleton]
              tauto
    rcases hEmitEq with ⟨σ, hσ_mem, hσ_iff, f_emit, hEmitMap, hSetFEmit⟩
    refine ⟨σ, hσ_mem, hσ_iff, ?_⟩
    intro s
    have hSub_iff : ∀ τ : CombTri N₂,
        ({v₁, v₂} : Finset (Fin (N_out + N₂))) ⊆ zhTetFinset (f_emit τ) ↔ u ∈ dTriFinset τ := by
      intro τ
      rw [hSetFEmit τ]
      constructor
      · intro hsub
        have hv₂ : v₂ ∈ insert v₁ ((dTriFinset τ).image vMap) := hsub (by simp)
        rcases Finset.mem_insert.mp hv₂ with h | h
        · exact False.elim (hEmbNeVMap x u h.symm)
        · rcases Finset.mem_image.mp h with ⟨z, hz, hzv⟩
          rwa [← hVMapInj hzv]
      · intro hu_τ q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact Finset.mem_insert_self _ _
        · rw [Finset.mem_singleton.mp hq']
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem vMap hu_τ)
    have hDiff_eq : ∀ τ : CombTri N₂,
        zhTetFinset (f_emit τ) \ {v₁, v₂} = (dTriFinset τ \ {u}).image vMap := by
      intro τ
      rw [hSetFEmit τ]
      ext q
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | ⟨z, hz, rfl⟩, hne⟩
        · exact False.elim (hne (Or.inl rfl))
        · refine ⟨z, ⟨hz, ?_⟩, rfl⟩
          intro hzu
          subst hzu
          exact hne (Or.inr rfl)
      · rintro ⟨z, ⟨hz, hzu⟩, rfl⟩
        refine ⟨Or.inr ⟨z, hz, rfl⟩, ?_⟩
        rintro (h1 | h2)
        · exact hEmbNeVMap x z h1.symm
        · exact hzu (hVMapInj h2)
    dsimp only [E_of, lkEdges_P, pred_act, f_lk]
    rw [hEmitMap]
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨t', ⟨⟨τ, hτ_P, rfl⟩, hsub⟩, rfl⟩
      have hu_τ : u ∈ dTriFinset τ := (hSub_iff τ).mp hsub
      exact ⟨dTriFinset τ \ {u}, ⟨dTriFinset τ, ⟨⟨τ, hτ_P, rfl⟩, hu_τ⟩, rfl⟩,
        (hDiff_eq τ).symm⟩
    · rintro ⟨e, ⟨f, ⟨⟨τ, hτ_P, rfl⟩, hu_τ⟩, rfl⟩, rfl⟩
      exact ⟨f_emit τ, ⟨⟨τ, hτ_P, rfl⟩, (hSub_iff τ).mpr hu_τ⟩, hDiff_eq τ⟩

  have hPushDiskConn : ∀ (σ : CombTri C₁.card), σ ∈ tris_ori →
      ∀ (L : List (Finset (Fin (N_out + N₂)))),
        (∀ s : Finset (Fin (N_out + N₂)), s ∈ L ↔ ∃ e ∈ lkEdges_P σ, e.image vMap = s) →
        (∃ e ∈ lkEdges_P σ, True) →
        (Finset.univ.filter (fun q : Fin (N_out + N₂) => ∃ s ∈ L, q ∈ s)).Nonempty ∧
        (∀ s₁ ∈ L, ∀ q₁ ∈ s₁, ∀ s₂ ∈ L, ∀ q₂ ∈ s₂,
          Relation.ReflTransGen (fun a b => ∃ s ∈ L, a ∈ s ∧ b ∈ s) q₁ q₂) := by
    intro σ hσ_mem L hL ⟨e₀, he₀, _⟩
    let P_std := (fc1tpPatchTris σ tris₂ ι_surf).map dTriFinset
    have hDisk : IsCombDisk2 N₂ P_std := (hPatch.2.1 σ hσ_mem).2.1
    dsimp only [lkEdges_P] at he₀
    rcases List.mem_map.mp he₀ with ⟨f₀, hf₀_filt, rfl⟩
    obtain ⟨hf₀_P, hu_dec⟩ := List.mem_filter.mp hf₀_filt
    have hu_f₀ : u ∈ f₀ := by simpa using hu_dec
    have hu_verts : u ∈ surf2Verts N₂ P_std := by
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨f₀, hf₀_P, hu_f₀⟩
    have hConnP := (hDisk.2.2.2.2.1 u hu_verts).1
    obtain ⟨⟨z₀, hz₀_lk⟩, hRelP⟩ := hConnP
    have hPushRel : ∀ z₁ z₂ : Fin N₂,
        Relation.ReflTransGen (fun a b => ∃ e ∈ lkEdges_P σ, a ∈ e ∧ b ∈ e) z₁ z₂ →
        Relation.ReflTransGen (fun a b => ∃ s ∈ L, a ∈ s ∧ b ∈ s) (vMap z₁) (vMap z₂) := by
      intro z₁ z₂ hrel
      induction hrel with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
          rcases hstep with ⟨e, he_lk, ha_e, hb_e⟩
          exact ih.tail ⟨e.image vMap, (hL _).mpr ⟨e, he_lk, rfl⟩,
            Finset.mem_image_of_mem vMap ha_e, Finset.mem_image_of_mem vMap hb_e⟩
    refine ⟨?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₀_lk
      rcases hz₀_lk with ⟨e, he_lk, hz₀_e⟩
      refine ⟨vMap z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      exact ⟨e.image vMap, (hL _).mpr ⟨e, he_lk, rfl⟩, Finset.mem_image_of_mem vMap hz₀_e⟩
    · intro s₁ hs₁ q₁ hq₁ s₂ hs₂ q₂ hq₂
      rcases (hL s₁).mp hs₁ with ⟨e₁, he₁, rfl⟩
      rcases (hL s₂).mp hs₂ with ⟨e₂, he₂, rfl⟩
      rcases Finset.mem_image.mp hq₁ with ⟨z₁, hz₁_e₁, rfl⟩
      rcases Finset.mem_image.mp hq₂ with ⟨z₂, hz₂_e₂, rfl⟩
      have hz₁_lk : z₁ ∈ Finset.univ.filter (fun z => ∃ e ∈ lkEdges_P σ, z ∈ e) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₁, he₁, hz₁_e₁⟩
      have hz₂_lk : z₂ ∈ Finset.univ.filter (fun z => ∃ e ∈ lkEdges_P σ, z ∈ e) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₂, he₂, hz₂_e₂⟩
      exact hPushRel z₁ z₂ (hRelP z₁ hz₁_lk z₂ hz₂_lk)

  
  rcases hActive with ⟨t'_init, ht'_init_K', hsub_init⟩
  rcases List.mem_flatMap.mp ht'_init_K' with ⟨t_init, ht_init, ht'_init⟩
  obtain ⟨_, hx_init, hPos_init, ⟨σ₀, hσ₀_mem, hp_σ₀⟩⟩ :=
    hParent t_init ht_init t'_init ht'_init hsub_init

  have hDichot :
      (∀ i ∈ dTriFinset σ₀, 0 < p i) ∨
      (∃ a b : Fin C₁.card, a < b ∧ 0 < p a ∧ 0 < p b ∧
        p ∈ simplexCarrier C₁.card {a, b}) := by
    let i₀ := σ₀.1
    let i₁ := σ₀.2.1
    let i₂ := σ₀.2.2
    obtain ⟨h01_ne, h12_ne, h20_ne⟩ := hOri1.2.2.2.1 σ₀ hσ₀_mem
    have hSum3 : p i₀ + p i₁ + p i₂ = 1 := by
      have hSub : dTriFinset σ₀ ⊆ Finset.univ := Finset.subset_univ _
      have hEqSum : ∑ i ∈ dTriFinset σ₀, p i = 1 := by
        rw [Finset.sum_subset hSub (fun i _ hi => hp_σ₀.2.2 i hi), hp_σ₀.2.1]
      have hNot0 : i₀ ∉ ({i₁, i₂} : Finset (Fin C₁.card)) := by
        simp [i₀, i₁, i₂, h01_ne, h20_ne.symm]
      dsimp only [dTriFinset] at hEqSum
      rw [Finset.sum_insert hNot0, Finset.sum_pair h12_ne] at hEqSum
      linarith
    have hNoSingle : ∀ a : Fin C₁.card, ¬ (∀ j : Fin C₁.card, j ≠ a → p j = 0) := by
      intro a hZero
      have hpa1 : p a = 1 := by
        have hEq := Finset.sum_eq_single a (fun j _ hja => hZero j hja)
          (fun ha => False.elim (ha (Finset.mem_univ a)))
        rw [hp_σ₀.2.1] at hEq
        exact hEq.symm
      apply hNonCorner
      refine ⟨a, ?_⟩
      ext j
      by_cases hja : j = a
      · subst hja; simp [p, hpa1]
      · simp [p, Pi.single_eq_of_ne hja, hZero j hja]
    have hMakePair : ∀ α β γ : Fin C₁.card,
        dTriFinset σ₀ = {α, β, γ} → α ≠ β → 0 < p α → 0 < p β → p γ = 0 →
        ∃ a b : Fin C₁.card, a < b ∧ 0 < p a ∧ 0 < p b ∧
          p ∈ simplexCarrier C₁.card {a, b} := by
      intro α β γ hSet hne hpα hpβ hpγ
      have hp_pair : p ∈ simplexCarrier C₁.card {α, β} := by
        refine ⟨hp_σ₀.1, hp_σ₀.2.1, ?_⟩
        intro j hj
        by_cases hjσ : j ∈ dTriFinset σ₀
        · rw [hSet] at hjσ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj hjσ
          rcases hjσ with rfl | rfl | rfl
          · exact False.elim (hj (Or.inl rfl))
          · exact False.elim (hj (Or.inr rfl))
          · exact hpγ
        · exact hp_σ₀.2.2 j hjσ
      rcases lt_trichotomy α β with hlt | rfl | hgt
      · exact ⟨α, β, hlt, hpα, hpβ, hp_pair⟩
      · exact False.elim (hne rfl)
      · rw [Finset.pair_comm] at hp_pair
        exact ⟨β, α, hgt, hpβ, hpα, hp_pair⟩
    have hKill1 : ∀ α β γ : Fin C₁.card,
        dTriFinset σ₀ = {α, β, γ} → p β = 0 → p γ = 0 → False := by
      intro α β γ hSet hpβ hpγ
      refine hNoSingle α (fun j hj => ?_)
      by_cases hjσ : j ∈ dTriFinset σ₀
      · rw [hSet] at hjσ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hjσ
        rcases hjσ with rfl | rfl | rfl
        · exact False.elim (hj rfl)
        · exact hpβ
        · exact hpγ
      · exact hp_σ₀.2.2 j hjσ
    rcases lt_or_eq_of_le (hp_σ₀.1 i₀) with hp0 | hp0 <;>
      rcases lt_or_eq_of_le (hp_σ₀.1 i₁) with hp1 | hp1 <;>
      rcases lt_or_eq_of_le (hp_σ₀.1 i₂) with hp2 | hp2
    · left
      intro i hi
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact hp0
      · exact hp1
      · exact hp2
    · right
      exact hMakePair i₀ i₁ i₂ rfl h01_ne hp0 hp1 hp2.symm
    · right
      refine hMakePair i₀ i₂ i₁ ?_ h20_ne.symm hp0 hp2 hp1.symm
      ext j; simp [dTriFinset, i₀, i₁, i₂]; tauto
    · exact False.elim (hKill1 i₀ i₁ i₂ rfl hp1.symm hp2.symm)
    · right
      refine hMakePair i₁ i₂ i₀ ?_ h12_ne hp1 hp2 hp0.symm
      ext j; simp [dTriFinset, i₀, i₁, i₂]; tauto
    · exact False.elim (hKill1 i₁ i₀ i₂
        (by ext j; simp [dTriFinset, i₀, i₁, i₂]; tauto) hp0.symm hp2.symm)
    · exact False.elim (hKill1 i₂ i₀ i₁
        (by ext j; simp [dTriFinset, i₀, i₁, i₂]; tauto) hp0.symm hp1.symm)
    · linarith

  
  
  rcases hDichot with hAllPos | ⟨a, b, hab, hpa, hpb, hp_ab⟩
  · 
    obtain ⟨h01_ne, h12_ne, h20_ne⟩ := hOri1.2.2.2.1 σ₀ hσ₀_mem
    have hCardσ₀ : (dTriFinset σ₀).card = 3 := by
      have hNot0 : σ₀.1 ∉ ({σ₀.2.1, σ₀.2.2} : Finset (Fin C₁.card)) := by
        simp [h01_ne, h20_ne.symm]
      dsimp only [dTriFinset]
      rw [Finset.card_insert_of_notMem hNot0, Finset.card_pair h12_ne]
    let Q : Finset (Fin K.n) := insert x.1 ((dTriFinset σ₀).image vOf)
    have hx_not_img : x.1 ∉ (dTriFinset σ₀).image vOf := by
      intro hx_img
      rcases Finset.mem_image.mp hx_img with ⟨i, _, hi_eq⟩
      exact x.2 (hi_eq ▸ hVOfMem i)
    have hCardQ : Q.card = 4 := by
      dsimp only [Q]
      rw [Finset.card_insert_of_notMem hx_not_img,
        Finset.card_image_of_injective _ hVOfInj, hCardσ₀]
    have hTetEqQ : ∀ t ∈ K.tets,
        (∃ t' ∈ emitTet t, ({v₁, v₂} : Finset (Fin (N_out + N₂))) ⊆ zhTetFinset t') →
        zhTetFinset t = Q := by
      intro t ht ⟨t', ht', hsub⟩
      obtain ⟨_, hxt, hPos_t, _⟩ := hParent t ht t' ht' hsub
      have hSubQ : Q ⊆ zhTetFinset t := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw_img
        · exact hxt
        · rcases Finset.mem_image.mp hw_img with ⟨i, hi_σ₀, rfl⟩
          exact hPos_t i (hAllPos i hi_σ₀)
      exact (Finset.eq_of_subset_of_card_le hSubQ (by rw [hKTetCard4 t ht, hCardQ])).symm
    have ht_init_Q : zhTetFinset t_init = Q :=
      hTetEqQ t_init ht_init ⟨t'_init, ht'_init, hsub_init⟩
    have hct_init3 : (zhTetFinset t_init ∩ C₁).card = 3 := by
      have hInterEq : Q ∩ C₁ = (dTriFinset σ₀).image vOf := by
        ext w
        simp only [Q, Finset.mem_inter, Finset.mem_insert, Finset.mem_image]
        constructor
        · rintro ⟨rfl | ⟨i, hi, rfl⟩, hwc⟩
          · exact False.elim (x.2 hwc)
          · exact ⟨i, hi, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨Or.inr ⟨i, hi, rfl⟩, hVOfMem i⟩
      rw [ht_init_Q, hInterEq, Finset.card_image_of_injective _ hVOfInj, hCardσ₀]
    obtain ⟨σ, hσ_mem, _, hEt_init_iff⟩ := hArm3_edges t_init ht_init hct_init3 hx_init
    have hLk_iff : ∀ s : Finset (Fin (N_out + N₂)),
        s ∈ lkEdges ↔ ∃ e ∈ lkEdges_P σ, e.image vMap = s := by
      intro s
      rw [hMemLkEdges, ← hEt_init_iff]
      constructor
      · rintro ⟨t, ht, hs_t⟩
        have hex_t' :
            ∃ t' ∈ emitTet t, ({v₁, v₂} : Finset (Fin (N_out + N₂))) ⊆ zhTetFinset t' := by
          rcases List.mem_map.mp hs_t with ⟨t', ht'_filt, _⟩
          obtain ⟨ht'_em, hdec⟩ := List.mem_filter.mp ht'_filt
          exact ⟨t', ht'_em, by simpa [pred_act] using hdec⟩
        have hEqT : t = t_init := hInjOfMapNodup hKTetsMapNodup t ht t_init ht_init
          ((hTetEqQ t ht hex_t').trans ht_init_Q.symm)
        rwa [← hEqT]
      · intro hs_init
        exact ⟨t_init, ht_init, hs_init⟩
    have hs₀_in : f_lk t'_init ∈ E_of t_init := by
      dsimp only [E_of, pred_act]
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨ht'_init, by simpa using hsub_init⟩)
    rcases (hEt_init_iff _).mp hs₀_in with ⟨e₀, he₀_lk, _⟩
    obtain ⟨hNonempty, hPairConn⟩ := hPushDiskConn σ hσ_mem lkEdges hLk_iff ⟨e₀, he₀_lk, trivial⟩
    refine ⟨hNonempty, ?_⟩
    intro q₁ hq₁ q₂ hq₂
    rcases (Finset.mem_filter.mp hq₁).2 with ⟨s₁, hs₁, hq₁_s₁⟩
    rcases (Finset.mem_filter.mp hq₂).2 with ⟨s₂, hs₂, hq₂_s₂⟩
    exact hPairConn s₁ hs₁ q₁ hq₁_s₁ s₂ hs₂ q₂ hq₂_s₂

  · 
    have hva_init : vOf a ∈ zhTetFinset t_init := hPos_init a hpa
    have hvb_init : vOf b ∈ zhTetFinset t_init := hPos_init b hpb
    have hab_dir : (a, b) ∈ combDirEdges tris_ori :=
      hEdgeOri t_init ht_init a b hab hva_init hvb_init
    let ch := fc1tpzChCan tris₂ ι_surf a b
    obtain ⟨hChLen, hChNodup, hChHead, hChLast, hChMono, hChMem, _⟩ := hChCanSpec a b hab_dir
    have hu_ch : u ∈ ch := (hChMem u).mp hp_ab
    rcases List.mem_iff_getElem.mp hu_ch with ⟨k₀, hk₀_lt, hk₀_eq⟩
    have hk₀_pos : 0 < k₀ := by
      by_contra hle
      have hk0 : k₀ = 0 := by omega
      subst hk0
      have hpa1 := hChHead hk₀_lt
      rw [hk₀_eq] at hpa1
      exact hNonCorner ⟨a, hpa1⟩
    have hk₀_next_lt : k₀ + 1 < ch.length := by
      by_contra hge
      have hkL : k₀ = ch.length - 1 := by omega
      have hL_lt : ch.length - 1 < ch.length := by omega
      have hpb1 := hChLast hL_lt
      rw [hGetEq ch (ch.length - 1) k₀ hL_lt hk₀_lt hkL.symm, hk₀_eq] at hpb1
      exact hNonCorner ⟨b, hpb1⟩
    have hk₀_prev_lt : k₀ - 1 < ch.length := by omega
    let u_star : Fin N₂ := ch[k₀ - 1]'hk₀_prev_lt
    let u_next : Fin N₂ := ch[k₀ + 1]'hk₀_next_lt
    let q_star : Fin (N_out + N₂) := vMap u_star
    have hu_star_ne : u_star ≠ u := by
      intro hEq
      rw [← hk₀_eq] at hEq
      have hIdx : k₀ - 1 = k₀ := (hChNodup.getElem_inj_iff).mp hEq
      omega
    have hu_next_ne : u_next ≠ u := by
      intro hEq
      rw [← hk₀_eq] at hEq
      have hIdx : k₀ + 1 = k₀ := (hChNodup.getElem_inj_iff).mp hEq
      omega

    have hHub : ∀ t ∈ K.tets,
        x.1 ∈ zhTetFinset t → vOf a ∈ zhTetFinset t → vOf b ∈ zhTetFinset t →
        (∃ s ∈ E_of t, q_star ∈ s) ∧
        (∀ s ∈ E_of t, ∀ q ∈ s,
          Relation.ReflTransGen (fun q₁ q₂ => ∃ s' ∈ E_of t, q₁ ∈ s' ∧ q₂ ∈ s') q q_star) := by
      intro t ht hxt hva_t hvb_t
      have hPairSub : ({vOf a, vOf b} : Finset (Fin K.n)) ⊆ zhTetFinset t ∩ C₁ := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact Finset.mem_inter.mpr ⟨hva_t, hVOfMem a⟩
        · rw [Finset.mem_singleton.mp hw']
          exact Finset.mem_inter.mpr ⟨hvb_t, hVOfMem b⟩
      have hCt_ge2 : 2 ≤ (zhTetFinset t ∩ C₁).card := by
        have hCardPair : ({vOf a, vOf b} : Finset (Fin K.n)).card = 2 :=
          Finset.card_pair (hVOfInj.ne (ne_of_lt hab))
        exact hCardPair ▸ Finset.card_le_card hPairSub
      have hCt_le : (zhTetFinset t ∩ C₁).card ≤ 3 := hCt_le3 t ht
      rcases (by omega : (zhTetFinset t ∩ C₁).card = 2 ∨ (zhTetFinset t ∩ C₁).card = 3) with
        hct2 | hct3
      · 
        have hEmit2 : ∃ (x' : {w : Fin K.n // w ∉ C₁})
            (emit_k : Fin (ch.length - 1) →
              Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂)),
            x' ≠ x ∧
            emitTet t = (List.finRange (ch.length - 1)).map emit_k ∧
            ∀ k : Fin (ch.length - 1),
              zhTetFinset (emit_k k) =
                {v₁, emb_out x',
                 vMap (ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
                 vMap (ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt))} := by
          dsimp only [emitTet]
          unfold fc1tpzEmitTet
          dsimp only
          generalize h_in : (List.finRange C₁.card).filter (p_in t) = inC
          generalize h_out : (List.finRange K.n).filterMap (g_out t) = outC
          obtain ⟨_, hInPair, hInMem, hInLen⟩ := hInC_exact t
          obtain ⟨hOutNodup, hOutMem, hOutLen⟩ := hOutC_exact t
          rw [h_in] at hInPair hInMem hInLen
          rw [h_out] at hOutNodup hOutMem hOutLen
          have hSum4 : inC.length + outC.length = 4 := by
            rw [hInLen, hOutLen, Finset.card_inter_add_card_sdiff, hKTetCard4 t ht]
          have hIn2 : inC.length = 2 := hInLen.trans hct2
          have hOut2 : outC.length = 2 := by omega
          rcases inC with _ | ⟨i₀, _ | ⟨i₁, _ | _⟩⟩
          any_goals simp at hIn2
          rcases outC with _ | ⟨x_a, _ | ⟨x_b, _ | _⟩⟩
          any_goals simp at hOut2
          dsimp only
          have h01 : i₀ < i₁ := (List.pairwise_cons.mp hInPair).1 i₁ (by simp)
          have ha_in : a = i₀ ∨ a = i₁ := by simpa using (hInMem a).mpr hva_t
          have hb_in : b = i₀ ∨ b = i₁ := by simpa using (hInMem b).mpr hvb_t
          have hai₀ : i₀ = a := by
            rcases ha_in with rfl | rfl <;> rcases hb_in with rfl | rfl <;> omega
          have hbi₁ : i₁ = b := by
            rcases ha_in with rfl | rfl <;> rcases hb_in with rfl | rfl <;> omega
          subst i₀; subst i₁
          have hxa_ne : x_a ≠ x_b := by
            have h := (List.nodup_cons.mp hOutNodup).1
            simpa using h
          let w₀ :=
            letI := Classical.propDecidable
            if zhTetHasOrientedFace t x_b.1 (vOf a) (vOf b) then x_a else x_b
          let w₁ :=
            letI := Classical.propDecidable
            if zhTetHasOrientedFace t x_b.1 (vOf a) (vOf b) then x_b else x_a
          have hw_ne : w₀ ≠ w₁ := by
            dsimp only [w₀, w₁]
            by_cases h_ori : zhTetHasOrientedFace t x_b.1 (vOf a) (vOf b) = true
            · rw [hItePos h_ori, hItePos h_ori]; exact hxa_ne
            · rw [hIteNeg h_ori, hIteNeg h_ori]; exact hxa_ne.symm
          have hw_iff : ∀ y : {w : Fin K.n // w ∉ C₁}, (y = w₀ ∨ y = w₁) ↔ (y = x_a ∨ y = x_b) := by
            intro y
            dsimp only [w₀, w₁]
            by_cases h_ori : zhTetHasOrientedFace t x_b.1 (vOf a) (vOf b) = true
            · rw [hItePos h_ori, hItePos h_ori]
            · rw [hIteNeg h_ori, hIteNeg h_ori]; exact or_comm
          let emit_k : Fin (ch.length - 1) →
              Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂) := fun k =>
            let u₀ := ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
            let u₁ := ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
            (emb_out w₀, emb_out w₁, vMap u₀, vMap u₁)
          have hx_w : x = w₀ ∨ x = w₁ :=
            (hw_iff x).mpr (by simpa using (hOutMem x).mpr hxt)
          rcases hx_w with rfl | rfl
          · refine ⟨w₁, emit_k, hw_ne.symm, rfl, ?_⟩
            intro k
            ext q; simp [emit_k, zhTetFinset, v₁, emb_out]
          · refine ⟨w₀, emit_k, hw_ne, rfl, ?_⟩
            intro k
            ext q; simp [emit_k, zhTetFinset, v₁, emb_out]; tauto
        rcases hEmit2 with ⟨x', emit_k, hx'_ne, hEmitEq, hSetK⟩
        let q_out : Fin (N_out + N₂) := emb_out x'
        have hq_out_ne1 : q_out ≠ v₁ := hEmbInj.ne hx'_ne
        let k₁ : Fin (ch.length - 1) := ⟨k₀ - 1, by omega⟩
        let k₂ : Fin (ch.length - 1) := ⟨k₀, by omega⟩
        have hSetK1 : zhTetFinset (emit_k k₁) = {v₁, q_out, q_star, v₂} := by
          rw [hSetK k₁]
          have h0 : ch[k₁.val]'(Nat.lt_of_lt_of_le k₁.isLt (Nat.sub_le _ _)) = u_star :=
            hGetEq ch k₁.val (k₀ - 1) _ hk₀_prev_lt rfl
          have h1 : ch[k₁.val + 1]'(Nat.add_lt_of_lt_sub k₁.isLt) = u :=
            (hGetEq ch (k₁.val + 1) k₀ _ hk₀_lt (by dsimp [k₁]; omega)).trans hk₀_eq
          rw [h0, h1]
        have hSetK2 : zhTetFinset (emit_k k₂) = {v₁, q_out, v₂, vMap u_next} := by
          rw [hSetK k₂]
          have h0 : ch[k₂.val]'(Nat.lt_of_lt_of_le k₂.isLt (Nat.sub_le _ _)) = u :=
            (hGetEq ch k₂.val k₀ _ hk₀_lt rfl).trans hk₀_eq
          have h1 : ch[k₂.val + 1]'(Nat.add_lt_of_lt_sub k₂.isLt) = u_next :=
            hGetEq ch (k₂.val + 1) (k₀ + 1) _ hk₀_next_lt rfl
          rw [h0, h1]
        have hs₁_eq : f_lk (emit_k k₁) = {q_out, q_star} := by
          dsimp only [f_lk]
          rw [hSetK1]
          ext q
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
            · exact False.elim (hne (Or.inl rfl))
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact False.elim (hne (Or.inr rfl))
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), by
                rintro (h | h)
                · exact hq_out_ne1 h
                · exact hEmbNeVMap x' u h⟩
            · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by
                rintro (h | h)
                · exact hEmbNeVMap x u_star h.symm
                · exact hVMapInj.ne hu_star_ne h⟩
        have hs₂_eq : f_lk (emit_k k₂) = {q_out, vMap u_next} := by
          dsimp only [f_lk]
          rw [hSetK2]
          ext q
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
            · exact False.elim (hne (Or.inl rfl))
            · exact Or.inl rfl
            · exact False.elim (hne (Or.inr rfl))
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), by
                rintro (h | h)
                · exact hq_out_ne1 h
                · exact hEmbNeVMap x' u h⟩
            · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by
                rintro (h | h)
                · exact hEmbNeVMap x u_next h.symm
                · exact hVMapInj.ne hu_next_ne h⟩
        have hs₁_mem : ({q_out, q_star} : Finset (Fin (N_out + N₂))) ∈ E_of t := by
          rw [← hs₁_eq]
          dsimp only [E_of, pred_act]
          rw [hEmitEq]
          refine List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_map_of_mem (List.mem_finRange k₁), ?_⟩)
          rw [decide_eq_true_eq, hSetK1]
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
          tauto
        have hs₂_mem : ({q_out, vMap u_next} : Finset (Fin (N_out + N₂))) ∈ E_of t := by
          rw [← hs₂_eq]
          dsimp only [E_of, pred_act]
          rw [hEmitEq]
          refine List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_map_of_mem (List.mem_finRange k₂), ?_⟩)
          rw [decide_eq_true_eq, hSetK2]
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
          tauto
        refine ⟨⟨{q_out, q_star}, hs₁_mem, by simp⟩, ?_⟩
        intro s hs q hq
        dsimp only [E_of, pred_act] at hs
        rw [hEmitEq] at hs
        rcases List.mem_map.mp hs with ⟨t', ht'_filt, rfl⟩
        obtain ⟨ht'_map, hdec⟩ := List.mem_filter.mp ht'_filt
        rcases List.mem_map.mp ht'_map with ⟨k, _, rfl⟩
        rw [decide_eq_true_eq] at hdec
        have hv₂_k : v₂ ∈ zhTetFinset (emit_k k) := hdec (by simp)
        rw [hSetK k] at hv₂_k
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv₂_k
        have hk_cases : k = k₁ ∨ k = k₂ := by
          rcases hv₂_k with h | h | h | h
          · exact False.elim (hEmbNeVMap x u h.symm)
          · exact False.elim (hEmbNeVMap x' u h.symm)
          · right
            have hu_eq : u = ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)) :=
              hVMapInj h
            rw [← hk₀_eq] at hu_eq
            have hIdx : k₀ = k.val := (hChNodup.getElem_inj_iff).mp hu_eq
            exact Fin.ext hIdx.symm
          · left
            have hu_eq : u = ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt) :=
              hVMapInj h
            rw [← hk₀_eq] at hu_eq
            have hIdx : k₀ = k.val + 1 := (hChNodup.getElem_inj_iff).mp hu_eq
            exact Fin.ext (by dsimp [k₁]; omega)
        rcases hk_cases with rfl | rfl
        · rw [hs₁_eq] at hq
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact Relation.ReflTransGen.single ⟨{q_out, q_star}, hs₁_mem, by simp, by simp⟩
          · rw [Finset.mem_singleton.mp hq']
        · rw [hs₂_eq] at hq
          have hStepOut : Relation.ReflTransGen
              (fun q₁ q₂ => ∃ s' ∈ E_of t, q₁ ∈ s' ∧ q₂ ∈ s') q_out q_star :=
            Relation.ReflTransGen.single ⟨{q_out, q_star}, hs₁_mem, by simp, by simp⟩
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact hStepOut
          · rw [Finset.mem_singleton.mp hq']
            exact (Relation.ReflTransGen.single
              ⟨{q_out, vMap u_next}, hs₂_mem, by simp, by simp⟩).trans hStepOut

      · 
        obtain ⟨σ, hσ_mem, hσ_iff, hEt_iff⟩ := hArm3_edges t ht hct3 hxt
        have ha_σ : a ∈ dTriFinset σ := (hσ_iff a).mpr hva_t
        have hb_σ : b ∈ dTriFinset σ := (hσ_iff b).mpr hvb_t
        have hab_or_ba :
            (a, b) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] ∨
            (b, a) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] := by
          have hab_ne : a ≠ b := ne_of_lt hab
          simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at ha_σ hb_σ
          rcases ha_σ with rfl | rfl | rfl <;> rcases hb_σ with rfl | rfl | rfl
          · exact False.elim (hab_ne rfl)
          · exact Or.inl (by simp)
          · exact Or.inr (by simp)
          · exact Or.inr (by simp)
          · exact False.elim (hab_ne rfl)
          · exact Or.inl (by simp)
          · exact Or.inl (by simp)
          · exact Or.inr (by simp)
          · exact False.elim (hab_ne rfl)
        have hex_τ : ∃ τ_star ∈ fc1tpPatchTris σ tris₂ ι_surf,
            u ∈ dTriFinset τ_star ∧ u_star ∈ dTriFinset τ_star := by
          rcases hab_or_ba with hab_σ | hba_σ
          · have hAdj := (hPatch.2.2 a b hab_dir ch hChLen hChNodup hChMono hChMem).2 σ hσ_mem hab_σ
            have hk_sub : (k₀ - 1) + 1 < ch.length := by omega
            obtain ⟨τ_star, ⟨hτ_P, hτ_sub, _⟩, _⟩ := hAdj.1 (k₀ - 1) hk_sub
            have h0 : ch[k₀ - 1]'(Nat.lt_of_succ_lt hk_sub) = u_star :=
              hGetEq ch (k₀ - 1) (k₀ - 1) _ hk₀_prev_lt rfl
            have h1 : ch[(k₀ - 1) + 1]'hk_sub = u :=
              (hGetEq ch ((k₀ - 1) + 1) k₀ _ hk₀_lt (by omega)).trans hk₀_eq
            rw [h0, h1] at hτ_sub
            exact ⟨τ_star, hτ_P, hτ_sub (by simp), hτ_sub (by simp)⟩
          · have hba_dir : (b, a) ∈ combDirEdges tris_ori :=
              List.mem_flatMap.mpr ⟨σ, hσ_mem, hba_σ⟩
            obtain ⟨ch_ba, hBaLen, hBaNodup, _, _, hBaMono, hBaMem, _⟩ := hRefCh b a hba_dir
            have hEqRev : ch_ba = ch.reverse :=
              (hPatch.2.2 a b hab_dir ch hChLen hChNodup hChMono hChMem).1
                ch_ba hBaLen hBaNodup (fun k hk => (hBaMono k hk).1) hBaMem
            subst hEqRev
            have hAdj :=
              (hPatch.2.2 b a hba_dir ch.reverse hBaLen hBaNodup hBaMono hBaMem).2 σ hσ_mem hba_σ
            let k' : ℕ := ch.length - 1 - k₀
            have hk'1 : k' + 1 < ch.reverse.length := by
              rw [List.length_reverse]
              dsimp only [k']
              omega
            obtain ⟨τ_star, ⟨hτ_P, hτ_sub, _⟩, _⟩ := hAdj.1 k' hk'1
            have h0 : (ch.reverse)[k']'(Nat.lt_of_succ_lt hk'1) = u := by
              simp only [List.getElem_reverse]
              exact (hGetEq ch (ch.length - 1 - k') k₀ _ hk₀_lt (by dsimp [k']; omega)).trans hk₀_eq
            have h1 : (ch.reverse)[k' + 1]'hk'1 = u_star := by
              simp only [List.getElem_reverse]
              exact hGetEq ch (ch.length - 1 - (k' + 1)) (k₀ - 1) _ hk₀_prev_lt
                (by dsimp [k']; omega)
            rw [h0, h1] at hτ_sub
            exact ⟨τ_star, hτ_P, hτ_sub (by simp), hτ_sub (by simp)⟩
        rcases hex_τ with ⟨τ_star, hτ_P, hu_τ, hustar_τ⟩
        let e_star : Finset (Fin N₂) := dTriFinset τ_star \ {u}
        have he_lk : e_star ∈ lkEdges_P σ := by
          dsimp only [lkEdges_P, e_star]
          exact List.mem_map_of_mem (List.mem_filter.mpr
            ⟨List.mem_map_of_mem hτ_P, by simpa using hu_τ⟩)
        have hustar_e : u_star ∈ e_star := by
          simp [e_star, hustar_τ, hu_star_ne]
        let s_star : Finset (Fin (N_out + N₂)) := e_star.image vMap
        have hs_star : s_star ∈ E_of t := (hEt_iff s_star).mpr ⟨e_star, he_lk, rfl⟩
        have hqstar_s : q_star ∈ s_star := Finset.mem_image_of_mem vMap hustar_e
        obtain ⟨_, hPairConn⟩ := hPushDiskConn σ hσ_mem (E_of t) hEt_iff ⟨e_star, he_lk, trivial⟩
        refine ⟨⟨s_star, hs_star, hqstar_s⟩, ?_⟩
        intro s hs q hq
        exact hPairConn s hs q hq s_star hs_star q_star hqstar_s

    
    obtain ⟨⟨s_init, hs_init, hq_star_s⟩, _⟩ := hHub t_init ht_init hx_init hva_init hvb_init
    have hs_init_lk : s_init ∈ lkEdges := (hMemLkEdges s_init).mpr ⟨t_init, ht_init, hs_init⟩
    have hq_star_verts : q_star ∈ lkVerts :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, s_init, hs_init_lk, hq_star_s⟩
    have hToHub : ∀ q ∈ lkVerts,
        Relation.ReflTransGen (fun q₁ q₂ => ∃ s ∈ lkEdges, q₁ ∈ s ∧ q₂ ∈ s) q q_star := by
      intro q hq
      rcases (Finset.mem_filter.mp hq).2 with ⟨s, hs_lk, hq_s⟩
      rcases (hMemLkEdges s).mp hs_lk with ⟨t, ht, hs_t⟩
      have hex_t' :
          ∃ t' ∈ emitTet t, ({v₁, v₂} : Finset (Fin (N_out + N₂))) ⊆ zhTetFinset t' := by
        rcases List.mem_map.mp hs_t with ⟨t', ht'_filt, _⟩
        obtain ⟨ht'_em, hdec⟩ := List.mem_filter.mp ht'_filt
        exact ⟨t', ht'_em, by simpa [pred_act] using hdec⟩
      rcases hex_t' with ⟨t', ht', hsub⟩
      obtain ⟨_, hxt, hPos_t, _⟩ := hParent t ht t' ht' hsub
      have hRelLocal :=
        (hHub t ht hxt (hPos_t a hpa) (hPos_t b hpb)).2 s hs_t q hq_s
      exact hRelMono
        (fun a' b' ⟨s', hs'_t, ha', hb'⟩ => ⟨s', (hMemLkEdges s').mpr ⟨t, ht, hs'_t⟩, ha', hb'⟩)
        hRelLocal
    refine ⟨⟨q_star, hq_star_verts⟩, ?_⟩
    intro q₁ hq₁ q₂ hq₂
    have h1 := hToHub q₁ hq₁
    have h2 := hRelSymm (fun a' b' ⟨s, hs, ha', hb'⟩ => ⟨s, hs, hb', ha'⟩) (hToHub q₂ hq₂)
    exact h1.trans h2


theorem fc1tpzve_mixed_corner_edge_link_conn : ∀ (W₁₁ : ZHCombMan3)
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
      (let K' := fc1tpzMan K C₁ tris_ori N₂ tris₂ ι_surf
       ∀ (x : {w : Fin K.n // w ∉ C₁}) (u : Fin N₂) (a : Fin C₁.card),
         ι_surf (Pi.single u 1) = Pi.single a 1 →
         let v₁ : Fin K'.n := fc1tpzEmbOut C₁ N₂ x
         let v₂ : Fin K'.n := fc1tpzVMap C₁ N₂ u
         (∃ t' ∈ K'.tets, ({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t') →
         (let lkEdges := (K'.tets.filter (fun t' =>
            decide (({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t'))).map
            (fun t' => zhTetFinset t' \ {v₁, v₂})
          let lkVerts := Finset.univ.filter (fun q : Fin K'.n => ∃ s ∈ lkEdges, q ∈ s)
          IsSimpleGraphConn lkVerts lkEdges)) :=
by
  intro W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop C₁ tris_ori N₂ tris₂ ι_surf
    hState hSel hRef hPatch hCarr K' x u a hu_a v₁ v₂ hEx lkEdges lkVerts

  
  have hInstFin : ∀ m : ℕ,
      (fun i j : Fin m => Classical.propDecidable (i = j)) = instDecidableEqFin m :=
    fun _ => Subsingleton.elim _ _
  have hDifPos : ∀ {α : Type} {P : Prop} (h : P) (inst : Decidable P)
      (f_t : P → α) (f_e : ¬ P → α), @dite α P inst f_t f_e = f_t h := by
    intro _ _ h inst _ _
    cases inst with
    | isFalse hn => exact False.elim (hn h)
    | isTrue _ => rfl
  have hDifNeg : ∀ {α : Type} {P : Prop} (h : ¬ P) (inst : Decidable P)
      (f_t : P → α) (f_e : ¬ P → α), @dite α P inst f_t f_e = f_e h := by
    intro _ _ h inst _ _
    cases inst with
    | isFalse _ => rfl
    | isTrue hp => exact False.elim (h hp)
  have hItePos : ∀ {α : Type} {P : Prop} (h : P) (inst : Decidable P) (v_t v_e : α),
      @ite α P inst v_t v_e = v_t := by
    intro _ _ h inst _ _
    cases inst with
    | isFalse hn => exact False.elim (hn h)
    | isTrue _ => rfl
  have hIteNeg : ∀ {α : Type} {P : Prop} (h : ¬ P) (inst : Decidable P) (v_t v_e : α),
      @ite α P inst v_t v_e = v_e := by
    intro _ _ h inst _ _
    cases inst with
    | isFalse _ => rfl
    | isTrue hp => exact False.elim (h hp)
  have hDecTrue : ∀ {P : Prop} {inst : Decidable P}, (@decide P inst = true) ↔ P := by
    intro P inst
    cases inst with
    | isFalse hn => exact ⟨fun h => Bool.noConfusion h, fun hp => False.elim (hn hp)⟩
    | isTrue hp => exact ⟨fun _ => hp, fun _ => rfl⟩
  have hIdxEq : ∀ {α : Type} (l : List α) (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
      i = j → l[i]'hi = l[j]'hj := by
    intro _ _ _ _ _ _ rfl
    rfl
  have hListEqGet : ∀ {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂) (i : ℕ)
      (hi₁ : i < l₁.length) (hi₂ : i < l₂.length), l₁[i]'hi₁ = l₂[i]'hi₂ := by
    intro _ _ _ rfl _ _ _
    rfl
  have hFinRangeFilterSing : ∀ {M : ℕ} (k₀ : Fin M) (p : Fin M → Bool),
      (∀ k : Fin M, p k = true ↔ k = k₀) → (List.finRange M).filter p = [k₀] := by
    intro M k₀ p hp
    have hnd : ((List.finRange M).filter p).Nodup := (List.nodup_finRange M).filter p
    have hmem : k₀ ∈ (List.finRange M).filter p :=
      List.mem_filter.mpr ⟨List.mem_finRange k₀, (hp k₀).mpr rfl⟩
    have hall : ∀ k ∈ (List.finRange M).filter p, k = k₀ :=
      fun k hk => (hp k).mp (List.mem_filter.mp hk).2
    rcases hL : (List.finRange M).filter p with _ | ⟨q₀, _ | ⟨q₁, tl⟩⟩
    · rw [hL] at hmem; cases hmem
    · rw [hall q₀ (by rw [hL]; simp)]
    · rw [hL] at hnd
      have hq₀ : q₀ = k₀ := hall q₀ (by rw [hL]; simp)
      have hq₁ : q₁ = k₀ := hall q₁ (by rw [hL]; simp)
      rw [hq₀, hq₁] at hnd
      exact False.elim ((List.nodup_cons.mp hnd).1 List.mem_cons_self)

  
  let N_out : ℕ := fc1tpzNOut C₁
  let emb_out : {w : Fin K.n // w ∉ C₁} → Fin K'.n := fc1tpzEmbOut C₁ N₂
  let vMap : Fin N₂ → Fin K'.n := fc1tpzVMap C₁ N₂
  let vOf : Fin C₁.card → Fin K.n := fun i => (C₁.equivFin.symm i).1
  let v₀ : Fin K.n := vOf a
  have hv₀_mem : v₀ ∈ C₁ := (C₁.equivFin.symm a).2
  have hx_ne_v₀ : x.1 ≠ v₀ := fun h => x.2 (h ▸ hv₀_mem)
  have hvOf_inj : Function.Injective vOf := by
    intro i₁ i₂ h
    exact C₁.equivFin.symm.injective (Subtype.ext h)
  have hvOf_equiv : ∀ (z : Fin K.n) (hz : z ∈ C₁), vOf (C₁.equivFin ⟨z, hz⟩) = z := by
    intro z hz
    dsimp only [vOf]
    rw [C₁.equivFin.symm_apply_apply]
  have hemb_lt : ∀ w : {z : Fin K.n // z ∉ C₁}, (emb_out w).val < N_out :=
    fun w => Fin.castAdd_lt N₂ _
  have hvMap_ge : ∀ u' : Fin N₂, N_out ≤ (vMap u').val := by
    intro u'
    change N_out ≤ (Fin.natAdd N_out u').val
    rw [Fin.val_natAdd]
    omega
  have hemb_ne_vMap : ∀ (w : {z : Fin K.n // z ∉ C₁}) (u' : Fin N₂), emb_out w ≠ vMap u' := by
    intro w u' h
    have h1 := hemb_lt w
    have h2 := hvMap_ge u'
    have hval : (emb_out w).val = (vMap u').val := congrArg Fin.val h
    omega
  have hv₁_ne_v₂ : v₁ ≠ v₂ := hemb_ne_vMap x u
  have hemb_inj : Function.Injective emb_out := by
    intro w₁ w₂ h
    have h1 := Fin.castAdd_injective N_out N₂ h
    have h2 := (fc1tpzOutFinset C₁).equivFin.injective h1
    exact Subtype.ext (Subtype.mk.inj h2)
  have hvMap_inj : Function.Injective vMap := Fin.natAdd_injective N₂ N_out

  
  let π : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) := fc1tpzPi C₁ N₂ ι_surf
  have hSingleInSimp : ∀ (m : ℕ) (S : Finset (Fin m)) (q : Fin m),
      q ∈ S → Pi.single q (1 : ℝ) ∈ zhSimplexCarrier m S := by
    intro m S q hq
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · by_cases h : i = q <;> simp [h]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro b _ hb; simp [hb]
      · intro habs; exact False.elim (habs (Finset.mem_univ q))
    · have hne : i ≠ q := fun h => hi (h ▸ hq)
      simp [hne]
  have hPi_v₁ : π (Pi.single v₁ 1) = Pi.single x.1 1 := by
    change Fintype.linearCombination ℝ (fc1tpzVertVec C₁ N₂ ι_surf) (Pi.single v₁ 1) =
      Pi.single x.1 1
    rw [Fintype.linearCombination_apply_single, one_smul]
    let j_x := (fc1tpzOutFinset C₁).equivFin
      ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩
    change Fin.addCases
      (fun j => Pi.single (((fc1tpzOutFinset C₁).equivFin.symm j).1) (1 : ℝ))
      (fun u' => fc1tEmbedSub C₁ (ι_surf (Pi.single u' 1)))
      (Fin.castAdd N₂ j_x) = Pi.single x.1 1
    rw [Fin.addCases_left]
    dsimp only [j_x]
    rw [(fc1tpzOutFinset C₁).equivFin.symm_apply_apply]
  have hPi_v₂ : π (Pi.single v₂ 1) = Pi.single v₀ 1 := by
    change Fintype.linearCombination ℝ (fc1tpzVertVec C₁ N₂ ι_surf) (Pi.single v₂ 1) =
      Pi.single v₀ 1
    rw [Fintype.linearCombination_apply_single, one_smul]
    change Fin.addCases
      (fun j => Pi.single (((fc1tpzOutFinset C₁).equivFin.symm j).1) (1 : ℝ))
      (fun u' => fc1tEmbedSub C₁ (ι_surf (Pi.single u' 1)))
      (Fin.natAdd N_out u) = Pi.single v₀ 1
    rw [Fin.addCases_right, hu_a]
    change (∑ i : Fin C₁.card,
        ((Pi.single a (1 : ℝ) : Fin C₁.card → ℝ) i) •
          (Pi.single (vOf i) (1 : ℝ) : Fin K.n → ℝ)) =
      Pi.single v₀ 1
    rw [Finset.sum_eq_single a]
    · simp [v₀]
    · intro b _ hb; simp [hb]
    · intro habs; exact False.elim (habs (Finset.mem_univ a))
  have hParentTet : ∀ t' ∈ K'.tets, ({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t' →
      ∃ t ∈ K.tets,
        t' ∈ fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t ∧
        ({x.1, v₀} : Finset (Fin K.n)) ⊆ zhTetFinset t := by
    intro t' ht' hsub'
    obtain ⟨t, ht, ht'_emit, _, hCarrSub⟩ := hCarr.2.2.2 t' ht'
    refine ⟨t, ht, ht'_emit, ?_⟩
    have hv₁_mem : v₁ ∈ zhTetFinset t' := hsub' (Finset.mem_insert_self v₁ {v₂})
    have hv₂_mem : v₂ ∈ zhTetFinset t' :=
      hsub' (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂))
    have hx_simp : Pi.single x.1 (1 : ℝ) ∈ zhSimplexCarrier K.n (zhTetFinset t) := by
      rw [← hPi_v₁]
      exact hCarrSub (Set.mem_image_of_mem π (hSingleInSimp K'.n (zhTetFinset t') v₁ hv₁_mem))
    have hv₀_simp : Pi.single v₀ (1 : ℝ) ∈ zhSimplexCarrier K.n (zhTetFinset t) := by
      rw [← hPi_v₂]
      exact hCarrSub (Set.mem_image_of_mem π (hSingleInSimp K'.n (zhTetFinset t') v₂ hv₂_mem))
    have hx_in_t : x.1 ∈ zhTetFinset t := by
      by_contra hnot
      have h0 := hx_simp.2.2 x.1 hnot
      simp at h0
    have hv₀_in_t : v₀ ∈ zhTetFinset t := by
      by_contra hnot
      have h0 := hv₀_simp.2.2 v₀ hnot
      simp at h0
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hx_in_t
    · rw [Finset.mem_singleton.mp hz']
      exact hv₀_in_t

  let lkK : List (Finset (Fin K.n)) :=
    (K.tets.filter (fun t => decide (({x.1, v₀} : Finset (Fin K.n)) ⊆ zhTetFinset t))).map
      (fun t => zhTetFinset t \ {x.1, v₀})
  let VK : Finset (Fin K.n) := Finset.univ.filter (fun y : Fin K.n => ∃ s ∈ lkK, y ∈ s)
  have hVK_conn : IsSimpleGraphConn VK lkK := by
    obtain ⟨t'₀, ht'₀, hsub'₀⟩ := hEx
    obtain ⟨t₀_K, ht₀_K, _, hsub₀_K⟩ := hParentTet t'₀ ht'₀ hsub'₀
    have hx_t₀ : x.1 ∈ zhTetFinset t₀_K := hsub₀_K (Finset.mem_insert_self x.1 {v₀})
    have hv₀_t₀ : v₀ ∈ zhTetFinset t₀_K :=
      hsub₀_K (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₀))
    have hne_X₀ : (zhTetFinset t₀_K ∩ X₀).Nonempty :=
      ⟨v₀, Finset.mem_inter.mpr ⟨hv₀_t₀, hSel.2.1 hv₀_mem⟩⟩
    have hNoBdry_t₀ := (hState.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t₀_K ht₀_K hne_X₀).2
    have hInt_v₀ : ∀ f : Finset (Fin K.n), K.isBdryFace f → v₀ ∉ f :=
      fun f hf => hNoBdry_t₀ v₀ hv₀_t₀ f hf
    let lkTris_v₀ : List (Finset (Fin K.n)) :=
      (K.tets.filter (fun t => decide (v₀ ∈ zhTetFinset t))).map (fun t => zhTetFinset t \ {v₀})
    have hClosed_v₀ : IsClosedCombSurf2 K.n lkTris_v₀ :=
      ((hState.1.2.2.2.2.2.2 v₀).1 hInt_v₀).1
    have hx_in_lkv₀ : x.1 ∈ surf2Verts K.n lkTris_v₀ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, zhTetFinset t₀_K \ {v₀}, ?_, ?_⟩
      · exact List.mem_map.mpr ⟨t₀_K, List.mem_filter.mpr ⟨ht₀_K, decide_eq_true hv₀_t₀⟩, rfl⟩
      · exact Finset.mem_sdiff.mpr ⟨hx_t₀, fun h => hx_ne_v₀ (Finset.mem_singleton.mp h)⟩
    have hConn_x := (hClosed_v₀.2.2.2.2 x.1 hx_in_lkv₀).1
    have hEdgesEq :
        (lkTris_v₀.filter (fun f => decide (x.1 ∈ f))).map (fun f => f \ {x.1}) = lkK := by
      dsimp only [lkTris_v₀, lkK]
      rw [List.filter_map, List.filter_filter, List.map_map]
      dsimp only [Function.comp_def]
      have hFltEq :
          K.tets.filter (fun t =>
            decide (x.1 ∈ zhTetFinset t \ {v₀}) && decide (v₀ ∈ zhTetFinset t)) =
          K.tets.filter (fun t =>
            decide (({x.1, v₀} : Finset (Fin K.n)) ⊆ zhTetFinset t)) := by
        refine List.filter_congr fun t _ => ?_
        by_cases hSub : ({x.1, v₀} : Finset (Fin K.n)) ⊆ zhTetFinset t
        · have hx_t : x.1 ∈ zhTetFinset t \ {v₀} :=
            Finset.mem_sdiff.mpr ⟨hSub (Finset.mem_insert_self x.1 {v₀}),
              fun h => hx_ne_v₀ (Finset.mem_singleton.mp h)⟩
          have hv_t : v₀ ∈ zhTetFinset t :=
            hSub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₀))
          simp [hSub, hx_t, hv_t]
        · by_cases hx_t : x.1 ∈ zhTetFinset t \ {v₀}
          · have hv_nt : v₀ ∉ zhTetFinset t := by
              intro hv_t
              apply hSub
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact (Finset.mem_sdiff.mp hx_t).1
              · exact (Finset.mem_singleton.mp hz').symm ▸ hv_t
            simp [hSub, hx_t, hv_nt]
          · simp [hSub, hx_t]
      rw [hFltEq]
      refine List.map_congr_left fun t _ => ?_
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun h => h.elim h3 h2⟩,
        fun ⟨h1, h2⟩ => ⟨⟨h1, fun h => h2 (Or.inr h)⟩, fun h => h2 (Or.inl h)⟩⟩
    simpa only [hEdgesEq] using hConn_x

  have hTetBounds : ∀ t ∈ K.tets, ({x.1, v₀} : Finset (Fin K.n)) ⊆ zhTetFinset t →
      (zhTetFinset t \ {x.1, v₀}).card = 2 ∧
      1 ≤ (zhTetFinset t ∩ C₁).card ∧
      (zhTetFinset t ∩ C₁).card ≤ 3 := by
    intro t ht hsub
    have hcard4 : (zhTetFinset t).card = 4 := hState.1.2.2.1 t ht
    have hpair2 : ({x.1, v₀} : Finset (Fin K.n)).card = 2 := Finset.card_pair hx_ne_v₀
    have hsdiff : (zhTetFinset t \ {x.1, v₀}).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsub, hcard4, hpair2]
    have hv₀_in : v₀ ∈ zhTetFinset t ∩ C₁ :=
      Finset.mem_inter.mpr
        ⟨hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₀)), hv₀_mem⟩
    have hge1 : 1 ≤ (zhTetFinset t ∩ C₁).card := Finset.card_pos.mpr ⟨v₀, hv₀_in⟩
    have hx_in : x.1 ∈ zhTetFinset t := hsub (Finset.mem_insert_self x.1 {v₀})
    have hsub_erase : zhTetFinset t ∩ C₁ ⊆ (zhTetFinset t).erase x.1 := by
      intro z hz
      obtain ⟨hz_t, hz_C₁⟩ := Finset.mem_inter.mp hz
      exact Finset.mem_erase.mpr ⟨fun hzx => x.2 (hzx ▸ hz_C₁), hz_t⟩
    have herase3 : ((zhTetFinset t).erase x.1).card = 3 := by
      rw [Finset.card_erase_of_mem hx_in, hcard4]
    have hle3 : (zhTetFinset t ∩ C₁).card ≤ 3 := by
      calc (zhTetFinset t ∩ C₁).card
          ≤ ((zhTetFinset t).erase x.1).card := Finset.card_le_card hsub_erase
        _ = 3 := herase3
    exact ⟨hsdiff, hge1, hle3⟩

  
  have hOri : IsClosedOriSurf2 C₁.card tris_ori := hSel.2.2.2.2.2.1
  let F₁ : List (Finset (Fin K.n)) := (fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₁))
  have hF₁_iff : ∀ f : Finset (Fin K.n),
      f ∈ F₁ ↔ ∃ τ ∈ tris_ori, f = {vOf τ.1, vOf τ.2.1, vOf τ.2.2} :=
    hSel.2.2.2.2.2.2.2.1
  have hFullE : ∀ e : Finset (Fin K.n), e.card = 2 → e ⊆ C₁ →
      (∃ t ∈ K.tets, e ⊆ zhTetFinset t) → e ∈ surf2Edges K.n F₁ :=
    hSel.2.2.2.2.2.2.2.2.2.2.2.1
  have hFullF : ∀ f : Finset (Fin K.n), f.card = 3 → f ⊆ C₁ →
      (∃ t ∈ K.tets, f ⊆ zhTetFinset t) → f ∈ F₁ :=
    hSel.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTriPairDir : ∀ (σ : CombTri C₁.card) (i j : Fin C₁.card),
      i ∈ dTriFinset σ → j ∈ dTriFinset σ → i ≠ j →
      (i, j) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] ∨
      (j, i) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] := by
    intro σ i j hi hj hij
    change i ∈ ({σ.1, σ.2.1, σ.2.2} : Finset (Fin C₁.card)) at hi
    change j ∈ ({σ.1, σ.2.1, σ.2.2} : Finset (Fin C₁.card)) at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · exact False.elim (hij rfl)
    · left; simp
    · right; simp
    · right; simp
    · exact False.elim (hij rfl)
    · left; simp
    · left; simp
    · right; simp
    · exact False.elim (hij rfl)
  have hEdgeOri : ∀ t ∈ K.tets, ({x.1, v₀} : Finset (Fin K.n)) ⊆ zhTetFinset t →
      ∀ b : Fin C₁.card, b ≠ a → vOf b ∈ zhTetFinset t →
      (a, b) ∈ combDirEdges tris_ori := by
    intro t ht hsub b hba hvb_t
    have hv₀_ne_vb : v₀ ≠ vOf b := fun h => hba (hvOf_inj h).symm
    have he_card : ({v₀, vOf b} : Finset (Fin K.n)).card = 2 := Finset.card_pair hv₀_ne_vb
    have he_sub_C₁ : ({v₀, vOf b} : Finset (Fin K.n)) ⊆ C₁ := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hv₀_mem
      · rw [Finset.mem_singleton.mp hz']
        exact (C₁.equivFin.symm b).2
    have he_sub_t : ({v₀, vOf b} : Finset (Fin K.n)) ⊆ zhTetFinset t := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₀))
      · rw [Finset.mem_singleton.mp hz']
        exact hvb_t
    have he_surf : ({v₀, vOf b} : Finset (Fin K.n)) ∈ surf2Edges K.n F₁ :=
      hFullE {v₀, vOf b} he_card he_sub_C₁ ⟨t, ht, he_sub_t⟩
    obtain ⟨_, f, hf_F₁, he_sub_f⟩ := (Finset.mem_filter.mp he_surf).2
    obtain ⟨σ, hσ_mem, rfl⟩ := (hF₁_iff f).mp hf_F₁
    have ha_in_f : vOf a ∈ ({vOf σ.1, vOf σ.2.1, vOf σ.2.2} : Finset (Fin K.n)) :=
      he_sub_f (Finset.mem_insert_self v₀ {vOf b})
    have hb_in_f : vOf b ∈ ({vOf σ.1, vOf σ.2.1, vOf σ.2.2} : Finset (Fin K.n)) :=
      he_sub_f (Finset.mem_insert_of_mem (Finset.mem_singleton_self (vOf b)))
    have ha_in_σ : a ∈ dTriFinset σ := by
      change a ∈ ({σ.1, σ.2.1, σ.2.2} : Finset (Fin C₁.card))
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in_f ⊢
      rcases ha_in_f with h | h | h
      · exact Or.inl (hvOf_inj h)
      · exact Or.inr (Or.inl (hvOf_inj h))
      · exact Or.inr (Or.inr (hvOf_inj h))
    have hb_in_σ : b ∈ dTriFinset σ := by
      change b ∈ ({σ.1, σ.2.1, σ.2.2} : Finset (Fin C₁.card))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in_f ⊢
      rcases hb_in_f with h | h | h
      · exact Or.inl (hvOf_inj h)
      · exact Or.inr (Or.inl (hvOf_inj h))
      · exact Or.inr (Or.inr (hvOf_inj h))
    rcases hTriPairDir σ a b ha_in_σ hb_in_σ hba.symm with hab_σ | hba_σ
    · exact List.mem_flatMap.mpr ⟨σ, hσ_mem, hab_σ⟩
    · have hba_dir : (b, a) ∈ combDirEdges tris_ori := List.mem_flatMap.mpr ⟨σ, hσ_mem, hba_σ⟩
      exact hOri.2.2.2.2.2.1 (b, a) hba_dir
  have hFaceOri : ∀ t ∈ K.tets,
      ∀ i₀ i₁ i₂ : Fin C₁.card, i₀ < i₁ → i₁ < i₂ →
      vOf i₀ ∈ zhTetFinset t → vOf i₁ ∈ zhTetFinset t → vOf i₂ ∈ zhTetFinset t →
      ∃ σ ∈ tris_ori, dTriFinset σ = {i₀, i₁, i₂} := by
    intro t ht i₀ i₁ i₂ h01 h12 hv0 hv1 hv2
    have h01_ne : i₀ ≠ i₁ := ne_of_lt h01
    have h12_ne : i₁ ≠ i₂ := ne_of_lt h12
    have h02_ne : i₀ ≠ i₂ := ne_of_lt (lt_trans h01 h12)
    have hf_eq_img : ({vOf i₀, vOf i₁, vOf i₂} : Finset (Fin K.n)) =
        ({i₀, i₁, i₂} : Finset (Fin C₁.card)).image vOf := by
      simp [Finset.image_insert]
    have hi_card3 : ({i₀, i₁, i₂} : Finset (Fin C₁.card)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h12_ne]
      simp [h01_ne, h02_ne]
    have hf_card3 : ({vOf i₀, vOf i₁, vOf i₂} : Finset (Fin K.n)).card = 3 := by
      rw [hf_eq_img, Finset.card_image_of_injective _ hvOf_inj, hi_card3]
    have hf_sub_C₁ : ({vOf i₀, vOf i₁, vOf i₂} : Finset (Fin K.n)) ⊆ C₁ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact (C₁.equivFin.symm _).2
    have hf_sub_t : ({vOf i₀, vOf i₁, vOf i₂} : Finset (Fin K.n)) ⊆ zhTetFinset t := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hv0
      · exact hv1
      · exact hv2
    have hf_F₁ := hFullF _ hf_card3 hf_sub_C₁ ⟨t, ht, hf_sub_t⟩
    obtain ⟨σ, hσ_mem, hf_σ⟩ := (hF₁_iff _).mp hf_F₁
    refine ⟨σ, hσ_mem, ?_⟩
    have hσ_img : ({vOf σ.1, vOf σ.2.1, vOf σ.2.2} : Finset (Fin K.n)) =
        (dTriFinset σ).image vOf := by
      change ({vOf σ.1, vOf σ.2.1, vOf σ.2.2} : Finset (Fin K.n)) =
        ({σ.1, σ.2.1, σ.2.2} : Finset (Fin C₁.card)).image vOf
      simp [Finset.image_insert]
    rw [hf_eq_img, hσ_img] at hf_σ
    exact (Finset.image_injective hvOf_inj hf_σ).symm

  have hUniq_a : ∀ u' : Fin N₂, ι_surf (Pi.single u' 1) = Pi.single a 1 ↔ u' = u := by
    obtain ⟨u_star, _, hu_uniq⟩ := hRef.2.2.2.2.1 a
    have hu_eq : u = u_star := hu_uniq u hu_a
    intro u'
    constructor
    · intro hu'
      exact (hu_uniq u' hu').trans hu_eq.symm
    · rintro rfl
      exact hu_a
  have hChSpec : ∀ c d : Fin C₁.card, (c, d) ∈ combDirEdges tris_ori →
      let ch := fc1tpzChCan tris₂ ι_surf c d
      2 ≤ ch.length ∧
      ch.Nodup ∧
      (∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) 1) = Pi.single c 1) ∧
      (∀ hL : ch.length - 1 < ch.length,
        ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single d 1) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
        ι_surf (Pi.single (ch[k]'(Nat.lt_of_succ_lt hk)) 1) d <
          ι_surf (Pi.single (ch[k + 1]'hk) 1) d ∧
        (ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk) ∈ combDirEdges tris₂) ∧
      (∀ u' : Fin N₂, ι_surf (Pi.single u' 1) ∈ simplexCarrier C₁.card {c, d} ↔ u' ∈ ch) := by
    intro c d hcd_dir
    have hex := hRef.2.2.2.2.2.2 c d hcd_dir
    have hInstC₁ := hInstFin C₁.card
    have hInstN₂ := hInstFin N₂
    have hex_cl : (letI := Classical.propDecidable
        let F₂_std := tris₂.map dTriFinset
        ∃ ch : List (Fin N₂),
          2 ≤ ch.length ∧
          ch.Nodup ∧
          (∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) 1) = Pi.single c 1) ∧
          (∀ hL : ch.length - 1 < ch.length,
            ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single d 1) ∧
          (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
            let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
            let u₁ := ch[k + 1]'hk
            ι_surf (Pi.single u₀ 1) d < ι_surf (Pi.single u₁ 1) d ∧
            (u₀, u₁) ∈ combDirEdges tris₂) ∧
          (∀ u' : Fin N₂, ι_surf (Pi.single u' 1) ∈ simplexCarrier C₁.card {c, d} ↔ u' ∈ ch) ∧
          (∀ e ∈ surf2Edges N₂ F₂_std,
            (∀ u' ∈ e, ι_surf (Pi.single u' 1) ∈ simplexCarrier C₁.card {c, d}) →
            ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
              e = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk})) := by
      dsimp only
      rw [hInstC₁, hInstN₂]
      exact hex
    intro ch
    have hch_eq : ch = Classical.choose hex_cl :=
      hDifPos hex_cl (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => [])
    have hspec := Classical.choose_spec hex_cl
    rw [← hch_eq] at hspec
    rw [hInstC₁, hInstN₂] at hspec
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.1⟩

  
  let ψ : Fin K.n → Fin K'.n := fun z =>
    if hz : z ∈ C₁ then
      let b := C₁.equivFin ⟨z, hz⟩
      let ch := fc1tpzChCan tris₂ ι_surf a b
      if h1 : 1 < ch.length then vMap (ch[1]'h1) else v₂
    else
      emb_out ⟨z, hz⟩
  have hPsiOut : ∀ (z : Fin K.n) (hz : z ∉ C₁), ψ z = emb_out ⟨z, hz⟩ := by
    intro z hz
    dsimp only [ψ]
    rw [hDifNeg hz]
  have hCornerChain : ∀ b : Fin C₁.card, (a, b) ∈ combDirEdges tris_ori →
      let ch_ab := fc1tpzChCan tris₂ ι_surf a b
      let ch_ba := fc1tpzChCan tris₂ ι_surf b a
      ∃ (h1 : 1 < ch_ab.length),
        ch_ab.Nodup ∧
        ch_ab[0]'(Nat.zero_lt_of_lt h1) = u ∧
        ch_ab[1]'h1 ≠ u ∧
        ψ (vOf b) = vMap (ch_ab[1]'h1) ∧
        (b, a) ∈ combDirEdges tris_ori ∧
        ch_ba = ch_ab.reverse := by
    intro b hab_dir ch_ab ch_ba
    obtain ⟨hlen_ab, hnd_ab, h0_ab, _, hmono_ab, hiff_ab⟩ := hChSpec a b hab_dir
    have hlen_ab' : 2 ≤ ch_ab.length := hlen_ab
    have h1 : 1 < ch_ab.length := by omega
    have h0 : 0 < ch_ab.length := by omega
    have hch0 : ch_ab[0]'h0 = u := (hUniq_a (ch_ab[0]'h0)).mp (h0_ab h0)
    have hch1_ne : ch_ab[1]'h1 ≠ u := by
      intro heq
      have heq' : ch_ab[1]'h1 = ch_ab[0]'h0 := heq.trans hch0.symm
      have hidx : (1 : ℕ) = 0 := (hnd_ab.getElem_inj_iff).mp heq'
      omega
    have hpsi_vb : ψ (vOf b) = vMap (ch_ab[1]'h1) := by
      have hvb_C₁ : vOf b ∈ C₁ := (C₁.equivFin.symm b).2
      dsimp only [ψ]
      rw [hDifPos hvb_C₁]
      have hSubEq : (⟨vOf b, hvb_C₁⟩ : ↥C₁) = C₁.equivFin.symm b := Subtype.ext rfl
      have hEqIdx : C₁.equivFin ⟨vOf b, hvb_C₁⟩ = b := by
        rw [hSubEq, C₁.equivFin.apply_symm_apply]
      rw [hEqIdx, hDifPos h1]
    have hba_dir : (b, a) ∈ combDirEdges tris_ori := hOri.2.2.2.2.2.1 (a, b) hab_dir
    obtain ⟨hlen_ba, hnd_ba, _, _, hmono_ba, hiff_ba⟩ := hChSpec b a hba_dir
    have hrev : ch_ba = ch_ab.reverse :=
      (hPatch.2.2 a b hab_dir ch_ab hlen_ab hnd_ab hmono_ab hiff_ab).1
        ch_ba hlen_ba hnd_ba (fun k hk => (hmono_ba k hk).1) hiff_ba
    exact ⟨h1, hnd_ab, hch0, hch1_ne, hpsi_vb, hba_dir, hrev⟩

  
  let inC_of : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) → List (Fin C₁.card) := fun t =>
    letI := Classical.propDecidable
    (List.finRange C₁.card).filter (fun i =>
      decide ((C₁.equivFin.symm i).1 ∈ zhTetFinset t))
  let outC_of : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) → List {w : Fin K.n // w ∉ C₁} := fun t =>
    letI := Classical.propDecidable
    (List.finRange K.n).filterMap (fun w =>
      if hw : w ∈ zhTetFinset t ∧ w ∉ C₁ then some ⟨w, hw.2⟩ else none)
  let E_t_of : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) → List (Finset (Fin K'.n)) := fun t =>
    ((fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t).filter (fun t' =>
      decide (({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t'))).map
      (fun t' => zhTetFinset t' \ {v₁, v₂})
  let E_from_list : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) → List (Finset (Fin K'.n)) :=
    fun L => (L.filter (fun t' =>
      decide (({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t'))).map
      (fun t' => zhTetFinset t' \ {v₁, v₂})

  have hInOutProps : ∀ t ∈ K.tets,
      (inC_of t).Nodup ∧
      (inC_of t).Pairwise (· < ·) ∧
      (∀ i : Fin C₁.card, i ∈ inC_of t ↔ vOf i ∈ zhTetFinset t) ∧
      (inC_of t).length = (zhTetFinset t ∩ C₁).card ∧
      (outC_of t).Nodup ∧
      (∀ y : {w : Fin K.n // w ∉ C₁}, y ∈ outC_of t ↔ y.1 ∈ zhTetFinset t) ∧
      (inC_of t).length + (outC_of t).length = 4 := by
    intro t ht
    have hcard4 : (zhTetFinset t).card = 4 := hState.1.2.2.1 t ht
    have hinC_nd : (inC_of t).Nodup := (List.nodup_finRange C₁.card).filter _
    have hinC_pw : (inC_of t).Pairwise (· < ·) :=
      List.Pairwise.filter _ (List.pairwise_lt_finRange C₁.card)
    have hinC_mem : ∀ i : Fin C₁.card, i ∈ inC_of t ↔ vOf i ∈ zhTetFinset t := by
      intro i
      dsimp only [inC_of]
      rw [List.mem_filter]
      simp only [List.mem_finRange, true_and]
      exact hDecTrue
    have hInImg : (inC_of t).toFinset.image vOf = zhTetFinset t ∩ C₁ := by
      ext z
      simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_inter]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨(hinC_mem i).mp hi, (C₁.equivFin.symm i).2⟩
      · rintro ⟨hz_t, hz_C₁⟩
        refine ⟨C₁.equivFin ⟨z, hz_C₁⟩, (hinC_mem _).mpr ?_, hvOf_equiv z hz_C₁⟩
        rw [hvOf_equiv]
        exact hz_t
    have hinC_len : (inC_of t).length = (zhTetFinset t ∩ C₁).card := by
      rw [← hInImg, Finset.card_image_of_injective _ hvOf_inj,
        List.toFinset_card_of_nodup hinC_nd]
    have houtC_nd : (outC_of t).Nodup := by
      dsimp only [outC_of]
      refine (List.nodup_finRange K.n).filterMap ?_
      intro w₁ w₂ y hw₁ hw₂
      by_cases h1 : w₁ ∈ zhTetFinset t ∧ w₁ ∉ C₁
      · rw [hDifPos h1] at hw₁
        by_cases h2 : w₂ ∈ zhTetFinset t ∧ w₂ ∉ C₁
        · rw [hDifPos h2] at hw₂
          have hy₁ : (⟨w₁, h1.2⟩ : {w : Fin K.n // w ∉ C₁}) = y := Option.some.inj hw₁
          have hy₂ : (⟨w₂, h2.2⟩ : {w : Fin K.n // w ∉ C₁}) = y := Option.some.inj hw₂
          exact congrArg Subtype.val (hy₁.trans hy₂.symm)
        · rw [hDifNeg h2] at hw₂; cases hw₂
      · rw [hDifNeg h1] at hw₁; cases hw₁
    have houtC_mem : ∀ y : {w : Fin K.n // w ∉ C₁}, y ∈ outC_of t ↔ y.1 ∈ zhTetFinset t := by
      intro y
      dsimp only [outC_of]
      rw [List.mem_filterMap]
      constructor
      · rintro ⟨w, _, hw⟩
        by_cases h : w ∈ zhTetFinset t ∧ w ∉ C₁
        · rw [hDifPos h] at hw
          have hy := Option.some.inj hw
          rw [← hy]
          exact h.1
        · rw [hDifNeg h] at hw; cases hw
      · intro hy_t
        refine ⟨y.1, List.mem_finRange y.1, ?_⟩
        have hy_cond : y.1 ∈ zhTetFinset t ∧ y.1 ∉ C₁ := ⟨hy_t, y.2⟩
        rw [hDifPos hy_cond]
    have hOutValNd : ((outC_of t).map Subtype.val).Nodup := houtC_nd.map Subtype.val_injective
    have hOutFin : ((outC_of t).map Subtype.val).toFinset = zhTetFinset t \ C₁ := by
      ext z
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_sdiff]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(houtC_mem y).mp hy, y.2⟩
      · rintro ⟨hz_t, hz_not⟩
        exact ⟨⟨z, hz_not⟩, (houtC_mem ⟨z, hz_not⟩).mpr hz_t, rfl⟩
    have houtC_len : (outC_of t).length = (zhTetFinset t \ C₁).card := by
      rw [← hOutFin, List.toFinset_card_of_nodup hOutValNd, List.length_map]
    have hSum4 : (inC_of t).length + (outC_of t).length = 4 := by
      rw [hinC_len, houtC_len, Finset.card_inter_add_card_sdiff, hcard4]
    exact ⟨hinC_nd, hinC_pw, hinC_mem, hinC_len, houtC_nd, houtC_mem, hSum4⟩

  have hEt_sub_lkEdges : ∀ t ∈ K.tets, ∀ c ∈ E_t_of t, c ∈ lkEdges := by
    intro t ht c hc
    rcases List.mem_map.mp hc with ⟨t', ht'_flt, rfl⟩
    obtain ⟨ht'_emit, hdec⟩ := List.mem_filter.mp ht'_flt
    have ht'_K' : t' ∈ K'.tets := List.mem_flatMap.mpr ⟨t, ht, ht'_emit⟩
    exact List.mem_map.mpr ⟨t', List.mem_filter.mpr ⟨ht'_K', hdec⟩, rfl⟩

  have hParentEdge : ∀ s' ∈ lkEdges, ∃ t ∈ K.tets,
      ({x.1, v₀} : Finset (Fin K.n)) ⊆ zhTetFinset t ∧ s' ∈ E_t_of t := by
    intro s' hs'
    rcases List.mem_map.mp hs' with ⟨t', ht'_flt, rfl⟩
    obtain ⟨ht'_K', hdec⟩ := List.mem_filter.mp ht'_flt
    have hsub' : ({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t' := of_decide_eq_true hdec
    obtain ⟨t, ht, ht'_emit, hsub_t⟩ := hParentTet t' ht'_K' hsub'
    exact ⟨t, ht, hsub_t,
      List.mem_map.mpr ⟨t', List.mem_filter.mpr ⟨ht'_emit, hdec⟩, rfl⟩⟩

  
  have hEmit_ct1 : ∀ t ∈ K.tets, ({x.1, v₀} : Finset (Fin K.n)) ⊆ zhTetFinset t →
      (zhTetFinset t ∩ C₁).card = 1 →
      E_t_of t = [(zhTetFinset t \ {x.1, v₀}).image ψ] := by
    intro t ht hsub hct1
    obtain ⟨_, _, hinC_mem, hinC_len, _, _, hSum4⟩ := hInOutProps t ht
    have ha_inC : a ∈ inC_of t :=
      (hinC_mem a).mpr (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₀)))
    have hlen_in1 : (inC_of t).length = 1 := hinC_len.trans hct1
    have hlen_out3 : (outC_of t).length = 3 := by omega
    have h_in : inC_of t = [a] := by
      rcases hL : inC_of t with _ | ⟨i₀, _ | ⟨i₁, tl⟩⟩
      · rw [hL] at hlen_in1; simp at hlen_in1
      · rw [hL] at ha_inC
        rw [List.mem_singleton.mp ha_inC]
      · rw [hL] at hlen_in1; simp at hlen_in1
    obtain ⟨w₀, w₁, w₂, h_out⟩ : ∃ w₀ w₁ w₂, outC_of t = [w₀, w₁, w₂] := by
      rcases hL : outC_of t with _ | ⟨w₀, _ | ⟨w₁, _ | ⟨w₂, _ | ⟨w₃, tl⟩⟩⟩⟩
      · rw [hL] at hlen_out3; simp at hlen_out3
      · rw [hL] at hlen_out3; simp at hlen_out3
      · rw [hL] at hlen_out3; simp at hlen_out3
      · exact ⟨w₀, w₁, w₂, rfl⟩
      · rw [hL] at hlen_out3; simp at hlen_out3
    have hC₁_uniq_t : ∀ (z : Fin K.n), z ∈ zhTetFinset t → ∀ (hzC : z ∈ C₁),
        C₁.equivFin ⟨z, hzC⟩ = a ∧ z = v₀ := by
      intro z hz_t hzC
      let i := C₁.equivFin ⟨z, hzC⟩
      have hi_in : i ∈ inC_of t := (hinC_mem i).mpr (by rw [hvOf_equiv z hzC]; exact hz_t)
      rw [h_in] at hi_in
      have hia : i = a := List.mem_singleton.mp hi_in
      refine ⟨hia, ?_⟩
      calc z = vOf i := (hvOf_equiv z hzC).symm
        _ = vOf a := congrArg vOf hia
    let f_t : Fin K.n → Fin K'.n := fun z => if hz : z ∈ C₁ then v₂ else emb_out ⟨z, hz⟩
    let f_t_raw : Fin K.n → Fin (fc1tpzNOut C₁ + N₂) := fun z =>
      if hz : z ∈ C₁ then fc1tpzVMap C₁ N₂ u else fc1tpzEmbOut C₁ N₂ ⟨z, hz⟩
    have hMapVOpt_t : ∀ z ∈ zhTetFinset t,
        fc1tpzMapVOpt C₁ N₂ ι_surf z = some (f_t_raw z) := by
      intro z hz_t
      unfold fc1tpzMapVOpt
      by_cases hzC : z ∈ C₁
      · rw [hDifPos hzC]
        let p_opt : Fin N₂ → Bool :=
          letI := Classical.propDecidable
          fun u' => decide (ι_surf (Pi.single u' 1) = Pi.single (C₁.equivFin ⟨z, hzC⟩) 1)
        have hp_opt : ∀ u' : Fin N₂, p_opt u' = true ↔ u' = u := by
          intro u'
          dsimp only [p_opt]
          rw [hDecTrue, hInstFin N₂, hInstFin C₁.card, (hC₁_uniq_t z hz_t hzC).1]
          exact hUniq_a u'
        change Option.map (fc1tpzVMap C₁ N₂) ((List.finRange N₂).find? p_opt) = some (f_t_raw z)
        cases hfind : (List.finRange N₂).find? p_opt with
        | none =>
            exfalso
            have hfalse := (List.find?_eq_none.mp hfind) u (List.mem_finRange u)
            have htrue := (hp_opt u).mpr rfl
            simp [htrue] at hfalse
        | some u₀ =>
            have hu₀ : u₀ = u := (hp_opt u₀).mp (List.find?_some hfind)
            dsimp only [Option.map, f_t_raw]
            rw [hDifPos hzC, hu₀]
      · rw [hDifNeg hzC]
        dsimp only [f_t_raw]
        rw [hDifNeg hzC]
    let t'₁_raw := (f_t_raw t.1, f_t_raw t.2.1, f_t_raw t.2.2.1, f_t_raw t.2.2.2)
    let t'₁ : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n :=
      (f_t t.1, f_t t.2.1, f_t t.2.2.1, f_t t.2.2.2)
    have hEmit1 : fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t = [t'₁_raw] := by
      unfold fc1tpzEmitTet
      dsimp only
      rw [show (letI := Classical.propDecidable
          (List.finRange C₁.card).filter (fun i =>
            decide ((C₁.equivFin.symm i).1 ∈ zhTetFinset t))) = inC_of t from rfl,
        show (letI := Classical.propDecidable
          (List.finRange K.n).filterMap (fun w =>
            if hw : w ∈ zhTetFinset t ∧ w ∉ C₁ then some ⟨w, hw.2⟩ else none)) = outC_of t from rfl,
        h_in, h_out]
      dsimp only
      rw [hMapVOpt_t t.1 (by simp [zhTetFinset]),
        hMapVOpt_t t.2.1 (by simp [zhTetFinset]),
        hMapVOpt_t t.2.2.1 (by simp [zhTetFinset]),
        hMapVOpt_t t.2.2.2 (by simp [zhTetFinset])]
    have ht'₁_set : zhTetFinset t'₁ = (zhTetFinset t).image f_t := by
      simp [t'₁, zhTetFinset, Finset.image_insert]
    have hf_x : f_t x.1 = v₁ := by
      dsimp only [f_t]
      rw [hDifNeg x.2]
    have hf_v₀ : f_t v₀ = v₂ := by
      dsimp only [f_t]
      rw [hDifPos hv₀_mem]
    have hf_inj : ∀ z₁ ∈ zhTetFinset t, ∀ z₂ ∈ zhTetFinset t, f_t z₁ = f_t z₂ → z₁ = z₂ := by
      intro z₁ h₁ z₂ h₂ heq
      dsimp only [f_t] at heq
      by_cases hz₁ : z₁ ∈ C₁ <;> by_cases hz₂ : z₂ ∈ C₁
      · exact (hC₁_uniq_t z₁ h₁ hz₁).2.trans (hC₁_uniq_t z₂ h₂ hz₂).2.symm
      · rw [hDifPos hz₁, hDifNeg hz₂] at heq
        exact False.elim (hemb_ne_vMap ⟨z₂, hz₂⟩ u heq.symm)
      · rw [hDifNeg hz₁, hDifPos hz₂] at heq
        exact False.elim (hemb_ne_vMap ⟨z₁, hz₁⟩ u heq)
      · rw [hDifNeg hz₁, hDifNeg hz₂] at heq
        exact congrArg Subtype.val (hemb_inj heq)
    have hsub_t'₁ : ({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t'₁ := by
      rw [ht'₁_set]
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact Finset.mem_image.mpr ⟨x.1, hsub (Finset.mem_insert_self x.1 {v₀}), hf_x⟩
      · rw [Finset.mem_singleton.mp hq']
        exact Finset.mem_image.mpr
          ⟨v₀, hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₀)), hf_v₀⟩
    have hsdiff_t'₁ : zhTetFinset t'₁ \ {v₁, v₂} = (zhTetFinset t \ {x.1, v₀}).image ψ := by
      ext q
      rw [ht'₁_set]
      simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨z, hz_t, rfl⟩, hnot⟩
        have hzx : z ≠ x.1 := fun h => hnot (Or.inl (h ▸ hf_x))
        have hzv₀ : z ≠ v₀ := fun h => hnot (Or.inr (h ▸ hf_v₀))
        have hz_not_C₁ : z ∉ C₁ := fun hzC => hzv₀ (hC₁_uniq_t z hz_t hzC).2
        refine ⟨z, ⟨hz_t, fun h => h.elim hzx hzv₀⟩, ?_⟩
        rw [hPsiOut z hz_not_C₁]
        dsimp only [f_t]
        rw [hDifNeg hz_not_C₁]
      · rintro ⟨z, ⟨hz_t, hnot_xv₀⟩, rfl⟩
        have hzx : z ≠ x.1 := fun h => hnot_xv₀ (Or.inl h)
        have hzv₀ : z ≠ v₀ := fun h => hnot_xv₀ (Or.inr h)
        have hz_not_C₁ : z ∉ C₁ := fun hzC => hzv₀ (hC₁_uniq_t z hz_t hzC).2
        have hψf : ψ z = f_t z := by
          rw [hPsiOut z hz_not_C₁]
          dsimp only [f_t]
          rw [hDifNeg hz_not_C₁]
        rw [hψf]
        refine ⟨⟨z, hz_t, rfl⟩, ?_⟩
        rintro (h1 | h2)
        · exact hzx (hf_inj z hz_t x.1 (hsub (Finset.mem_insert_self x.1 {v₀})) (h1.trans hf_x.symm))
        · exact hzv₀ (hf_inj z hz_t v₀
            (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₀))) (h2.trans hf_v₀.symm))
    have hEt1 : E_t_of t = E_from_list [t'₁] := congrArg E_from_list hEmit1
    rw [hEt1]
    dsimp only [E_from_list]
    simp [hsub_t'₁, hsdiff_t'₁]

  have hEmit_ct2 : ∀ t ∈ K.tets, ({x.1, v₀} : Finset (Fin K.n)) ⊆ zhTetFinset t →
      (zhTetFinset t ∩ C₁).card = 2 →
      E_t_of t = [(zhTetFinset t \ {x.1, v₀}).image ψ] := by
    intro t ht hsub hct2
    have hcard4 : (zhTetFinset t).card = 4 := hState.1.2.2.1 t ht
    obtain ⟨_, hinC_pw, hinC_mem, hinC_len, houtC_nd, houtC_mem, hSum4⟩ := hInOutProps t ht
    have hlen_in2 : (inC_of t).length = 2 := hinC_len.trans hct2
    have hlen_out2 : (outC_of t).length = 2 := by omega
    obtain ⟨i₀, i₁, h_in⟩ : ∃ i₀ i₁, inC_of t = [i₀, i₁] := by
      rcases hL : inC_of t with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, tl⟩⟩⟩
      · rw [hL] at hlen_in2; simp at hlen_in2
      · rw [hL] at hlen_in2; simp at hlen_in2
      · exact ⟨i₀, i₁, rfl⟩
      · rw [hL] at hlen_in2; simp at hlen_in2
    obtain ⟨x_a, x_b, h_out⟩ : ∃ x_a x_b, outC_of t = [x_a, x_b] := by
      rcases hL : outC_of t with _ | ⟨x_a, _ | ⟨x_b, _ | ⟨x_c, tl⟩⟩⟩
      · rw [hL] at hlen_out2; simp at hlen_out2
      · rw [hL] at hlen_out2; simp at hlen_out2
      · exact ⟨x_a, x_b, rfl⟩
      · rw [hL] at hlen_out2; simp at hlen_out2
    have hi₀₁ : i₀ < i₁ := by
      rw [h_in] at hinC_pw
      exact (List.pairwise_cons.mp hinC_pw).1 i₁ List.mem_cons_self
    have hi₀₁_ne : i₀ ≠ i₁ := ne_of_lt hi₀₁
    have hx_ab_ne : x_a ≠ x_b := by
      rw [h_out] at houtC_nd
      intro h
      exact (List.nodup_cons.mp houtC_nd).1 (h ▸ List.mem_cons_self)
    have ha_in : a ∈ [i₀, i₁] := by
      rw [← h_in, hinC_mem]
      exact hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₀))
    have hx_out : x ∈ [x_a, x_b] := by
      rw [← h_out, houtC_mem]
      exact hsub (Finset.mem_insert_self x.1 {v₀})
    let b : Fin C₁.card := if a = i₀ then i₁ else i₀
    let x' : {w : Fin K.n // w ∉ C₁} := if x = x_a then x_b else x_a
    have hab_cases : (a = i₀ ∧ b = i₁) ∨ (b = i₀ ∧ a = i₁) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_in
      rcases ha_in with rfl | rfl
      · left; simp [b]
      · right; simp [b, hi₀₁_ne.symm]
    have hb_ne_a : b ≠ a := by
      rcases hab_cases with ⟨rfl, hb⟩ | ⟨hb, rfl⟩
      · rw [hb]; exact hi₀₁_ne.symm
      · rw [hb]; exact hi₀₁_ne
    have hvb_in_t : vOf b ∈ zhTetFinset t := by
      rw [← hinC_mem, h_in]
      rcases hab_cases with ⟨_, hb⟩ | ⟨hb, _⟩ <;> simp [hb]
    have hx'_cases : (x = x_a ∧ x' = x_b) ∨ (x' = x_a ∧ x = x_b) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_out
      rcases hx_out with rfl | rfl
      · left; simp [x']
      · right; simp [x', hx_ab_ne.symm]
    have hx'_ne_x : x' ≠ x := by
      rcases hx'_cases with ⟨rfl, hx'⟩ | ⟨hx', rfl⟩
      · rw [hx']; exact hx_ab_ne.symm
      · rw [hx']; exact hx_ab_ne
    have hx'1_ne_x1 : x'.1 ≠ x.1 := fun h => hx'_ne_x (Subtype.ext h)
    have hx'_in_t : x'.1 ∈ zhTetFinset t := by
      rw [← houtC_mem, h_out]
      rcases hx'_cases with ⟨_, hx'⟩ | ⟨hx', _⟩ <;> simp [hx']
    have ht_set4 : zhTetFinset t = {x.1, x'.1, v₀, vOf b} := by
      have hsub4 : ({x.1, x'.1, v₀, vOf b} : Finset (Fin K.n)) ⊆ zhTetFinset t := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact hsub (Finset.mem_insert_self x.1 {v₀})
        · exact hx'_in_t
        · exact hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₀))
        · exact hvb_in_t
      have hvb_mem_C₁ : vOf b ∈ C₁ := (C₁.equivFin.symm b).2
      have hx1_not : x.1 ∉ ({x'.1, v₀, vOf b} : Finset (Fin K.n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h)
        · exact hx'1_ne_x1 h.symm
        · exact hx_ne_v₀ h
        · exact x.2 (h ▸ hvb_mem_C₁)
      have hx'1_not : x'.1 ∉ ({v₀, vOf b} : Finset (Fin K.n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h)
        · exact x'.2 (h ▸ hv₀_mem)
        · exact x'.2 (h ▸ hvb_mem_C₁)
      have hv₀_ne_vb : v₀ ≠ vOf b := fun h => hb_ne_a (hvOf_inj h).symm
      have hc4 : ({x.1, x'.1, v₀, vOf b} : Finset (Fin K.n)).card = 4 := by
        rw [Finset.card_insert_of_notMem hx1_not, Finset.card_insert_of_notMem hx'1_not,
          Finset.card_pair hv₀_ne_vb]
      exact (Finset.eq_of_subset_of_card_le hsub4 (by rw [hcard4, hc4])).symm
    have hs_K_eq : zhTetFinset t \ {x.1, v₀} = {x'.1, vOf b} := by
      have hvb_mem_C₁ : vOf b ∈ C₁ := (C₁.equivFin.symm b).2
      have hx'1_ne_v₀ : x'.1 ≠ v₀ := fun h => x'.2 (h ▸ hv₀_mem)
      have hvb_ne_x1 : vOf b ≠ x.1 := fun h => x.2 (h ▸ hvb_mem_C₁)
      have hvb_ne_v₀ : vOf b ≠ v₀ := fun h => hb_ne_a (hvOf_inj h)
      rw [ht_set4]
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
        · exact False.elim (hnot (Or.inl rfl))
        · exact Or.inl rfl
        · exact False.elim (hnot (Or.inr rfl))
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), fun h => h.elim hx'1_ne_x1 hx'1_ne_v₀⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), fun h => h.elim hvb_ne_x1 hvb_ne_v₀⟩
    have hab_dir : (a, b) ∈ combDirEdges tris_ori :=
      hEdgeOri t ht hsub b hb_ne_a hvb_in_t
    let ch_ab := fc1tpzChCan tris₂ ι_surf a b
    obtain ⟨h1_ab, hnd_ab, hch0_ab, hch1_ne_u, hpsi_vb, _, hrev_ba⟩ := hCornerChain b hab_dir
    have h1_ab' : 1 < ch_ab.length := h1_ab
    have hs_K_img : (zhTetFinset t \ {x.1, v₀}).image ψ =
        {emb_out x', vMap (ch_ab[1]'h1_ab)} := by
      rw [hs_K_eq, Finset.image_insert, Finset.image_singleton, hPsiOut x'.1 x'.2, hpsi_vb]
    let ch_emit := fc1tpzChCan tris₂ ι_surf i₀ i₁
    have hEmit2 : ∃ w₀ w₁ : {w : Fin K.n // w ∉ C₁},
        ({emb_out w₀, emb_out w₁} : Finset (Fin K'.n)) = {v₁, emb_out x'} ∧
        fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t =
          (List.finRange (ch_emit.length - 1)).map (fun k =>
            let u₀ := ch_emit[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
            let u₁ := ch_emit[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
            (fc1tpzEmbOut C₁ N₂ w₀, fc1tpzEmbOut C₁ N₂ w₁,
             fc1tpzVMap C₁ N₂ u₀, fc1tpzVMap C₁ N₂ u₁)) := by
      have hw_pair_x : ({emb_out x_a, emb_out x_b} : Finset (Fin K'.n)) = {v₁, emb_out x'} := by
        rcases hx'_cases with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
        · rw [← hx1, ← hx2]
        · rw [← hx1, ← hx2]; exact Finset.pair_comm _ _
      by_cases hori : zhTetHasOrientedFace t x_b.1 (vOf i₀) (vOf i₁) = true
      · refine ⟨x_a, x_b, hw_pair_x, ?_⟩
        unfold fc1tpzEmitTet
        dsimp only
        rw [show (letI := Classical.propDecidable
            (List.finRange C₁.card).filter (fun i =>
              decide ((C₁.equivFin.symm i).1 ∈ zhTetFinset t))) = inC_of t from rfl,
          show (letI := Classical.propDecidable
            (List.finRange K.n).filterMap (fun w =>
              if hw : w ∈ zhTetFinset t ∧ w ∉ C₁ then some ⟨w, hw.2⟩ else none)) = outC_of t from rfl,
          h_in, h_out]
        dsimp only
        refine List.map_congr_left fun k _ => ?_
        rw [hItePos hori, hItePos hori]
      · refine ⟨x_b, x_a, (Finset.pair_comm _ _).trans hw_pair_x, ?_⟩
        unfold fc1tpzEmitTet
        dsimp only
        rw [show (letI := Classical.propDecidable
            (List.finRange C₁.card).filter (fun i =>
              decide ((C₁.equivFin.symm i).1 ∈ zhTetFinset t))) = inC_of t from rfl,
          show (letI := Classical.propDecidable
            (List.finRange K.n).filterMap (fun w =>
              if hw : w ∈ zhTetFinset t ∧ w ∉ C₁ then some ⟨w, hw.2⟩ else none)) = outC_of t from rfl,
          h_in, h_out]
        dsimp only
        refine List.map_congr_left fun k _ => ?_
        rw [hIteNeg hori, hIteNeg hori]
    obtain ⟨w₀, w₁, hw_pair, hEmit2_eq⟩ := hEmit2
    let f_seg : Fin (ch_emit.length - 1) →
        Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n := fun k =>
      let u₀ := ch_emit[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
      let u₁ := ch_emit[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
      (emb_out w₀, emb_out w₁, vMap u₀, vMap u₁)
    have hf_seg_set : ∀ k : Fin (ch_emit.length - 1),
        zhTetFinset (f_seg k) =
          {v₁, emb_out x',
           vMap (ch_emit[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
           vMap (ch_emit[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt))} := by
      intro k
      ext q
      have h1 : q ∈ ({emb_out w₀, emb_out w₁} : Finset (Fin K'.n)) ↔
          q ∈ ({v₁, emb_out x'} : Finset (Fin K'.n)) := by rw [hw_pair]
      simp only [f_seg, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
      constructor
      · rintro (hq0 | hq1 | hq2 | hq3)
        · rcases h1.mp (Or.inl hq0) with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rcases h1.mp (Or.inr hq1) with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl hq2))
        · exact Or.inr (Or.inr (Or.inr hq3))
      · rintro (hq0 | hq1 | hq2 | hq3)
        · rcases h1.mpr (Or.inl hq0) with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rcases h1.mpr (Or.inr hq1) with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl hq2))
        · exact Or.inr (Or.inr (Or.inr hq3))
    have hp_seg_iff : ∀ k : Fin (ch_emit.length - 1),
        decide (({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset (f_seg k)) = true ↔
          (ch_emit[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)) = u ∨
           ch_emit[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt) = u) := by
      intro k
      rw [decide_eq_true_eq, hf_seg_set k]
      constructor
      · intro hsub_k
        have hv₂_in : v₂ ∈ ({v₁, emb_out x',
            vMap (ch_emit[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
            vMap (ch_emit[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt))} : Finset (Fin K'.n)) :=
          hsub_k (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv₂_in
        rcases hv₂_in with h | h | h | h
        · exact False.elim (hv₁_ne_v₂ h.symm)
        · exact False.elim (hemb_ne_vMap x' u h.symm)
        · exact Or.inl (hvMap_inj h.symm)
        · exact Or.inr (hvMap_inj h.symm)
      · intro hor q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
        rcases hq with rfl | rfl
        · exact Or.inl rfl
        · rcases hor with h0 | h1
          · exact Or.inr (Or.inr (Or.inl (congrArg vMap h0.symm)))
          · exact Or.inr (Or.inr (Or.inr (congrArg vMap h1.symm)))
    have hsdiff_pair : ∀ (u_other : Fin N₂), u_other ≠ u →
        ({v₁, emb_out x', v₂, vMap u_other} : Finset (Fin K'.n)) \ {v₁, v₂} =
          {emb_out x', vMap u_other} := by
      intro u_other hu_ne
      have hx'_ne_v₁ : emb_out x' ≠ v₁ := fun h => hx'_ne_x (hemb_inj h)
      have hx'_ne_v₂ : emb_out x' ≠ v₂ := hemb_ne_vMap x' u
      have huo_ne_v₁ : vMap u_other ≠ v₁ := (hemb_ne_vMap x u_other).symm
      have huo_ne_v₂ : vMap u_other ≠ v₂ := fun h => hu_ne (hvMap_inj h)
      ext q
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
        · exact False.elim (hnot (Or.inl rfl))
        · exact Or.inl rfl
        · exact False.elim (hnot (Or.inr rfl))
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), fun h => h.elim hx'_ne_v₁ hx'_ne_v₂⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), fun h => h.elim huo_ne_v₁ huo_ne_v₂⟩
    have hEt2 : E_t_of t = E_from_list ((List.finRange (ch_emit.length - 1)).map f_seg) :=
      congrArg E_from_list hEmit2_eq
    rw [hEt2]
    dsimp only [E_from_list]
    rw [List.filter_map, List.map_map]
    rcases hab_cases with ⟨ha_eq, hb_eq⟩ | ⟨hb_eq, ha_eq⟩
    · have hch_eq : ch_emit = ch_ab := by
        dsimp only [ch_emit, ch_ab]
        rw [ha_eq, hb_eq]
      have hk₀_lt : 0 < ch_emit.length - 1 := by rw [hch_eq]; omega
      let k₀ : Fin (ch_emit.length - 1) := ⟨0, hk₀_lt⟩
      have hflt : (List.finRange (ch_emit.length - 1)).filter
          ((fun t' => decide (({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t')) ∘ f_seg) = [k₀] := by
        refine hFinRangeFilterSing k₀ _ (fun k => ?_)
        dsimp only [Function.comp_apply]
        rw [hp_seg_iff k]
        have hnd_emit : ch_emit.Nodup := hch_eq ▸ hnd_ab
        have h0_u : ch_emit[0]'(by rw [hch_eq]; omega) = u := by
          rw [hListEqGet hch_eq 0 (by rw [hch_eq]; omega) (Nat.zero_lt_of_lt h1_ab)]
          exact hch0_ab
        constructor
        · rintro (h0 | h1)
          · apply Fin.ext
            exact (hnd_emit.getElem_inj_iff).mp (h0.trans h0_u.symm)
          · exfalso
            have hidx : k.val + 1 = 0 := (hnd_emit.getElem_inj_iff).mp (h1.trans h0_u.symm)
            omega
        · rintro rfl
          exact Or.inl h0_u
      rw [hflt]
      dsimp only [List.map, Function.comp_apply]
      have h0_eq : ch_emit[0]'(Nat.lt_of_lt_of_le k₀.isLt (Nat.sub_le _ _)) = u := by
        rw [hListEqGet hch_eq 0 _ (Nat.zero_lt_of_lt h1_ab)]
        exact hch0_ab
      have h1_eq : ch_emit[1]'(Nat.add_lt_of_lt_sub k₀.isLt) = ch_ab[1]'h1_ab :=
        hListEqGet hch_eq 1 _ h1_ab
      have hset_k₀ : zhTetFinset (f_seg k₀) = {v₁, emb_out x', v₂, vMap (ch_ab[1]'h1_ab)} := by
        rw [hf_seg_set k₀]
        dsimp only [k₀]
        rw [h0_eq, h1_eq]
      rw [hset_k₀, hsdiff_pair (ch_ab[1]'h1_ab) hch1_ne_u, hs_K_img]
    · have hch_eq : ch_emit = ch_ab.reverse := by
        change fc1tpzChCan tris₂ ι_surf i₀ i₁ = ch_ab.reverse
        rw [← hb_eq, ← ha_eq]
        exact hrev_ba
      have hlen_emit : ch_emit.length = ch_ab.length := by
        rw [hch_eq, List.length_reverse]
      have hnd_emit : ch_emit.Nodup := by
        rw [hch_eq, List.nodup_reverse]
        exact hnd_ab
      have hk₀_lt : ch_emit.length - 2 < ch_emit.length - 1 := by omega
      let k₀ : Fin (ch_emit.length - 1) := ⟨ch_emit.length - 2, hk₀_lt⟩
      have hlast_u : ch_emit[ch_emit.length - 1]'(by omega) = u := by
        rw [hListEqGet hch_eq (ch_emit.length - 1) (by omega)
          (by rw [List.length_reverse]; omega)]
        rw [List.getElem_reverse]
        rw [hIdxEq ch_ab _ 0 _ (Nat.zero_lt_of_lt h1_ab) (by omega)]
        exact hch0_ab
      have hprev_ch1 : ch_emit[ch_emit.length - 2]'(by omega) = ch_ab[1]'h1_ab := by
        rw [hListEqGet hch_eq (ch_emit.length - 2) (by omega)
          (by rw [List.length_reverse]; omega)]
        rw [List.getElem_reverse]
        exact hIdxEq ch_ab _ 1 _ h1_ab (by omega)
      have hflt : (List.finRange (ch_emit.length - 1)).filter
          ((fun t' => decide (({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t')) ∘ f_seg) = [k₀] := by
        refine hFinRangeFilterSing k₀ _ (fun k => ?_)
        dsimp only [Function.comp_apply]
        rw [hp_seg_iff k]
        constructor
        · rintro (h0 | h1)
          · exfalso
            have hidx : k.val = ch_emit.length - 1 :=
              (hnd_emit.getElem_inj_iff).mp (h0.trans hlast_u.symm)
            have hk_lt := k.isLt
            omega
          · apply Fin.ext
            have hidx : k.val + 1 = ch_emit.length - 1 :=
              (hnd_emit.getElem_inj_iff).mp (h1.trans hlast_u.symm)
            dsimp only [k₀]
            omega
        · rintro rfl
          right
          rw [hIdxEq ch_emit (k₀.val + 1) (ch_emit.length - 1) _ (by omega)
            (by dsimp only [k₀]; omega)]
          exact hlast_u
      rw [hflt]
      dsimp only [List.map, Function.comp_apply]
      have hset_k₀ : zhTetFinset (f_seg k₀) = {v₁, emb_out x', v₂, vMap (ch_ab[1]'h1_ab)} := by
        rw [hf_seg_set k₀]
        have hk0_val : ch_emit[k₀.val]'(Nat.lt_of_lt_of_le k₀.isLt (Nat.sub_le _ _)) =
            ch_ab[1]'h1_ab := hprev_ch1
        have hk1_val : ch_emit[k₀.val + 1]'(Nat.add_lt_of_lt_sub k₀.isLt) = u := by
          rw [hIdxEq ch_emit (k₀.val + 1) (ch_emit.length - 1) _ (by omega)
            (by dsimp only [k₀]; omega)]
          exact hlast_u
        rw [hk0_val, hk1_val]
        ext q
        change (q ∈ ({v₁, emb_out x', vMap (ch_ab[1]'h1_ab), v₂} : Finset (Fin K'.n))) ↔
          (q ∈ ({v₁, emb_out x', v₂, vMap (ch_ab[1]'h1_ab)} : Finset (Fin K'.n)))
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => by
            rcases h with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr h))
            · exact Or.inr (Or.inr (Or.inl h)),
          fun h => by
            rcases h with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr h))
            · exact Or.inr (Or.inr (Or.inl h))⟩
      rw [hset_k₀, hsdiff_pair (ch_ab[1]'h1_ab) hch1_ne_u, hs_K_img]

  
  let R' : Fin K'.n → Fin K'.n → Prop := fun q₁ q₂ => ∃ c ∈ lkEdges, q₁ ∈ c ∧ q₂ ∈ c
  have hEmit_ct3 : ∀ t ∈ K.tets, ({x.1, v₀} : Finset (Fin K.n)) ⊆ zhTetFinset t →
      (zhTetFinset t ∩ C₁).card = 3 →
      (∀ y ∈ zhTetFinset t \ {x.1, v₀}, ∃ c ∈ E_t_of t, ψ y ∈ c) ∧
      (∀ q₁ q₂ : Fin K'.n,
        (∃ c₁ ∈ E_t_of t, q₁ ∈ c₁) →
        (∃ c₂ ∈ E_t_of t, q₂ ∈ c₂) →
        Relation.ReflTransGen R' q₁ q₂) := by
    intro t ht hsub hct3
    obtain ⟨_, hinC_pw, hinC_mem, hinC_len, _, houtC_mem, hSum4⟩ := hInOutProps t ht
    have hlen_in3 : (inC_of t).length = 3 := hinC_len.trans hct3
    have hlen_out1 : (outC_of t).length = 1 := by omega
    obtain ⟨i₀, i₁, i₂, h_in⟩ : ∃ i₀ i₁ i₂, inC_of t = [i₀, i₁, i₂] := by
      rcases hL : inC_of t with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | ⟨i₃, tl⟩⟩⟩⟩
      · rw [hL] at hlen_in3; simp at hlen_in3
      · rw [hL] at hlen_in3; simp at hlen_in3
      · rw [hL] at hlen_in3; simp at hlen_in3
      · exact ⟨i₀, i₁, i₂, rfl⟩
      · rw [hL] at hlen_in3; simp at hlen_in3
    have h_out : outC_of t = [x] := by
      have hx_out : x ∈ outC_of t :=
        (houtC_mem x).mpr (hsub (Finset.mem_insert_self x.1 {v₀}))
      rcases hL : outC_of t with _ | ⟨w₀, _ | ⟨w₁, tl⟩⟩
      · rw [hL] at hlen_out1; simp at hlen_out1
      · rw [hL] at hx_out
        rw [List.mem_singleton.mp hx_out]
      · rw [hL] at hlen_out1; simp at hlen_out1
    have h012 : i₀ < i₁ ∧ i₁ < i₂ := by
      rw [h_in] at hinC_pw
      obtain ⟨hi₀, hpw1⟩ := List.pairwise_cons.mp hinC_pw
      exact ⟨hi₀ i₁ List.mem_cons_self, (List.pairwise_cons.mp hpw1).1 i₂ List.mem_cons_self⟩
    have hv_in_t : vOf i₀ ∈ zhTetFinset t ∧ vOf i₁ ∈ zhTetFinset t ∧ vOf i₂ ∈ zhTetFinset t := by
      refine ⟨(hinC_mem i₀).mp ?_, (hinC_mem i₁).mp ?_, (hinC_mem i₂).mp ?_⟩ <;> simp [h_in]
    have hExσ : ∃ σ ∈ tris_ori, dTriFinset σ = {i₀, i₁, i₂} :=
      hFaceOri t ht i₀ i₁ i₂ h012.1 h012.2 hv_in_t.1 hv_in_t.2.1 hv_in_t.2.2
    let p_σ : CombTri C₁.card → Bool :=
      letI := Classical.propDecidable
      fun σ => decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C₁.card)))
    have hp_σ : ∀ σ : CombTri C₁.card, p_σ σ = true ↔ dTriFinset σ = {i₀, i₁, i₂} := by
      intro σ
      dsimp only [p_σ]
      rw [hDecTrue, hInstFin C₁.card]
    have hEmit3 : ∃ σ ∈ tris_ori, dTriFinset σ = {i₀, i₁, i₂} ∧
        ∃ (f_emit_raw : CombTri N₂ →
            Fin (fc1tpzNOut C₁ + N₂) × Fin (fc1tpzNOut C₁ + N₂) ×
            Fin (fc1tpzNOut C₁ + N₂) × Fin (fc1tpzNOut C₁ + N₂))
          (f_emit : CombTri N₂ → Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
          (∀ τ : CombTri N₂,
            zhTetFinset (f_emit τ) = insert v₁ ((dTriFinset τ).image vMap)) ∧
          E_t_of t = E_from_list ((fc1tpPatchTris σ tris₂ ι_surf).map f_emit) ∧
          fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t =
            (fc1tpPatchTris σ tris₂ ι_surf).map f_emit_raw := by
      cases hfind : tris_ori.find? p_σ with
      | none =>
          exfalso
          obtain ⟨σ₀, hσ₀_mem, hσ₀_eq⟩ := hExσ
          have hfalse := (List.find?_eq_none.mp hfind) σ₀ hσ₀_mem
          have htrue := (hp_σ σ₀).mpr hσ₀_eq
          simp [htrue] at hfalse
      | some σ =>
          have hσ_mem : σ ∈ tris_ori := List.mem_of_find?_eq_some hfind
          have hσ_eq : dTriFinset σ = {i₀, i₁, i₂} := (hp_σ σ).mp (List.find?_some hfind)
          refine ⟨σ, hσ_mem, hσ_eq, ?_⟩
          by_cases hori : zhTetHasOrientedFace t (vOf σ.1) (vOf σ.2.1) (vOf σ.2.2) = true
          · let f_raw : CombTri N₂ →
                Fin (fc1tpzNOut C₁ + N₂) × Fin (fc1tpzNOut C₁ + N₂) ×
                Fin (fc1tpzNOut C₁ + N₂) × Fin (fc1tpzNOut C₁ + N₂) :=
              fun τ => (fc1tpzEmbOut C₁ N₂ x, fc1tpzVMap C₁ N₂ τ.1,
                fc1tpzVMap C₁ N₂ τ.2.1, fc1tpzVMap C₁ N₂ τ.2.2)
            let f_K' : CombTri N₂ → Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n :=
              fun τ => (v₁, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
            have hraw_eq : fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t =
                (fc1tpPatchTris σ tris₂ ι_surf).map f_raw := by
              unfold fc1tpzEmitTet
              dsimp only
              rw [show (letI := Classical.propDecidable
                  (List.finRange C₁.card).filter (fun i =>
                    decide ((C₁.equivFin.symm i).1 ∈ zhTetFinset t))) = inC_of t from rfl,
                show (letI := Classical.propDecidable
                  (List.finRange K.n).filterMap (fun w =>
                    if hw : w ∈ zhTetFinset t ∧ w ∉ C₁ then some ⟨w, hw.2⟩ else none)) = outC_of t from rfl,
                h_in, h_out]
              dsimp only
              rw [show (letI := Classical.propDecidable
                  tris_ori.find? (fun σ =>
                    decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C₁.card))))) =
                  tris_ori.find? p_σ from rfl, hfind]
              dsimp only
              exact List.map_congr_left fun τ _ => hItePos hori _ _ _
            refine ⟨f_raw, f_K', fun τ => ?_, congrArg E_from_list hraw_eq, hraw_eq⟩
            simp [f_K', zhTetFinset, dTriFinset, Finset.image_insert]
          · let f_raw : CombTri N₂ →
                Fin (fc1tpzNOut C₁ + N₂) × Fin (fc1tpzNOut C₁ + N₂) ×
                Fin (fc1tpzNOut C₁ + N₂) × Fin (fc1tpzNOut C₁ + N₂) :=
              fun τ => (fc1tpzEmbOut C₁ N₂ x, fc1tpzVMap C₁ N₂ τ.1,
                fc1tpzVMap C₁ N₂ τ.2.2, fc1tpzVMap C₁ N₂ τ.2.1)
            let f_K' : CombTri N₂ → Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n :=
              fun τ => (v₁, vMap τ.1, vMap τ.2.2, vMap τ.2.1)
            have hraw_eq : fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t =
                (fc1tpPatchTris σ tris₂ ι_surf).map f_raw := by
              unfold fc1tpzEmitTet
              dsimp only
              rw [show (letI := Classical.propDecidable
                  (List.finRange C₁.card).filter (fun i =>
                    decide ((C₁.equivFin.symm i).1 ∈ zhTetFinset t))) = inC_of t from rfl,
                show (letI := Classical.propDecidable
                  (List.finRange K.n).filterMap (fun w =>
                    if hw : w ∈ zhTetFinset t ∧ w ∉ C₁ then some ⟨w, hw.2⟩ else none)) = outC_of t from rfl,
                h_in, h_out]
              dsimp only
              rw [show (letI := Classical.propDecidable
                  tris_ori.find? (fun σ =>
                    decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C₁.card))))) =
                  tris_ori.find? p_σ from rfl, hfind]
              dsimp only
              exact List.map_congr_left fun τ _ => hIteNeg hori _ _ _
            refine ⟨f_raw, f_K', fun τ => ?_, congrArg E_from_list hraw_eq, hraw_eq⟩
            ext q
            simp only [f_K', zhTetFinset, dTriFinset, Finset.image_insert, Finset.image_singleton,
              Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => by
                rcases h with h | h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inr h))
                · exact Or.inr (Or.inr (Or.inl h)),
              fun h => by
                rcases h with h | h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inr h))
                · exact Or.inr (Or.inr (Or.inl h))⟩
    obtain ⟨σ, hσ_mem, hσ_eq, _, f_emit, hf_emit_set, hEt_emit3, _⟩ := hEmit3
    let P_σ : List (CombTri N₂) := fc1tpPatchTris σ tris₂ ι_surf
    let P_std : List (Finset (Fin N₂)) := P_σ.map dTriFinset
    let lkP_edges : List (Finset (Fin N₂)) :=
      (P_std.filter (fun g => decide (u ∈ g))).map (fun g => g \ {u})
    let lkP_verts : Finset (Fin N₂) :=
      Finset.univ.filter (fun w : Fin N₂ => ∃ s ∈ lkP_edges, w ∈ s)
    have hEt_eq_lkP : E_t_of t = lkP_edges.map (fun s => s.image vMap) := by
      rw [hEt_emit3]
      dsimp only [E_from_list, lkP_edges, P_std]
      rw [List.filter_map, List.map_map, List.filter_map, List.map_map, List.map_map]
      have hFltEq : P_σ.filter
          ((fun t' => decide (({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t')) ∘ f_emit) =
          P_σ.filter ((fun g => decide (u ∈ g)) ∘ dTriFinset) := by
        refine List.filter_congr fun τ _ => ?_
        dsimp only [Function.comp_apply]
        rw [hf_emit_set τ]
        have hiff : ({v₁, v₂} : Finset (Fin K'.n)) ⊆ insert v₁ ((dTriFinset τ).image vMap) ↔
            u ∈ dTriFinset τ := by
          constructor
          · intro hsub_τ
            have hv₂_in : v₂ ∈ insert v₁ ((dTriFinset τ).image vMap) :=
              hsub_τ (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂))
            rcases Finset.mem_insert.mp hv₂_in with hv₂_v₁ | hv₂_img
            · exact False.elim (hv₁_ne_v₂ hv₂_v₁.symm)
            · rcases Finset.mem_image.mp hv₂_img with ⟨u', hu'_τ, hu'_eq⟩
              rwa [hvMap_inj hu'_eq] at hu'_τ
          · intro hu_τ q hq
            rcases Finset.mem_insert.mp hq with rfl | hq'
            · exact Finset.mem_insert_self v₁ _
            · rw [Finset.mem_singleton.mp hq']
              exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem vMap hu_τ)
        simp [hiff]
      rw [hFltEq]
      refine List.map_congr_left fun τ _ => ?_
      dsimp only [Function.comp_apply]
      rw [hf_emit_set τ]
      ext q
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | ⟨u', hu'_τ, rfl⟩, hnot⟩
        · exact False.elim (hnot (Or.inl rfl))
        · refine ⟨u', ⟨hu'_τ, fun hu'u => hnot (Or.inr (congrArg vMap hu'u))⟩, rfl⟩
      · rintro ⟨u', ⟨hu'_τ, hu'_ne⟩, rfl⟩
        refine ⟨Or.inr ⟨u', hu'_τ, rfl⟩, ?_⟩
        rintro (h1 | h2)
        · exact hemb_ne_vMap x u' h1.symm
        · exact hu'_ne (hvMap_inj h2)
    constructor
    · intro y hy_sK
      obtain ⟨hy_t, hy_not_xv₀⟩ := Finset.mem_sdiff.mp hy_sK
      have hy_ne_x : y ≠ x.1 := fun h => hy_not_xv₀ (Finset.mem_insert.mpr (Or.inl h))
      have hy_ne_v₀ : y ≠ v₀ := fun h => hy_not_xv₀ (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
      have hy_C₁ : y ∈ C₁ := by
        by_contra hy_not
        have hy_out : (⟨y, hy_not⟩ : {w : Fin K.n // w ∉ C₁}) ∈ outC_of t :=
          (houtC_mem ⟨y, hy_not⟩).mpr hy_t
        rw [h_out] at hy_out
        exact hy_ne_x (congrArg Subtype.val (List.mem_singleton.mp hy_out))
      let b : Fin C₁.card := C₁.equivFin ⟨y, hy_C₁⟩
      have hvb_eq : vOf b = y := hvOf_equiv y hy_C₁
      have hvb_t : vOf b ∈ zhTetFinset t := hvb_eq.symm ▸ hy_t
      have hb_ne_a : b ≠ a := fun h => hy_ne_v₀ (hvb_eq.symm.trans (congrArg vOf h))
      have ha_σ : a ∈ dTriFinset σ := by
        have ha_inC : a ∈ inC_of t :=
          (hinC_mem a).mpr (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₀)))
        rw [h_in] at ha_inC
        rw [hσ_eq]
        simpa using ha_inC
      have hb_σ : b ∈ dTriFinset σ := by
        have hb_inC : b ∈ inC_of t := (hinC_mem b).mpr hvb_t
        rw [h_in] at hb_inC
        rw [hσ_eq]
        simpa using hb_inC
      have hab_dir : (a, b) ∈ combDirEdges tris_ori := hEdgeOri t ht hsub b hb_ne_a hvb_t
      let ch_ab := fc1tpzChCan tris₂ ι_surf a b
      obtain ⟨h1_ab, hnd_ab, hch0_ab, hch1_ne_u, hpsi_vb, hba_dir, hrev_ba⟩ :=
        hCornerChain b hab_dir
      have h1_ab' : 1 < ch_ab.length := h1_ab
      have hEx_τ : ∃ τ ∈ P_σ, ({u, ch_ab[1]'h1_ab} : Finset (Fin N₂)) ⊆ dTriFinset τ := by
        rcases hTriPairDir σ a b ha_σ hb_σ hb_ne_a.symm with hab_in_σ | hba_in_σ
        · obtain ⟨hlen_ab, _, _, _, hmono_ab, hiff_ab⟩ := hChSpec a b hab_dir
          obtain ⟨τ, ⟨hτ_P, hτ_sub, _⟩, _⟩ :=
            ((hPatch.2.2 a b hab_dir ch_ab hlen_ab hnd_ab hmono_ab hiff_ab).2
              σ hσ_mem hab_in_σ).1 0 h1_ab
          refine ⟨τ, hτ_P, ?_⟩
          have hch0_ab' : ch_ab[0]'(Nat.zero_lt_of_lt h1_ab) = u := hch0_ab
          change ({ch_ab[0]'(Nat.zero_lt_of_lt h1_ab), ch_ab[1]'h1_ab} : Finset (Fin N₂)) ⊆
            dTriFinset τ at hτ_sub
          rwa [hch0_ab'] at hτ_sub
        · let ch_ba := fc1tpzChCan tris₂ ι_surf b a
          obtain ⟨hlen_ba, hnd_ba, _, _, hmono_ba, hiff_ba⟩ := hChSpec b a hba_dir
          have hlen_ba' : 2 ≤ ch_ba.length := hlen_ba
          have hrev_ba' : ch_ba = ch_ab.reverse := hrev_ba
          have hlen_eq : ch_ba.length = ch_ab.length := by rw [hrev_ba', List.length_reverse]
          have hk_ba : (ch_ba.length - 2) + 1 < ch_ba.length := by omega
          obtain ⟨τ, ⟨hτ_P, hτ_sub, _⟩, _⟩ :=
            ((hPatch.2.2 b a hba_dir ch_ba hlen_ba hnd_ba hmono_ba hiff_ba).2
              σ hσ_mem hba_in_σ).1 (ch_ba.length - 2) hk_ba
          have hba_prev : ch_ba[ch_ba.length - 2]'(Nat.lt_of_succ_lt hk_ba) = ch_ab[1]'h1_ab := by
            rw [hListEqGet hrev_ba' (ch_ba.length - 2) _ (by rw [List.length_reverse]; omega)]
            rw [List.getElem_reverse]
            exact hIdxEq ch_ab _ 1 _ h1_ab (by omega)
          have hba_last : ch_ba[(ch_ba.length - 2) + 1]'hk_ba = u := by
            rw [hListEqGet hrev_ba' ((ch_ba.length - 2) + 1) _ (by rw [List.length_reverse]; omega)]
            rw [List.getElem_reverse]
            rw [hIdxEq ch_ab _ 0 _ (Nat.zero_lt_of_lt h1_ab) (by omega)]
            exact hch0_ab
          refine ⟨τ, hτ_P, ?_⟩
          change ({ch_ba[ch_ba.length - 2]'(Nat.lt_of_succ_lt hk_ba),
            ch_ba[(ch_ba.length - 2) + 1]'hk_ba} : Finset (Fin N₂)) ⊆ dTriFinset τ at hτ_sub
          rw [hba_prev, hba_last, Finset.pair_comm] at hτ_sub
          exact hτ_sub
      obtain ⟨τ, hτ_P, hτ_sub⟩ := hEx_τ
      have hu_τ : u ∈ dTriFinset τ :=
        hτ_sub (Finset.mem_insert_self u {ch_ab[1]'h1_ab})
      have hch1_τ : ch_ab[1]'h1_ab ∈ dTriFinset τ :=
        hτ_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      let s_b : Finset (Fin N₂) := dTriFinset τ \ {u}
      have hs_b_mem : s_b ∈ lkP_edges :=
        List.mem_map.mpr ⟨dTriFinset τ,
          List.mem_filter.mpr ⟨List.mem_map_of_mem hτ_P, decide_eq_true hu_τ⟩, rfl⟩
      have hch1_sb : ch_ab[1]'h1_ab ∈ s_b :=
        Finset.mem_sdiff.mpr ⟨hch1_τ, fun h => hch1_ne_u (Finset.mem_singleton.mp h)⟩
      refine ⟨s_b.image vMap, ?_, ?_⟩
      · rw [hEt_eq_lkP]
        exact List.mem_map_of_mem hs_b_mem
      · rw [← hvb_eq, hpsi_vb]
        exact Finset.mem_image_of_mem vMap hch1_sb
    · intro q₁ q₂ hq₁ hq₂
      rcases hq₁ with ⟨c₁, hc₁, hq₁_c₁⟩
      rcases hq₂ with ⟨c₂, hc₂, hq₂_c₂⟩
      rw [hEt_eq_lkP] at hc₁ hc₂
      rcases List.mem_map.mp hc₁ with ⟨s₁, hs₁, rfl⟩
      rcases List.mem_map.mp hc₂ with ⟨s₂, hs₂, rfl⟩
      rcases Finset.mem_image.mp hq₁_c₁ with ⟨w₁, hw₁_s₁, rfl⟩
      rcases Finset.mem_image.mp hq₂_c₂ with ⟨w₂, hw₂_s₂, rfl⟩
      have hw₁_V : w₁ ∈ lkP_verts :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ w₁, s₁, hs₁, hw₁_s₁⟩
      have hw₂_V : w₂ ∈ lkP_verts :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ w₂, s₂, hs₂, hw₂_s₂⟩
      rcases List.mem_map.mp hs₁ with ⟨g₁, hg₁_flt, _⟩
      obtain ⟨hg₁_P, hu_g₁_dec⟩ := List.mem_filter.mp hg₁_flt
      have hu_surf : u ∈ surf2Verts N₂ P_std :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, g₁, hg₁_P, of_decide_eq_true hu_g₁_dec⟩
      have hDisk : IsCombDisk2 N₂ P_std := (hPatch.2.1 σ hσ_mem).2.1
      have hConnP : IsSimpleGraphConn lkP_verts lkP_edges :=
        (hDisk.2.2.2.2.1 u hu_surf).1
      have hw_walk := hConnP.2 w₁ hw₁_V w₂ hw₂_V
      refine Relation.ReflTransGen.head_induction_on hw_walk Relation.ReflTransGen.refl ?_
      intro z₁ z₂ hstep _ ih
      rcases hstep with ⟨s, hs, hz₁_s, hz₂_s⟩
      have hc_Et : s.image vMap ∈ E_t_of t := by
        rw [hEt_eq_lkP]
        exact List.mem_map_of_mem hs
      have hc_lk : s.image vMap ∈ lkEdges := hEt_sub_lkEdges t ht (s.image vMap) hc_Et
      exact Relation.ReflTransGen.head
        ⟨s.image vMap, hc_lk, Finset.mem_image_of_mem vMap hz₁_s,
          Finset.mem_image_of_mem vMap hz₂_s⟩ ih

  
  have hPerTet : ∀ t ∈ K.tets, ({x.1, v₀} : Finset (Fin K.n)) ⊆ zhTetFinset t →
      let s_K := zhTetFinset t \ {x.1, v₀}
      (∀ y ∈ s_K, ψ y ∈ lkVerts) ∧
      (∀ y₁ ∈ s_K, ∀ y₂ ∈ s_K, Relation.ReflTransGen R' (ψ y₁) (ψ y₂)) ∧
      (∀ c ∈ E_t_of t, ∀ q ∈ c, ∃ y ∈ VK, Relation.ReflTransGen R' q (ψ y)) := by
    intro t ht hsub s_K
    obtain ⟨hsK_card2, hct_ge1, hct_le3⟩ := hTetBounds t ht hsub
    have hsK_card2' : s_K.card = 2 := hsK_card2
    have hsK_in_lkK : s_K ∈ lkK :=
      List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hsub⟩, rfl⟩
    have hsK_sub_VK : s_K ⊆ VK := fun y hy =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, s_K, hsK_in_lkK, hy⟩
    have hct_cases : (zhTetFinset t ∩ C₁).card = 1 ∨
        (zhTetFinset t ∩ C₁).card = 2 ∨
        (zhTetFinset t ∩ C₁).card = 3 := by omega
    rcases hct_cases with h1 | h2 | h3
    · have hEt : E_t_of t = [s_K.image ψ] := hEmit_ct1 t ht hsub h1
      have hc_lk : s_K.image ψ ∈ lkEdges :=
        hEt_sub_lkEdges t ht (s_K.image ψ) (by rw [hEt]; exact List.mem_cons_self)
      refine ⟨?_, ?_, ?_⟩
      · intro y hy
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ (ψ y), s_K.image ψ, hc_lk, Finset.mem_image_of_mem ψ hy⟩
      · intro y₁ hy₁ y₂ hy₂
        exact Relation.ReflTransGen.single
          ⟨s_K.image ψ, hc_lk, Finset.mem_image_of_mem ψ hy₁, Finset.mem_image_of_mem ψ hy₂⟩
      · intro c hc q hq
        rw [hEt, List.mem_singleton] at hc
        rw [hc] at hq
        rcases Finset.mem_image.mp hq with ⟨y, hy, rfl⟩
        exact ⟨y, hsK_sub_VK hy, Relation.ReflTransGen.refl⟩
    · have hEt : E_t_of t = [s_K.image ψ] := hEmit_ct2 t ht hsub h2
      have hc_lk : s_K.image ψ ∈ lkEdges :=
        hEt_sub_lkEdges t ht (s_K.image ψ) (by rw [hEt]; exact List.mem_cons_self)
      refine ⟨?_, ?_, ?_⟩
      · intro y hy
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ (ψ y), s_K.image ψ, hc_lk, Finset.mem_image_of_mem ψ hy⟩
      · intro y₁ hy₁ y₂ hy₂
        exact Relation.ReflTransGen.single
          ⟨s_K.image ψ, hc_lk, Finset.mem_image_of_mem ψ hy₁, Finset.mem_image_of_mem ψ hy₂⟩
      · intro c hc q hq
        rw [hEt, List.mem_singleton] at hc
        rw [hc] at hq
        rcases Finset.mem_image.mp hq with ⟨y, hy, rfl⟩
        exact ⟨y, hsK_sub_VK hy, Relation.ReflTransGen.refl⟩
    · obtain ⟨hMem3, hFan3⟩ := hEmit_ct3 t ht hsub h3
      refine ⟨?_, ?_, ?_⟩
      · intro y hy
        obtain ⟨c, hc_Et, hψ_c⟩ := hMem3 y hy
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ (ψ y), c, hEt_sub_lkEdges t ht c hc_Et, hψ_c⟩
      · intro y₁ hy₁ y₂ hy₂
        exact hFan3 (ψ y₁) (ψ y₂) (hMem3 y₁ hy₁) (hMem3 y₂ hy₂)
      · intro c hc q hq
        have hsK_ne : s_K.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨y₀, hy₀⟩ := hsK_ne
        exact ⟨y₀, hsK_sub_VK hy₀, hFan3 q (ψ y₀) ⟨c, hc, hq⟩ (hMem3 y₀ hy₀)⟩

  have hSymmR' : ∀ {q₁ q₂ : Fin K'.n},
      Relation.ReflTransGen R' q₁ q₂ → Relation.ReflTransGen R' q₂ q₁ := by
    intro q₁ q₂ hwalk
    refine Relation.ReflTransGen.head_induction_on hwalk Relation.ReflTransGen.refl ?_
    intro z₁ z₂ hstep _ ih
    rcases hstep with ⟨c, hc, hz₁, hz₂⟩
    exact ih.tail ⟨c, hc, hz₂, hz₁⟩

  have hPushWalkK : ∀ {y₁ y₂ : Fin K.n},
      Relation.ReflTransGen (fun z₁ z₂ => ∃ s ∈ lkK, z₁ ∈ s ∧ z₂ ∈ s) y₁ y₂ →
      Relation.ReflTransGen R' (ψ y₁) (ψ y₂) := by
    intro y₁ y₂ hwalk
    refine Relation.ReflTransGen.head_induction_on hwalk Relation.ReflTransGen.refl ?_
    intro z₁ z₂ hstep _ ih
    rcases hstep with ⟨s, hs, hz₁, hz₂⟩
    rcases List.mem_map.mp hs with ⟨t, ht_flt, rfl⟩
    obtain ⟨ht, hsub_dec⟩ := List.mem_filter.mp ht_flt
    have hseg := (hPerTet t ht (of_decide_eq_true hsub_dec)).2.1 z₁ hz₁ z₂ hz₂
    exact hseg.trans ih

  refine ⟨?_, ?_⟩
  · obtain ⟨y_star, hy_star⟩ := hVK_conn.1
    obtain ⟨s, hs, hy_s⟩ := (Finset.mem_filter.mp hy_star).2
    rcases List.mem_map.mp hs with ⟨t, ht_flt, rfl⟩
    obtain ⟨ht, hsub_dec⟩ := List.mem_filter.mp ht_flt
    exact ⟨ψ y_star, (hPerTet t ht (of_decide_eq_true hsub_dec)).1 y_star hy_s⟩
  · intro q₁ hq₁ q₂ hq₂
    obtain ⟨s'₁, hs'₁, hq₁_s⟩ := (Finset.mem_filter.mp hq₁).2
    obtain ⟨s'₂, hs'₂, hq₂_s⟩ := (Finset.mem_filter.mp hq₂).2
    obtain ⟨t₁, ht₁, hsub₁, hs'₁_Et⟩ := hParentEdge s'₁ hs'₁
    obtain ⟨t₂, ht₂, hsub₂, hs'₂_Et⟩ := hParentEdge s'₂ hs'₂
    obtain ⟨y₁, hy₁_VK, hw₁⟩ := (hPerTet t₁ ht₁ hsub₁).2.2 s'₁ hs'₁_Et q₁ hq₁_s
    obtain ⟨y₂, hy₂_VK, hw₂⟩ := (hPerTet t₂ ht₂ hsub₂).2.2 s'₂ hs'₂_Et q₂ hq₂_s
    have hw_mid : Relation.ReflTransGen R' (ψ y₁) (ψ y₂) :=
      hPushWalkK (hVK_conn.2 y₁ hy₁_VK y₂ hy₂_VK)
    exact hw₁.trans (hw_mid.trans (hSymmR' hw₂))


theorem fc1tpzv_int_edge_link_conn : ∀ (W₁₁ : ZHCombMan3)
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
       ∀ v₁ v₂ : Fin K'.n,
         v₁ ≠ v₂ →
         (∃ t' ∈ K'.tets, ({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t') →
         (∀ f' : Finset (Fin K'.n), K'.isBdryFace f' → ¬ (({v₁, v₂} : Finset (Fin K'.n)) ⊆ f')) →
         (let lkEdges := (K'.tets.filter (fun t' =>
            decide (({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t'))).map
            (fun t' => zhTetFinset t' \ {v₁, v₂})
          let lkVerts := Finset.univ.filter (fun q : Fin K'.n => ∃ s ∈ lkEdges, q ∈ s)
          IsSimpleGraphConn lkVerts lkEdges)) :=
by
  intro W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop C₁ tris_ori N₂ tris₂ ι_surf
    hState hSel hRef hPatch hCarr hBase
  let K' : ZHCombMan3 := fc1tpzMan K C₁ tris_ori N₂ tris₂ ι_surf
  let lkEOf : Finset (Fin K'.n) → List (Finset (Fin K'.n)) := fun S =>
    (K'.tets.filter (fun t' => decide (S ⊆ zhTetFinset t'))).map (fun t' => zhTetFinset t' \ S)
  let lkVOf : Finset (Fin K'.n) → Finset (Fin K'.n) := fun S =>
    Finset.univ.filter (fun q : Fin K'.n => ∃ s ∈ lkEOf S, q ∈ s)
  have hSplitVert : ∀ v : Fin K'.n,
      (∃ x : {w : Fin K.n // w ∉ C₁}, v = fc1tpzEmbOut C₁ N₂ x) ∨
      (∃ u : Fin N₂, v = fc1tpzVMap C₁ N₂ u) := by
    intro v
    by_cases hv : v.val < fc1tpzNOut C₁
    · left
      let j : Fin (fc1tpzOutFinset C₁).card := ⟨v.val, hv⟩
      let y := (fc1tpzOutFinset C₁).equivFin.symm j
      have hy_not : y.1 ∉ C₁ := (Finset.mem_sdiff.mp y.2).2
      let x : {w : Fin K.n // w ∉ C₁} := ⟨y.1, hy_not⟩
      refine ⟨x, ?_⟩
      apply Fin.ext
      have hx_eq :
          (⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩ :
            ↥(fc1tpzOutFinset C₁)) = y := Subtype.ext rfl
      have hj_eq : (fc1tpzOutFinset C₁).equivFin y = j :=
        (fc1tpzOutFinset C₁).equivFin.apply_symm_apply j
      change v.val = (Fin.castAdd N₂ ((fc1tpzOutFinset C₁).equivFin
        ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩)).val
      rw [hx_eq, hj_eq, Fin.val_castAdd]
    · right
      have hv_lt : v.val < fc1tpzNOut C₁ + N₂ := v.isLt
      let u : Fin N₂ := ⟨v.val - fc1tpzNOut C₁, by omega⟩
      refine ⟨u, ?_⟩
      apply Fin.ext
      change v.val = (Fin.natAdd (fc1tpzNOut C₁) u).val
      rw [Fin.val_natAdd]
      dsimp only [u]
      omega
  have hMixed : ∀ (x : {w : Fin K.n // w ∉ C₁}) (u : Fin N₂),
      (∃ t' ∈ K'.tets,
        ({fc1tpzEmbOut C₁ N₂ x, fc1tpzVMap C₁ N₂ u} : Finset (Fin K'.n)) ⊆ zhTetFinset t') →
      IsSimpleGraphConn (lkVOf {fc1tpzEmbOut C₁ N₂ x, fc1tpzVMap C₁ N₂ u})
        (lkEOf {fc1tpzEmbOut C₁ N₂ x, fc1tpzVMap C₁ N₂ u}) := by
    intro x u hEx
    by_cases hCorner : ∃ a : Fin C₁.card, ι_surf (Pi.single u 1) = Pi.single a 1
    · rcases hCorner with ⟨a, ha⟩
      exact fc1tpzve_mixed_corner_edge_link_conn W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop
        C₁ tris_ori N₂ tris₂ ι_surf hState hSel hRef hPatch hCarr x u a ha hEx
    · exact fc1tpzve_mixed_noncorner_edge_link_conn W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop
        C₁ tris_ori N₂ tris₂ ι_surf hState hSel hRef hPatch hCarr x u hCorner hEx
  dsimp only
  intro v₁ v₂
  rcases hSplitVert v₁ with ⟨x₁, rfl⟩ | ⟨u₁, rfl⟩ <;>
    rcases hSplitVert v₂ with ⟨x₂, rfl⟩ | ⟨u₂, rfl⟩
  · intro hv_ne hEx hNoBdry
    have hx_ne : x₁ ≠ x₂ := fun h => hv_ne (congrArg (fc1tpzEmbOut C₁ N₂) h)
    exact fc1tpzve_outside_edge_link_conn W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop
      C₁ tris_ori N₂ tris₂ ι_surf hState hSel hRef hCarr hBase x₁ x₂ hx_ne hEx hNoBdry
  · intro _ hEx _
    exact hMixed x₁ u₂ hEx
  · intro _ hEx _
    have hPair :
        ({fc1tpzVMap C₁ N₂ u₁, fc1tpzEmbOut C₁ N₂ x₂} : Finset (Fin K'.n)) =
          {fc1tpzEmbOut C₁ N₂ x₂, fc1tpzVMap C₁ N₂ u₁} :=
      Finset.pair_comm _ _
    have hEx' : ∃ t' ∈ K'.tets,
        ({fc1tpzEmbOut C₁ N₂ x₂, fc1tpzVMap C₁ N₂ u₁} : Finset (Fin K'.n)) ⊆ zhTetFinset t' := by
      rcases hEx with ⟨t', ht', hsub⟩
      exact ⟨t', ht', hPair ▸ hsub⟩
    change IsSimpleGraphConn
      (lkVOf {fc1tpzVMap C₁ N₂ u₁, fc1tpzEmbOut C₁ N₂ x₂})
      (lkEOf {fc1tpzVMap C₁ N₂ u₁, fc1tpzEmbOut C₁ N₂ x₂})
    rw [hPair]
    exact hMixed x₂ u₁ hEx'
  · intro hv_ne hEx _
    have hu_ne : u₁ ≠ u₂ := fun h => hv_ne (congrArg (fc1tpzVMap C₁ N₂) h)
    exact fc1tpzve_torus_edge_link_conn W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop
      C₁ tris_ori N₂ tris₂ ι_surf hState hSel hRef hPatch hCarr u₁ u₂ hu_ne hEx

