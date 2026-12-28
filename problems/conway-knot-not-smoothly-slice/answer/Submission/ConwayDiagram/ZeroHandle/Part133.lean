import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part132

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2epzle_ann_edge_link_conn : ∀ (K₁ : ZHCombMan3)
      (C_ann : Finset (Fin K₁.n))
      (tris_ann : List (CombTri C_ann.card))
      (cyc_m cyc_p : List (Fin C_ann.card))
      (z_m : Fin (cyc_m.length + 1) → ℝ)
      (z_p : Fin (cyc_p.length + 1) → ℝ)
      (N₂ : ℕ)
      (tris₂ : List (CombTri N₂))
      (cyc₂_m cyc₂_p : List (Fin N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C_ann.card → ℝ))
      (pFund : Fin N₂ → ℝ × ℝ),
      (∀ t₁ ∈ K₁.tets, (zhTetFinset t₁).card = 4) →
      (∀ t₁ ∈ K₁.tets, ¬ (zhTetFinset t₁ ⊆ C_ann)) →
      (∀ w₁ w₂ : Fin K₁.n, w₁ ≠ w₂ →
        (∃ t₁ ∈ K₁.tets, ({w₁, w₂} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁) →
        let lkE₁ := (K₁.tets.filter (fun t₁ =>
          decide (({w₁, w₂} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁))).map
          (fun t₁ => zhTetFinset t₁ \ {w₁, w₂})
        let lkV₁ := Finset.univ.filter (fun z : Fin K₁.n => ∃ s ∈ lkE₁, z ∈ s)
        IsSimpleGraphConn lkV₁ lkE₁) →
      IsCut2EOriAnnulus2 C_ann.card tris_ann cyc_m cyc_p →
      (∀ t₁ ∈ K₁.tets, ∀ a b : Fin C_ann.card, a ≠ b →
        ({(C_ann.equivFin.symm a).1, (C_ann.equivFin.symm b).1} : Finset (Fin K₁.n)) ⊆
          zhTetFinset t₁ →
        (a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) →
      (∀ t₁ ∈ K₁.tets, ∀ s : Finset (Fin C_ann.card), s.card = 3 →
        s.image (fun i => (C_ann.equivFin.symm i).1) ⊆ zhTetFinset t₁ →
        ∃ σ ∈ tris_ann, dTriFinset σ = s) →
      (∀ σ ∈ tris_ann, ∃ t₁ ∈ K₁.tets,
        (dTriFinset σ).image (fun i => (C_ann.equivFin.symm i).1) ⊆ zhTetFinset t₁) →
      IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund →
      IsCut2EPAnnulusPatchSpec tris_ann cyc_m cyc_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      (let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
       ∀ t' ∈ K'.tets, ∃ t₁ ∈ K₁.tets,
         t' ∈ cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ ∧
         ∀ u : Fin N₂,
           fc1tpzVMap C_ann N₂ u ∈ zhTetFinset t' →
           ∀ i : Fin C_ann.card, 0 < ι_surf (Pi.single u 1) i →
             (C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁) →
      (let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
       ∀ u₁ u₂ : Fin N₂,
         u₁ ≠ u₂ →
         let v₁ : Fin K'.n := fc1tpzVMap C_ann N₂ u₁
         let v₂ : Fin K'.n := fc1tpzVMap C_ann N₂ u₂
         (∃ t' ∈ K'.tets, ({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t') →
         (let lkEdges := (K'.tets.filter (fun t' =>
            decide (({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t'))).map
            (fun t' => zhTetFinset t' \ {v₁, v₂})
          let lkVerts := Finset.univ.filter (fun q : Fin K'.n => ∃ s ∈ lkEdges, q ∈ s)
          IsSimpleGraphConn lkVerts lkEdges)) :=
by
  intro K₁ C_ann tris_ann cyc_m cyc_p z_m z_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
    hCard4_K1 hNotSubC hEdgeK₁ hAnn1 hCoarseEdge hCoarseTri hCoarseWing
    hRef hPatch hParentVMap
  dsimp only
  intro u₁ u₂ hu_ne hEx

  let N' : ℕ := fc1tpzNOut C_ann + N₂
  let emb_out : {w : Fin K₁.n // w ∉ C_ann} → Fin N' := fc1tpzEmbOut C_ann N₂
  let vMap : Fin N₂ → Fin N' := fc1tpzVMap C_ann N₂
  let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
  let v₁₀ : Fin N' := vMap u₁
  let v₂₀ : Fin N' := vMap u₂
  let e_u : Finset (Fin N₂) := {u₁, u₂}
  let tets' : List (Fin N' × Fin N' × Fin N' × Fin N') :=
    K₁.tets.flatMap (cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf)
  let lkEdges₀ : List (Finset (Fin N')) :=
    (tets'.filter (fun t' => decide (({v₁₀, v₂₀} : Finset (Fin N')) ⊆ zhTetFinset t'))).map
      (fun t' => zhTetFinset t' \ {v₁₀, v₂₀})
  let lkVerts₀ : Finset (Fin N') :=
    Finset.univ.filter (fun q : Fin N' => ∃ s ∈ lkEdges₀, q ∈ s)
  have hEx₀ : ∃ t' ∈ tets', ({v₁₀, v₂₀} : Finset (Fin N')) ⊆ zhTetFinset t' := hEx
  have hParentVMap₀ : ∀ t' ∈ tets', ∃ t₁ ∈ K₁.tets,
      t' ∈ cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ ∧
      ∀ u : Fin N₂,
        vMap u ∈ zhTetFinset t' →
        ∀ i : Fin C_ann.card, 0 < ι_surf (Pi.single u 1) i →
          vAnn i ∈ zhTetFinset t₁ := hParentVMap

  
  have hAnn1_nodup : (tris_ann.map dTriFinset).Nodup := hAnn1.2.2.1
  have hAnn1_dist : ∀ σ ∈ tris_ann, σ.1 ≠ σ.2.1 ∧ σ.2.1 ≠ σ.2.2 ∧ σ.2.2 ≠ σ.1 :=
    hAnn1.2.2.2.1
  clear hAnn1

  have hTris2_dist : ∀ τ ∈ tris₂, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1 :=
    hRef.1.2.2.2.1
  have hCornerEx : ∀ i : Fin C_ann.card, ∃! u : Fin N₂, ι_surf (Pi.single u 1) = Pi.single i 1 :=
    hRef.2.2.2.1
  have hChainEx := hRef.2.2.2.2.2.1
  clear hRef z_m z_p pFund

  have hPatchOwner := hPatch.1
  have hPatchDisk := hPatch.2.1
  have hPatchChain := hPatch.2.2.1
  clear hPatch cyc_m cyc_p cyc₂_m cyc₂_p hParentVMap hEx

  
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
  have hTet4Union : ∀ (p₀ p₁ p₂ p₃ : Fin N'),
      zhTetFinset (p₀, p₁, p₂, p₃) = ({p₀, p₁} : Finset (Fin N')) ∪ {p₂, p₃} := by
    intro p₀ p₁ p₂ p₃
    ext z
    simp only [zhTetFinset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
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
  have hTriCard3 : ∀ {M : ℕ} (p : CombTri M),
      (p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.2.2 ≠ p.1) → (dTriFinset p).card = 3 := by
    intro M p hp
    have hnot : p.1 ∉ ({p.2.1, p.2.2} : Finset (Fin M)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact hp.1 h
      · exact hp.2.2 h.symm
    change (insert p.1 ({p.2.1, p.2.2} : Finset (Fin M))).card = 3
    rw [Finset.card_insert_of_notMem hnot, Finset.card_pair hp.2.1]

  
  have hInj_vMap : Function.Injective vMap := by
    intro x₁ x₂ h
    have hv : fc1tpzNOut C_ann + x₁.val = fc1tpzNOut C_ann + x₂.val := congrArg Fin.val h
    exact Fin.ext (by omega)
  have hv_ne : v₁₀ ≠ v₂₀ := fun h => hu_ne (hInj_vMap h)
  have he_u_card : e_u.card = 2 := Finset.card_pair hu_ne
  have hInj_vAnn : Function.Injective vAnn :=
    fun _ _ h => C_ann.equivFin.symm.injective (Subtype.ext h)
  have hNe_emb_vMap : ∀ (y : {w : Fin K₁.n // w ∉ C_ann}) (u : Fin N₂), emb_out y ≠ vMap u := by
    intro y u h
    let s : ↥(fc1tpzOutFinset C_ann) :=
      ⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y.1, y.2⟩⟩
    have hlt : (emb_out y).val < fc1tpzNOut C_ann := ((fc1tpzOutFinset C_ann).equivFin s).isLt
    have hge : (vMap u).val = fc1tpzNOut C_ann + u.val := rfl
    have heq : (emb_out y).val = (vMap u).val := congrArg Fin.val h
    omega

  let cornerOf : Fin C_ann.card → Fin N₂ := fun i => Classical.choose (hCornerEx i)
  have hCorner_spec : ∀ i : Fin C_ann.card, ι_surf (Pi.single (cornerOf i) 1) = Pi.single i 1 :=
    fun i => (Classical.choose_spec (hCornerEx i)).1
  have hCorner_uniq : ∀ (i : Fin C_ann.card) (u : Fin N₂),
      ι_surf (Pi.single u 1) = Pi.single i 1 → u = cornerOf i :=
    fun i u hu => (Classical.choose_spec (hCornerEx i)).2 u hu

  let mapV : Fin K₁.n → Fin N' := fun z =>
    if hz : z ∈ C_ann then vMap (cornerOf (C_ann.equivFin ⟨z, hz⟩))
    else emb_out ⟨z, hz⟩
  have hMapVOpt_eq : ∀ z : Fin K₁.n, fc1tpzMapVOpt C_ann N₂ ι_surf z = some (mapV z) := by
    intro z
    by_cases hz : z ∈ C_ann
    · dsimp only [fc1tpzMapVOpt, mapV]
      rw [hDitePos hz, hDitePos hz, hInstFin N₂, hInstFin C_ann.card]
      set i := C_ann.equivFin ⟨z, hz⟩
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

  
  let inC_of : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → List (Fin C_ann.card) :=
    fun t₁ => (List.finRange C_ann.card).filter (fun i => decide (vAnn i ∈ zhTetFinset t₁))
  let outC_of : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) →
      List {w : Fin K₁.n // w ∉ C_ann} :=
    fun t₁ => (List.finRange K₁.n).filterMap (fun w =>
      if hw : w ∈ zhTetFinset t₁ ∧ w ∉ C_ann then some ⟨w, hw.2⟩ else none)
  have hInCEq : ∀ t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n,
      (List.finRange C_ann.card).filter (fun i =>
        @decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁) (Classical.propDecidable _)) =
        inC_of t₁ := by
    intro t₁
    dsimp only [inC_of, vAnn]
    congr 1
    funext i
    exact congrArg (@decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁)) (Subsingleton.elim _ _)
  have hOutCEq : ∀ t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n,
      (List.finRange K₁.n).filterMap (fun w =>
        @dite (Option {w : Fin K₁.n // w ∉ C_ann}) (w ∈ zhTetFinset t₁ ∧ w ∉ C_ann)
          (Classical.propDecidable _) (fun hw => some ⟨w, hw.2⟩) (fun _ => none)) =
        outC_of t₁ := by
    intro t₁
    dsimp only [outC_of]
    congr 1
    funext w
    exact congrArg
      (fun inst => @dite (Option {w : Fin K₁.n // w ∉ C_ann}) (w ∈ zhTetFinset t₁ ∧ w ∉ C_ann)
        inst (fun hw => some ⟨w, hw.2⟩) (fun _ => none))
      (Subsingleton.elim _ _)
  have hInMem : ∀ (t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (i : Fin C_ann.card),
      i ∈ inC_of t₁ ↔ vAnn i ∈ zhTetFinset t₁ := by
    intro t₁ i
    simp [inC_of, List.mem_finRange]
  have hOutMem : ∀ (t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (y : {w : Fin K₁.n // w ∉ C_ann}), y ∈ outC_of t₁ ↔ y.1 ∈ zhTetFinset t₁ := by
    intro t₁ y
    simp only [outC_of, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨w, hw_eq⟩
      by_cases hw : w ∈ zhTetFinset t₁ ∧ w ∉ C_ann
      · rw [hDitePos hw] at hw_eq
        have hy : (⟨w, hw.2⟩ : {w : Fin K₁.n // w ∉ C_ann}) = y := Option.some.inj hw_eq
        exact hy ▸ hw.1
      · rw [hDiteNeg hw] at hw_eq
        cases hw_eq
    · intro hy_t
      refine ⟨y.1, ?_⟩
      rw [hDitePos ⟨hy_t, y.2⟩]
  have hOutNodup : ∀ t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n, (outC_of t₁).Nodup := by
    intro t₁
    refine List.Nodup.filterMap ?_ (List.nodup_finRange K₁.n)
    intro a a' b hb hb'
    rw [Option.mem_def] at hb hb'
    by_cases ha : a ∈ zhTetFinset t₁ ∧ a ∉ C_ann
    · rw [hDitePos ha] at hb
      have hba : (⟨a, ha.2⟩ : {w : Fin K₁.n // w ∉ C_ann}) = b := Option.some.inj hb
      by_cases ha' : a' ∈ zhTetFinset t₁ ∧ a' ∉ C_ann
      · rw [hDitePos ha'] at hb'
        have hba' : (⟨a', ha'.2⟩ : {w : Fin K₁.n // w ∉ C_ann}) = b := Option.some.inj hb'
        exact congrArg Subtype.val (hba.trans hba'.symm)
      · rw [hDiteNeg ha'] at hb'; cases hb'
    · rw [hDiteNeg ha] at hb; cases hb
  have hInSet : ∀ t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n,
      ((inC_of t₁).map vAnn).toFinset = zhTetFinset t₁ ∩ C_ann := by
    intro t₁
    ext z
    simp only [List.mem_toFinset, List.mem_map, hInMem, Finset.mem_inter]
    constructor
    · rintro ⟨i, hi_t, rfl⟩
      exact ⟨hi_t, (C_ann.equivFin.symm i).2⟩
    · rintro ⟨hz_t, hz_C⟩
      refine ⟨C_ann.equivFin ⟨z, hz_C⟩, ?_, ?_⟩
      · dsimp only [vAnn]; rw [C_ann.equivFin.symm_apply_apply]; exact hz_t
      · dsimp only [vAnn]; rw [C_ann.equivFin.symm_apply_apply]
  have hInLen : ∀ t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n,
      (inC_of t₁).length = (zhTetFinset t₁ ∩ C_ann).card := by
    intro t₁
    have h1 : ((inC_of t₁).map vAnn).Nodup :=
      ((List.nodup_finRange C_ann.card).filter _).map hInj_vAnn
    have h2 : ((inC_of t₁).map vAnn).toFinset.card = ((inC_of t₁).map vAnn).length :=
      List.toFinset_card_of_nodup h1
    rw [hInSet t₁, List.length_map] at h2
    exact h2.symm
  have hOutSet : ∀ t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n,
      ((outC_of t₁).map Subtype.val).toFinset = zhTetFinset t₁ \ C_ann := by
    intro t₁
    ext z
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_sdiff]
    constructor
    · rintro ⟨y, hy_out, rfl⟩
      exact ⟨(hOutMem t₁ y).mp hy_out, y.2⟩
    · rintro ⟨hz_t, hz_not⟩
      exact ⟨⟨z, hz_not⟩, (hOutMem t₁ ⟨z, hz_not⟩).mpr hz_t, rfl⟩
  have hOutLen : ∀ t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n,
      (outC_of t₁).length = (zhTetFinset t₁ \ C_ann).card := by
    intro t₁
    have h1 : ((outC_of t₁).map Subtype.val).Nodup := (hOutNodup t₁).map Subtype.val_injective
    have h2 : ((outC_of t₁).map Subtype.val).toFinset.card =
        ((outC_of t₁).map Subtype.val).length :=
      List.toFinset_card_of_nodup h1
    rw [hOutSet t₁, List.length_map] at h2
    exact h2.symm

  have hPatchTris_mem : ∀ (σ : CombTri C_ann.card) (τ : CombTri N₂),
      τ ∈ cut2epPatchTris σ tris₂ ι_surf →
      τ ∈ tris₂ ∧
      ∀ u ∈ dTriFinset τ, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card (dTriFinset σ) := by
    intro σ τ hτ
    obtain ⟨hτ_tris, hdec⟩ := List.mem_filter.mp hτ
    have hprop := hOfDecTrue hdec
    rw [hInstFin N₂] at hprop
    exact ⟨hτ_tris, hprop⟩

  have hFindTriEq : ∀ (i₀ i₁ i₂ : Fin C_ann.card),
      (letI := Classical.propDecidable
       tris_ann.find? (fun σ =>
         decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C_ann.card))))) =
      tris_ann.find? (fun σ =>
        decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C_ann.card)))) := by
    intro i₀ i₁ i₂
    rw [hInstFin C_ann.card]
    congr 1
    funext σ
    exact congrArg (@decide (dTriFinset σ = {i₀, i₁, i₂})) (Subsingleton.elim _ _)

  have hChCan_spec : ∀ (a' b' : Fin C_ann.card),
      ((a', b') ∈ combDirEdges tris_ann ∨ (b', a') ∈ combDirEdges tris_ann) →
      let ch := cut2epzChCan tris_ann tris₂ ι_surf a' b'
      2 ≤ ch.length ∧
      ch.Nodup ∧
      (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
        let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
        let u₁ := ch[k + 1]'hk
        ι_surf (Pi.single u₀ 1) b' < ι_surf (Pi.single u₁ 1) b' ∧
        ((a', b') ∈ combDirEdges tris_ann → (u₀, u₁) ∈ combDirEdges tris₂)) ∧
      (∀ u : Fin N₂,
        ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {a', b'} ↔ u ∈ ch) ∧
      (∀ e ∈ surf2Edges N₂ (tris₂.map dTriFinset),
        (∀ u ∈ e, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {a', b'}) →
        ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
          e = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk}) := by
    intro a' b' hdir
    have hChEx := hChainEx a' b' hdir
    have hChEx_cl :
        letI := Classical.propDecidable
        let F₂_std := tris₂.map dTriFinset
        ∃ ch' : List (Fin N₂),
          2 ≤ ch'.length ∧
          ch'.Nodup ∧
          (∀ h0 : 0 < ch'.length, ι_surf (Pi.single (ch'[0]'h0) 1) = Pi.single a' 1) ∧
          (∀ hL : ch'.length - 1 < ch'.length,
            ι_surf (Pi.single (ch'[ch'.length - 1]'hL) 1) = Pi.single b' 1) ∧
          (∀ k : ℕ, ∀ hk : k + 1 < ch'.length,
            let u₀ := ch'[k]'(Nat.lt_of_succ_lt hk)
            let u₁ := ch'[k + 1]'hk
            ι_surf (Pi.single u₀ 1) b' < ι_surf (Pi.single u₁ 1) b' ∧
            ((a', b') ∈ combDirEdges tris_ann → (u₀, u₁) ∈ combDirEdges tris₂)) ∧
          (∀ u : Fin N₂,
            ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {a', b'} ↔ u ∈ ch') ∧
          (∀ e ∈ surf2Edges N₂ F₂_std,
            (∀ u ∈ e, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {a', b'}) →
            ∃ k : ℕ, ∃ hk : k + 1 < ch'.length,
              e = {ch'[k]'(Nat.lt_of_succ_lt hk), ch'[k + 1]'hk}) := by
      dsimp only
      rw [hInstFin N₂, hInstFin C_ann.card]
      exact hChEx
    have hCh_eq : cut2epzChCan tris_ann tris₂ ι_surf a' b' = Classical.choose hChEx_cl := by
      dsimp only [cut2epzChCan]
      rw [hDitePos hChEx_cl]
    have hSpec := Classical.choose_spec hChEx_cl
    dsimp only at hSpec
    rw [← hCh_eq, hInstFin N₂, hInstFin C_ann.card] at hSpec
    exact ⟨hSpec.1, hSpec.2.1, hSpec.2.2.2.2.1, hSpec.2.2.2.2.2.1, hSpec.2.2.2.2.2.2⟩

  have hPosOriTetSet : ∀ (w : {x : Fin K₁.n // x ∉ C_ann}) (posOri : Bool) (τ : CombTri N₂),
      zhTetFinset
        (@ite _ (posOri = true) (Classical.propDecidable _)
          (emb_out w, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
          (emb_out w, vMap τ.1, vMap τ.2.2, vMap τ.2.1)) =
        insert (emb_out w) ((dTriFinset τ).image vMap) := by
    intro w posOri τ
    by_cases hpos : posOri = true
    · rw [hItePos hpos]
      simp only [zhTetFinset, dTriFinset, Finset.image_insert, Finset.image_singleton]
    · rw [hIteNeg hpos]
      simp only [zhTetFinset, dTriFinset, Finset.image_insert, Finset.image_singleton]
      rw [Finset.pair_comm (vMap τ.2.2) (vMap τ.2.1)]

  
  have hEmitCard3 : ∀ (t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (σ : CombTri C_ann.card),
      t₁ ∈ K₁.tets →
      σ ∈ tris_ann →
      zhTetFinset t₁ ∩ C_ann = (dTriFinset σ).image vAnn →
      ∃ w : {x : Fin K₁.n // x ∉ C_ann},
        zhTetFinset t₁ \ C_ann = {w.1} ∧
        (∀ τ ∈ cut2epPatchTris σ tris₂ ι_surf,
          ∃ t' ∈ cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁,
            zhTetFinset t' = insert (emb_out w) ((dTriFinset τ).image vMap)) ∧
        (∀ t' ∈ cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁,
          ∃ τ ∈ cut2epPatchTris σ tris₂ ι_surf,
            zhTetFinset t' = insert (emb_out w) ((dTriFinset τ).image vMap)) := by
    intro t₁ σ ht₁ hσ hInter_eq
    have hσ_card : (dTriFinset σ).card = 3 := hTriCard3 σ (hAnn1_dist σ hσ)
    have hInter_card : (zhTetFinset t₁ ∩ C_ann).card = 3 := by
      rw [hInter_eq, Finset.card_image_of_injective _ hInj_vAnn]
      exact hσ_card
    have hSdiff_card : (zhTetFinset t₁ \ C_ann).card = 1 := by
      have hsum := Finset.card_inter_add_card_sdiff (zhTetFinset t₁) C_ann
      have h4 := hCard4_K1 t₁ ht₁
      omega
    have hin3 : (inC_of t₁).length = 3 := (hInLen t₁).trans hInter_card
    have hout1 : (outC_of t₁).length = 1 := (hOutLen t₁).trans hSdiff_card
    rcases hin_eq : inC_of t₁ with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | ⟨i₃, rest_i⟩⟩⟩⟩
    · rw [hin_eq] at hin3; simp only [List.length_nil] at hin3; omega
    · rw [hin_eq] at hin3; simp only [List.length_cons, List.length_nil] at hin3; omega
    · rw [hin_eq] at hin3; simp only [List.length_cons, List.length_nil] at hin3; omega
    · rcases hout_eq : outC_of t₁ with _ | ⟨w, _ | ⟨w₂, rest_w⟩⟩
      · rw [hout_eq] at hout1; simp only [List.length_nil] at hout1; omega
      · have hw_set : zhTetFinset t₁ \ C_ann = {w.1} := by
          have h := hOutSet t₁
          rw [hout_eq] at h
          simpa using h.symm
        have hSet_i : ({i₀, i₁, i₂} : Finset (Fin C_ann.card)) = dTriFinset σ := by
          ext j
          have hj_in : j ∈ ({i₀, i₁, i₂} : Finset (Fin C_ann.card)) ↔ j ∈ inC_of t₁ := by
            rw [hin_eq]
            simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil,
              or_false]
          rw [hj_in, hInMem t₁ j]
          constructor
          · intro hvj
            have hv_inter : vAnn j ∈ zhTetFinset t₁ ∩ C_ann :=
              Finset.mem_inter.mpr ⟨hvj, (C_ann.equivFin.symm j).2⟩
            rw [hInter_eq] at hv_inter
            rcases Finset.mem_image.mp hv_inter with ⟨k, hk, hvk⟩
            exact (hInj_vAnn hvk) ▸ hk
          · intro hj_σ
            have hv_inter : vAnn j ∈ zhTetFinset t₁ ∩ C_ann := by
              rw [hInter_eq]
              exact Finset.mem_image_of_mem vAnn hj_σ
            exact (Finset.mem_inter.mp hv_inter).1
        have hFind_eq :
            tris_ann.find? (fun σ' =>
              decide (dTriFinset σ' = ({i₀, i₁, i₂} : Finset (Fin C_ann.card)))) = some σ := by
          cases hfind : tris_ann.find? (fun σ' =>
              decide (dTriFinset σ' = ({i₀, i₁, i₂} : Finset (Fin C_ann.card)))) with
          | none =>
            exfalso
            exact List.find?_eq_none.mp hfind σ hσ (decide_eq_true hSet_i.symm)
          | some σ' =>
            have hσ'_mem : σ' ∈ tris_ann := List.mem_of_find?_eq_some hfind
            have hsome := List.find?_some hfind
            have hσ'_eq : dTriFinset σ' = dTriFinset σ :=
              (of_decide_eq_true hsome).trans hSet_i
            exact congrArg some (List.inj_on_of_nodup_map hAnn1_nodup hσ'_mem hσ hσ'_eq)
        let posOri : Bool := zhTetHasOrientedFace t₁ (vAnn σ.1) (vAnn σ.2.1) (vAnn σ.2.2)
        have hEmit3 : cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ =
            (cut2epPatchTris σ tris₂ ι_surf).map (fun τ =>
              @ite _ (posOri = true) (Classical.propDecidable _)
                (emb_out w, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
                (emb_out w, vMap τ.1, vMap τ.2.2, vMap τ.2.1)) := by
          dsimp only [cut2epzEmitTet]
          rw [hInCEq t₁, hOutCEq t₁, hin_eq, hout_eq]
          dsimp only
          rw [hFindTriEq i₀ i₁ i₂, hFind_eq]
        refine ⟨w, hw_set, ?_, ?_⟩
        · intro τ hτ
          refine ⟨_, ?_, hPosOriTetSet w posOri τ⟩
          rw [hEmit3]
          exact List.mem_map_of_mem hτ
        · intro t' ht'
          rw [hEmit3] at ht'
          rcases List.mem_map.mp ht' with ⟨τ, hτ, rfl⟩
          exact ⟨τ, hτ, hPosOriTetSet w posOri τ⟩
      · rw [hout_eq] at hout1; simp only [List.length_cons] at hout1; omega
    · rw [hin_eq] at hin3; simp only [List.length_cons] at hin3; omega

  have hPatchTetSdiff : ∀ (w : {x : Fin K₁.n // x ∉ C_ann}) (z : Fin N₂)
      (t' : Fin N' × Fin N' × Fin N' × Fin N'),
      z ∉ e_u →
      zhTetFinset t' = insert (emb_out w) ((insert z e_u).image vMap) →
      ({v₁₀, v₂₀} : Finset (Fin N')) ⊆ zhTetFinset t' ∧
        zhTetFinset t' \ {v₁₀, v₂₀} = {emb_out w, vMap z} := by
    intro w z t' hz_not ht'_eq
    have hUnion : zhTetFinset t' = ({emb_out w, vMap z} : Finset (Fin N')) ∪ {v₁₀, v₂₀} := by
      rw [ht'_eq]
      ext q
      simp only [e_u, v₁₀, v₂₀, Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_union]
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
    refine ⟨by rw [hUnion]; exact Finset.subset_union_right, ?_⟩
    rw [hUnion]
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hq_wz | hq_12, hnot_12⟩
      · exact hq_wz
      · exact False.elim (hnot_12 hq_12)
    · intro hq_wz
      refine ⟨Or.inl hq_wz, ?_⟩
      rcases hq_wz with rfl | rfl <;> rintro (h | h)
      · exact hNe_emb_vMap w u₁ h
      · exact hNe_emb_vMap w u₂ h
      · exact hz_not (by simp [e_u, hInj_vMap h])
      · exact hz_not (by simp [e_u, hInj_vMap h])

  have hPatchTetSub : ∀ (w : {x : Fin K₁.n // x ∉ C_ann}) (τ : CombTri N₂)
      (t' : Fin N' × Fin N' × Fin N' × Fin N'),
      zhTetFinset t' = insert (emb_out w) ((dTriFinset τ).image vMap) →
      ({v₁₀, v₂₀} : Finset (Fin N')) ⊆ zhTetFinset t' →
      e_u ⊆ dTriFinset τ := by
    intro w τ t' ht'_eq hv12 u hu
    have hv_mem : vMap u ∈ ({v₁₀, v₂₀} : Finset (Fin N')) := by
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact Finset.mem_insert_self _ _
      · rw [Finset.mem_singleton.mp hu']
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hv_in : vMap u ∈ insert (emb_out w) ((dTriFinset τ).image vMap) :=
      ht'_eq ▸ hv12 hv_mem
    rcases Finset.mem_insert.mp hv_in with h_eq | h_img
    · exact False.elim (hNe_emb_vMap w u h_eq.symm)
    · rcases Finset.mem_image.mp h_img with ⟨u', hu', hu'_eq⟩
      exact (hInj_vMap hu'_eq) ▸ hu'

  let R' : Fin N' → Fin N' → Prop := fun a b => ∃ s ∈ lkEdges₀, a ∈ s ∧ b ∈ s
  have hSymmR' : ∀ {p q : Fin N'},
      Relation.ReflTransGen R' p q → Relation.ReflTransGen R' q p := by
    intro p q hpq
    refine @Relation.ReflTransGen.head_induction_on _ R' q
      (fun x _ => Relation.ReflTransGen R' q x) p hpq Relation.ReflTransGen.refl ?_
    intro a c hac _ ih
    rcases hac with ⟨s, hs, ha, hc⟩
    exact Relation.ReflTransGen.tail ih ⟨s, hs, hc, ha⟩

  
  
  
  have hDir₂ : (u₁, u₂) ∈ combDirEdges tris₂ ∨ (u₂, u₁) ∈ combDirEdges tris₂ := by
    obtain ⟨t'₀, ht'₀, hv12_₀⟩ := hEx₀
    obtain ⟨t₁₀, ht₁₀, ht'₀_em⟩ := List.mem_flatMap.mp ht'₀
    have hv₁_in : v₁₀ ∈ zhTetFinset t'₀ := hv12_₀ (Finset.mem_insert_self _ _)
    have hv₂_in : v₂₀ ∈ zhTetFinset t'₀ :=
      hv12_₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    dsimp only [cut2epzEmitTet] at ht'₀_em
    rw [hInCEq t₁₀, hOutCEq t₁₀] at ht'₀_em
    have hinC_pw₀ : (inC_of t₁₀).Pairwise (· < ·) :=
      (List.pairwise_lt_finRange C_ann.card).filter _
    rcases hin_eq : inC_of t₁₀ with _ | ⟨a₀, _ | ⟨b₀, _ | ⟨c₀, _ | ⟨d₀, rest_in⟩⟩⟩⟩
    · 
      rw [hin_eq] at ht'₀_em
      rcases hout_eq : outC_of t₁₀ with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, _ | ⟨y₃, _ | ⟨y₄, ys⟩⟩⟩⟩⟩ <;>
        rw [hout_eq] at ht'₀_em
      · cases ht'₀_em
      · cases ht'₀_em
      · cases ht'₀_em
      · cases ht'₀_em
      · dsimp only at ht'₀_em
        rw [hMapVOpt_eq, hMapVOpt_eq, hMapVOpt_eq, hMapVOpt_eq] at ht'₀_em
        rcases List.mem_singleton.mp ht'₀_em with rfl
        have hImg : zhTetFinset (mapV t₁₀.1, mapV t₁₀.2.1, mapV t₁₀.2.2.1, mapV t₁₀.2.2.2) =
            (zhTetFinset t₁₀).image mapV := by
          simp [zhTetFinset, Finset.image_insert, Finset.image_singleton]
        rw [hImg] at hv₁_in
        rcases Finset.mem_image.mp hv₁_in with ⟨z, hz_t, hz_eq⟩
        by_cases hz_C : z ∈ C_ann
        · have hi_mem : C_ann.equivFin ⟨z, hz_C⟩ ∈ inC_of t₁₀ := by
            rw [hInMem t₁₀]
            dsimp only [vAnn]
            rw [C_ann.equivFin.symm_apply_apply]
            exact hz_t
          rw [hin_eq] at hi_mem
          cases hi_mem
        · dsimp only [mapV] at hz_eq
          rw [hDiteNeg hz_C] at hz_eq
          exact False.elim (hNe_emb_vMap ⟨z, hz_C⟩ u₁ hz_eq)
      · cases ht'₀_em
    · 
      rw [hin_eq] at ht'₀_em
      rcases hout_eq : outC_of t₁₀ with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, _ | ⟨y₃, ys⟩⟩⟩⟩ <;>
        rw [hout_eq] at ht'₀_em
      · cases ht'₀_em
      · cases ht'₀_em
      · cases ht'₀_em
      · dsimp only at ht'₀_em
        rw [hMapVOpt_eq, hMapVOpt_eq, hMapVOpt_eq, hMapVOpt_eq] at ht'₀_em
        rcases List.mem_singleton.mp ht'₀_em with rfl
        have hImg : zhTetFinset (mapV t₁₀.1, mapV t₁₀.2.1, mapV t₁₀.2.2.1, mapV t₁₀.2.2.2) =
            (zhTetFinset t₁₀).image mapV := by
          simp [zhTetFinset, Finset.image_insert, Finset.image_singleton]
        rw [hImg] at hv₁_in hv₂_in
        rcases Finset.mem_image.mp hv₁_in with ⟨z₁, hz₁_t, hz₁_eq⟩
        rcases Finset.mem_image.mp hv₂_in with ⟨z₂, hz₂_t, hz₂_eq⟩
        have hz₁_C : z₁ ∈ C_ann := by
          by_contra hnot
          dsimp only [mapV] at hz₁_eq
          rw [hDiteNeg hnot] at hz₁_eq
          exact hNe_emb_vMap ⟨z₁, hnot⟩ u₁ hz₁_eq
        have hz₂_C : z₂ ∈ C_ann := by
          by_contra hnot
          dsimp only [mapV] at hz₂_eq
          rw [hDiteNeg hnot] at hz₂_eq
          exact hNe_emb_vMap ⟨z₂, hnot⟩ u₂ hz₂_eq
        have hi₁ : C_ann.equivFin ⟨z₁, hz₁_C⟩ ∈ inC_of t₁₀ := by
          rw [hInMem t₁₀]; dsimp only [vAnn]; rw [C_ann.equivFin.symm_apply_apply]; exact hz₁_t
        have hi₂ : C_ann.equivFin ⟨z₂, hz₂_C⟩ ∈ inC_of t₁₀ := by
          rw [hInMem t₁₀]; dsimp only [vAnn]; rw [C_ann.equivFin.symm_apply_apply]; exact hz₂_t
        rw [hin_eq] at hi₁ hi₂
        have heq_i : C_ann.equivFin ⟨z₁, hz₁_C⟩ = C_ann.equivFin ⟨z₂, hz₂_C⟩ :=
          (List.mem_singleton.mp hi₁).trans (List.mem_singleton.mp hi₂).symm
        have hz_eq : z₁ = z₂ := Subtype.ext_iff.mp (C_ann.equivFin.injective heq_i)
        exact False.elim (hv_ne (hz₁_eq.symm.trans (hz_eq ▸ hz₂_eq)))
      · cases ht'₀_em
    · 
      rw [hin_eq] at ht'₀_em
      rcases hout_eq : outC_of t₁₀ with _ | ⟨x_a, _ | ⟨x_b, _ | ⟨x_c, ys⟩⟩⟩ <;>
        rw [hout_eq] at ht'₀_em
      · cases ht'₀_em
      · cases ht'₀_em
      · dsimp only at ht'₀_em
        have hab₀ : a₀ < b₀ := by
          rw [hin_eq] at hinC_pw₀
          exact (List.pairwise_cons.mp hinC_pw₀).1 b₀ (List.mem_singleton_self b₀)
        have hvab₀_sub : ({vAnn a₀, vAnn b₀} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁₀ := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact (hInMem t₁₀ a₀).mp (by rw [hin_eq]; simp)
          · rw [Finset.mem_singleton.mp hz']
            exact (hInMem t₁₀ b₀).mp (by rw [hin_eq]; simp)
        have hDir₀ : (a₀, b₀) ∈ combDirEdges tris_ann ∨ (b₀, a₀) ∈ combDirEdges tris_ann :=
          hCoarseEdge t₁₀ ht₁₀ a₀ b₀ (ne_of_lt hab₀) hvab₀_sub
        set ch := cut2epzChCan tris_ann tris₂ ι_surf a₀ b₀
        obtain ⟨hCh2, hChNodup, hChStep, hChMem, _⟩ := hChCan_spec a₀ b₀ hDir₀
        rcases List.mem_map.mp ht'₀_em with ⟨kf, _, rfl⟩
        have hk0 : kf.val < ch.length := Nat.lt_of_lt_of_le kf.isLt (Nat.sub_le _ _)
        have hk1 : kf.val + 1 < ch.length := Nat.add_lt_of_lt_sub kf.isLt
        let u_k0 := ch[kf.val]'hk0
        let u_k1 := ch[kf.val + 1]'hk1
        have hu₁_pair : u₁ = u_k0 ∨ u₁ = u_k1 := by
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv₁_in
          rcases hv₁_in with h | h | h | h
          · exact False.elim (hNe_emb_vMap _ u₁ h.symm)
          · exact False.elim (hNe_emb_vMap _ u₁ h.symm)
          · exact Or.inl (hInj_vMap h)
          · exact Or.inr (hInj_vMap h)
        have hu₂_pair : u₂ = u_k0 ∨ u₂ = u_k1 := by
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv₂_in
          rcases hv₂_in with h | h | h | h
          · exact False.elim (hNe_emb_vMap _ u₂ h.symm)
          · exact False.elim (hNe_emb_vMap _ u₂ h.symm)
          · exact Or.inl (hInj_vMap h)
          · exact Or.inr (hInj_vMap h)
        have hStepDir : (u_k0, u_k1) ∈ combDirEdges tris₂ ∨
            (u_k1, u_k0) ∈ combDirEdges tris₂ := by
          rcases hDir₀ with ha₀b₀ | hb₀a₀
          · exact Or.inl ((hChStep kf.val hk1).2 ha₀b₀)
          · obtain ⟨ch_ba, hba2, hbaNodup, _, _, hbaStep, hbaMem, _⟩ :=
              hChainEx b₀ a₀ (Or.inl hb₀a₀)
            have hRev : ch_ba = ch.reverse :=
              (hPatchChain a₀ b₀ (Or.inr hb₀a₀) ch hCh2 hChNodup hChStep hChMem).1
                ch_ba hba2 hbaNodup (fun r hr => (hbaStep r hr).1) hbaMem
            subst hRev
            let r : ℕ := ch.length - 2 - kf.val
            have hr1 : r + 1 < ch.reverse.length := by
              rw [List.length_reverse]
              omega
            have hr0 : r < ch.reverse.length := Nat.lt_of_succ_lt hr1
            have hEdge_r : (ch.reverse[r]'hr0, ch.reverse[r + 1]'hr1) ∈ combDirEdges tris₂ :=
              (hbaStep r hr1).2 hb₀a₀
            have hEq_r0 : ch.reverse[r]'hr0 = u_k1 := by
              rw [List.getElem_reverse]
              dsimp only [u_k1]
              congr 1
              omega
            have hEq_r1 : ch.reverse[r + 1]'hr1 = u_k0 := by
              rw [List.getElem_reverse]
              dsimp only [u_k0]
              congr 1
              omega
            rw [hEq_r0, hEq_r1] at hEdge_r
            exact Or.inr hEdge_r
        rcases hu₁_pair with rfl | rfl <;> rcases hu₂_pair with rfl | rfl
        · exact absurd rfl hu_ne
        · exact hStepDir
        · exact hStepDir.symm
        · exact absurd rfl hu_ne
      · cases ht'₀_em
    · 
      rw [hin_eq] at ht'₀_em
      rcases hout_eq : outC_of t₁₀ with _ | ⟨w, _ | ⟨w₂, ys⟩⟩ <;>
        rw [hout_eq] at ht'₀_em
      · cases ht'₀_em
      · dsimp only at ht'₀_em
        rw [hFindTriEq a₀ b₀ c₀] at ht'₀_em
        cases hfind : tris_ann.find? (fun σ =>
            decide (dTriFinset σ = ({a₀, b₀, c₀} : Finset (Fin C_ann.card)))) with
        | none =>
          rw [hfind] at ht'₀_em
          cases ht'₀_em
        | some σ =>
          rw [hfind] at ht'₀_em
          dsimp only at ht'₀_em
          rcases List.mem_map.mp ht'₀_em with ⟨τ, hτ_patch, ht'₀_eq⟩
          have hτ_mem : τ ∈ tris₂ := (hPatchTris_mem σ τ hτ_patch).1
          let posOri := zhTetHasOrientedFace t₁₀ (vAnn σ.1) (vAnn σ.2.1) (vAnn σ.2.2)
          have ht'₀_set : zhTetFinset t'₀ = insert (emb_out w) ((dTriFinset τ).image vMap) := by
            rw [← ht'₀_eq]
            exact hPosOriTetSet w posOri τ
          have he_sub : e_u ⊆ dTriFinset τ := hPatchTetSub w τ t'₀ ht'₀_set hv12_₀
          have hu₁_τ : u₁ ∈ ({τ.1, τ.2.1, τ.2.2} : Finset (Fin N₂)) :=
            he_sub (Finset.mem_insert_self _ _)
          have hu₂_τ : u₂ ∈ ({τ.1, τ.2.1, τ.2.2} : Finset (Fin N₂)) :=
            he_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁_τ hu₂_τ
          rcases hu₁_τ with rfl | rfl | rfl <;> rcases hu₂_τ with rfl | rfl | rfl
          · exact absurd rfl hu_ne
          · exact Or.inl (List.mem_flatMap.mpr ⟨τ, hτ_mem, by simp⟩)
          · exact Or.inr (List.mem_flatMap.mpr ⟨τ, hτ_mem, by simp⟩)
          · exact Or.inr (List.mem_flatMap.mpr ⟨τ, hτ_mem, by simp⟩)
          · exact absurd rfl hu_ne
          · exact Or.inl (List.mem_flatMap.mpr ⟨τ, hτ_mem, by simp⟩)
          · exact Or.inl (List.mem_flatMap.mpr ⟨τ, hτ_mem, by simp⟩)
          · exact Or.inr (List.mem_flatMap.mpr ⟨τ, hτ_mem, by simp⟩)
          · exact absurd rfl hu_ne
      · cases ht'₀_em
    · 
      rw [hin_eq] at ht'₀_em
      cases ht'₀_em

  
  
  
  have hEx_τ₀ : ∃ τ₀ ∈ tris₂, e_u ⊆ dTriFinset τ₀ := by
    have hPairSub : ∀ (τ : CombTri N₂) (x y : Fin N₂),
        (x, y) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] →
        ({x, y} : Finset (Fin N₂)) ⊆ dTriFinset τ := by
      intro τ x y hxy z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxy
      change z ∈ ({τ.1, τ.2.1, τ.2.2} : Finset (Fin N₂))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hz with rfl | rfl <;> simp
    rcases hDir₂ with h12 | h21
    · rcases List.mem_flatMap.mp h12 with ⟨τ₀, hτ₀, hmem⟩
      exact ⟨τ₀, hτ₀, hPairSub τ₀ u₁ u₂ hmem⟩
    · rcases List.mem_flatMap.mp h21 with ⟨τ₀, hτ₀, hmem⟩
      refine ⟨τ₀, hτ₀, ?_⟩
      rw [show e_u = {u₂, u₁} from Finset.pair_comm u₁ u₂]
      exact hPairSub τ₀ u₂ u₁ hmem

  obtain ⟨τ₀, hτ₀_tris, he_sub_τ₀⟩ := hEx_τ₀
  have he_F₂ : e_u ∈ surf2Edges N₂ (tris₂.map dTriFinset) :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_univ e_u, he_u_card, dTriFinset τ₀, List.mem_map_of_mem hτ₀_tris, he_sub_τ₀⟩
  obtain ⟨σ₀, hσ₀, hτ₀_patch⟩ := (hPatchOwner τ₀ hτ₀_tris).exists
  have he_P₀ : e_u ∈ surf2Edges N₂ ((cut2epPatchTris σ₀ tris₂ ι_surf).map dTriFinset) :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_univ e_u, he_u_card, dTriFinset τ₀, List.mem_map_of_mem hτ₀_patch, he_sub_τ₀⟩
  let p₁ : Fin C_ann.card → ℝ := ι_surf (Pi.single u₁ 1)
  let p₂ : Fin C_ann.card → ℝ := ι_surf (Pi.single u₂ 1)
  have hp₁_σ₀ : p₁ ∈ zhSimplexCarrier C_ann.card (dTriFinset σ₀) :=
    (hPatchTris_mem σ₀ τ₀ hτ₀_patch).2 u₁ (he_sub_τ₀ (Finset.mem_insert_self _ _))
  have hp₂_σ₀ : p₂ ∈ zhSimplexCarrier C_ann.card (dTriFinset σ₀) :=
    (hPatchTris_mem σ₀ τ₀ hτ₀_patch).2 u₂
      (he_sub_τ₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))

  by_cases hSpan : ∀ i ∈ dTriFinset σ₀, 0 < p₁ i ∨ 0 < p₂ i
  · 
    
    
    let P_σ₀ := cut2epPatchTris σ₀ tris₂ ι_surf
    let P_std := P_σ₀.map dTriFinset
    obtain ⟨_, hDisk, _, hBdry_iff⟩ := hPatchDisk σ₀ hσ₀
    have hσ₀_card : (dTriFinset σ₀).card = 3 := hTriCard3 σ₀ (hAnn1_dist σ₀ hσ₀)
    have he_not_bdry : e_u ∉ surf2BdryEdges N₂ P_std := by
      intro he_bdry
      obtain ⟨_, a', ha'_σ, b', hb'_σ, ha'b'_ne, hu_ab'⟩ := (hBdry_iff e_u).mp he_bdry
      have hNotSub : ¬ (dTriFinset σ₀ ⊆ ({a', b'} : Finset (Fin C_ann.card))) := by
        intro hsub
        have hle : (dTriFinset σ₀).card ≤ ({a', b'} : Finset (Fin C_ann.card)).card :=
          Finset.card_le_card hsub
        rw [hσ₀_card, Finset.card_pair ha'b'_ne] at hle
        omega
      obtain ⟨c, hc_σ, hc_not⟩ := Finset.not_subset.mp hNotSub
      have hp₁_c : p₁ c = 0 := (hu_ab' u₁ (Finset.mem_insert_self _ _)).2.2 c hc_not
      have hp₂_c : p₂ c = 0 :=
        (hu_ab' u₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2.2 c hc_not
      rcases hSpan c hc_σ with hc1 | hc2 <;> linarith

    have hMult2 : (P_std.filter (fun g => decide (e_u ⊆ g))).length = 2 := by
      rcases hDisk.2.2.2.1 e_u he_P₀ with h1 | h2
      · exfalso
        exact he_not_bdry (Finset.mem_filter.mpr ⟨he_P₀, h1⟩)
      · exact h2

    set L_e := P_std.filter (fun g => decide (e_u ⊆ g))
    rcases hLe_eq : L_e with _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g₃, rest_g⟩⟩⟩
    · rw [hLe_eq, List.length_nil] at hMult2; omega
    · rw [hLe_eq] at hMult2; simp only [List.length_cons, List.length_nil] at hMult2; omega
    · have hg₁_flt : g₁ ∈ L_e := by rw [hLe_eq]; simp
      have hg₂_flt : g₂ ∈ L_e := by rw [hLe_eq]; simp
      obtain ⟨hg₁_std, hg₁_dec⟩ := List.mem_filter.mp hg₁_flt
      obtain ⟨hg₂_std, hg₂_dec⟩ := List.mem_filter.mp hg₂_flt
      have he_g₁ : e_u ⊆ g₁ := of_decide_eq_true hg₁_dec
      have he_g₂ : e_u ⊆ g₂ := of_decide_eq_true hg₂_dec
      have hg_exhaust : ∀ g ∈ P_std, e_u ⊆ g → g = g₁ ∨ g = g₂ := by
        intro g hg he_g
        have hg_in : g ∈ L_e := List.mem_filter.mpr ⟨hg, decide_eq_true he_g⟩
        rw [hLe_eq] at hg_in
        simpa only [List.mem_cons, List.not_mem_nil, or_false] using hg_in

      obtain ⟨τ₁, hτ₁_P, hτ₁_eq⟩ := List.mem_map.mp hg₁_std
      obtain ⟨τ₂, hτ₂_P, hτ₂_eq⟩ := List.mem_map.mp hg₂_std
      have hg₁_sdiff1 : (g₁ \ e_u).card = 1 := by
        rw [Finset.card_sdiff_of_subset he_g₁, hDisk.2.2.1 g₁ hg₁_std, he_u_card]
      have hg₂_sdiff1 : (g₂ \ e_u).card = 1 := by
        rw [Finset.card_sdiff_of_subset he_g₂, hDisk.2.2.1 g₂ hg₂_std, he_u_card]
      obtain ⟨z₁, hz₁_eq⟩ := Finset.card_eq_one.mp hg₁_sdiff1
      obtain ⟨z₂, hz₂_eq⟩ := Finset.card_eq_one.mp hg₂_sdiff1
      have hz₁_not : z₁ ∉ e_u :=
        (Finset.mem_sdiff.mp (hz₁_eq ▸ Finset.mem_singleton_self z₁)).2
      have hz₂_not : z₂ ∉ e_u :=
        (Finset.mem_sdiff.mp (hz₂_eq ▸ Finset.mem_singleton_self z₂)).2
      have hg₁_ins : g₁ = insert z₁ e_u := by
        calc g₁ = g₁ \ e_u ∪ e_u := (Finset.sdiff_union_of_subset he_g₁).symm
          _ = {z₁} ∪ e_u := by rw [hz₁_eq]
          _ = insert z₁ e_u := Finset.singleton_union z₁ e_u
      have hg₂_ins : g₂ = insert z₂ e_u := by
        calc g₂ = g₂ \ e_u ∪ e_u := (Finset.sdiff_union_of_subset he_g₂).symm
          _ = {z₂} ∪ e_u := by rw [hz₂_eq]
          _ = insert z₂ e_u := Finset.singleton_union z₂ e_u

      have hLocalSpan : ∀ t₁ ∈ K₁.tets,
          (dTriFinset σ₀).image vAnn ⊆ zhTetFinset t₁ →
          ∃ w : {x : Fin K₁.n // x ∉ C_ann},
            ({emb_out w, vMap z₁} : Finset (Fin N')) ∈ lkEdges₀ ∧
            ({emb_out w, vMap z₂} : Finset (Fin N')) ∈ lkEdges₀ ∧
            (∀ t' ∈ cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁,
              ({v₁₀, v₂₀} : Finset (Fin N')) ⊆ zhTetFinset t' →
              zhTetFinset t' \ {v₁₀, v₂₀} = {emb_out w, vMap z₁} ∨
              zhTetFinset t' \ {v₁₀, v₂₀} = {emb_out w, vMap z₂}) := by
        intro t₁ ht₁ hSub_σ₀
        have hSub_inter : (dTriFinset σ₀).image vAnn ⊆ zhTetFinset t₁ ∩ C_ann := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          exact Finset.mem_inter.mpr ⟨hSub_σ₀ hx, (C_ann.equivFin.symm i).2⟩
        have hSdiff_ne : (zhTetFinset t₁ \ C_ann).card ≠ 0 := by
          intro h0
          exact hNotSubC t₁ ht₁
            (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0))
        have hInter_le3 : (zhTetFinset t₁ ∩ C_ann).card ≤ 3 := by
          have hsum := Finset.card_inter_add_card_sdiff (zhTetFinset t₁) C_ann
          have h4 := hCard4_K1 t₁ ht₁
          omega
        have hImg_card3 : ((dTriFinset σ₀).image vAnn).card = 3 :=
          (Finset.card_image_of_injective _ hInj_vAnn).trans hσ₀_card
        have hInter_eq : zhTetFinset t₁ ∩ C_ann = (dTriFinset σ₀).image vAnn :=
          (Finset.eq_of_subset_of_card_le hSub_inter (by omega)).symm
        obtain ⟨w, _, hFwd, hBwd⟩ := hEmitCard3 t₁ σ₀ ht₁ hσ₀ hInter_eq
        obtain ⟨t'₁, ht'₁_em, ht'₁_set⟩ := hFwd τ₁ hτ₁_P
        obtain ⟨t'₂, ht'₂_em, ht'₂_set⟩ := hFwd τ₂ hτ₂_P
        rw [hτ₁_eq, hg₁_ins] at ht'₁_set
        rw [hτ₂_eq, hg₂_ins] at ht'₂_set
        obtain ⟨hv12_t'₁, hsdiff₁⟩ := hPatchTetSdiff w z₁ t'₁ hz₁_not ht'₁_set
        obtain ⟨hv12_t'₂, hsdiff₂⟩ := hPatchTetSdiff w z₂ t'₂ hz₂_not ht'₂_set
        have hlk₁ : ({emb_out w, vMap z₁} : Finset (Fin N')) ∈ lkEdges₀ :=
          List.mem_map.mpr
            ⟨t'₁, List.mem_filter.mpr
              ⟨List.mem_flatMap.mpr ⟨t₁, ht₁, ht'₁_em⟩, decide_eq_true hv12_t'₁⟩, hsdiff₁⟩
        have hlk₂ : ({emb_out w, vMap z₂} : Finset (Fin N')) ∈ lkEdges₀ :=
          List.mem_map.mpr
            ⟨t'₂, List.mem_filter.mpr
              ⟨List.mem_flatMap.mpr ⟨t₁, ht₁, ht'₂_em⟩, decide_eq_true hv12_t'₂⟩, hsdiff₂⟩
        refine ⟨w, hlk₁, hlk₂, ?_⟩
        intro t' ht'_em hv12_t'
        obtain ⟨τ, hτ_P, ht'_set⟩ := hBwd t' ht'_em
        have he_τ : e_u ⊆ dTriFinset τ := hPatchTetSub w τ t' ht'_set hv12_t'
        rcases hg_exhaust (dTriFinset τ) (List.mem_map_of_mem hτ_P) he_τ with h_eq₁ | h_eq₂
        · left
          rw [h_eq₁, hg₁_ins] at ht'_set
          exact (hPatchTetSdiff w z₁ t' hz₁_not ht'_set).2
        · right
          rw [h_eq₂, hg₂_ins] at ht'_set
          exact (hPatchTetSdiff w z₂ t' hz₂_not ht'_set).2

      obtain ⟨t_pos, ht_pos, hSub_pos⟩ := hCoarseWing σ₀ hσ₀
      obtain ⟨w_pos, hlk_pos₁, hlk_pos₂, _⟩ := hLocalSpan t_pos ht_pos hSub_pos
      have hvz₁_mem : vMap z₁ ∈ lkVerts₀ :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, {emb_out w_pos, vMap z₁}, hlk_pos₁,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      have hWalk_z2_z1 : Relation.ReflTransGen R' (vMap z₂) (vMap z₁) :=
        Relation.ReflTransGen.head
          ⟨{emb_out w_pos, vMap z₂}, hlk_pos₂,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
            Finset.mem_insert_self _ _⟩
          (Relation.ReflTransGen.single
            ⟨{emb_out w_pos, vMap z₁}, hlk_pos₁,
              Finset.mem_insert_self _ _,
              Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)

      have hConnToZ1 : ∀ q ∈ lkVerts₀, Relation.ReflTransGen R' q (vMap z₁) := by
        intro q hq
        obtain ⟨s', hs', hq_s'⟩ := (Finset.mem_filter.mp hq).2
        rcases List.mem_map.mp hs' with ⟨t', ht'_flt, rfl⟩
        obtain ⟨ht'_tets, hv12_dec⟩ := List.mem_filter.mp ht'_flt
        have hv12_t' : ({v₁₀, v₂₀} : Finset (Fin N')) ⊆ zhTetFinset t' :=
          of_decide_eq_true hv12_dec
        obtain ⟨t₁, ht₁, ht'_em, hvmap⟩ := hParentVMap₀ t' ht'_tets
        have hSub_t₁ : (dTriFinset σ₀).image vAnn ⊆ zhTetFinset t₁ := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          rcases hSpan i hi with hp1_i | hp2_i
          · exact hvmap u₁ (hv12_t' (Finset.mem_insert_self _ _)) i hp1_i
          · exact hvmap u₂
              (hv12_t' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) i hp2_i
        obtain ⟨w_t, hlk_t₁, _, hExh_t⟩ := hLocalSpan t₁ ht₁ hSub_t₁
        rcases hExh_t t' ht'_em hv12_t' with hs_eq1 | hs_eq2
        · rw [hs_eq1] at hq_s'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq_s'
          rcases hq_s' with rfl | rfl
          · exact Relation.ReflTransGen.single
              ⟨{emb_out w_t, vMap z₁}, hlk_t₁,
                Finset.mem_insert_self _ _,
                Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
          · exact Relation.ReflTransGen.refl
        · rw [hs_eq2] at hq_s'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq_s'
          rcases hq_s' with rfl | rfl
          · exact Relation.ReflTransGen.single
              ⟨{emb_out w_t, vMap z₁}, hlk_t₁,
                Finset.mem_insert_self _ _,
                Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
          · exact hWalk_z2_z1

      refine ⟨⟨vMap z₁, hvz₁_mem⟩, ?_⟩
      intro q₁ hq₁ q₂ hq₂
      exact (hConnToZ1 q₁ hq₁).trans (hSymmR' (hConnToZ1 q₂ hq₂))
    · rw [hLe_eq] at hMult2; simp only [List.length_cons] at hMult2; omega

  · 
    
    
    have hEx_c₀ : ∃ c₀ ∈ dTriFinset σ₀, p₁ c₀ = 0 ∧ p₂ c₀ = 0 := by
      by_contra hAll
      apply hSpan
      intro i hi
      by_contra hni
      apply hAll
      refine ⟨i, hi, ?_, ?_⟩
      · have hle : p₁ i ≤ 0 := by
          by_contra hgt
          exact hni (Or.inl (lt_of_not_ge hgt))
        exact le_antisymm hle (hp₁_σ₀.1 i)
      · have hle : p₂ i ≤ 0 := by
          by_contra hgt
          exact hni (Or.inr (lt_of_not_ge hgt))
        exact le_antisymm hle (hp₂_σ₀.1 i)

    obtain ⟨c₀, hc₀_σ, hp₁_c₀, hp₂_c₀⟩ := hEx_c₀
    obtain ⟨hd12, hd23, hd31⟩ := hAnn1_dist σ₀ hσ₀
    have hEx_a₀b₀ : ∃ a₀ b₀ : Fin C_ann.card,
        a₀ ≠ b₀ ∧
        (a₀, b₀) ∈ combDirEdges tris_ann ∧
        ({a₀, b₀} : Finset (Fin C_ann.card)) ⊆ dTriFinset σ₀ ∧
        dTriFinset σ₀ ⊆ insert c₀ {a₀, b₀} := by
      have hc₀_3 : c₀ = σ₀.1 ∨ c₀ = σ₀.2.1 ∨ c₀ = σ₀.2.2 := by
        simpa only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] using hc₀_σ
      rcases hc₀_3 with rfl | rfl | rfl
      · refine ⟨σ₀.2.1, σ₀.2.2, hd23, List.mem_flatMap.mpr ⟨σ₀, hσ₀, by simp⟩, ?_, ?_⟩
        · intro x hx; change x ∈ ({σ₀.1, σ₀.2.1, σ₀.2.2} : Finset _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl <;> simp
        · exact Finset.Subset.rfl
      · refine ⟨σ₀.2.2, σ₀.1, hd31, List.mem_flatMap.mpr ⟨σ₀, hσ₀, by simp⟩, ?_, ?_⟩
        · intro x hx; change x ∈ ({σ₀.1, σ₀.2.1, σ₀.2.2} : Finset _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl <;> simp
        · intro x hx; change x ∈ ({σ₀.1, σ₀.2.1, σ₀.2.2} : Finset _) at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl <;> simp
      · refine ⟨σ₀.1, σ₀.2.1, hd12, List.mem_flatMap.mpr ⟨σ₀, hσ₀, by simp⟩, ?_, ?_⟩
        · intro x hx; change x ∈ ({σ₀.1, σ₀.2.1, σ₀.2.2} : Finset _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl <;> simp
        · intro x hx; change x ∈ ({σ₀.1, σ₀.2.1, σ₀.2.2} : Finset _) at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl <;> simp

    obtain ⟨a₀, b₀, ha₀b₀_ne, ha₀b₀_dir, ha₀b₀_σ₀, hσ₀_sub_c⟩ := hEx_a₀b₀
    have hp₁_a₀b₀ : p₁ ∈ zhSimplexCarrier C_ann.card {a₀, b₀} := by
      refine ⟨hp₁_σ₀.1, hp₁_σ₀.2.1, ?_⟩
      intro j hj
      by_cases hjc : j = c₀
      · exact hjc ▸ hp₁_c₀
      · refine hp₁_σ₀.2.2 j (fun hj_σ => ?_)
        have hj_ins := hσ₀_sub_c hj_σ
        rcases Finset.mem_insert.mp hj_ins with rfl | hj_ab
        · exact hjc rfl
        · exact hj hj_ab
    have hp₂_a₀b₀ : p₂ ∈ zhSimplexCarrier C_ann.card {a₀, b₀} := by
      refine ⟨hp₂_σ₀.1, hp₂_σ₀.2.1, ?_⟩
      intro j hj
      by_cases hjc : j = c₀
      · exact hjc ▸ hp₂_c₀
      · refine hp₂_σ₀.2.2 j (fun hj_σ => ?_)
        have hj_ins := hσ₀_sub_c hj_σ
        rcases Finset.mem_insert.mp hj_ins with rfl | hj_ab
        · exact hjc rfl
        · exact hj hj_ab

    have hEdgeSingleOfZero : ∀ {x y : Fin C_ann.card} {p : Fin C_ann.card → ℝ},
        x ≠ y → p ∈ zhSimplexCarrier C_ann.card {x, y} → p x = 0 → p = Pi.single y 1 := by
      intro x y p hxy hp hpx
      have hsum : p x + p y = 1 := by
        rw [← Finset.sum_pair hxy,
          Finset.sum_subset (Finset.subset_univ {x, y}) (fun j _ hj => hp.2.2 j hj)]
        exact hp.2.1
      have hpy : p y = 1 := by linarith
      funext j
      by_cases hjy : j = y
      · subst hjy; rw [hpy, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hjy]
        by_cases hjx : j = x
        · exact hjx ▸ hpx
        · exact hp.2.2 j (by simp [hjx, hjy])

    have hPos_a₀ : 0 < p₁ a₀ ∨ 0 < p₂ a₀ := by
      by_contra hnot
      have hp1_0 : p₁ a₀ = 0 := le_antisymm (by
        by_contra hgt; exact hnot (Or.inl (lt_of_not_ge hgt))) (hp₁_a₀b₀.1 a₀)
      have hp2_0 : p₂ a₀ = 0 := le_antisymm (by
        by_contra hgt; exact hnot (Or.inr (lt_of_not_ge hgt))) (hp₂_a₀b₀.1 a₀)
      have hu1_c : u₁ = cornerOf b₀ :=
        hCorner_uniq b₀ u₁ (hEdgeSingleOfZero ha₀b₀_ne hp₁_a₀b₀ hp1_0)
      have hu2_c : u₂ = cornerOf b₀ :=
        hCorner_uniq b₀ u₂ (hEdgeSingleOfZero ha₀b₀_ne hp₂_a₀b₀ hp2_0)
      exact hu_ne (hu1_c.trans hu2_c.symm)

    have hPos_b₀ : 0 < p₁ b₀ ∨ 0 < p₂ b₀ := by
      by_contra hnot
      have hp1_0 : p₁ b₀ = 0 := le_antisymm (by
        by_contra hgt; exact hnot (Or.inl (lt_of_not_ge hgt))) (hp₁_a₀b₀.1 b₀)
      have hp2_0 : p₂ b₀ = 0 := le_antisymm (by
        by_contra hgt; exact hnot (Or.inr (lt_of_not_ge hgt))) (hp₂_a₀b₀.1 b₀)
      have hPairSwap : ({a₀, b₀} : Finset (Fin C_ann.card)) = {b₀, a₀} := Finset.pair_comm a₀ b₀
      have hu1_c : u₁ = cornerOf a₀ :=
        hCorner_uniq a₀ u₁ (hEdgeSingleOfZero ha₀b₀_ne.symm (hPairSwap ▸ hp₁_a₀b₀) hp1_0)
      have hu2_c : u₂ = cornerOf a₀ :=
        hCorner_uniq a₀ u₂ (hEdgeSingleOfZero ha₀b₀_ne.symm (hPairSwap ▸ hp₂_a₀b₀) hp2_0)
      exact hu_ne (hu1_c.trans hu2_c.symm)

    have hSortedCoarse : ∃ a b : Fin C_ann.card,
        a < b ∧
        ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) ∧
        ({a, b} : Finset (Fin C_ann.card)) ⊆ dTriFinset σ₀ ∧
        p₁ ∈ zhSimplexCarrier C_ann.card {a, b} ∧
        p₂ ∈ zhSimplexCarrier C_ann.card {a, b} ∧
        (0 < p₁ a ∨ 0 < p₂ a) ∧
        (0 < p₁ b ∨ 0 < p₂ b) := by
      rcases lt_or_gt_of_ne ha₀b₀_ne with hlt | hgt
      · exact ⟨a₀, b₀, hlt, Or.inl ha₀b₀_dir, ha₀b₀_σ₀, hp₁_a₀b₀, hp₂_a₀b₀, hPos_a₀, hPos_b₀⟩
      · have hSwap : ({a₀, b₀} : Finset (Fin C_ann.card)) = {b₀, a₀} := Finset.pair_comm a₀ b₀
        exact ⟨b₀, a₀, hgt, Or.inr ha₀b₀_dir, hSwap ▸ ha₀b₀_σ₀,
          hSwap ▸ hp₁_a₀b₀, hSwap ▸ hp₂_a₀b₀, hPos_b₀, hPos_a₀⟩

    obtain ⟨a, b, hab_lt, hDir_ab, hab_σ₀, hp₁_ab, hp₂_ab, hpa_pos, hpb_pos⟩ := hSortedCoarse
    have hab_ne : a ≠ b := ne_of_lt hab_lt
    let va : Fin K₁.n := vAnn a
    let vb : Fin K₁.n := vAnn b
    have hvab_ne : va ≠ vb := fun h => hab_ne (hInj_vAnn h)

    
    obtain ⟨t_pos, ht_pos, hSub_pos⟩ := hCoarseWing σ₀ hσ₀
    have hvab_pos : ({va, vb} : Finset (Fin K₁.n)) ⊆ zhTetFinset t_pos := by
      intro z hz
      apply hSub_pos
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_image_of_mem vAnn (hab_σ₀ (Finset.mem_insert_self _ _))
      · rw [Finset.mem_singleton.mp hz']
        exact Finset.mem_image_of_mem vAnn
          (hab_σ₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    let lkE₁ : List (Finset (Fin K₁.n)) :=
      (K₁.tets.filter (fun t₁ =>
        decide (({va, vb} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁))).map
        (fun t₁ => zhTetFinset t₁ \ {va, vb})
    let lkV₁ : Finset (Fin K₁.n) :=
      Finset.univ.filter (fun z : Fin K₁.n => ∃ s ∈ lkE₁, z ∈ s)
    have hConn₁ : IsSimpleGraphConn lkV₁ lkE₁ :=
      hEdgeK₁ va vb hvab_ne ⟨t_pos, ht_pos, hvab_pos⟩

    have hPar_ab : ∀ t' ∈ tets', ({v₁₀, v₂₀} : Finset (Fin N')) ⊆ zhTetFinset t' →
        ∃ t₁ ∈ K₁.tets,
          t' ∈ cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ ∧
          ({va, vb} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ := by
      intro t' ht' hv12
      obtain ⟨t₁, ht₁, ht'_em, hvmap⟩ := hParentVMap₀ t' ht'
      refine ⟨t₁, ht₁, ht'_em, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · rcases hpa_pos with h1 | h2
        · exact hvmap u₁ (hv12 (Finset.mem_insert_self _ _)) a h1
        · exact hvmap u₂ (hv12 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) a h2
      · rw [Finset.mem_singleton.mp hz']
        rcases hpb_pos with h1 | h2
        · exact hvmap u₁ (hv12 (Finset.mem_insert_self _ _)) b h1
        · exact hvmap u₂ (hv12 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) b h2

    
    have hPatchPosUniq : ∀ (a' b' : Fin C_ann.card) (σ : CombTri C_ann.card),
        σ ∈ tris_ann →
        (a', b') ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] →
        p₁ ∈ zhSimplexCarrier C_ann.card {a', b'} →
        p₂ ∈ zhSimplexCarrier C_ann.card {a', b'} →
        ∃ τ_σ : CombTri N₂,
          τ_σ ∈ cut2epPatchTris σ tris₂ ι_surf ∧
          e_u ⊆ dTriFinset τ_σ ∧
          ∀ τ ∈ cut2epPatchTris σ tris₂ ι_surf, e_u ⊆ dTriFinset τ → τ = τ_σ := by
      intro a' b' σ hσ h_tri hp₁' hp₂'
      have h_dir' : (a', b') ∈ combDirEdges tris_ann :=
        List.mem_flatMap.mpr ⟨σ, hσ, h_tri⟩
      obtain ⟨ch', h2', hnodup', _, _, hstep', hmem', hedge'⟩ :=
        hChainEx a' b' (Or.inl h_dir')
      have he_supp' : ∀ u ∈ e_u, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {a', b'} := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hp₁'
        · rw [Finset.mem_singleton.mp hu']; exact hp₂'
      obtain ⟨k₀, hk₀, he_k₀⟩ := hedge' e_u he_F₂ he_supp'
      have hBoth :=
        (hPatchChain a' b' (Or.inl h_dir') ch' h2' hnodup' hstep' hmem').2 h_dir' σ hσ h_tri
      obtain ⟨τ_σ, ⟨hτ_σ_P, hτ_σ_sub, hτ_σ_dir⟩, hτ_σ_uniq⟩ := hBoth.1 k₀ hk₀
      refine ⟨τ_σ, hτ_σ_P, he_k₀ ▸ hτ_σ_sub, ?_⟩
      intro τ hτ_P he_τ
      have hu₁_τ : u₁ ∈ dTriFinset τ := he_τ (Finset.mem_insert_self _ _)
      have hu₂_τ : u₂ ∈ dTriFinset τ :=
        he_τ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      obtain ⟨k', hk', he_k', hdir_k'⟩ := hBoth.2 τ hτ_P u₁ hu₁_τ u₂ hu₂_τ hu_ne hp₁' hp₂'
      have hPairEq :
          ({ch'[k']'(Nat.lt_of_succ_lt hk'), ch'[k' + 1]'hk'} : Finset (Fin N₂)) =
            {ch'[k₀]'(Nat.lt_of_succ_lt hk₀), ch'[k₀ + 1]'hk₀} :=
        he_k'.symm.trans he_k₀
      have hk'_mem0 : ch'[k']'(Nat.lt_of_succ_lt hk') ∈
          ({ch'[k₀]'(Nat.lt_of_succ_lt hk₀), ch'[k₀ + 1]'hk₀} : Finset (Fin N₂)) := by
        rw [← hPairEq]; exact Finset.mem_insert_self _ _
      have hk'_mem1 : ch'[k' + 1]'hk' ∈
          ({ch'[k₀]'(Nat.lt_of_succ_lt hk₀), ch'[k₀ + 1]'hk₀} : Finset (Fin N₂)) := by
        rw [← hPairEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk'_mem0 hk'_mem1
      have hk_eq : k' = k₀ := by
        rcases hk'_mem0 with h00 | h01 <;> rcases hk'_mem1 with h10 | h11
        · exact (List.Nodup.getElem_inj_iff hnodup').mp h00
        · exact (List.Nodup.getElem_inj_iff hnodup').mp h00
        · have e1 : k' = k₀ + 1 := (List.Nodup.getElem_inj_iff hnodup').mp h01
          have e2 : k' + 1 = k₀ := (List.Nodup.getElem_inj_iff hnodup').mp h10
          omega
        · have e1 : k' = k₀ + 1 := (List.Nodup.getElem_inj_iff hnodup').mp h01
          have e2 : k' + 1 = k₀ + 1 := (List.Nodup.getElem_inj_iff hnodup').mp h11
          omega
      subst hk_eq
      exact hτ_σ_uniq τ ⟨hτ_P, he_k₀ ▸ he_τ, hdir_k'⟩

    have hPatchEdgeUniq : ∀ σ ∈ tris_ann, ({a, b} : Finset (Fin C_ann.card)) ⊆ dTriFinset σ →
        ∃ (z_σ : Fin N₂) (τ_σ : CombTri N₂),
          τ_σ ∈ cut2epPatchTris σ tris₂ ι_surf ∧
          z_σ ∉ e_u ∧
          dTriFinset τ_σ = insert z_σ e_u ∧
          (∀ τ ∈ cut2epPatchTris σ tris₂ ι_surf, e_u ⊆ dTriFinset τ → τ = τ_σ) := by
      intro σ hσ hab_σ
      have ha_σ : a ∈ ({σ.1, σ.2.1, σ.2.2} : Finset (Fin C_ann.card)) :=
        hab_σ (Finset.mem_insert_self _ _)
      have hb_σ : b ∈ ({σ.1, σ.2.1, σ.2.2} : Finset (Fin C_ann.card)) :=
        hab_σ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hDirTri : (a, b) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] ∨
          (b, a) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_σ hb_σ
        rcases ha_σ with rfl | rfl | rfl <;> rcases hb_σ with rfl | rfl | rfl
        · exact absurd rfl hab_ne
        · exact Or.inl (by simp)
        · exact Or.inr (by simp)
        · exact Or.inr (by simp)
        · exact absurd rfl hab_ne
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inr (by simp)
        · exact absurd rfl hab_ne
      have hEx_τ : ∃ τ_σ : CombTri N₂,
          τ_σ ∈ cut2epPatchTris σ tris₂ ι_surf ∧
          e_u ⊆ dTriFinset τ_σ ∧
          ∀ τ ∈ cut2epPatchTris σ tris₂ ι_surf, e_u ⊆ dTriFinset τ → τ = τ_σ := by
        rcases hDirTri with hab_t | hba_t
        · exact hPatchPosUniq a b σ hσ hab_t hp₁_ab hp₂_ab
        · have hSwap : ({a, b} : Finset (Fin C_ann.card)) = {b, a} := Finset.pair_comm a b
          exact hPatchPosUniq b a σ hσ hba_t (hSwap ▸ hp₁_ab) (hSwap ▸ hp₂_ab)
      obtain ⟨τ_σ, hτ_σ_P, he_τ_σ, hτ_σ_uniq⟩ := hEx_τ
      have hτ_σ_tris : τ_σ ∈ tris₂ := (hPatchTris_mem σ τ_σ hτ_σ_P).1
      have hCard_τ_σ : (dTriFinset τ_σ).card = 3 := hTriCard3 τ_σ (hTris2_dist τ_σ hτ_σ_tris)
      have hSdiff1 : (dTriFinset τ_σ \ e_u).card = 1 := by
        rw [Finset.card_sdiff_of_subset he_τ_σ, hCard_τ_σ, he_u_card]
      obtain ⟨z_σ, hz_σ_eq⟩ := Finset.card_eq_one.mp hSdiff1
      have hz_σ_not : z_σ ∉ e_u :=
        (Finset.mem_sdiff.mp (hz_σ_eq ▸ Finset.mem_singleton_self z_σ)).2
      have hτ_σ_ins : dTriFinset τ_σ = insert z_σ e_u := by
        calc dTriFinset τ_σ = dTriFinset τ_σ \ e_u ∪ e_u :=
              (Finset.sdiff_union_of_subset he_τ_σ).symm
          _ = {z_σ} ∪ e_u := by rw [hz_σ_eq]
          _ = insert z_σ e_u := Finset.singleton_union z_σ e_u
      exact ⟨z_σ, τ_σ, hτ_σ_P, hz_σ_not, hτ_σ_ins, hτ_σ_uniq⟩

    
    let zOfCand : CombTri C_ann.card → Fin N' := fun σ' =>
      @dite _ (σ' ∈ tris_ann ∧ ({a, b} : Finset (Fin C_ann.card)) ⊆ dTriFinset σ')
        (Classical.propDecidable _)
        (fun h => vMap (Classical.choose (hPatchEdgeUniq σ' h.1 h.2)))
        (fun _ => v₁₀)

    let φ : Fin K₁.n → Fin N' := fun y =>
      if hy : y ∈ C_ann then
        let c := C_ann.equivFin ⟨y, hy⟩
        match tris_ann.find? (fun σ' => decide (dTriFinset σ' = insert c {a, b})) with
        | some σ' => zOfCand σ'
        | none => v₁₀
      else
        emb_out ⟨y, hy⟩

    have hφ_out : ∀ y : {w : Fin K₁.n // w ∉ C_ann}, φ y.1 = emb_out y := by
      intro y
      dsimp only [φ]
      rw [hDiteNeg y.2]

    have hφ_wing : ∀ (c : Fin C_ann.card) (σ : CombTri C_ann.card)
        (hσ : σ ∈ tris_ann) (hab_σ : ({a, b} : Finset (Fin C_ann.card)) ⊆ dTriFinset σ),
        dTriFinset σ = insert c {a, b} →
        φ (vAnn c) = vMap (Classical.choose (hPatchEdgeUniq σ hσ hab_σ)) := by
      intro c σ hσ hab_σ hσ_eq
      have hvc : vAnn c ∈ C_ann := (C_ann.equivFin.symm c).2
      have hc_eq : C_ann.equivFin ⟨vAnn c, hvc⟩ = c := by
        have hSub : (⟨vAnn c, hvc⟩ : ↥C_ann) = C_ann.equivFin.symm c := Subtype.ext rfl
        rw [hSub, C_ann.equivFin.apply_symm_apply]
      have hFind_c :
          tris_ann.find? (fun σ' => decide (dTriFinset σ' = insert c {a, b})) = some σ := by
        cases hfind : tris_ann.find? (fun σ' => decide (dTriFinset σ' = insert c {a, b})) with
        | none =>
          exfalso
          exact List.find?_eq_none.mp hfind σ hσ (decide_eq_true hσ_eq)
        | some σ' =>
          have hσ'_mem : σ' ∈ tris_ann := List.mem_of_find?_eq_some hfind
          have hsome := List.find?_some hfind
          have hσ'_eq : dTriFinset σ' = dTriFinset σ :=
            (of_decide_eq_true hsome).trans hσ_eq.symm
          exact congrArg some (List.inj_on_of_nodup_map hAnn1_nodup hσ'_mem hσ hσ'_eq)
      dsimp only [φ]
      rw [hDitePos hvc, hc_eq, hFind_c]
      dsimp only [zOfCand]
      rw [hDitePos (And.intro hσ hab_σ)]

    
    have hLocalCoarse : ∀ t₁ ∈ K₁.tets,
        ({va, vb} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ →
        let s_K := zhTetFinset t₁ \ {va, vb}
        (∃ t' ∈ cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁,
          ({v₁₀, v₂₀} : Finset (Fin N')) ⊆ zhTetFinset t' ∧
          zhTetFinset t' \ {v₁₀, v₂₀} = s_K.image φ) ∧
        (∀ t' ∈ cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁,
          ({v₁₀, v₂₀} : Finset (Fin N')) ⊆ zhTetFinset t' →
          zhTetFinset t' \ {v₁₀, v₂₀} = s_K.image φ) := by
      intro t₁ ht₁ hvab_sub
      dsimp only
      let s_K : Finset (Fin K₁.n) := zhTetFinset t₁ \ {va, vb}
      have hvab_inter : ({va, vb} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ ∩ C_ann := by
        intro z hz
        refine Finset.mem_inter.mpr ⟨hvab_sub hz, ?_⟩
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact (C_ann.equivFin.symm a).2
        · rw [Finset.mem_singleton.mp hz']; exact (C_ann.equivFin.symm b).2
      have hGe2 : 2 ≤ (zhTetFinset t₁ ∩ C_ann).card := by
        rw [← Finset.card_pair hvab_ne]
        exact Finset.card_le_card hvab_inter
      have hSdiff_ne : (zhTetFinset t₁ \ C_ann).card ≠ 0 := by
        intro h0
        exact hNotSubC t₁ ht₁
          (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0))
      have hLe3 : (zhTetFinset t₁ ∩ C_ann).card ≤ 3 := by
        have hsum := Finset.card_inter_add_card_sdiff (zhTetFinset t₁) C_ann
        have h4 := hCard4_K1 t₁ ht₁
        omega
      have hCardCases : (zhTetFinset t₁ ∩ C_ann).card = 2 ∨
          (zhTetFinset t₁ ∩ C_ann).card = 3 := by omega

      rcases hCardCases with hCard2 | hCard3
      · 
        have hInter_ab : zhTetFinset t₁ ∩ C_ann = {va, vb} :=
          (Finset.eq_of_subset_of_card_le hvab_inter
            (by rw [hCard2, Finset.card_pair hvab_ne])).symm
        have hSdiff2 : (zhTetFinset t₁ \ C_ann).card = 2 := by
          have hsum := Finset.card_inter_add_card_sdiff (zhTetFinset t₁) C_ann
          have h4 := hCard4_K1 t₁ ht₁
          omega
        have hin2 : (inC_of t₁).length = 2 := (hInLen t₁).trans hCard2
        have hout2 : (outC_of t₁).length = 2 := (hOutLen t₁).trans hSdiff2
        have hinC_pw : (inC_of t₁).Pairwise (· < ·) :=
          (List.pairwise_lt_finRange C_ann.card).filter _
        rcases hin_eq : inC_of t₁ with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, rest_i⟩⟩⟩
        · rw [hin_eq] at hin2; simp only [List.length_nil] at hin2; omega
        · rw [hin_eq] at hin2; simp only [List.length_cons, List.length_nil] at hin2; omega
        · rcases hout_eq : outC_of t₁ with _ | ⟨x_a, _ | ⟨x_b, _ | ⟨x_c, rest_x⟩⟩⟩
          · rw [hout_eq] at hout2; simp only [List.length_nil] at hout2; omega
          · rw [hout_eq] at hout2; simp only [List.length_cons, List.length_nil] at hout2; omega
          · have hi01_lt : i₀ < i₁ := by
              rw [hin_eq] at hinC_pw
              exact (List.pairwise_cons.mp hinC_pw).1 i₁ (List.mem_singleton_self i₁)
            have ha_in : a ∈ ([i₀, i₁] : List (Fin C_ann.card)) := by
              rw [← hin_eq, hInMem t₁ a]
              exact hvab_sub (Finset.mem_insert_self _ _)
            have hb_in : b ∈ ([i₀, i₁] : List (Fin C_ann.card)) := by
              rw [← hin_eq, hInMem t₁ b]
              exact hvab_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_in hb_in
            have hi_ab : i₀ = a ∧ i₁ = b := by
              rcases ha_in with rfl | rfl <;> rcases hb_in with rfl | rfl
              · exact False.elim (lt_irrefl _ hab_lt)
              · exact ⟨rfl, rfl⟩
              · exact False.elim (lt_asymm hab_lt hi01_lt)
              · exact False.elim (lt_irrefl _ hab_lt)
            rcases hi_ab with ⟨hi0_eq, hi1_eq⟩
            rw [hi0_eq, hi1_eq] at hin_eq

            have hsK_eq : s_K = {x_a.1, x_b.1} := by
              have hOut_eq := hOutSet t₁
              rw [hout_eq] at hOut_eq
              have hSdiff_xab : zhTetFinset t₁ \ C_ann = {x_a.1, x_b.1} := by
                simpa using hOut_eq.symm
              dsimp only [s_K]
              rw [← hSdiff_xab]
              ext z
              simp only [Finset.mem_sdiff]
              constructor
              · rintro ⟨hzt, hnvab⟩
                refine ⟨hzt, fun hzC => hnvab ?_⟩
                rw [← hInter_ab]
                exact Finset.mem_inter.mpr ⟨hzt, hzC⟩
              · rintro ⟨hzt, hnzC⟩
                refine ⟨hzt, fun hzvab => hnzC ?_⟩
                have hz_int : z ∈ zhTetFinset t₁ ∩ C_ann := by
                  rw [hInter_ab]; exact hzvab
                exact (Finset.mem_inter.mp hz_int).2

            have hsK_img : s_K.image φ = {emb_out x_a, emb_out x_b} := by
              rw [hsK_eq, Finset.image_insert, Finset.image_singleton, hφ_out x_a, hφ_out x_b]

            let b_ori : Bool := zhTetHasOrientedFace t₁ x_b.1 va vb
            let w₀ : {w : Fin K₁.n // w ∉ C_ann} :=
              @ite _ (b_ori = true) (Classical.propDecidable _) x_a x_b
            let w₁' : {w : Fin K₁.n // w ∉ C_ann} :=
              @ite _ (b_ori = true) (Classical.propDecidable _) x_b x_a
            have hw01_eq : ({emb_out w₀, emb_out w₁'} : Finset (Fin N')) = s_K.image φ := by
              rw [hsK_img]
              dsimp only [w₀, w₁']
              by_cases hb_ori : b_ori = true
              · rw [hItePos hb_ori, hItePos hb_ori]
              · rw [hIteNeg hb_ori, hIteNeg hb_ori, Finset.pair_comm]

            set ch := cut2epzChCan tris_ann tris₂ ι_surf a b
            have hEmit2 : cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ =
                (List.finRange (ch.length - 1)).map (fun k =>
                  let u₀ := ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
                  let u₁ := ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
                  (emb_out w₀, emb_out w₁', vMap u₀, vMap u₁)) := by
              dsimp only [cut2epzEmitTet]
              rw [hInCEq t₁, hOutCEq t₁, hin_eq, hout_eq]

            obtain ⟨hCh2, _, _, _, hChEdge⟩ := hChCan_spec a b hDir_ab
            have he_supp_ab :
                ∀ u ∈ e_u, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {a, b} := by
              intro u hu
              rcases Finset.mem_insert.mp hu with rfl | hu'
              · exact hp₁_ab
              · rw [Finset.mem_singleton.mp hu']; exact hp₂_ab
            obtain ⟨k₀, hk₀, he_k₀⟩ := hChEdge e_u he_F₂ he_supp_ab
            have hk₀_ch : k₀ + 1 < ch.length := hk₀
            let kf₀ : Fin (ch.length - 1) := ⟨k₀, by omega⟩
            let t'_k₀ : Fin N' × Fin N' × Fin N' × Fin N' :=
              (emb_out w₀, emb_out w₁', vMap (ch[k₀]'(Nat.lt_of_succ_lt hk₀)),
               vMap (ch[k₀ + 1]'hk₀))
            have ht'_k₀_em : t'_k₀ ∈ cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ := by
              rw [hEmit2]
              exact List.mem_map.mpr ⟨kf₀, List.mem_finRange kf₀, rfl⟩
            have hvMap_k₀ :
                ({vMap (ch[k₀]'(Nat.lt_of_succ_lt hk₀)), vMap (ch[k₀ + 1]'hk₀)} :
                  Finset (Fin N')) = {v₁₀, v₂₀} := by
              have hImg := congrArg (Finset.image vMap) he_k₀.symm
              simpa only [e_u, v₁₀, v₂₀, Finset.image_insert, Finset.image_singleton] using hImg

            have hSdiffPair :
                ((s_K.image φ) ∪ {v₁₀, v₂₀}) \ {v₁₀, v₂₀} = s_K.image φ := by
              rw [hsK_img]
              ext q
              simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
                Finset.mem_singleton]
              constructor
              · rintro ⟨hq_x | hq_v, hnot_v⟩
                · exact hq_x
                · exact False.elim (hnot_v hq_v)
              · intro hq_x
                refine ⟨Or.inl hq_x, ?_⟩
                rcases hq_x with rfl | rfl <;> rintro (h | h)
                · exact hNe_emb_vMap x_a u₁ h
                · exact hNe_emb_vMap x_a u₂ h
                · exact hNe_emb_vMap x_b u₁ h
                · exact hNe_emb_vMap x_b u₂ h

            constructor
            · refine ⟨t'_k₀, ht'_k₀_em, ?_, ?_⟩
              · rw [hTet4Union, hw01_eq, hvMap_k₀]
                exact Finset.subset_union_right
              · rw [hTet4Union, hw01_eq, hvMap_k₀]
                exact hSdiffPair
            · intro t' ht'_em hv12_t'
              rw [hEmit2] at ht'_em
              rcases List.mem_map.mp ht'_em with ⟨kf, _, rfl⟩
              have hk0 : kf.val < ch.length := Nat.lt_of_lt_of_le kf.isLt (Nat.sub_le _ _)
              have hk1 : kf.val + 1 < ch.length := Nat.add_lt_of_lt_sub kf.isLt
              let pair_k : Finset (Fin N') := {vMap (ch[kf.val]'hk0), vMap (ch[kf.val + 1]'hk1)}
              have ht'_union :
                  zhTetFinset
                    (emb_out w₀, emb_out w₁', vMap (ch[kf.val]'hk0), vMap (ch[kf.val + 1]'hk1)) =
                    (s_K.image φ) ∪ pair_k := by
                rw [hTet4Union, hw01_eq]
              have hv12_sub_k : ({v₁₀, v₂₀} : Finset (Fin N')) ⊆ pair_k := by
                intro q hq
                have hq_un : q ∈ (s_K.image φ) ∪ pair_k := ht'_union ▸ hv12_t' hq
                rcases Finset.mem_union.mp hq_un with hq_sK | hq_pk
                · exfalso
                  rw [hsK_img] at hq_sK
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hq hq_sK
                  rcases hq_sK with rfl | rfl <;> rcases hq with h | h
                  · exact hNe_emb_vMap x_a u₁ h
                  · exact hNe_emb_vMap x_a u₂ h
                  · exact hNe_emb_vMap x_b u₁ h
                  · exact hNe_emb_vMap x_b u₂ h
                · exact hq_pk
              have hCard_pk : pair_k.card ≤ 2 := by
                dsimp only [pair_k]
                have hle := Finset.card_insert_le (vMap (ch[kf.val]'hk0))
                  ({vMap (ch[kf.val + 1]'hk1)} : Finset (Fin N'))
                rw [Finset.card_singleton] at hle
                exact hle
              have hpk_eq : pair_k = {v₁₀, v₂₀} :=
                (Finset.eq_of_subset_of_card_le hv12_sub_k
                  (by rw [Finset.card_pair hv_ne]; exact hCard_pk)).symm
              rw [ht'_union, hpk_eq]
              exact hSdiffPair
          · rw [hout_eq] at hout2; simp only [List.length_cons] at hout2; omega
        · rw [hin_eq] at hin2; simp only [List.length_cons] at hin2; omega

      · 
        let s_in : Finset (Fin C_ann.card) := (inC_of t₁).toFinset
        have hs_in_card : s_in.card = 3 := by
          have hnodup : (inC_of t₁).Nodup := (List.nodup_finRange C_ann.card).filter _
          exact (List.toFinset_card_of_nodup hnodup).trans ((hInLen t₁).trans hCard3)
        have hs_in_img : s_in.image vAnn = zhTetFinset t₁ ∩ C_ann := by
          rw [← hInSet t₁]
          ext z
          simp [s_in, List.mem_toFinset, List.mem_map]
        have hs_in_sub : s_in.image vAnn ⊆ zhTetFinset t₁ := by
          rw [hs_in_img]
          exact Finset.inter_subset_left
        have hab_s_in : ({a, b} : Finset (Fin C_ann.card)) ⊆ s_in := by
          intro i hi
          rw [List.mem_toFinset, hInMem t₁ i]
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact hvab_sub (Finset.mem_insert_self _ _)
          · rw [Finset.mem_singleton.mp hi']
            exact hvab_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hSdiff_in1 : (s_in \ {a, b}).card = 1 := by
          rw [Finset.card_sdiff_of_subset hab_s_in, hs_in_card, Finset.card_pair hab_ne]
        obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hSdiff_in1
        have hc_not_ab : c ∉ ({a, b} : Finset (Fin C_ann.card)) :=
          (Finset.mem_sdiff.mp (hc_eq ▸ Finset.mem_singleton_self c)).2
        have hs_in_ins : s_in = insert c {a, b} := by
          calc s_in = s_in \ {a, b} ∪ {a, b} := (Finset.sdiff_union_of_subset hab_s_in).symm
            _ = {c} ∪ {a, b} := by rw [hc_eq]
            _ = insert c {a, b} := Finset.singleton_union c {a, b}

        obtain ⟨σ, hσ, hσ_s_in⟩ := hCoarseTri t₁ ht₁ s_in hs_in_card hs_in_sub
        have hσ_ins : dTriFinset σ = insert c {a, b} := hσ_s_in.trans hs_in_ins
        have hab_σ : ({a, b} : Finset (Fin C_ann.card)) ⊆ dTriFinset σ := hσ_s_in.symm ▸ hab_s_in
        have hInter_σ : zhTetFinset t₁ ∩ C_ann = (dTriFinset σ).image vAnn := by
          rw [hσ_s_in, hs_in_img]

        obtain ⟨w, hw_sdiff, hFwd, hBwd⟩ := hEmitCard3 t₁ σ ht₁ hσ hInter_σ
        have hsK_eq : s_K = {w.1, vAnn c} := by
          have ht₁_split : zhTetFinset t₁ =
              (zhTetFinset t₁ ∩ C_ann) ∪ (zhTetFinset t₁ \ C_ann) := by
            ext z
            simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
            by_cases hz : z ∈ C_ann <;> simp [hz]
          rw [hInter_σ, hσ_ins, hw_sdiff] at ht₁_split
          dsimp only [s_K]
          rw [ht₁_split]
          ext z
          simp only [va, vb, Finset.image_insert, Finset.image_singleton, Finset.mem_sdiff,
            Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨(rfl | rfl | rfl) | rfl, hnot_ab⟩
            · exact Or.inr rfl
            · exact False.elim (hnot_ab (Or.inl rfl))
            · exact False.elim (hnot_ab (Or.inr rfl))
            · exact Or.inl rfl
          · rintro (rfl | rfl)
            · refine ⟨Or.inr rfl, ?_⟩
              rintro (h | h)
              · exact w.2 (h ▸ (C_ann.equivFin.symm a).2)
              · exact w.2 (h ▸ (C_ann.equivFin.symm b).2)
            · refine ⟨Or.inl (Or.inl rfl), ?_⟩
              rintro (h | h)
              · exact hc_not_ab (by simp [hInj_vAnn h])
              · exact hc_not_ab (by simp [hInj_vAnn h])

        let z_σ : Fin N₂ := Classical.choose (hPatchEdgeUniq σ hσ hab_σ)
        obtain ⟨τ_σ, hτ_σ_P, hz_σ_not, hτ_σ_ins, hτ_σ_uniq⟩ :=
          Classical.choose_spec (hPatchEdgeUniq σ hσ hab_σ)
        have hsK_img : s_K.image φ = {emb_out w, vMap z_σ} := by
          rw [hsK_eq, Finset.image_insert, Finset.image_singleton, hφ_out w,
            hφ_wing c σ hσ hab_σ hσ_ins]

        obtain ⟨t'_σ, ht'_σ_em, ht'_σ_set⟩ := hFwd τ_σ hτ_σ_P
        rw [hτ_σ_ins] at ht'_σ_set
        obtain ⟨hv12_σ, hsdiff_σ⟩ := hPatchTetSdiff w z_σ t'_σ hz_σ_not ht'_σ_set
        constructor
        · exact ⟨t'_σ, ht'_σ_em, hv12_σ, hsdiff_σ.trans hsK_img.symm⟩
        · intro t' ht'_em hv12_t'
          obtain ⟨τ, hτ_P, ht'_set⟩ := hBwd t' ht'_em
          have he_τ : e_u ⊆ dTriFinset τ := hPatchTetSub w τ t' ht'_set hv12_t'
          have hτ_eq : τ = τ_σ := hτ_σ_uniq τ hτ_P he_τ
          rw [hτ_eq, hτ_σ_ins] at ht'_set
          exact (hPatchTetSdiff w z_σ t' hz_σ_not ht'_set).2.trans hsK_img.symm

    
    have hEdges_iff : ∀ s' : Finset (Fin N'),
        s' ∈ lkEdges₀ ↔ ∃ s_K ∈ lkE₁, s' = s_K.image φ := by
      intro s'
      constructor
      · intro hs'
        rcases List.mem_map.mp hs' with ⟨t', ht'_flt, rfl⟩
        obtain ⟨ht'_tets, hv12_dec⟩ := List.mem_filter.mp ht'_flt
        have hv12_t' : ({v₁₀, v₂₀} : Finset (Fin N')) ⊆ zhTetFinset t' :=
          of_decide_eq_true hv12_dec
        obtain ⟨t₁, ht₁, ht'_em, hvab_t₁⟩ := hPar_ab t' ht'_tets hv12_t'
        have hsK_mem : zhTetFinset t₁ \ {va, vb} ∈ lkE₁ :=
          List.mem_map.mpr ⟨t₁, List.mem_filter.mpr ⟨ht₁, decide_eq_true hvab_t₁⟩, rfl⟩
        exact ⟨zhTetFinset t₁ \ {va, vb}, hsK_mem,
          (hLocalCoarse t₁ ht₁ hvab_t₁).2 t' ht'_em hv12_t'⟩
      · rintro ⟨s_K, hsK_mem, rfl⟩
        rcases List.mem_map.mp hsK_mem with ⟨t₁, ht₁_flt, rfl⟩
        obtain ⟨ht₁, hvab_dec⟩ := List.mem_filter.mp ht₁_flt
        have hvab_t₁ : ({va, vb} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ :=
          of_decide_eq_true hvab_dec
        obtain ⟨t', ht'_em, hv12_t', hsdiff_eq⟩ := (hLocalCoarse t₁ ht₁ hvab_t₁).1
        exact List.mem_map.mpr
          ⟨t', List.mem_filter.mpr
            ⟨List.mem_flatMap.mpr ⟨t₁, ht₁, ht'_em⟩, decide_eq_true hv12_t'⟩, hsdiff_eq⟩

    have hVerts_iff : ∀ q : Fin N', q ∈ lkVerts₀ ↔ ∃ y ∈ lkV₁, φ y = q := by
      intro q
      simp only [lkVerts₀, lkV₁, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨s', hs', hq_s'⟩
        obtain ⟨s_K, hsK_mem, rfl⟩ := (hEdges_iff s').mp hs'
        rcases Finset.mem_image.mp hq_s' with ⟨y, hy_sK, rfl⟩
        exact ⟨y, ⟨s_K, hsK_mem, hy_sK⟩, rfl⟩
      · rintro ⟨y, ⟨s_K, hsK_mem, hy_sK⟩, rfl⟩
        exact ⟨s_K.image φ, (hEdges_iff (s_K.image φ)).mpr ⟨s_K, hsK_mem, rfl⟩,
          Finset.mem_image_of_mem φ hy_sK⟩

    let R₁ : Fin K₁.n → Fin K₁.n → Prop := fun x y => ∃ s_K ∈ lkE₁, x ∈ s_K ∧ y ∈ s_K
    have hPushWalk : ∀ {y₁ y₂ : Fin K₁.n},
        Relation.ReflTransGen R₁ y₁ y₂ → Relation.ReflTransGen R' (φ y₁) (φ y₂) := by
      intro y₁ y₂ hwalk
      refine @Relation.ReflTransGen.head_induction_on _ R₁ y₂
        (fun x _ => Relation.ReflTransGen R' (φ x) (φ y₂)) y₁ hwalk
        Relation.ReflTransGen.refl ?_
      intro x z hxz _ ih
      rcases hxz with ⟨s_K, hsK_mem, hx_sK, hz_sK⟩
      exact Relation.ReflTransGen.head
        ⟨s_K.image φ, (hEdges_iff (s_K.image φ)).mpr ⟨s_K, hsK_mem, rfl⟩,
          Finset.mem_image_of_mem φ hx_sK, Finset.mem_image_of_mem φ hz_sK⟩
        ih

    obtain ⟨y₀, hy₀⟩ := hConn₁.1
    refine ⟨⟨φ y₀, (hVerts_iff (φ y₀)).mpr ⟨y₀, hy₀, rfl⟩⟩, ?_⟩
    intro q₁ hq₁ q₂ hq₂
    obtain ⟨y₁, hy₁, rfl⟩ := (hVerts_iff q₁).mp hq₁
    obtain ⟨y₂, hy₂, rfl⟩ := (hVerts_iff q₂).mp hq₂
    exact hPushWalk (hConn₁.2 y₁ hy₁ y₂ hy₂)


theorem cut2epzle_mixed_noncorner_edge_link_conn : ∀ (K₁ : ZHCombMan3)
      (C_ann : Finset (Fin K₁.n))
      (tris_ann : List (CombTri C_ann.card))
      (cyc_m cyc_p : List (Fin C_ann.card))
      (z_m : Fin (cyc_m.length + 1) → ℝ)
      (z_p : Fin (cyc_p.length + 1) → ℝ)
      (N₂ : ℕ)
      (tris₂ : List (CombTri N₂))
      (cyc₂_m cyc₂_p : List (Fin N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C_ann.card → ℝ))
      (pFund : Fin N₂ → ℝ × ℝ),
      (K₁.tets.map zhTetFinset).Nodup →
      (∀ t₁ ∈ K₁.tets, (zhTetFinset t₁).card = 4) →
      IsCut2EOriAnnulus2 C_ann.card tris_ann cyc_m cyc_p →
      (∀ t₁ ∈ K₁.tets, ∀ s : Finset (Fin C_ann.card), s.card = 3 →
        s.image (fun i => (C_ann.equivFin.symm i).1) ⊆ zhTetFinset t₁ →
        ∃ σ ∈ tris_ann, dTriFinset σ = s) →
      IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund →
      IsCut2EPAnnulusPatchSpec tris_ann cyc_m cyc_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      (let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
       ∀ t' ∈ K'.tets, ∃ t₁ ∈ K₁.tets,
         t' ∈ cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ ∧
         (∀ y : {w : Fin K₁.n // w ∉ C_ann},
           fc1tpzEmbOut C_ann N₂ y ∈ zhTetFinset t' → y.1 ∈ zhTetFinset t₁) ∧
         (∀ u : Fin N₂,
           fc1tpzVMap C_ann N₂ u ∈ zhTetFinset t' →
           ∀ i : Fin C_ann.card, 0 < ι_surf (Pi.single u 1) i →
             (C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁)) →
      (let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
       ∀ (x : {w : Fin K₁.n // w ∉ C_ann}) (u : Fin N₂),
         (¬ ∃ a : Fin C_ann.card, ι_surf (Pi.single u 1) = Pi.single a 1) →
         let v₁ : Fin K'.n := fc1tpzEmbOut C_ann N₂ x
         let v₂ : Fin K'.n := fc1tpzVMap C_ann N₂ u
         (∃ t' ∈ K'.tets, ({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t') →
         (let lkEdges := (K'.tets.filter (fun t' =>
            decide (({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t'))).map
            (fun t' => zhTetFinset t' \ {v₁, v₂})
          let lkVerts := Finset.univ.filter (fun q : Fin K'.n => ∃ s ∈ lkEdges, q ∈ s)
          IsSimpleGraphConn lkVerts lkEdges)) :=
by
  intro K₁ C_ann tris_ann cyc_m cyc_p z_m z_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
    hTets_nodup hCard4_K1 hAnn1 hCoarseTri hRef hPatch hParentSupp
    K' x u hNonCorner v₁ v₂ hEx lkEdges lkVerts

  
  let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
  let emb_out : {w : Fin K₁.n // w ∉ C_ann} → Fin K'.n := fc1tpzEmbOut C_ann N₂
  let vMap : Fin N₂ → Fin K'.n := fc1tpzVMap C_ann N₂

  have hvAnn_inj : Function.Injective vAnn :=
    Subtype.val_injective.comp C_ann.equivFin.symm.injective
  have hvAnn_mem : ∀ i : Fin C_ann.card, vAnn i ∈ C_ann :=
    fun i => (C_ann.equivFin.symm i).2
  have hemb_inj : Function.Injective emb_out := by
    intro y₁ y₂ hEq
    have h1 := Fin.castAdd_injective (fc1tpzNOut C_ann) N₂ hEq
    have h2 := (fc1tpzOutFinset C_ann).equivFin.injective h1
    have h3 : y₁.1 = y₂.1 := congrArg (fun z : ↥(fc1tpzOutFinset C_ann) => z.1) h2
    exact Subtype.ext h3
  have hvMap_inj : Function.Injective vMap :=
    Fin.natAdd_injective N₂ (fc1tpzNOut C_ann)
  have hemb_ne_vMap : ∀ (y : {w : Fin K₁.n // w ∉ C_ann}) (z : Fin N₂), emb_out y ≠ vMap z := by
    intro y z hEq
    have hlt : (emb_out y).val < fc1tpzNOut C_ann := Fin.castAdd_lt N₂ _
    have hval : (vMap z).val = fc1tpzNOut C_ann + z.val := Fin.val_natAdd (fc1tpzNOut C_ann) z
    have hEqVal : (emb_out y).val = (vMap z).val := congrArg Fin.val hEq
    omega
  have hv12_ne : v₁ ≠ v₂ := hemb_ne_vMap x u

  have hInstFin : ∀ m : ℕ,
      (fun a b : Fin m => Classical.propDecidable (a = b)) = instDecidableEqFin m :=
    fun m => Subsingleton.elim _ _

  have hChCanSpec : ∀ (a b : Fin C_ann.card),
      ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) →
      let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
      2 ≤ ch.length ∧
      ch.Nodup ∧
      (∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) 1) = Pi.single a 1) ∧
      (∀ hL : ch.length - 1 < ch.length,
        ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single b 1) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
        let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
        let u₁ := ch[k + 1]'hk
        ι_surf (Pi.single u₀ 1) b < ι_surf (Pi.single u₁ 1) b ∧
        ((a, b) ∈ combDirEdges tris_ann → (u₀, u₁) ∈ combDirEdges tris₂)) ∧
      (∀ z : Fin N₂, ι_surf (Pi.single z 1) ∈ zhSimplexCarrier C_ann.card {a, b} ↔ z ∈ ch) := by
    intro a b hab_undir ch
    have hExCh := hRef.2.2.2.2.2.1 a b hab_undir
    have hEx_cls : (letI := Classical.propDecidable
        let F₂_std := tris₂.map dTriFinset
        ∃ ch : List (Fin N₂),
          2 ≤ ch.length ∧
          ch.Nodup ∧
          (∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) 1) = Pi.single a 1) ∧
          (∀ hL : ch.length - 1 < ch.length,
            ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single b 1) ∧
          (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
            let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
            let u₁ := ch[k + 1]'hk
            ι_surf (Pi.single u₀ 1) b < ι_surf (Pi.single u₁ 1) b ∧
            ((a, b) ∈ combDirEdges tris_ann → (u₀, u₁) ∈ combDirEdges tris₂)) ∧
          (∀ u : Fin N₂, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {a, b} ↔ u ∈ ch) ∧
          (∀ e ∈ surf2Edges N₂ F₂_std,
            (∀ u ∈ e, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {a, b}) →
            ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
              e = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk})) := by
      rw [hInstFin C_ann.card, hInstFin N₂]
      exact hExCh
    have hDef : ch = Classical.choose hEx_cls := by
      dsimp only [ch]
      unfold cut2epzChCan
      simp only [hEx_cls, ↓reduceDIte]
    have hSpec := Classical.choose_spec hEx_cls
    rw [← hDef] at hSpec
    rw [hInstFin C_ann.card, hInstFin N₂] at hSpec
    exact ⟨hSpec.1, hSpec.2.1, hSpec.2.2.1, hSpec.2.2.2.1, hSpec.2.2.2.2.1, hSpec.2.2.2.2.2.1⟩

  
  let inC_of : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → List (Fin C_ann.card) :=
    fun t =>
      letI := Classical.propDecidable
      (List.finRange C_ann.card).filter (fun i =>
        decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t))
  let outC_of : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → List {w : Fin K₁.n // w ∉ C_ann} :=
    fun t =>
      letI := Classical.propDecidable
      (List.finRange K₁.n).filterMap (fun w =>
        if hw : w ∈ zhTetFinset t ∧ w ∉ C_ann then some ⟨w, hw.2⟩ else none)

  have hInC_nodup : ∀ t, (inC_of t).Nodup :=
    fun _ => (List.nodup_finRange C_ann.card).filter _
  have hInC_lt : ∀ t, List.Pairwise (· < ·) (inC_of t) :=
    fun _ => (List.pairwise_lt_finRange C_ann.card).filter _
  have hInC_mem : ∀ t (i : Fin C_ann.card), i ∈ inC_of t ↔ vAnn i ∈ zhTetFinset t := by
    intro t i
    dsimp only [inC_of, vAnn]
    rw [List.mem_filter, @decide_eq_true_eq _ (Classical.propDecidable _)]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange i, h⟩⟩
  have hInC_len : ∀ t, (inC_of t).length = (zhTetFinset t ∩ C_ann).card := by
    intro t
    have hImg : (inC_of t).toFinset.image vAnn = zhTetFinset t ∩ C_ann := by
      ext w
      simp only [Finset.mem_image, List.mem_toFinset, hInC_mem, Finset.mem_inter]
      constructor
      · rintro ⟨i, hi_t, rfl⟩
        exact ⟨hi_t, hvAnn_mem i⟩
      · rintro ⟨hw_t, hw_C⟩
        refine ⟨C_ann.equivFin ⟨w, hw_C⟩, ?_, ?_⟩
        · dsimp only [vAnn]
          rw [C_ann.equivFin.symm_apply_apply]
          exact hw_t
        · dsimp only [vAnn]
          rw [C_ann.equivFin.symm_apply_apply]
    rw [← hImg, Finset.card_image_of_injective _ hvAnn_inj,
      List.toFinset_card_of_nodup (hInC_nodup t)]

  have hOutC_nodup : ∀ t, (outC_of t).Nodup := by
    intro t
    have hAux : ∀ (l : List (Fin K₁.n)), l.Nodup →
        (letI := Classical.propDecidable
         l.filterMap (fun w =>
           if hw : w ∈ zhTetFinset t ∧ w ∉ C_ann then
             some (⟨w, hw.2⟩ : {w : Fin K₁.n // w ∉ C_ann})
           else none)).Nodup := by
      intro l hl
      induction l with
      | nil => simp
      | cons w ws ih =>
        rcases List.nodup_cons.mp hl with ⟨hw_not_ws, hws_nodup⟩
        dsimp only [List.filterMap_cons]
        by_cases hw : w ∈ zhTetFinset t ∧ w ∉ C_ann
        · simp only [eq_true hw, ↓reduceDIte]
          refine List.nodup_cons.mpr ⟨?_, ih hws_nodup⟩
          intro hmem
          rcases List.mem_filterMap.mp hmem with ⟨w', hw'_ws, hw'_eq⟩
          by_cases hw' : w' ∈ zhTetFinset t ∧ w' ∉ C_ann
          · simp only [eq_true hw', ↓reduceDIte, Option.some.injEq] at hw'_eq
            have hEq : w' = w := Subtype.ext_iff.mp hw'_eq
            exact hw_not_ws (hEq ▸ hw'_ws)
          · simp only [eq_false hw', ↓reduceDIte] at hw'_eq
            nomatch hw'_eq
        · simp only [eq_false hw, ↓reduceDIte]
          exact ih hws_nodup
    exact hAux (List.finRange K₁.n) (List.nodup_finRange K₁.n)

  have hOutC_mem : ∀ t (y : {w : Fin K₁.n // w ∉ C_ann}),
      y ∈ outC_of t ↔ y.1 ∈ zhTetFinset t := by
    intro t y
    dsimp only [outC_of]
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨w, _, hw_eq⟩
      by_cases hw : w ∈ zhTetFinset t ∧ w ∉ C_ann
      · simp only [eq_true hw, ↓reduceDIte, Option.some.injEq] at hw_eq
        have hwy : w = y.1 := Subtype.ext_iff.mp hw_eq
        rw [← hwy]
        exact hw.1
      · simp only [eq_false hw, ↓reduceDIte] at hw_eq
        nomatch hw_eq
    · intro hy_t
      have hy : y.1 ∈ zhTetFinset t ∧ y.1 ∉ C_ann := ⟨hy_t, y.2⟩
      refine ⟨y.1, List.mem_finRange y.1, ?_⟩
      simp only [eq_true hy, ↓reduceDIte]

  have hOutC_len : ∀ t, (outC_of t).length = (zhTetFinset t \ C_ann).card := by
    intro t
    have hImg : (outC_of t).toFinset.image Subtype.val = zhTetFinset t \ C_ann := by
      ext w
      simp only [Finset.mem_image, List.mem_toFinset, hOutC_mem, Finset.mem_sdiff]
      constructor
      · rintro ⟨y, hy_t, rfl⟩
        exact ⟨hy_t, y.2⟩
      · rintro ⟨hw_t, hw_not_C⟩
        exact ⟨⟨w, hw_not_C⟩, hw_t, rfl⟩
    rw [← hImg, Finset.card_image_of_injective _ Subtype.val_injective,
      List.toFinset_card_of_nodup (hOutC_nodup t)]

  have hInOut_sum : ∀ t, (inC_of t).length + (outC_of t).length = (zhTetFinset t).card := by
    intro t
    rw [hInC_len t, hOutC_len t, Finset.card_inter_add_card_sdiff]

  have hArm3_edges : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (j₀ j₁ j₂ : Fin C_ann.card),
      inC_of t = [j₀, j₁, j₂] →
      outC_of t = [x] →
      (∃ σ_wit ∈ tris_ann, dTriFinset σ_wit = ({j₀, j₁, j₂} : Finset (Fin C_ann.card))) →
      ∃ σ ∈ tris_ann,
        dTriFinset σ = ({j₀, j₁, j₂} : Finset (Fin C_ann.card)) ∧
        ((cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t).filter (fun t' =>
          decide (({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t'))).map
          (fun t' => zhTetFinset t' \ {v₁, v₂}) =
        ((((cut2epPatchTris σ tris₂ ι_surf).map dTriFinset).filter
          (fun f => decide (u ∈ f))).map (fun f => f \ {u})).map (fun e => e.image vMap) := by
    intro t j₀ j₁ j₂ hIn hOut ⟨σ_wit, hσ_wit, hd_wit⟩
    have hIn' : (letI := Classical.propDecidable
        (List.finRange C_ann.card).filter (fun i =>
          decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t))) = [j₀, j₁, j₂] := hIn
    have hOut' : (letI := Classical.propDecidable
        (List.finRange K₁.n).filterMap (fun w =>
          if hw : w ∈ zhTetFinset t ∧ w ∉ C_ann then some ⟨w, hw.2⟩ else none)) = [x] := hOut
    unfold cut2epzEmitTet
    rw [hIn', hOut']
    dsimp only
    rw [hInstFin C_ann.card]
    cases hFind : tris_ann.find? (fun σ =>
        @decide (dTriFinset σ = ({j₀, j₁, j₂} : Finset (Fin C_ann.card)))
          (Classical.propDecidable _)) with
    | none =>
      exfalso
      have hNone := List.find?_eq_none.mp hFind σ_wit hσ_wit
      exact hNone (@decide_eq_true _ (Classical.propDecidable _) hd_wit)
    | some σ =>
      dsimp only
      have hσ_mem : σ ∈ tris_ann := List.mem_of_find?_eq_some hFind
      have hpred_σ := (List.find?_eq_some_iff_append.mp hFind).1
      have hd_σ : dTriFinset σ = ({j₀, j₁, j₂} : Finset (Fin C_ann.card)) :=
        @of_decide_eq_true _ (Classical.propDecidable _) hpred_σ
      let posOri := zhTetHasOrientedFace t
        (C_ann.equivFin.symm σ.1).1
        (C_ann.equivFin.symm σ.2.1).1
        (C_ann.equivFin.symm σ.2.2).1
      let f_emit : CombTri N₂ → Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n :=
        fun τ =>
          @ite _ (posOri = true) (Classical.propDecidable _)
            (v₁, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
            (v₁, vMap τ.1, vMap τ.2.2, vMap τ.2.1)
      have hf_finset : ∀ τ : CombTri N₂,
          zhTetFinset (f_emit τ) = insert v₁ ((dTriFinset τ).image vMap) := by
        intro τ
        dsimp only [f_emit]
        by_cases hPos : posOri = true
        · simp only [eq_true hPos, ↓reduceIte, zhTetFinset, dTriFinset,
            Finset.image_insert, Finset.image_singleton]
        · simp only [eq_false hPos, ↓reduceIte, zhTetFinset, dTriFinset,
            Finset.image_insert, Finset.image_singleton]
          ext q
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto
      have hf_sub : ∀ τ : CombTri N₂,
          (({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset (f_emit τ)) ↔ u ∈ dTriFinset τ := by
        intro τ
        rw [hf_finset τ]
        constructor
        · intro hsub
          have hv2_in : v₂ ∈ insert v₁ ((dTriFinset τ).image vMap) :=
            hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂))
          rcases Finset.mem_insert.mp hv2_in with hEq | hv2_img
          · exact absurd hEq.symm hv12_ne
          · rcases Finset.mem_image.mp hv2_img with ⟨z, hz_τ, hz_eq⟩
            exact (hvMap_inj hz_eq) ▸ hz_τ
        · intro hu_τ q hq
          rcases Finset.mem_insert.mp hq with rfl | hq2
          · exact Finset.mem_insert_self _ _
          · rw [Finset.mem_singleton.mp hq2]
            exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem vMap hu_τ)
      have hf_sdiff : ∀ τ : CombTri N₂,
          zhTetFinset (f_emit τ) \ {v₁, v₂} = (dTriFinset τ \ {u}).image vMap := by
        intro τ
        rw [hf_finset τ]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | ⟨z, hz_τ, rfl⟩, hnot⟩
          · exact absurd (Or.inl rfl) hnot
          · refine ⟨z, ⟨hz_τ, fun hzu => hnot (Or.inr (congrArg vMap hzu))⟩, rfl⟩
        · rintro ⟨z, ⟨hz_τ, hzu⟩, rfl⟩
          refine ⟨Or.inr ⟨z, hz_τ, rfl⟩, ?_⟩
          rintro (h1 | h2)
          · exact hemb_ne_vMap x z h1.symm
          · exact hzu (hvMap_inj h2)
      refine ⟨σ, hσ_mem, hd_σ, ?_⟩
      change (((cut2epPatchTris σ tris₂ ι_surf).map f_emit).filter
          (fun t' => decide (({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t'))).map
          (fun t' => zhTetFinset t' \ {v₁, v₂}) = _
      rw [List.filter_map, List.map_map, List.filter_map, List.map_map, List.map_map]
      have hFlt : (cut2epPatchTris σ tris₂ ι_surf).filter
          ((fun t' => decide (({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t')) ∘ f_emit) =
          (cut2epPatchTris σ tris₂ ι_surf).filter
          ((fun f => decide (u ∈ f)) ∘ dTriFinset) := by
        refine List.filter_congr fun τ _ => ?_
        dsimp only [Function.comp_apply]
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
        exact hf_sub τ
      rw [hFlt]
      refine List.map_congr_left fun τ _ => ?_
      simp only [Function.comp_apply]
      exact hf_sdiff τ

  have hPushPath : ∀ (lkEdges_P : List (Finset (Fin N₂))) (E : List (Finset (Fin K'.n))),
      (∀ s, s ∈ E ↔ s ∈ lkEdges_P.map (fun e => e.image vMap)) →
      ∀ z₁ z₂ : Fin N₂,
        Relation.ReflTransGen (fun a b => ∃ e ∈ lkEdges_P, a ∈ e ∧ b ∈ e) z₁ z₂ →
        Relation.ReflTransGen (fun q₁ q₂ => ∃ s ∈ E, q₁ ∈ s ∧ q₂ ∈ s) (vMap z₁) (vMap z₂) := by
    intro lkEdges_P E hE_iff z₁ z₂ hRel
    induction hRel using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head a c hstep _ ih =>
      rcases hstep with ⟨e, he_P, ha_e, hc_e⟩
      have hs_E : e.image vMap ∈ E := (hE_iff _).mpr (List.mem_map_of_mem he_P)
      exact Relation.ReflTransGen.head
        ⟨e.image vMap, hs_E, Finset.mem_image_of_mem vMap ha_e, Finset.mem_image_of_mem vMap hc_e⟩
        ih

  
  let p : Fin C_ann.card → ℝ := ι_surf (Pi.single u 1)

  have hu_surfV : u ∈ surf2Verts N₂ (tris₂.map dTriFinset) := by
    rw [hRef.1.2.2.2.2.1]
    exact Finset.mem_univ u
  rcases Finset.mem_filter.mp hu_surfV with ⟨_, f₀_u, hf₀_u_map, hu_in_f₀⟩
  rcases List.mem_map.mp hf₀_u_map with ⟨τ₀, hτ₀_mem, rfl⟩
  obtain ⟨σ₀, hσ₀_mem, hτ₀_carr, _⟩ := hRef.2.2.2.2.1 τ₀ hτ₀_mem
  have hp_σ₀ : p ∈ zhSimplexCarrier C_ann.card (dTriFinset σ₀) := hτ₀_carr u hu_in_f₀
  rcases hp_σ₀ with ⟨hp_nonneg, hp_sum, hp_zero⟩

  have hNoSingle : ∀ c : Fin C_ann.card, ¬ (∀ j : Fin C_ann.card, j ≠ c → p j = 0) := by
    intro c hOther
    have hpc : p c = 1 := by
      rw [← hp_sum, Finset.sum_eq_single c]
      · intro j _ hjc
        exact hOther j hjc
      · intro hc
        exact absurd (Finset.mem_univ c) hc
    have hp_eq : p = Pi.single c 1 := by
      ext j
      by_cases hj : j = c
      · subst hj
        rw [hpc, Pi.single_eq_same]
      · rw [hOther j hj, Pi.single_eq_of_ne hj]
    exact hNonCorner ⟨c, hp_eq⟩

  have hTwoPos : ∀ (α β : Fin C_ann.card),
      α ∈ dTriFinset σ₀ → β ∈ dTriFinset σ₀ → α ≠ β →
      0 < p α → 0 < p β →
      (∀ j : Fin C_ann.card, j ≠ α → j ≠ β → p j = 0) →
      ∃ (a b : Fin C_ann.card) (k₀ : ℕ)
        (hk₀ : k₀ + 1 < (cut2epzChCan tris_ann tris₂ ι_surf a b).length),
        a < b ∧
        ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) ∧
        0 < p a ∧ 0 < p b ∧ 0 < k₀ ∧
        (cut2epzChCan tris_ann tris₂ ι_surf a b)[k₀]'(Nat.lt_of_succ_lt hk₀) = u := by
    intro α β hα_σ₀ hβ_σ₀ hαβ_ne hpα hpβ hZeroOther
    have hp_αβ : p ∈ zhSimplexCarrier C_ann.card {α, β} := by
      refine ⟨hp_nonneg, hp_sum, ?_⟩
      intro j hj_not
      have hjα : j ≠ α := by
        rintro rfl
        exact hj_not (Finset.mem_insert_self j {β})
      have hjβ : j ≠ β := by
        rintro rfl
        exact hj_not (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
      exact hZeroOther j hjα hjβ
    have hSorted : ∃ a b : Fin C_ann.card,
        a < b ∧ a ∈ dTriFinset σ₀ ∧ b ∈ dTriFinset σ₀ ∧
        0 < p a ∧ 0 < p b ∧ p ∈ zhSimplexCarrier C_ann.card {a, b} := by
      rcases lt_trichotomy α β with hlt | hEq | hgt
      · exact ⟨α, β, hlt, hα_σ₀, hβ_σ₀, hpα, hpβ, hp_αβ⟩
      · exact absurd hEq hαβ_ne
      · rw [Finset.pair_comm α β] at hp_αβ
        exact ⟨β, α, hgt, hβ_σ₀, hα_σ₀, hpβ, hpα, hp_αβ⟩
    rcases hSorted with ⟨a, b, hab, ha_σ₀, hb_σ₀, hpa, hpb, hp_ab⟩
    have hab_ne : a ≠ b := ne_of_lt hab
    have hab_undir : (a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann := by
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at ha_σ₀ hb_σ₀
      rcases ha_σ₀ with rfl | rfl | rfl <;> rcases hb_σ₀ with rfl | rfl | rfl
      · exact absurd rfl hab_ne
      · exact Or.inl (List.mem_flatMap.mpr ⟨σ₀, hσ₀_mem, by simp⟩)
      · exact Or.inr (List.mem_flatMap.mpr ⟨σ₀, hσ₀_mem, by simp⟩)
      · exact Or.inr (List.mem_flatMap.mpr ⟨σ₀, hσ₀_mem, by simp⟩)
      · exact absurd rfl hab_ne
      · exact Or.inl (List.mem_flatMap.mpr ⟨σ₀, hσ₀_mem, by simp⟩)
      · exact Or.inl (List.mem_flatMap.mpr ⟨σ₀, hσ₀_mem, by simp⟩)
      · exact Or.inr (List.mem_flatMap.mpr ⟨σ₀, hσ₀_mem, by simp⟩)
      · exact absurd rfl hab_ne
    let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
    obtain ⟨hChLen, _, hCh0, hChL, _, hChMem⟩ := hChCanSpec a b hab_undir
    have hu_ch : u ∈ ch := (hChMem u).mp hp_ab
    obtain ⟨k₀, hk₀_lt, hk₀_eq⟩ := List.mem_iff_getElem.mp hu_ch
    have hk₀_pos : 0 < k₀ := by
      by_contra hnot
      have hk0 : k₀ = 0 := by omega
      subst hk0
      have hCornerA : ι_surf (Pi.single u 1) = Pi.single a 1 := by
        rw [← hk₀_eq]
        exact hCh0 hk₀_lt
      exact hNonCorner ⟨a, hCornerA⟩
    have hk₀_succ : k₀ + 1 < ch.length := by
      by_contra hnot
      have hkL : k₀ = ch.length - 1 := by omega
      subst hkL
      have hCornerB : ι_surf (Pi.single u 1) = Pi.single b 1 := by
        rw [← hk₀_eq]
        exact hChL hk₀_lt
      exact hNonCorner ⟨b, hCornerB⟩
    exact ⟨a, b, k₀, hk₀_succ, hab, hab_undir, hpa, hpb, hk₀_pos, hk₀_eq⟩

  have hDichotomy :
      (∀ i ∈ dTriFinset σ₀, 0 < p i) ∨
      (∃ (a b : Fin C_ann.card) (k₀ : ℕ)
        (hk₀ : k₀ + 1 < (cut2epzChCan tris_ann tris₂ ι_surf a b).length),
        a < b ∧
        ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) ∧
        0 < p a ∧ 0 < p b ∧ 0 < k₀ ∧
        (cut2epzChCan tris_ann tris₂ ι_surf a b)[k₀]'(Nat.lt_of_succ_lt hk₀) = u) := by
    let i₀ := σ₀.1
    let i₁ := σ₀.2.1
    let i₂ := σ₀.2.2
    obtain ⟨hi01, hi12, hi20⟩ := hAnn1.2.2.2.1 σ₀ hσ₀_mem
    have hi0_not : i₀ ∉ ({i₁, i₂} : Finset (Fin C_ann.card)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact hi01 h
      · exact hi20 h.symm
    have hp_sum3 : p i₀ + p i₁ + p i₂ = 1 := by
      have hsub_sum : (∑ j ∈ dTriFinset σ₀, p j) = ∑ j : Fin C_ann.card, p j :=
        Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hp_zero j hj)
      rw [hp_sum] at hsub_sum
      dsimp only [dTriFinset] at hsub_sum
      rw [Finset.sum_insert hi0_not, Finset.sum_pair hi12] at hsub_sum
      dsimp only [i₀, i₁, i₂]
      linarith
    have hi0_mem : i₀ ∈ dTriFinset σ₀ := by simp [i₀, dTriFinset]
    have hi1_mem : i₁ ∈ dTriFinset σ₀ := by simp [i₁, dTriFinset]
    have hi2_mem : i₂ ∈ dTriFinset σ₀ := by simp [i₂, dTriFinset]
    have hZero3 : ∀ j : Fin C_ann.card, j ≠ i₀ → j ≠ i₁ → j ≠ i₂ → p j = 0 := by
      intro j hj0 hj1 hj2
      apply hp_zero j
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h)
      · exact hj0 h
      · exact hj1 h
      · exact hj2 h
    rcases lt_or_eq_of_le (hp_nonneg i₀) with hp0_pos | hp0_zero <;>
      rcases lt_or_eq_of_le (hp_nonneg i₁) with hp1_pos | hp1_zero <;>
      rcases lt_or_eq_of_le (hp_nonneg i₂) with hp2_pos | hp2_zero
    · left
      intro i hi
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact hp0_pos
      · exact hp1_pos
      · exact hp2_pos
    · right
      refine hTwoPos i₀ i₁ hi0_mem hi1_mem hi01 hp0_pos hp1_pos ?_
      intro j hj0 hj1
      by_cases hj2 : j = i₂
      · rw [hj2, ← hp2_zero]
      · exact hZero3 j hj0 hj1 hj2
    · right
      refine hTwoPos i₀ i₂ hi0_mem hi2_mem hi20.symm hp0_pos hp2_pos ?_
      intro j hj0 hj2
      by_cases hj1 : j = i₁
      · rw [hj1, ← hp1_zero]
      · exact hZero3 j hj0 hj1 hj2
    · exfalso
      apply hNoSingle i₀
      intro j hj0
      by_cases hj1 : j = i₁
      · rw [hj1, ← hp1_zero]
      · by_cases hj2 : j = i₂
        · rw [hj2, ← hp2_zero]
        · exact hZero3 j hj0 hj1 hj2
    · right
      refine hTwoPos i₁ i₂ hi1_mem hi2_mem hi12 hp1_pos hp2_pos ?_
      intro j hj1 hj2
      by_cases hj0 : j = i₀
      · rw [hj0, ← hp0_zero]
      · exact hZero3 j hj0 hj1 hj2
    · exfalso
      apply hNoSingle i₁
      intro j hj1
      by_cases hj0 : j = i₀
      · rw [hj0, ← hp0_zero]
      · by_cases hj2 : j = i₂
        · rw [hj2, ← hp2_zero]
        · exact hZero3 j hj0 hj1 hj2
    · exfalso
      apply hNoSingle i₂
      intro j hj2
      by_cases hj0 : j = i₀
      · rw [hj0, ← hp0_zero]
      · by_cases hj1 : j = i₁
        · rw [hj1, ← hp1_zero]
        · exact hZero3 j hj0 hj1 hj2
    · exfalso
      linarith

  rcases hDichotomy with hAllPos | ⟨a, b, k₀, hk₀, hab, hab_undir, hpa, hpb, hk₀_pos, hk₀_eq⟩

  · 
    let Q : Finset (Fin K₁.n) := insert x.1 ((dTriFinset σ₀).image vAnn)
    obtain ⟨h01_σ₀, h12_σ₀, h20_σ₀⟩ := hAnn1.2.2.2.1 σ₀ hσ₀_mem
    have hd_σ₀_card : (dTriFinset σ₀).card = 3 := by
      dsimp only [dTriFinset]
      have h0_not : σ₀.1 ∉ ({σ₀.2.1, σ₀.2.2} : Finset (Fin C_ann.card)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h)
        · exact h01_σ₀ h
        · exact h20_σ₀ h.symm
      rw [Finset.card_insert_of_notMem h0_not, Finset.card_pair h12_σ₀]
    have hx_not_img : x.1 ∉ (dTriFinset σ₀).image vAnn := by
      intro hx_img
      rcases Finset.mem_image.mp hx_img with ⟨i, _, hi_eq⟩
      exact x.2 (hi_eq ▸ hvAnn_mem i)
    have hQ_card : Q.card = 4 := by
      dsimp only [Q]
      rw [Finset.card_insert_of_notMem hx_not_img, Finset.card_image_of_injective _ hvAnn_inj,
        hd_σ₀_card]
    have hK1_nodup : K₁.tets.Nodup := List.Nodup.of_map zhTetFinset hTets_nodup
    have hK1_inj : ∀ t_a ∈ K₁.tets, ∀ t_b ∈ K₁.tets,
        zhTetFinset t_a = zhTetFinset t_b → t_a = t_b :=
      (List.nodup_map_iff_inj_on hK1_nodup).mp hTets_nodup
    have hActiveParentQ : ∀ t' ∈ K'.tets,
        ({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t' →
        ∃ t₁ ∈ K₁.tets,
          t' ∈ cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ ∧
          zhTetFinset t₁ = Q := by
      intro t' ht' hsub
      obtain ⟨t₁, ht₁, ht'_em, hout_t1, hvmap_t1⟩ := hParentSupp t' ht'
      have hx_t1 : x.1 ∈ zhTetFinset t₁ :=
        hout_t1 x (hsub (Finset.mem_insert_self v₁ {v₂}))
      have hv2_t' : v₂ ∈ zhTetFinset t' :=
        hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂))
      have hQ_sub : Q ⊆ zhTetFinset t₁ := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw_img
        · exact hx_t1
        · rcases Finset.mem_image.mp hw_img with ⟨i, hi_σ₀, rfl⟩
          exact hvmap_t1 u hv2_t' i (hAllPos i hi_σ₀)
      have hCard_t1 : (zhTetFinset t₁).card = 4 := hCard4_K1 t₁ ht₁
      have hEqQ : zhTetFinset t₁ = Q :=
        (Finset.eq_of_subset_of_card_le hQ_sub (by omega)).symm
      exact ⟨t₁, ht₁, ht'_em, hEqQ⟩

    rcases hEx with ⟨t'_init, ht'_init_K', hsub_init⟩
    obtain ⟨t_init, ht_init_K1, ht'_init_em, hQ_init⟩ :=
      hActiveParentQ t'_init ht'_init_K' hsub_init

    let E_init := ((cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t_init).filter
      (fun t' => decide (({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t'))).map
      (fun t' => zhTetFinset t' \ {v₁, v₂})

    have hEdges_iff_init : ∀ s : Finset (Fin K'.n), s ∈ lkEdges ↔ s ∈ E_init := by
      intro s
      constructor
      · intro hs
        rcases List.mem_map.mp hs with ⟨t', ht'_flt, rfl⟩
        rcases List.mem_filter.mp ht'_flt with ⟨ht'_K', hsub_b⟩
        have hsub : ({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t' := of_decide_eq_true hsub_b
        obtain ⟨t₁, ht₁_K1, ht'_em, hQ_t1⟩ := hActiveParentQ t' ht'_K' hsub
        have ht_eq : t₁ = t_init := hK1_inj t₁ ht₁_K1 t_init ht_init_K1 (hQ_t1.trans hQ_init.symm)
        subst ht_eq
        exact List.mem_map.mpr ⟨t', List.mem_filter.mpr ⟨ht'_em, hsub_b⟩, rfl⟩
      · intro hs
        rcases List.mem_map.mp hs with ⟨t', ht'_flt, rfl⟩
        rcases List.mem_filter.mp ht'_flt with ⟨ht'_em, hsub_b⟩
        have ht'_K' : t' ∈ K'.tets := List.mem_flatMap.mpr ⟨t_init, ht_init_K1, ht'_em⟩
        exact List.mem_map.mpr ⟨t', List.mem_filter.mpr ⟨ht'_K', hsub_b⟩, rfl⟩

    have hIn_mem_iff : ∀ i : Fin C_ann.card, i ∈ inC_of t_init ↔ i ∈ dTriFinset σ₀ := by
      intro i
      rw [hInC_mem t_init i, hQ_init]
      dsimp only [Q]
      simp only [Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro (hEq | ⟨j, hj_σ₀, hj_eq⟩)
        · exact absurd (hEq ▸ hvAnn_mem i) x.2
        · exact (hvAnn_inj hj_eq) ▸ hj_σ₀
      · intro hi_σ₀
        exact Or.inr ⟨i, hi_σ₀, rfl⟩
    have hIn_toFinset : (inC_of t_init).toFinset = dTriFinset σ₀ := by
      ext i
      simp only [List.mem_toFinset, hIn_mem_iff]
    have hIn_len3 : (inC_of t_init).length = 3 := by
      rw [← List.toFinset_card_of_nodup (hInC_nodup t_init), hIn_toFinset, hd_σ₀_card]
    obtain ⟨j₀, j₁, j₂, hIn_eq⟩ := List.length_eq_three.mp hIn_len3
    have hd_j012 : dTriFinset σ₀ = ({j₀, j₁, j₂} : Finset (Fin C_ann.card)) := by
      rw [← hIn_toFinset, hIn_eq]
      simp

    have hOut_len1 : (outC_of t_init).length = 1 := by
      have hsum := hInOut_sum t_init
      rw [hIn_len3, hCard4_K1 t_init ht_init_K1] at hsum
      omega
    obtain ⟨w_out, hOut_eq⟩ := List.length_eq_one_iff.mp hOut_len1
    have hx_in_out : x ∈ outC_of t_init := by
      rw [hOutC_mem t_init x, hQ_init]
      exact Finset.mem_insert_self _ _
    rw [hOut_eq, List.mem_singleton] at hx_in_out
    subst w_out

    obtain ⟨σ, hσ_mem, _, hE_init_eq⟩ :=
      hArm3_edges t_init j₀ j₁ j₂ hIn_eq hOut_eq ⟨σ₀, hσ₀_mem, hd_j012⟩
    let P_std := (cut2epPatchTris σ tris₂ ι_surf).map dTriFinset
    let lkEdges_P := (P_std.filter (fun f => decide (u ∈ f))).map (fun f => f \ {u})
    let lkVerts_P := Finset.univ.filter (fun z : Fin N₂ => ∃ e ∈ lkEdges_P, z ∈ e)

    have hLkEdges_iff : ∀ s : Finset (Fin K'.n),
        s ∈ lkEdges ↔ s ∈ lkEdges_P.map (fun e => e.image vMap) := by
      intro s
      rw [hEdges_iff_init s]
      dsimp only [E_init, lkEdges_P, P_std]
      rw [hE_init_eq]

    have hs_init_E : zhTetFinset t'_init \ {v₁, v₂} ∈ lkEdges :=
      List.mem_map.mpr ⟨t'_init, List.mem_filter.mpr ⟨ht'_init_K', decide_eq_true hsub_init⟩, rfl⟩
    rcases List.mem_map.mp ((hLkEdges_iff _).mp hs_init_E) with ⟨e_init, he_init_P, _⟩
    rcases List.mem_map.mp he_init_P with ⟨f_init, hf_init_flt, _⟩
    rcases List.mem_filter.mp hf_init_flt with ⟨hf_init_P, hu_finit_b⟩
    have hu_P_verts : u ∈ surf2Verts N₂ P_std :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, f_init, hf_init_P, of_decide_eq_true hu_finit_b⟩

    have hDisk_σ : IsCombDisk2 N₂ P_std := (hPatch.2.1 σ hσ_mem).2.1
    have hConn_P : IsSimpleGraphConn lkVerts_P lkEdges_P :=
      (hDisk_σ.2.2.2.2.1 u hu_P_verts).1

    refine ⟨?_, ?_⟩
    · rcases hConn_P.1 with ⟨z₀, hz₀_V⟩
      rcases Finset.mem_filter.mp hz₀_V with ⟨_, e₀, he₀_P, hz₀_e₀⟩
      have hs₀_lk : e₀.image vMap ∈ lkEdges :=
        (hLkEdges_iff _).mpr (List.mem_map_of_mem he₀_P)
      exact ⟨vMap z₀, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, e₀.image vMap, hs₀_lk, Finset.mem_image_of_mem vMap hz₀_e₀⟩⟩
    · intro q₁ hq₁ q₂ hq₂
      rcases Finset.mem_filter.mp hq₁ with ⟨_, s₁, hs₁_lk, hq₁_s₁⟩
      rcases Finset.mem_filter.mp hq₂ with ⟨_, s₂, hs₂_lk, hq₂_s₂⟩
      rcases List.mem_map.mp ((hLkEdges_iff s₁).mp hs₁_lk) with ⟨e₁, he₁_P, rfl⟩
      rcases List.mem_map.mp ((hLkEdges_iff s₂).mp hs₂_lk) with ⟨e₂, he₂_P, rfl⟩
      rcases Finset.mem_image.mp hq₁_s₁ with ⟨z₁, hz₁_e₁, rfl⟩
      rcases Finset.mem_image.mp hq₂_s₂ with ⟨z₂, hz₂_e₂, rfl⟩
      have hz₁_V : z₁ ∈ lkVerts_P := Finset.mem_filter.mpr ⟨Finset.mem_univ z₁, e₁, he₁_P, hz₁_e₁⟩
      have hz₂_V : z₂ ∈ lkVerts_P := Finset.mem_filter.mpr ⟨Finset.mem_univ z₂, e₂, he₂_P, hz₂_e₂⟩
      exact hPushPath lkEdges_P lkEdges hLkEdges_iff z₁ z₂ (hConn_P.2 z₁ hz₁_V z₂ hz₂_V)

  · 
    let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
    have hk₀_ch : k₀ + 1 < ch.length := hk₀
    have hk₀_ch_eq : ch[k₀]'(Nat.lt_of_succ_lt hk₀_ch) = u := hk₀_eq
    obtain ⟨hChLen, hChNodup, _, _, hChMono, hChMem⟩ := hChCanSpec a b hab_undir
    have hk₀_lt : k₀ < ch.length := Nat.lt_of_succ_lt hk₀_ch
    have hk₀_m1_lt : k₀ - 1 < ch.length := Nat.lt_of_le_of_lt (Nat.sub_le k₀ 1) hk₀_lt
    let u_star : Fin N₂ := ch[k₀ - 1]'hk₀_m1_lt
    let u_next : Fin N₂ := ch[k₀ + 1]'hk₀_ch
    let q_star : Fin K'.n := vMap u_star

    have hu_star_ne : u_star ≠ u := by
      intro hEq
      have hEq' : ch[k₀ - 1]'hk₀_m1_lt = ch[k₀]'hk₀_lt := hEq.trans hk₀_ch_eq.symm
      have hIdx : k₀ - 1 = k₀ := hChNodup.getElem_inj_iff.mp hEq'
      omega
    have hu_next_ne : u_next ≠ u := by
      intro hEq
      have hEq' : ch[k₀ + 1]'hk₀_ch = ch[k₀]'hk₀_lt := hEq.trans hk₀_ch_eq.symm
      have hIdx : k₀ + 1 = k₀ := hChNodup.getElem_inj_iff.mp hEq'
      omega
    have hq_star_ne_v1 : q_star ≠ v₁ := (hemb_ne_vMap x u_star).symm
    have hq_star_ne_v2 : q_star ≠ v₂ := fun h => hu_star_ne (hvMap_inj h)
    have hq_next_ne_v1 : vMap u_next ≠ v₁ := (hemb_ne_vMap x u_next).symm
    have hq_next_ne_v2 : vMap u_next ≠ v₂ := fun h => hu_next_ne (hvMap_inj h)

    
    have hTetHub : ∀ t₁ ∈ K₁.tets,
        x.1 ∈ zhTetFinset t₁ →
        vAnn a ∈ zhTetFinset t₁ →
        vAnn b ∈ zhTetFinset t₁ →
        let E_t := ((cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁).filter
          (fun t' => decide (({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t'))).map
          (fun t' => zhTetFinset t' \ {v₁, v₂})
        (∃ s ∈ E_t, q_star ∈ s) ∧
        ∀ s ∈ E_t, ∀ q ∈ s,
          Relation.ReflTransGen (fun q₁ q₂ => ∃ c ∈ E_t, q₁ ∈ c ∧ q₂ ∈ c) q q_star := by
      intro t₁ ht₁ hx_t1 ha_t1 hb_t1 E_t
      have hx_out : x ∈ outC_of t₁ := (hOutC_mem t₁ x).mpr hx_t1
      have hout_ge1 : 1 ≤ (outC_of t₁).length := List.length_pos_of_mem hx_out
      have ha_in : a ∈ inC_of t₁ := (hInC_mem t₁ a).mpr ha_t1
      have hb_in : b ∈ inC_of t₁ := (hInC_mem t₁ b).mpr hb_t1
      have hin_ge2 : 2 ≤ (inC_of t₁).length := by
        have hsub : ({a, b} : Finset (Fin C_ann.card)) ⊆ (inC_of t₁).toFinset := by
          intro i hi
          rw [List.mem_toFinset]
          rcases Finset.mem_insert.mp hi with rfl | hib
          · exact ha_in
          · exact (Finset.mem_singleton.mp hib) ▸ hb_in
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair (ne_of_lt hab), List.toFinset_card_of_nodup (hInC_nodup t₁)] at hle
        exact hle
      have hSum4 : (inC_of t₁).length + (outC_of t₁).length = 4 :=
        (hInOut_sum t₁).trans (hCard4_K1 t₁ ht₁)
      have hCases : ((inC_of t₁).length = 2 ∧ (outC_of t₁).length = 2) ∨
          ((inC_of t₁).length = 3 ∧ (outC_of t₁).length = 1) := by omega

      rcases hCases with ⟨hIn2, hOut2⟩ | ⟨hIn3, hOut1⟩
      · 
        obtain ⟨j₀, j₁, hIn_eq⟩ := List.length_eq_two.mp hIn2
        obtain ⟨x_a, x_b, hOut_eq⟩ := List.length_eq_two.mp hOut2
        have hPairIn := hInC_lt t₁
        rw [hIn_eq] at hPairIn ha_in hb_in
        have hj01_lt : j₀ < j₁ := (List.pairwise_cons.mp hPairIn).1 j₁ (List.mem_singleton.mpr rfl)
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha_in hb_in
        have hab_eq : j₀ = a ∧ j₁ = b := by
          rcases ha_in with ha0 | ha1 <;> rcases hb_in with hb0 | hb1
          · exact absurd (ha0 ▸ hb0 ▸ hab) (lt_irrefl _)
          · exact ⟨ha0.symm, hb1.symm⟩
          · exact absurd (lt_trans (ha1 ▸ hb0 ▸ hab) hj01_lt) (lt_irrefl _)
          · exact absurd (ha1 ▸ hb1 ▸ hab) (lt_irrefl _)
        rcases hab_eq with ⟨hja, hjb⟩
        subst j₀
        subst j₁

        have hOutNodup := hOutC_nodup t₁
        rw [hOut_eq] at hOutNodup hx_out
        have hxab_ne : x_a ≠ x_b :=
          fun h => (List.nodup_cons.mp hOutNodup).1 (List.mem_singleton.mpr h)
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx_out
        have hPartner : ∃ x' : {w : Fin K₁.n // w ∉ C_ann},
            x' ≠ x ∧
            ({emb_out x_a, emb_out x_b} : Finset (Fin K'.n)) = {v₁, emb_out x'} := by
          rcases hx_out with hx_eq | hx_eq
          · refine ⟨x_b, ?_, ?_⟩
            · rw [hx_eq]
              exact hxab_ne.symm
            · dsimp only [v₁, emb_out]
              rw [hx_eq]
          · refine ⟨x_a, ?_, ?_⟩
            · rw [hx_eq]
              exact hxab_ne
            · dsimp only [v₁, emb_out]
              rw [hx_eq]
              exact Finset.pair_comm _ _
        rcases hPartner with ⟨x', hx'_ne, hPairEmb⟩
        let q_x' : Fin K'.n := emb_out x'
        have hqx'_ne_v1 : q_x' ≠ v₁ := fun h => hx'_ne (hemb_inj h)
        have hqx'_ne_v2 : q_x' ≠ v₂ := hemb_ne_vMap x' u

        have hIn' : (letI := Classical.propDecidable
            (List.finRange C_ann.card).filter (fun i =>
              decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁))) = [a, b] := hIn_eq
        have hOut' : (letI := Classical.propDecidable
            (List.finRange K₁.n).filterMap (fun w =>
              if hw : w ∈ zhTetFinset t₁ ∧ w ∉ C_ann then some ⟨w, hw.2⟩ else none)) =
            [x_a, x_b] := hOut_eq
        let ori_b := zhTetHasOrientedFace t₁ x_b.1 (vAnn a) (vAnn b)
        let w₀ := @ite _ (ori_b = true) (Classical.propDecidable _) x_a x_b
        let w₁ := @ite _ (ori_b = true) (Classical.propDecidable _) x_b x_a
        let emit_k : Fin (ch.length - 1) → Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n :=
          fun k =>
            (emb_out w₀, emb_out w₁,
             vMap (ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
             vMap (ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)))
        have hEmit2 : cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ =
            (List.finRange (ch.length - 1)).map emit_k := by
          unfold cut2epzEmitTet
          rw [hIn', hOut']
          rfl
        have hw01_pair : ({emb_out w₀, emb_out w₁} : Finset (Fin K'.n)) = {v₁, q_x'} := by
          dsimp only [w₀, w₁]
          by_cases hOri : ori_b = true
          · simp only [eq_true hOri, ↓reduceIte]
            exact hPairEmb
          · simp only [eq_false hOri, ↓reduceIte]
            exact (Finset.pair_comm (emb_out x_b) (emb_out x_a)).trans hPairEmb
        have hEmitFinset : ∀ k : Fin (ch.length - 1),
            zhTetFinset (emit_k k) =
              {v₁, q_x',
               vMap (ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
               vMap (ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt))} := by
          intro k
          have hPairMem : ∀ z : Fin K'.n,
              (z = emb_out w₀ ∨ z = emb_out w₁) ↔ (z = v₁ ∨ z = q_x') := by
            intro z
            simpa only [Finset.mem_insert, Finset.mem_singleton] using
              Finset.ext_iff.mp hw01_pair z
          ext q
          simp only [emit_k, zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (h0 | h1 | h2 | h3)
            · rcases (hPairMem q).mp (Or.inl h0) with hv | hqx
              · exact Or.inl hv
              · exact Or.inr (Or.inl hqx)
            · rcases (hPairMem q).mp (Or.inr h1) with hv | hqx
              · exact Or.inl hv
              · exact Or.inr (Or.inl hqx)
            · exact Or.inr (Or.inr (Or.inl h2))
            · exact Or.inr (Or.inr (Or.inr h3))
          · rintro (hv | hqx | h2 | h3)
            · rcases (hPairMem q).mpr (Or.inl hv) with h0 | h1
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
            · rcases (hPairMem q).mpr (Or.inr hqx) with h0 | h1
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Or.inl h2))
            · exact Or.inr (Or.inr (Or.inr h3))

        let k₁ : Fin (ch.length - 1) := ⟨k₀ - 1, by omega⟩
        let k₂ : Fin (ch.length - 1) := ⟨k₀, by omega⟩
        have hk₁_0 : ch[k₁.val]'(Nat.lt_of_lt_of_le k₁.isLt (Nat.sub_le _ _)) = u_star := rfl
        have hk₁_1 : ch[k₁.val + 1]'(Nat.add_lt_of_lt_sub k₁.isLt) = u := by
          have hidx : k₁.val + 1 = k₀ := by dsimp only [k₁]; omega
          simp only [hidx]
          exact hk₀_ch_eq
        have hk₂_0 : ch[k₂.val]'(Nat.lt_of_lt_of_le k₂.isLt (Nat.sub_le _ _)) = u := hk₀_ch_eq
        have hk₂_1 : ch[k₂.val + 1]'(Nat.add_lt_of_lt_sub k₂.isLt) = u_next := rfl

        have hTet_k₁ : zhTetFinset (emit_k k₁) = {v₁, q_x', q_star, v₂} := by
          rw [hEmitFinset k₁, hk₁_0, hk₁_1]
        have hTet_k₂ : zhTetFinset (emit_k k₂) = {v₁, q_x', v₂, vMap u_next} := by
          rw [hEmitFinset k₂, hk₂_0, hk₂_1]

        let s₁ : Finset (Fin K'.n) := {q_x', q_star}
        let s₂ : Finset (Fin K'.n) := {q_x', vMap u_next}

        have hs₁_eq : zhTetFinset (emit_k k₁) \ {v₁, v₂} = s₁ := by
          rw [hTet_k₁]
          ext q
          simp only [s₁, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd (Or.inr rfl) hnot
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), fun h => h.elim hqx'_ne_v1 hqx'_ne_v2⟩
            · exact ⟨Or.inr (Or.inr (Or.inl rfl)), fun h => h.elim hq_star_ne_v1 hq_star_ne_v2⟩

        have hs₂_eq : zhTetFinset (emit_k k₂) \ {v₁, v₂} = s₂ := by
          rw [hTet_k₂]
          ext q
          simp only [s₂, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · exact Or.inl rfl
            · exact absurd (Or.inr rfl) hnot
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), fun h => h.elim hqx'_ne_v1 hqx'_ne_v2⟩
            · exact ⟨Or.inr (Or.inr (Or.inr rfl)), fun h => h.elim hq_next_ne_v1 hq_next_ne_v2⟩

        have hs₁_Et : s₁ ∈ E_t := by
          dsimp only [E_t]
          rw [hEmit2, ← hs₁_eq]
          refine List.mem_map.mpr ⟨emit_k k₁, List.mem_filter.mpr ⟨List.mem_map_of_mem (List.mem_finRange k₁), decide_eq_true ?_⟩, rfl⟩
          rw [hTet_k₁]
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq2
          · exact Finset.mem_insert_self _ _
          · rw [Finset.mem_singleton.mp hq2]
            simp
        have hs₂_Et : s₂ ∈ E_t := by
          dsimp only [E_t]
          rw [hEmit2, ← hs₂_eq]
          refine List.mem_map.mpr ⟨emit_k k₂, List.mem_filter.mpr ⟨List.mem_map_of_mem (List.mem_finRange k₂), decide_eq_true ?_⟩, rfl⟩
          rw [hTet_k₂]
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq2
          · exact Finset.mem_insert_self _ _
          · rw [Finset.mem_singleton.mp hq2]
            simp

        refine ⟨⟨s₁, hs₁_Et, Finset.mem_insert_of_mem (Finset.mem_singleton_self q_star)⟩, ?_⟩
        intro s hs q hq
        have hs_or : s = s₁ ∨ s = s₂ := by
          dsimp only [E_t] at hs
          rw [hEmit2] at hs
          rcases List.mem_map.mp hs with ⟨t', ht'_flt, rfl⟩
          rcases List.mem_filter.mp ht'_flt with ⟨ht'_map, hsub_b⟩
          rcases List.mem_map.mp ht'_map with ⟨k, _, rfl⟩
          have hsub : ({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset (emit_k k) :=
            of_decide_eq_true hsub_b
          have hv2_in : v₂ ∈ zhTetFinset (emit_k k) :=
            hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂))
          rw [hEmitFinset k] at hv2_in
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv2_in
          rcases hv2_in with h1 | h2 | h3 | h4
          · exact absurd h1.symm hv12_ne
          · exact absurd h2.symm hqx'_ne_v2
          · have hu_eq : ch[k₀]'hk₀_lt = ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)) :=
              hk₀_ch_eq.trans (hvMap_inj h3)
            have hk_eq : k = k₂ := Fin.ext (hChNodup.getElem_inj_iff.mp hu_eq).symm
            subst hk_eq
            exact Or.inr hs₂_eq
          · have hu_eq : ch[k₀]'hk₀_lt = ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt) :=
              hk₀_ch_eq.trans (hvMap_inj h4)
            have hidx : k₀ = k.val + 1 := hChNodup.getElem_inj_iff.mp hu_eq
            have hk_eq : k = k₁ := Fin.ext (by dsimp only [k₁]; omega)
            subst hk_eq
            exact Or.inl hs₁_eq
        have hStep_x' : Relation.ReflTransGen
            (fun q₁ q₂ => ∃ c ∈ E_t, q₁ ∈ c ∧ q₂ ∈ c) q_x' q_star :=
          Relation.ReflTransGen.single
            ⟨s₁, hs₁_Et, Finset.mem_insert_self _ _,
              Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        rcases hs_or with rfl | rfl
        · simp only [s₁, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact hStep_x'
          · exact Relation.ReflTransGen.refl
        · simp only [s₂, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact hStep_x'
          · exact Relation.ReflTransGen.head
              ⟨s₂, hs₂_Et,
                Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
                Finset.mem_insert_self _ _⟩
              hStep_x'

      · 
        obtain ⟨j₀, j₁, j₂, hIn_eq⟩ := List.length_eq_three.mp hIn3
        obtain ⟨w_out, hOut_eq⟩ := List.length_eq_one_iff.mp hOut1
        rw [hOut_eq, List.mem_singleton] at hx_out
        subst w_out

        have hPair3 := hInC_lt t₁
        rw [hIn_eq] at hPair3
        rcases List.pairwise_cons.mp hPair3 with ⟨hj0_lt, hPair2⟩
        have hj01 : j₀ < j₁ := hj0_lt j₁ (by simp)
        have hj02 : j₀ < j₂ := hj0_lt j₂ (by simp)
        have hj12 : j₁ < j₂ := (List.pairwise_cons.mp hPair2).1 j₂ (by simp)
        let s₀ : Finset (Fin C_ann.card) := {j₀, j₁, j₂}
        have hs₀_card : s₀.card = 3 := by
          dsimp only [s₀]
          have hj0_not : j₀ ∉ ({j₁, j₂} : Finset (Fin C_ann.card)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl)
            · exact lt_irrefl _ hj01
            · exact lt_irrefl _ hj02
          rw [Finset.card_insert_of_notMem hj0_not, Finset.card_pair (ne_of_lt hj12)]
        have hs₀_sub : s₀.image vAnn ⊆ zhTetFinset t₁ := by
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨i, hi_s₀, rfl⟩
          rw [← hInC_mem t₁ i, hIn_eq]
          simp only [s₀, Finset.mem_insert, Finset.mem_singleton] at hi_s₀
          simp [hi_s₀]
        obtain ⟨σ_wit, hσ_wit, hd_wit⟩ := hCoarseTri t₁ ht₁ s₀ hs₀_card hs₀_sub

        obtain ⟨σ, hσ_mem, hd_σ, hE_t_eq⟩ :=
          hArm3_edges t₁ j₀ j₁ j₂ hIn_eq hOut_eq ⟨σ_wit, hσ_wit, hd_wit⟩
        let P_σ := cut2epPatchTris σ tris₂ ι_surf
        let P_std := P_σ.map dTriFinset
        let lkEdges_P := (P_std.filter (fun f => decide (u ∈ f))).map (fun f => f \ {u})
        let lkVerts_P := Finset.univ.filter (fun z : Fin N₂ => ∃ e ∈ lkEdges_P, z ∈ e)

        have hEt_iff : ∀ s : Finset (Fin K'.n),
            s ∈ E_t ↔ s ∈ lkEdges_P.map (fun e => e.image vMap) := by
          intro s
          dsimp only [E_t, lkEdges_P, P_std, P_σ]
          rw [hE_t_eq]

        have ha_σ : a ∈ dTriFinset σ := by
          rw [hd_σ]
          rw [hIn_eq] at ha_in
          simpa using ha_in
        have hb_σ : b ∈ dTriFinset σ := by
          rw [hd_σ]
          rw [hIn_eq] at hb_in
          simpa using hb_in
        have hab_ne : a ≠ b := ne_of_lt hab
        have hDirSplit :
            (a, b) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] ∨
            (b, a) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] := by
          simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at ha_σ hb_σ
          rcases ha_σ with rfl | rfl | rfl <;> rcases hb_σ with rfl | rfl | rfl
          · exact absurd rfl hab_ne
          · exact Or.inl (by simp)
          · exact Or.inr (by simp)
          · exact Or.inr (by simp)
          · exact absurd rfl hab_ne
          · exact Or.inl (by simp)
          · exact Or.inl (by simp)
          · exact Or.inr (by simp)
          · exact absurd rfl hab_ne

        have hExTauStar : ∃ τ_star ∈ P_σ, ({u, u_star} : Finset (Fin N₂)) ⊆ dTriFinset τ_star := by
          rcases hDirSplit with hab_σ | hba_σ
          · 
            have hab_dir : (a, b) ∈ combDirEdges tris_ann :=
              List.mem_flatMap.mpr ⟨σ, hσ_mem, hab_σ⟩
            have hk_prev : (k₀ - 1) + 1 < ch.length := by omega
            obtain ⟨τ_star, ⟨hτ_mem, hsub_τ, _⟩, _⟩ :=
              ((hPatch.2.2.1 a b hab_undir ch hChLen hChNodup hChMono hChMem).2
                hab_dir σ hσ_mem hab_σ).1 (k₀ - 1) hk_prev
            have h0_eq : ch[k₀ - 1]'(Nat.lt_of_succ_lt hk_prev) = u_star := rfl
            have h1_eq : ch[(k₀ - 1) + 1]'hk_prev = u := by
              have hidx : (k₀ - 1) + 1 = k₀ := by omega
              simp only [hidx]
              exact hk₀_ch_eq
            rw [h0_eq, h1_eq, Finset.pair_comm u_star u] at hsub_τ
            exact ⟨τ_star, hτ_mem, hsub_τ⟩
          · 
            have hba_dir : (b, a) ∈ combDirEdges tris_ann :=
              List.mem_flatMap.mpr ⟨σ, hσ_mem, hba_σ⟩
            obtain ⟨ch_ba, hBaLen, hBaNodup, _, _, hBaMono, hBaMem, _⟩ :=
              hRef.2.2.2.2.2.1 b a (Or.inl hba_dir)
            have hBaRev : ch_ba = ch.reverse :=
              (hPatch.2.2.1 a b hab_undir ch hChLen hChNodup hChMono hChMem).1
                ch_ba hBaLen hBaNodup (fun k hk => (hBaMono k hk).1) hBaMem
            let k' : ℕ := ch.length - 1 - k₀
            have hk'_ba : k' + 1 < ch_ba.length := by
              rw [hBaRev, List.length_reverse]
              dsimp only [k']
              omega
            obtain ⟨τ_star, ⟨hτ_mem, hsub_τ, _⟩, _⟩ :=
              ((hPatch.2.2.1 b a (Or.inl hba_dir) ch_ba hBaLen hBaNodup hBaMono hBaMem).2
                hba_dir σ hσ_mem hba_σ).1 k' hk'_ba
            have hk'0_rev : k' < ch.reverse.length := by
              rw [List.length_reverse]
              dsimp only [k']
              omega
            have hk'1_rev : k' + 1 < ch.reverse.length := by
              rw [List.length_reverse]
              dsimp only [k']
              omega
            have h0_eq : ch_ba[k']'(Nat.lt_of_succ_lt hk'_ba) = u := by
              have hidx : ch.length - 1 - k' = k₀ := by dsimp only [k']; omega
              calc ch_ba[k']'(Nat.lt_of_succ_lt hk'_ba)
                  = ch.reverse[k']'hk'0_rev := by simp only [hBaRev]
                _ = ch[ch.length - 1 - k']'(by rw [hidx]; exact hk₀_lt) := List.getElem_reverse hk'0_rev
                _ = u := by simp only [hidx]; exact hk₀_ch_eq
            have h1_eq : ch_ba[k' + 1]'hk'_ba = u_star := by
              have hidx : ch.length - 1 - (k' + 1) = k₀ - 1 := by dsimp only [k']; omega
              calc ch_ba[k' + 1]'hk'_ba
                  = ch.reverse[k' + 1]'hk'1_rev := by simp only [hBaRev]
                _ = ch[ch.length - 1 - (k' + 1)]'(by rw [hidx]; exact hk₀_m1_lt) :=
                    List.getElem_reverse hk'1_rev
                _ = u_star := by simp only [hidx]; rfl
            rw [h0_eq, h1_eq] at hsub_τ
            exact ⟨τ_star, hτ_mem, hsub_τ⟩

        obtain ⟨τ_star, hτ_mem, hsub_τ⟩ := hExTauStar
        let f_star := dTriFinset τ_star
        have hf_star_P : f_star ∈ P_std := List.mem_map_of_mem hτ_mem
        have hu_fstar : u ∈ f_star := hsub_τ (Finset.mem_insert_self u {u_star})
        have hu_star_fstar : u_star ∈ f_star :=
          hsub_τ (Finset.mem_insert_of_mem (Finset.mem_singleton_self u_star))
        let e_star := f_star \ {u}
        have he_star_P : e_star ∈ lkEdges_P :=
          List.mem_map.mpr ⟨f_star, List.mem_filter.mpr ⟨hf_star_P, decide_eq_true hu_fstar⟩, rfl⟩
        have hu_star_estar : u_star ∈ e_star :=
          Finset.mem_sdiff.mpr ⟨hu_star_fstar, Finset.mem_singleton.not.mpr hu_star_ne⟩
        have hu_star_lkV : u_star ∈ lkVerts_P :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ u_star, e_star, he_star_P, hu_star_estar⟩
        have hs_star_Et : e_star.image vMap ∈ E_t :=
          (hEt_iff _).mpr (List.mem_map_of_mem he_star_P)

        have hu_P_verts : u ∈ surf2Verts N₂ P_std :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, f_star, hf_star_P, hu_fstar⟩
        have hDisk_σ : IsCombDisk2 N₂ P_std := (hPatch.2.1 σ hσ_mem).2.1
        have hConn_P : IsSimpleGraphConn lkVerts_P lkEdges_P :=
          (hDisk_σ.2.2.2.2.1 u hu_P_verts).1

        refine ⟨⟨e_star.image vMap, hs_star_Et, Finset.mem_image_of_mem vMap hu_star_estar⟩, ?_⟩
        intro s hs q hq
        rcases List.mem_map.mp ((hEt_iff s).mp hs) with ⟨e, he_P, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨z, hz_e, rfl⟩
        have hz_lkV : z ∈ lkVerts_P :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ z, e, he_P, hz_e⟩
        exact hPushPath lkEdges_P E_t hEt_iff z u_star
          (hConn_P.2 z hz_lkV u_star hu_star_lkV)

    
    let R' : Fin K'.n → Fin K'.n → Prop := fun q₁ q₂ => ∃ c ∈ lkEdges, q₁ ∈ c ∧ q₂ ∈ c
    have hLiftEt : ∀ t₁ ∈ K₁.tets,
        let E_t := ((cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁).filter
          (fun t' => decide (({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t'))).map
          (fun t' => zhTetFinset t' \ {v₁, v₂})
        (∀ s ∈ E_t, s ∈ lkEdges) ∧
        ∀ q₁ q₂ : Fin K'.n,
          Relation.ReflTransGen (fun a' b' => ∃ c ∈ E_t, a' ∈ c ∧ b' ∈ c) q₁ q₂ →
          Relation.ReflTransGen R' q₁ q₂ := by
      intro t₁ ht₁ E_t
      have hSub : ∀ s ∈ E_t, s ∈ lkEdges := by
        intro s hs
        rcases List.mem_map.mp hs with ⟨t', ht'_flt, rfl⟩
        rcases List.mem_filter.mp ht'_flt with ⟨ht'_em, hsub_b⟩
        have ht'_K' : t' ∈ K'.tets := List.mem_flatMap.mpr ⟨t₁, ht₁, ht'_em⟩
        exact List.mem_map.mpr ⟨t', List.mem_filter.mpr ⟨ht'_K', hsub_b⟩, rfl⟩
      refine ⟨hSub, ?_⟩
      intro q₁ q₂ hRel
      induction hRel using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | @head w₁ w₂ hstep _ ih =>
        rcases hstep with ⟨c, hc_Et, hw₁_c, hw₂_c⟩
        exact Relation.ReflTransGen.head ⟨c, hSub c hc_Et, hw₁_c, hw₂_c⟩ ih

    have hSymmR' : ∀ q₁ q₂ : Fin K'.n,
        Relation.ReflTransGen R' q₁ q₂ → Relation.ReflTransGen R' q₂ q₁ := by
      intro q₁ q₂ hRel
      induction hRel using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | @head w₁ w₂ hstep _ ih =>
        rcases hstep with ⟨c, hc, hw₁, hw₂⟩
        exact ih.tail ⟨c, hc, hw₂, hw₁⟩

    have hReachStar : ∀ q ∈ lkVerts, Relation.ReflTransGen R' q q_star := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨_, s, hs_lk, hq_s⟩
      rcases List.mem_map.mp hs_lk with ⟨t', ht'_flt, rfl⟩
      rcases List.mem_filter.mp ht'_flt with ⟨ht'_K', hsub_b⟩
      have hsub : ({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t' := of_decide_eq_true hsub_b
      obtain ⟨t₁, ht₁, ht'_em, hout_t1, hvmap_t1⟩ := hParentSupp t' ht'_K'
      have hx_t1 : x.1 ∈ zhTetFinset t₁ :=
        hout_t1 x (hsub (Finset.mem_insert_self v₁ {v₂}))
      have hv2_t' : v₂ ∈ zhTetFinset t' :=
        hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂))
      have ha_t1 : vAnn a ∈ zhTetFinset t₁ := hvmap_t1 u hv2_t' a hpa
      have hb_t1 : vAnn b ∈ zhTetFinset t₁ := hvmap_t1 u hv2_t' b hpb
      have hs_Et : zhTetFinset t' \ {v₁, v₂} ∈
          ((cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁).filter
            (fun q' => decide (({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset q'))).map
            (fun q' => zhTetFinset q' \ {v₁, v₂}) :=
        List.mem_map.mpr ⟨t', List.mem_filter.mpr ⟨ht'_em, hsub_b⟩, rfl⟩
      have hLocal := (hTetHub t₁ ht₁ hx_t1 ha_t1 hb_t1).2 _ hs_Et q hq_s
      exact (hLiftEt t₁ ht₁).2 q q_star hLocal

    rcases hEx with ⟨t'_init, ht'_init_K', hsub_init⟩
    obtain ⟨t_init, ht_init_K1, _, hout_init, hvmap_init⟩ := hParentSupp t'_init ht'_init_K'
    have hx_init : x.1 ∈ zhTetFinset t_init :=
      hout_init x (hsub_init (Finset.mem_insert_self v₁ {v₂}))
    have hv2_init : v₂ ∈ zhTetFinset t'_init :=
      hsub_init (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂))
    have ha_init : vAnn a ∈ zhTetFinset t_init := hvmap_init u hv2_init a hpa
    have hb_init : vAnn b ∈ zhTetFinset t_init := hvmap_init u hv2_init b hpb
    obtain ⟨s_init, hs_init_Et, hq_star_s⟩ :=
      (hTetHub t_init ht_init_K1 hx_init ha_init hb_init).1
    have hs_init_lk : s_init ∈ lkEdges := (hLiftEt t_init ht_init_K1).1 s_init hs_init_Et
    have hq_star_lkV : q_star ∈ lkVerts :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ q_star, s_init, hs_init_lk, hq_star_s⟩

    refine ⟨⟨q_star, hq_star_lkV⟩, ?_⟩
    intro q₁ hq₁ q₂ hq₂
    exact (hReachStar q₁ hq₁).trans (hSymmR' q₂ q_star (hReachStar q₂ hq₂))


theorem cut2epzle_mixed_corner_edge_link_conn : ∀ (K₁ : ZHCombMan3)
      (C_ann : Finset (Fin K₁.n))
      (tris_ann : List (CombTri C_ann.card))
      (cyc_m cyc_p : List (Fin C_ann.card))
      (z_m : Fin (cyc_m.length + 1) → ℝ)
      (z_p : Fin (cyc_p.length + 1) → ℝ)
      (N₂ : ℕ)
      (tris₂ : List (CombTri N₂))
      (cyc₂_m cyc₂_p : List (Fin N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C_ann.card → ℝ))
      (pFund : Fin N₂ → ℝ × ℝ),
      (∀ t₁ ∈ K₁.tets, (zhTetFinset t₁).card = 4) →
      (∀ w₁ w₂ : Fin K₁.n, w₁ ≠ w₂ →
        (∃ t₁ ∈ K₁.tets, ({w₁, w₂} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁) →
        let lkE₁ := (K₁.tets.filter (fun t₁ =>
          decide (({w₁, w₂} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁))).map
          (fun t₁ => zhTetFinset t₁ \ {w₁, w₂})
        let lkV₁ := Finset.univ.filter (fun z : Fin K₁.n => ∃ s ∈ lkE₁, z ∈ s)
        IsSimpleGraphConn lkV₁ lkE₁) →
      IsCut2EOriAnnulus2 C_ann.card tris_ann cyc_m cyc_p →
      (∀ t₁ ∈ K₁.tets, ∀ a b : Fin C_ann.card, a ≠ b →
        ({(C_ann.equivFin.symm a).1, (C_ann.equivFin.symm b).1} : Finset (Fin K₁.n)) ⊆
          zhTetFinset t₁ →
        (a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) →
      (∀ t₁ ∈ K₁.tets, ∀ s : Finset (Fin C_ann.card), s.card = 3 →
        s.image (fun i => (C_ann.equivFin.symm i).1) ⊆ zhTetFinset t₁ →
        ∃ σ ∈ tris_ann, dTriFinset σ = s) →
      IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund →
      IsCut2EPAnnulusPatchSpec tris_ann cyc_m cyc_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      (let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
       ∀ t' ∈ K'.tets, ∃ t₁ ∈ K₁.tets,
         t' ∈ cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ ∧
         (∀ y : {w : Fin K₁.n // w ∉ C_ann},
           fc1tpzEmbOut C_ann N₂ y ∈ zhTetFinset t' → y.1 ∈ zhTetFinset t₁) ∧
         (∀ u : Fin N₂,
           fc1tpzVMap C_ann N₂ u ∈ zhTetFinset t' →
           ∀ i : Fin C_ann.card, 0 < ι_surf (Pi.single u 1) i →
             (C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁)) →
      (let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
       ∀ (x : {w : Fin K₁.n // w ∉ C_ann}) (u : Fin N₂) (a : Fin C_ann.card),
         ι_surf (Pi.single u 1) = Pi.single a 1 →
         let v₁ : Fin K'.n := fc1tpzEmbOut C_ann N₂ x
         let v₂ : Fin K'.n := fc1tpzVMap C_ann N₂ u
         (∃ t' ∈ K'.tets, ({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t') →
         (let lkEdges := (K'.tets.filter (fun t' =>
            decide (({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t'))).map
            (fun t' => zhTetFinset t' \ {v₁, v₂})
          let lkVerts := Finset.univ.filter (fun q : Fin K'.n => ∃ s ∈ lkEdges, q ∈ s)
          IsSimpleGraphConn lkVerts lkEdges)) :=
by
  intro K₁ C_ann tris_ann cyc_m cyc_p z_m z_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
    hCard4_K1 hEdgeK₁ _hAnn1 hCoarseEdge hCoarseTri hRef hPatch hParentSupp
    K' x u a hu_a v₁ v₂ hEx lkEdges lkVerts

  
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

  
  let N_out : ℕ := fc1tpzNOut C_ann
  let emb_out : {w : Fin K₁.n // w ∉ C_ann} → Fin K'.n := fc1tpzEmbOut C_ann N₂
  let vMap : Fin N₂ → Fin K'.n := fc1tpzVMap C_ann N₂
  let vOf : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
  let v₀ : Fin K₁.n := vOf a
  have hv₀_mem : v₀ ∈ C_ann := (C_ann.equivFin.symm a).2
  have hx_ne_v₀ : x.1 ≠ v₀ := fun h => x.2 (h ▸ hv₀_mem)
  have hvOf_inj : Function.Injective vOf := by
    intro i₁ i₂ h
    exact C_ann.equivFin.symm.injective (Subtype.ext h)
  have hvOf_equiv : ∀ (z : Fin K₁.n) (hz : z ∈ C_ann), vOf (C_ann.equivFin ⟨z, hz⟩) = z := by
    intro z hz
    dsimp only [vOf]
    rw [C_ann.equivFin.symm_apply_apply]
  have hemb_lt : ∀ w : {z : Fin K₁.n // z ∉ C_ann}, (emb_out w).val < N_out :=
    fun w => Fin.castAdd_lt N₂ _
  have hvMap_ge : ∀ u' : Fin N₂, N_out ≤ (vMap u').val := by
    intro u'
    change N_out ≤ (Fin.natAdd N_out u').val
    rw [Fin.val_natAdd]
    omega
  have hemb_ne_vMap : ∀ (w : {z : Fin K₁.n // z ∉ C_ann}) (u' : Fin N₂), emb_out w ≠ vMap u' := by
    intro w u' h
    have h1 := hemb_lt w
    have h2 := hvMap_ge u'
    have hval : (emb_out w).val = (vMap u').val := congrArg Fin.val h
    omega
  have hv₁_ne_v₂ : v₁ ≠ v₂ := hemb_ne_vMap x u
  have hemb_inj : Function.Injective emb_out := by
    intro w₁ w₂ h
    have h1 := Fin.castAdd_injective N_out N₂ h
    have h2 := (fc1tpzOutFinset C_ann).equivFin.injective h1
    exact Subtype.ext (Subtype.mk.inj h2)
  have hvMap_inj : Function.Injective vMap := Fin.natAdd_injective N₂ N_out

  
  have hpos_a : 0 < ι_surf (Pi.single u 1) a := by
    rw [hu_a, Pi.single_eq_same]
    exact zero_lt_one
  have hParentTet : ∀ t' ∈ K'.tets, ({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t' →
      ∃ t₁ ∈ K₁.tets,
        t' ∈ cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ ∧
        ({x.1, v₀} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ := by
    intro t' ht' hsub'
    obtain ⟨t₁, ht₁, ht'_emit, hout_supp, hvmap_supp⟩ := hParentSupp t' ht'
    have hv₁_mem : v₁ ∈ zhTetFinset t' := hsub' (Finset.mem_insert_self v₁ {v₂})
    have hv₂_mem : v₂ ∈ zhTetFinset t' :=
      hsub' (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂))
    have hx_in_t₁ : x.1 ∈ zhTetFinset t₁ := hout_supp x hv₁_mem
    have hv₀_in_t₁ : v₀ ∈ zhTetFinset t₁ := hvmap_supp u hv₂_mem a hpos_a
    refine ⟨t₁, ht₁, ht'_emit, ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hx_in_t₁
    · rw [Finset.mem_singleton.mp hz']
      exact hv₀_in_t₁

  let lkK : List (Finset (Fin K₁.n)) :=
    (K₁.tets.filter (fun t₁ => decide (({x.1, v₀} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁))).map
      (fun t₁ => zhTetFinset t₁ \ {x.1, v₀})
  let VK : Finset (Fin K₁.n) := Finset.univ.filter (fun y : Fin K₁.n => ∃ s ∈ lkK, y ∈ s)
  have hVK_conn : IsSimpleGraphConn VK lkK := by
    obtain ⟨t'₀, ht'₀, hsub'₀⟩ := hEx
    obtain ⟨t₁₀, ht₁₀, _, hsub₁₀⟩ := hParentTet t'₀ ht'₀ hsub'₀
    exact hEdgeK₁ x.1 v₀ hx_ne_v₀ ⟨t₁₀, ht₁₀, hsub₁₀⟩

  have hTetBounds : ∀ t₁ ∈ K₁.tets, ({x.1, v₀} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ →
      (zhTetFinset t₁ \ {x.1, v₀}).card = 2 ∧
      1 ≤ (zhTetFinset t₁ ∩ C_ann).card ∧
      (zhTetFinset t₁ ∩ C_ann).card ≤ 3 := by
    intro t₁ ht₁ hsub
    have hcard4 : (zhTetFinset t₁).card = 4 := hCard4_K1 t₁ ht₁
    have hpair2 : ({x.1, v₀} : Finset (Fin K₁.n)).card = 2 := Finset.card_pair hx_ne_v₀
    have hsdiff : (zhTetFinset t₁ \ {x.1, v₀}).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsub, hcard4, hpair2]
    have hv₀_in : v₀ ∈ zhTetFinset t₁ ∩ C_ann :=
      Finset.mem_inter.mpr
        ⟨hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₀)), hv₀_mem⟩
    have hge1 : 1 ≤ (zhTetFinset t₁ ∩ C_ann).card := Finset.card_pos.mpr ⟨v₀, hv₀_in⟩
    have hx_in : x.1 ∈ zhTetFinset t₁ := hsub (Finset.mem_insert_self x.1 {v₀})
    have hsub_erase : zhTetFinset t₁ ∩ C_ann ⊆ (zhTetFinset t₁).erase x.1 := by
      intro z hz
      obtain ⟨hz_t, hz_C⟩ := Finset.mem_inter.mp hz
      exact Finset.mem_erase.mpr ⟨fun hzx => x.2 (hzx ▸ hz_C), hz_t⟩
    have herase3 : ((zhTetFinset t₁).erase x.1).card = 3 := by
      rw [Finset.card_erase_of_mem hx_in, hcard4]
    have hle3 : (zhTetFinset t₁ ∩ C_ann).card ≤ 3 := by
      calc (zhTetFinset t₁ ∩ C_ann).card
          ≤ ((zhTetFinset t₁).erase x.1).card := Finset.card_le_card hsub_erase
        _ = 3 := herase3
    exact ⟨hsdiff, hge1, hle3⟩

  
  have hTriPairDir : ∀ (σ : CombTri C_ann.card) (i j : Fin C_ann.card),
      i ∈ dTriFinset σ → j ∈ dTriFinset σ → i ≠ j →
      (i, j) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] ∨
      (j, i) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] := by
    intro σ i j hi hj hij
    change i ∈ ({σ.1, σ.2.1, σ.2.2} : Finset (Fin C_ann.card)) at hi
    change j ∈ ({σ.1, σ.2.1, σ.2.2} : Finset (Fin C_ann.card)) at hj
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

  have hUniq_a : ∀ u' : Fin N₂, ι_surf (Pi.single u' 1) = Pi.single a 1 ↔ u' = u := by
    obtain ⟨u_star, _, hu_uniq⟩ := hRef.2.2.2.1 a
    have hu_eq : u = u_star := hu_uniq u hu_a
    intro u'
    constructor
    · intro hu'
      exact (hu_uniq u' hu').trans hu_eq.symm
    · rintro rfl
      exact hu_a

  have hChSpec : ∀ c d : Fin C_ann.card,
      ((c, d) ∈ combDirEdges tris_ann ∨ (d, c) ∈ combDirEdges tris_ann) →
      let ch := cut2epzChCan tris_ann tris₂ ι_surf c d
      2 ≤ ch.length ∧
      ch.Nodup ∧
      (∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) 1) = Pi.single c 1) ∧
      (∀ hL : ch.length - 1 < ch.length,
        ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single d 1) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
        ι_surf (Pi.single (ch[k]'(Nat.lt_of_succ_lt hk)) 1) d <
          ι_surf (Pi.single (ch[k + 1]'hk) 1) d ∧
        ((c, d) ∈ combDirEdges tris_ann →
          (ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk) ∈ combDirEdges tris₂)) ∧
      (∀ u' : Fin N₂, ι_surf (Pi.single u' 1) ∈ zhSimplexCarrier C_ann.card {c, d} ↔ u' ∈ ch) := by
    intro c d hcd_sym
    have hex := hRef.2.2.2.2.2.1 c d hcd_sym
    have hInstC := hInstFin C_ann.card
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
            ((c, d) ∈ combDirEdges tris_ann → (u₀, u₁) ∈ combDirEdges tris₂)) ∧
          (∀ u' : Fin N₂, ι_surf (Pi.single u' 1) ∈ zhSimplexCarrier C_ann.card {c, d} ↔ u' ∈ ch) ∧
          (∀ e ∈ surf2Edges N₂ F₂_std,
            (∀ u' ∈ e, ι_surf (Pi.single u' 1) ∈ zhSimplexCarrier C_ann.card {c, d}) →
            ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
              e = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk})) := by
      dsimp only
      rw [hInstC, hInstN₂]
      exact hex
    intro ch
    have hch_eq : ch = Classical.choose hex_cl :=
      hDifPos hex_cl (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => [])
    have hspec := Classical.choose_spec hex_cl
    rw [← hch_eq] at hspec
    rw [hInstC, hInstN₂] at hspec
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.1⟩

  
  let ψ : Fin K₁.n → Fin K'.n := fun z =>
    if hz : z ∈ C_ann then
      let b := C_ann.equivFin ⟨z, hz⟩
      let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
      if h1 : 1 < ch.length then vMap (ch[1]'h1) else v₂
    else
      emb_out ⟨z, hz⟩
  have hPsiOut : ∀ (z : Fin K₁.n) (hz : z ∉ C_ann), ψ z = emb_out ⟨z, hz⟩ := by
    intro z hz
    dsimp only [ψ]
    rw [hDifNeg hz]

  have hCornerChain : ∀ b : Fin C_ann.card,
      ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) →
      let ch_ab := cut2epzChCan tris_ann tris₂ ι_surf a b
      let ch_ba := cut2epzChCan tris_ann tris₂ ι_surf b a
      ∃ (h1 : 1 < ch_ab.length),
        ch_ab.Nodup ∧
        ch_ab[0]'(Nat.zero_lt_of_lt h1) = u ∧
        ch_ab[1]'h1 ≠ u ∧
        ψ (vOf b) = vMap (ch_ab[1]'h1) ∧
        ch_ba = ch_ab.reverse := by
    intro b hab_sym ch_ab ch_ba
    have hba_sym : (b, a) ∈ combDirEdges tris_ann ∨ (a, b) ∈ combDirEdges tris_ann :=
      hab_sym.symm
    obtain ⟨hlen_ab, hnd_ab, h0_ab, _, hmono_ab, hiff_ab⟩ := hChSpec a b hab_sym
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
      have hvb_C : vOf b ∈ C_ann := (C_ann.equivFin.symm b).2
      dsimp only [ψ]
      rw [hDifPos hvb_C]
      have hSubEq : (⟨vOf b, hvb_C⟩ : ↥C_ann) = C_ann.equivFin.symm b := Subtype.ext rfl
      have hEqIdx : C_ann.equivFin ⟨vOf b, hvb_C⟩ = b := by
        rw [hSubEq, C_ann.equivFin.apply_symm_apply]
      rw [hEqIdx, hDifPos h1]
    obtain ⟨hlen_ba, hnd_ba, _, _, hmono_ba, hiff_ba⟩ := hChSpec b a hba_sym
    have hrev : ch_ba = ch_ab.reverse :=
      (hPatch.2.2.1 a b hab_sym ch_ab hlen_ab hnd_ab hmono_ab hiff_ab).1
        ch_ba hlen_ba hnd_ba (fun k hk => (hmono_ba k hk).1) hiff_ba
    exact ⟨h1, hnd_ab, hch0, hch1_ne, hpsi_vb, hrev⟩

  
  let inC_of : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → List (Fin C_ann.card) := fun t₁ =>
    letI := Classical.propDecidable
    (List.finRange C_ann.card).filter (fun i =>
      decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁))
  let outC_of : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → List {w : Fin K₁.n // w ∉ C_ann} :=
    fun t₁ =>
      letI := Classical.propDecidable
      (List.finRange K₁.n).filterMap (fun w =>
        if hw : w ∈ zhTetFinset t₁ ∧ w ∉ C_ann then some ⟨w, hw.2⟩ else none)
  let E_t_of : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → List (Finset (Fin K'.n)) := fun t₁ =>
    ((cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁).filter (fun t' =>
      decide (({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t'))).map
      (fun t' => zhTetFinset t' \ {v₁, v₂})
  let E_from_list : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) → List (Finset (Fin K'.n)) :=
    fun L => (L.filter (fun t' =>
      decide (({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t'))).map
      (fun t' => zhTetFinset t' \ {v₁, v₂})

  have hInOutProps : ∀ t₁ ∈ K₁.tets,
      (inC_of t₁).Nodup ∧
      (inC_of t₁).Pairwise (· < ·) ∧
      (∀ i : Fin C_ann.card, i ∈ inC_of t₁ ↔ vOf i ∈ zhTetFinset t₁) ∧
      (inC_of t₁).length = (zhTetFinset t₁ ∩ C_ann).card ∧
      (outC_of t₁).Nodup ∧
      (∀ y : {w : Fin K₁.n // w ∉ C_ann}, y ∈ outC_of t₁ ↔ y.1 ∈ zhTetFinset t₁) ∧
      (inC_of t₁).length + (outC_of t₁).length = 4 := by
    intro t₁ ht₁
    have hcard4 : (zhTetFinset t₁).card = 4 := hCard4_K1 t₁ ht₁
    have hinC_nd : (inC_of t₁).Nodup := (List.nodup_finRange C_ann.card).filter _
    have hinC_pw : (inC_of t₁).Pairwise (· < ·) :=
      List.Pairwise.filter _ (List.pairwise_lt_finRange C_ann.card)
    have hinC_mem : ∀ i : Fin C_ann.card, i ∈ inC_of t₁ ↔ vOf i ∈ zhTetFinset t₁ := by
      intro i
      dsimp only [inC_of]
      rw [List.mem_filter]
      simp only [List.mem_finRange, true_and]
      exact hDecTrue
    have hInImg : (inC_of t₁).toFinset.image vOf = zhTetFinset t₁ ∩ C_ann := by
      ext z
      simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_inter]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨(hinC_mem i).mp hi, (C_ann.equivFin.symm i).2⟩
      · rintro ⟨hz_t, hz_C⟩
        refine ⟨C_ann.equivFin ⟨z, hz_C⟩, (hinC_mem _).mpr ?_, hvOf_equiv z hz_C⟩
        rw [hvOf_equiv]
        exact hz_t
    have hinC_len : (inC_of t₁).length = (zhTetFinset t₁ ∩ C_ann).card := by
      rw [← hInImg, Finset.card_image_of_injective _ hvOf_inj,
        List.toFinset_card_of_nodup hinC_nd]
    have houtC_nd : (outC_of t₁).Nodup := by
      dsimp only [outC_of]
      refine (List.nodup_finRange K₁.n).filterMap ?_
      intro w₁ w₂ y hw₁ hw₂
      by_cases h1 : w₁ ∈ zhTetFinset t₁ ∧ w₁ ∉ C_ann
      · rw [hDifPos h1] at hw₁
        by_cases h2 : w₂ ∈ zhTetFinset t₁ ∧ w₂ ∉ C_ann
        · rw [hDifPos h2] at hw₂
          have hy₁ : (⟨w₁, h1.2⟩ : {w : Fin K₁.n // w ∉ C_ann}) = y := Option.some.inj hw₁
          have hy₂ : (⟨w₂, h2.2⟩ : {w : Fin K₁.n // w ∉ C_ann}) = y := Option.some.inj hw₂
          exact congrArg Subtype.val (hy₁.trans hy₂.symm)
        · rw [hDifNeg h2] at hw₂; cases hw₂
      · rw [hDifNeg h1] at hw₁; cases hw₁
    have houtC_mem : ∀ y : {w : Fin K₁.n // w ∉ C_ann}, y ∈ outC_of t₁ ↔ y.1 ∈ zhTetFinset t₁ := by
      intro y
      dsimp only [outC_of]
      rw [List.mem_filterMap]
      constructor
      · rintro ⟨w, _, hw⟩
        by_cases h : w ∈ zhTetFinset t₁ ∧ w ∉ C_ann
        · rw [hDifPos h] at hw
          have hy := Option.some.inj hw
          rw [← hy]
          exact h.1
        · rw [hDifNeg h] at hw; cases hw
      · intro hy_t
        refine ⟨y.1, List.mem_finRange y.1, ?_⟩
        have hy_cond : y.1 ∈ zhTetFinset t₁ ∧ y.1 ∉ C_ann := ⟨hy_t, y.2⟩
        rw [hDifPos hy_cond]
    have hOutValNd : ((outC_of t₁).map Subtype.val).Nodup := houtC_nd.map Subtype.val_injective
    have hOutFin : ((outC_of t₁).map Subtype.val).toFinset = zhTetFinset t₁ \ C_ann := by
      ext z
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_sdiff]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(houtC_mem y).mp hy, y.2⟩
      · rintro ⟨hz_t, hz_not⟩
        exact ⟨⟨z, hz_not⟩, (houtC_mem ⟨z, hz_not⟩).mpr hz_t, rfl⟩
    have houtC_len : (outC_of t₁).length = (zhTetFinset t₁ \ C_ann).card := by
      rw [← hOutFin, List.toFinset_card_of_nodup hOutValNd, List.length_map]
    have hSum4 : (inC_of t₁).length + (outC_of t₁).length = 4 := by
      rw [hinC_len, houtC_len, Finset.card_inter_add_card_sdiff, hcard4]
    exact ⟨hinC_nd, hinC_pw, hinC_mem, hinC_len, houtC_nd, houtC_mem, hSum4⟩

  have hEt_sub_lkEdges : ∀ t₁ ∈ K₁.tets, ∀ c ∈ E_t_of t₁, c ∈ lkEdges := by
    intro t₁ ht₁ c hc
    rcases List.mem_map.mp hc with ⟨t', ht'_flt, rfl⟩
    obtain ⟨ht'_emit, hdec⟩ := List.mem_filter.mp ht'_flt
    have ht'_K' : t' ∈ K'.tets := List.mem_flatMap.mpr ⟨t₁, ht₁, ht'_emit⟩
    exact List.mem_map.mpr ⟨t', List.mem_filter.mpr ⟨ht'_K', hdec⟩, rfl⟩

  have hParentEdge : ∀ s' ∈ lkEdges, ∃ t₁ ∈ K₁.tets,
      ({x.1, v₀} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ ∧ s' ∈ E_t_of t₁ := by
    intro s' hs'
    rcases List.mem_map.mp hs' with ⟨t', ht'_flt, rfl⟩
    obtain ⟨ht'_K', hdec⟩ := List.mem_filter.mp ht'_flt
    have hsub' : ({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t' := of_decide_eq_true hdec
    obtain ⟨t₁, ht₁, ht'_emit, hsub_t⟩ := hParentTet t' ht'_K' hsub'
    exact ⟨t₁, ht₁, hsub_t,
      List.mem_map.mpr ⟨t', List.mem_filter.mpr ⟨ht'_emit, hdec⟩, rfl⟩⟩

  
  have hEmit_ct1 : ∀ t₁ ∈ K₁.tets, ({x.1, v₀} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ →
      (zhTetFinset t₁ ∩ C_ann).card = 1 →
      E_t_of t₁ = [(zhTetFinset t₁ \ {x.1, v₀}).image ψ] := by
    intro t₁ ht₁ hsub hct1
    obtain ⟨_, _, hinC_mem, hinC_len, _, _, hSum4⟩ := hInOutProps t₁ ht₁
    have ha_inC : a ∈ inC_of t₁ :=
      (hinC_mem a).mpr (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₀)))
    have hlen_in1 : (inC_of t₁).length = 1 := hinC_len.trans hct1
    have hlen_out3 : (outC_of t₁).length = 3 := by omega
    have h_in : inC_of t₁ = [a] := by
      rcases hL : inC_of t₁ with _ | ⟨i₀, _ | ⟨i₁, tl⟩⟩
      · rw [hL] at hlen_in1; simp at hlen_in1
      · rw [hL] at ha_inC
        rw [List.mem_singleton.mp ha_inC]
      · rw [hL] at hlen_in1; simp at hlen_in1
    obtain ⟨w₀, w₁, w₂, h_out⟩ : ∃ w₀ w₁ w₂, outC_of t₁ = [w₀, w₁, w₂] := by
      rcases hL : outC_of t₁ with _ | ⟨w₀, _ | ⟨w₁, _ | ⟨w₂, _ | ⟨w₃, tl⟩⟩⟩⟩
      · rw [hL] at hlen_out3; simp at hlen_out3
      · rw [hL] at hlen_out3; simp at hlen_out3
      · rw [hL] at hlen_out3; simp at hlen_out3
      · exact ⟨w₀, w₁, w₂, rfl⟩
      · rw [hL] at hlen_out3; simp at hlen_out3
    have hC_uniq_t : ∀ (z : Fin K₁.n), z ∈ zhTetFinset t₁ → ∀ (hzC : z ∈ C_ann),
        C_ann.equivFin ⟨z, hzC⟩ = a ∧ z = v₀ := by
      intro z hz_t hzC
      let i := C_ann.equivFin ⟨z, hzC⟩
      have hi_in : i ∈ inC_of t₁ := (hinC_mem i).mpr (by rw [hvOf_equiv z hzC]; exact hz_t)
      rw [h_in] at hi_in
      have hia : i = a := List.mem_singleton.mp hi_in
      refine ⟨hia, ?_⟩
      calc z = vOf i := (hvOf_equiv z hzC).symm
        _ = vOf a := congrArg vOf hia
    let f_t : Fin K₁.n → Fin K'.n := fun z => if hz : z ∈ C_ann then v₂ else emb_out ⟨z, hz⟩
    let f_t_raw : Fin K₁.n → Fin (fc1tpzNOut C_ann + N₂) := fun z =>
      if hz : z ∈ C_ann then fc1tpzVMap C_ann N₂ u else fc1tpzEmbOut C_ann N₂ ⟨z, hz⟩
    have hMapVOpt_t : ∀ z ∈ zhTetFinset t₁,
        fc1tpzMapVOpt C_ann N₂ ι_surf z = some (f_t_raw z) := by
      intro z hz_t
      unfold fc1tpzMapVOpt
      by_cases hzC : z ∈ C_ann
      · rw [hDifPos hzC]
        let p_opt : Fin N₂ → Bool :=
          letI := Classical.propDecidable
          fun u' => decide (ι_surf (Pi.single u' 1) = Pi.single (C_ann.equivFin ⟨z, hzC⟩) 1)
        have hp_opt : ∀ u' : Fin N₂, p_opt u' = true ↔ u' = u := by
          intro u'
          dsimp only [p_opt]
          rw [hDecTrue, hInstFin N₂, hInstFin C_ann.card, (hC_uniq_t z hz_t hzC).1]
          exact hUniq_a u'
        change Option.map (fc1tpzVMap C_ann N₂) ((List.finRange N₂).find? p_opt) = some (f_t_raw z)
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
    let t'₁_raw := (f_t_raw t₁.1, f_t_raw t₁.2.1, f_t_raw t₁.2.2.1, f_t_raw t₁.2.2.2)
    let t'₁ : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n :=
      (f_t t₁.1, f_t t₁.2.1, f_t t₁.2.2.1, f_t t₁.2.2.2)
    have hEmit1 : cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ = [t'₁_raw] := by
      unfold cut2epzEmitTet
      dsimp only
      rw [show (letI := Classical.propDecidable
          (List.finRange C_ann.card).filter (fun i =>
            decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁))) = inC_of t₁ from rfl,
        show (letI := Classical.propDecidable
          (List.finRange K₁.n).filterMap (fun w =>
            if hw : w ∈ zhTetFinset t₁ ∧ w ∉ C_ann then some ⟨w, hw.2⟩ else none)) =
          outC_of t₁ from rfl,
        h_in, h_out]
      dsimp only
      rw [hMapVOpt_t t₁.1 (by simp [zhTetFinset]),
        hMapVOpt_t t₁.2.1 (by simp [zhTetFinset]),
        hMapVOpt_t t₁.2.2.1 (by simp [zhTetFinset]),
        hMapVOpt_t t₁.2.2.2 (by simp [zhTetFinset])]
    have ht'₁_set : zhTetFinset t'₁ = (zhTetFinset t₁).image f_t := by
      simp [t'₁, zhTetFinset, Finset.image_insert]
    have hf_x : f_t x.1 = v₁ := by
      dsimp only [f_t]
      rw [hDifNeg x.2]
    have hf_v₀ : f_t v₀ = v₂ := by
      dsimp only [f_t]
      rw [hDifPos hv₀_mem]
    have hf_inj : ∀ z₁ ∈ zhTetFinset t₁, ∀ z₂ ∈ zhTetFinset t₁, f_t z₁ = f_t z₂ → z₁ = z₂ := by
      intro z₁ h₁ z₂ h₂ heq
      dsimp only [f_t] at heq
      by_cases hz₁ : z₁ ∈ C_ann <;> by_cases hz₂ : z₂ ∈ C_ann
      · exact (hC_uniq_t z₁ h₁ hz₁).2.trans (hC_uniq_t z₂ h₂ hz₂).2.symm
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
    have hsdiff_t'₁ : zhTetFinset t'₁ \ {v₁, v₂} = (zhTetFinset t₁ \ {x.1, v₀}).image ψ := by
      ext q
      rw [ht'₁_set]
      simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨z, hz_t, rfl⟩, hnot⟩
        have hzx : z ≠ x.1 := fun h => hnot (Or.inl (h ▸ hf_x))
        have hzv₀ : z ≠ v₀ := fun h => hnot (Or.inr (h ▸ hf_v₀))
        have hz_not_C : z ∉ C_ann := fun hzC => hzv₀ (hC_uniq_t z hz_t hzC).2
        refine ⟨z, ⟨hz_t, fun h => h.elim hzx hzv₀⟩, ?_⟩
        rw [hPsiOut z hz_not_C]
        dsimp only [f_t]
        rw [hDifNeg hz_not_C]
      · rintro ⟨z, ⟨hz_t, hnot_xv₀⟩, rfl⟩
        have hzx : z ≠ x.1 := fun h => hnot_xv₀ (Or.inl h)
        have hzv₀ : z ≠ v₀ := fun h => hnot_xv₀ (Or.inr h)
        have hz_not_C : z ∉ C_ann := fun hzC => hzv₀ (hC_uniq_t z hz_t hzC).2
        have hψf : ψ z = f_t z := by
          rw [hPsiOut z hz_not_C]
          dsimp only [f_t]
          rw [hDifNeg hz_not_C]
        rw [hψf]
        refine ⟨⟨z, hz_t, rfl⟩, ?_⟩
        rintro (h1 | h2)
        · exact hzx (hf_inj z hz_t x.1 (hsub (Finset.mem_insert_self x.1 {v₀})) (h1.trans hf_x.symm))
        · exact hzv₀ (hf_inj z hz_t v₀
            (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₀))) (h2.trans hf_v₀.symm))
    have hEt1 : E_t_of t₁ = E_from_list [t'₁] := congrArg E_from_list hEmit1
    rw [hEt1]
    dsimp only [E_from_list]
    simp [hsub_t'₁, hsdiff_t'₁]

  have hEmit_ct2 : ∀ t₁ ∈ K₁.tets, ({x.1, v₀} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ →
      (zhTetFinset t₁ ∩ C_ann).card = 2 →
      E_t_of t₁ = [(zhTetFinset t₁ \ {x.1, v₀}).image ψ] := by
    intro t₁ ht₁ hsub hct2
    have hcard4 : (zhTetFinset t₁).card = 4 := hCard4_K1 t₁ ht₁
    obtain ⟨_, hinC_pw, hinC_mem, hinC_len, houtC_nd, houtC_mem, hSum4⟩ := hInOutProps t₁ ht₁
    have hlen_in2 : (inC_of t₁).length = 2 := hinC_len.trans hct2
    have hlen_out2 : (outC_of t₁).length = 2 := by omega
    obtain ⟨i₀, i₁, h_in⟩ : ∃ i₀ i₁, inC_of t₁ = [i₀, i₁] := by
      rcases hL : inC_of t₁ with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, tl⟩⟩⟩
      · rw [hL] at hlen_in2; simp at hlen_in2
      · rw [hL] at hlen_in2; simp at hlen_in2
      · exact ⟨i₀, i₁, rfl⟩
      · rw [hL] at hlen_in2; simp at hlen_in2
    obtain ⟨x_a, x_b, h_out⟩ : ∃ x_a x_b, outC_of t₁ = [x_a, x_b] := by
      rcases hL : outC_of t₁ with _ | ⟨x_a, _ | ⟨x_b, _ | ⟨x_c, tl⟩⟩⟩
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
    let b : Fin C_ann.card := if a = i₀ then i₁ else i₀
    let x' : {w : Fin K₁.n // w ∉ C_ann} := if x = x_a then x_b else x_a
    have hab_cases : (a = i₀ ∧ b = i₁) ∨ (b = i₀ ∧ a = i₁) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_in
      rcases ha_in with rfl | rfl
      · left; simp [b]
      · right; simp [b, hi₀₁_ne.symm]
    have hb_ne_a : b ≠ a := by
      rcases hab_cases with ⟨rfl, hb⟩ | ⟨hb, rfl⟩
      · rw [hb]; exact hi₀₁_ne.symm
      · rw [hb]; exact hi₀₁_ne
    have hvb_in_t : vOf b ∈ zhTetFinset t₁ := by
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
    have hx'_in_t : x'.1 ∈ zhTetFinset t₁ := by
      rw [← houtC_mem, h_out]
      rcases hx'_cases with ⟨_, hx'⟩ | ⟨hx', _⟩ <;> simp [hx']
    have ht_set4 : zhTetFinset t₁ = {x.1, x'.1, v₀, vOf b} := by
      have hsub4 : ({x.1, x'.1, v₀, vOf b} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact hsub (Finset.mem_insert_self x.1 {v₀})
        · exact hx'_in_t
        · exact hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₀))
        · exact hvb_in_t
      have hvb_mem_C : vOf b ∈ C_ann := (C_ann.equivFin.symm b).2
      have hx1_not : x.1 ∉ ({x'.1, v₀, vOf b} : Finset (Fin K₁.n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h)
        · exact hx'1_ne_x1 h.symm
        · exact hx_ne_v₀ h
        · exact x.2 (h ▸ hvb_mem_C)
      have hx'1_not : x'.1 ∉ ({v₀, vOf b} : Finset (Fin K₁.n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h)
        · exact x'.2 (h ▸ hv₀_mem)
        · exact x'.2 (h ▸ hvb_mem_C)
      have hv₀_ne_vb : v₀ ≠ vOf b := fun h => hb_ne_a (hvOf_inj h).symm
      have hc4 : ({x.1, x'.1, v₀, vOf b} : Finset (Fin K₁.n)).card = 4 := by
        rw [Finset.card_insert_of_notMem hx1_not, Finset.card_insert_of_notMem hx'1_not,
          Finset.card_pair hv₀_ne_vb]
      exact (Finset.eq_of_subset_of_card_le hsub4 (by rw [hcard4, hc4])).symm
    have hs_K_eq : zhTetFinset t₁ \ {x.1, v₀} = {x'.1, vOf b} := by
      have hvb_mem_C : vOf b ∈ C_ann := (C_ann.equivFin.symm b).2
      have hx'1_ne_v₀ : x'.1 ≠ v₀ := fun h => x'.2 (h ▸ hv₀_mem)
      have hvb_ne_x1 : vOf b ≠ x.1 := fun h => x.2 (h ▸ hvb_mem_C)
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
    have hvab_sub : ({vOf a, vOf b} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₀))
      · rw [Finset.mem_singleton.mp hz']
        exact hvb_in_t
    have hab_sym : (a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann :=
      hCoarseEdge t₁ ht₁ a b hb_ne_a.symm hvab_sub
    let ch_ab := cut2epzChCan tris_ann tris₂ ι_surf a b
    obtain ⟨h1_ab, hnd_ab, hch0_ab, hch1_ne_u, hpsi_vb, hrev_ba⟩ := hCornerChain b hab_sym
    have h1_ab' : 1 < ch_ab.length := h1_ab
    have hs_K_img : (zhTetFinset t₁ \ {x.1, v₀}).image ψ =
        {emb_out x', vMap (ch_ab[1]'h1_ab)} := by
      rw [hs_K_eq, Finset.image_insert, Finset.image_singleton, hPsiOut x'.1 x'.2, hpsi_vb]
    let ch_emit := cut2epzChCan tris_ann tris₂ ι_surf i₀ i₁
    have hEmit2 : ∃ w₀ w₁ : {w : Fin K₁.n // w ∉ C_ann},
        ({emb_out w₀, emb_out w₁} : Finset (Fin K'.n)) = {v₁, emb_out x'} ∧
        cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ =
          (List.finRange (ch_emit.length - 1)).map (fun k =>
            let u₀ := ch_emit[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
            let u₁ := ch_emit[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
            (fc1tpzEmbOut C_ann N₂ w₀, fc1tpzEmbOut C_ann N₂ w₁,
             fc1tpzVMap C_ann N₂ u₀, fc1tpzVMap C_ann N₂ u₁)) := by
      have hw_pair_x : ({emb_out x_a, emb_out x_b} : Finset (Fin K'.n)) = {v₁, emb_out x'} := by
        rcases hx'_cases with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
        · rw [← hx1, ← hx2]
        · rw [← hx1, ← hx2]; exact Finset.pair_comm _ _
      by_cases hori : zhTetHasOrientedFace t₁ x_b.1 (vOf i₀) (vOf i₁) = true
      · refine ⟨x_a, x_b, hw_pair_x, ?_⟩
        unfold cut2epzEmitTet
        dsimp only
        rw [show (letI := Classical.propDecidable
            (List.finRange C_ann.card).filter (fun i =>
              decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁))) = inC_of t₁ from rfl,
          show (letI := Classical.propDecidable
            (List.finRange K₁.n).filterMap (fun w =>
              if hw : w ∈ zhTetFinset t₁ ∧ w ∉ C_ann then some ⟨w, hw.2⟩ else none)) =
            outC_of t₁ from rfl,
          h_in, h_out]
        dsimp only
        refine List.map_congr_left fun k _ => ?_
        rw [hItePos hori, hItePos hori]
      · refine ⟨x_b, x_a, (Finset.pair_comm _ _).trans hw_pair_x, ?_⟩
        unfold cut2epzEmitTet
        dsimp only
        rw [show (letI := Classical.propDecidable
            (List.finRange C_ann.card).filter (fun i =>
              decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁))) = inC_of t₁ from rfl,
          show (letI := Classical.propDecidable
            (List.finRange K₁.n).filterMap (fun w =>
              if hw : w ∈ zhTetFinset t₁ ∧ w ∉ C_ann then some ⟨w, hw.2⟩ else none)) =
            outC_of t₁ from rfl,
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
    have hEt2 : E_t_of t₁ = E_from_list ((List.finRange (ch_emit.length - 1)).map f_seg) :=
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
        change cut2epzChCan tris_ann tris₂ ι_surf i₀ i₁ = ch_ab.reverse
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
  have hEmit_ct3 : ∀ t₁ ∈ K₁.tets, ({x.1, v₀} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ →
      (zhTetFinset t₁ ∩ C_ann).card = 3 →
      (∀ y ∈ zhTetFinset t₁ \ {x.1, v₀}, ∃ c ∈ E_t_of t₁, ψ y ∈ c) ∧
      (∀ q₁ q₂ : Fin K'.n,
        (∃ c₁ ∈ E_t_of t₁, q₁ ∈ c₁) →
        (∃ c₂ ∈ E_t_of t₁, q₂ ∈ c₂) →
        Relation.ReflTransGen R' q₁ q₂) := by
    intro t₁ ht₁ hsub hct3
    obtain ⟨_, hinC_pw, hinC_mem, hinC_len, _, houtC_mem, hSum4⟩ := hInOutProps t₁ ht₁
    have hlen_in3 : (inC_of t₁).length = 3 := hinC_len.trans hct3
    have hlen_out1 : (outC_of t₁).length = 1 := by omega
    obtain ⟨i₀, i₁, i₂, h_in⟩ : ∃ i₀ i₁ i₂, inC_of t₁ = [i₀, i₁, i₂] := by
      rcases hL : inC_of t₁ with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | ⟨i₃, tl⟩⟩⟩⟩
      · rw [hL] at hlen_in3; simp at hlen_in3
      · rw [hL] at hlen_in3; simp at hlen_in3
      · rw [hL] at hlen_in3; simp at hlen_in3
      · exact ⟨i₀, i₁, i₂, rfl⟩
      · rw [hL] at hlen_in3; simp at hlen_in3
    have h_out : outC_of t₁ = [x] := by
      have hx_out : x ∈ outC_of t₁ :=
        (houtC_mem x).mpr (hsub (Finset.mem_insert_self x.1 {v₀}))
      rcases hL : outC_of t₁ with _ | ⟨w₀, _ | ⟨w₁, tl⟩⟩
      · rw [hL] at hlen_out1; simp at hlen_out1
      · rw [hL] at hx_out
        rw [List.mem_singleton.mp hx_out]
      · rw [hL] at hlen_out1; simp at hlen_out1
    have h012 : i₀ < i₁ ∧ i₁ < i₂ := by
      rw [h_in] at hinC_pw
      obtain ⟨hi₀, hpw1⟩ := List.pairwise_cons.mp hinC_pw
      exact ⟨hi₀ i₁ List.mem_cons_self, (List.pairwise_cons.mp hpw1).1 i₂ List.mem_cons_self⟩
    have hi_card3 : ({i₀, i₁, i₂} : Finset (Fin C_ann.card)).card = 3 := by
      have h01_ne : i₀ ≠ i₁ := ne_of_lt h012.1
      have h12_ne : i₁ ≠ i₂ := ne_of_lt h012.2
      have h02_ne : i₀ ≠ i₂ := ne_of_lt (lt_trans h012.1 h012.2)
      rw [Finset.card_insert_of_notMem, Finset.card_pair h12_ne]
      simp [h01_ne, h02_ne]
    have hi_img_sub : ({i₀, i₁, i₂} : Finset (Fin C_ann.card)).image vOf ⊆ zhTetFinset t₁ := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨i, hi_set, rfl⟩
      apply (hinC_mem i).mp
      rw [h_in]
      simpa using hi_set
    have hExσ : ∃ σ ∈ tris_ann, dTriFinset σ = {i₀, i₁, i₂} :=
      hCoarseTri t₁ ht₁ {i₀, i₁, i₂} hi_card3 hi_img_sub
    let p_σ : CombTri C_ann.card → Bool :=
      letI := Classical.propDecidable
      fun σ => decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C_ann.card)))
    have hp_σ : ∀ σ : CombTri C_ann.card, p_σ σ = true ↔ dTriFinset σ = {i₀, i₁, i₂} := by
      intro σ
      dsimp only [p_σ]
      rw [hDecTrue, hInstFin C_ann.card]
    have hEmit3 : ∃ σ ∈ tris_ann, dTriFinset σ = {i₀, i₁, i₂} ∧
        ∃ (f_emit_raw : CombTri N₂ →
            Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
            Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂))
          (f_emit : CombTri N₂ → Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
          (∀ τ : CombTri N₂,
            zhTetFinset (f_emit τ) = insert v₁ ((dTriFinset τ).image vMap)) ∧
          E_t_of t₁ = E_from_list ((cut2epPatchTris σ tris₂ ι_surf).map f_emit) ∧
          cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ =
            (cut2epPatchTris σ tris₂ ι_surf).map f_emit_raw := by
      cases hfind : tris_ann.find? p_σ with
      | none =>
          exfalso
          obtain ⟨σ₀, hσ₀_mem, hσ₀_eq⟩ := hExσ
          have hfalse := (List.find?_eq_none.mp hfind) σ₀ hσ₀_mem
          have htrue := (hp_σ σ₀).mpr hσ₀_eq
          simp [htrue] at hfalse
      | some σ =>
          have hσ_mem : σ ∈ tris_ann := List.mem_of_find?_eq_some hfind
          have hσ_eq : dTriFinset σ = {i₀, i₁, i₂} := (hp_σ σ).mp (List.find?_some hfind)
          refine ⟨σ, hσ_mem, hσ_eq, ?_⟩
          by_cases hori : zhTetHasOrientedFace t₁ (vOf σ.1) (vOf σ.2.1) (vOf σ.2.2) = true
          · let f_raw : CombTri N₂ →
                Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
                Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) :=
              fun τ => (fc1tpzEmbOut C_ann N₂ x, fc1tpzVMap C_ann N₂ τ.1,
                fc1tpzVMap C_ann N₂ τ.2.1, fc1tpzVMap C_ann N₂ τ.2.2)
            let f_K' : CombTri N₂ → Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n :=
              fun τ => (v₁, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
            have hraw_eq : cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ =
                (cut2epPatchTris σ tris₂ ι_surf).map f_raw := by
              unfold cut2epzEmitTet
              dsimp only
              rw [show (letI := Classical.propDecidable
                  (List.finRange C_ann.card).filter (fun i =>
                    decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁))) = inC_of t₁ from rfl,
                show (letI := Classical.propDecidable
                  (List.finRange K₁.n).filterMap (fun w =>
                    if hw : w ∈ zhTetFinset t₁ ∧ w ∉ C_ann then some ⟨w, hw.2⟩ else none)) =
                  outC_of t₁ from rfl,
                h_in, h_out]
              dsimp only
              rw [show (letI := Classical.propDecidable
                  tris_ann.find? (fun σ =>
                    decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C_ann.card))))) =
                  tris_ann.find? p_σ from rfl, hfind]
              dsimp only
              exact List.map_congr_left fun τ _ => hItePos hori _ _ _
            refine ⟨f_raw, f_K', fun τ => ?_, congrArg E_from_list hraw_eq, hraw_eq⟩
            simp [f_K', zhTetFinset, dTriFinset, Finset.image_insert]
          · let f_raw : CombTri N₂ →
                Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
                Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) :=
              fun τ => (fc1tpzEmbOut C_ann N₂ x, fc1tpzVMap C_ann N₂ τ.1,
                fc1tpzVMap C_ann N₂ τ.2.2, fc1tpzVMap C_ann N₂ τ.2.1)
            let f_K' : CombTri N₂ → Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n :=
              fun τ => (v₁, vMap τ.1, vMap τ.2.2, vMap τ.2.1)
            have hraw_eq : cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ =
                (cut2epPatchTris σ tris₂ ι_surf).map f_raw := by
              unfold cut2epzEmitTet
              dsimp only
              rw [show (letI := Classical.propDecidable
                  (List.finRange C_ann.card).filter (fun i =>
                    decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁))) = inC_of t₁ from rfl,
                show (letI := Classical.propDecidable
                  (List.finRange K₁.n).filterMap (fun w =>
                    if hw : w ∈ zhTetFinset t₁ ∧ w ∉ C_ann then some ⟨w, hw.2⟩ else none)) =
                  outC_of t₁ from rfl,
                h_in, h_out]
              dsimp only
              rw [show (letI := Classical.propDecidable
                  tris_ann.find? (fun σ =>
                    decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C_ann.card))))) =
                  tris_ann.find? p_σ from rfl, hfind]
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
    let P_σ : List (CombTri N₂) := cut2epPatchTris σ tris₂ ι_surf
    let P_std : List (Finset (Fin N₂)) := P_σ.map dTriFinset
    let lkP_edges : List (Finset (Fin N₂)) :=
      (P_std.filter (fun g => decide (u ∈ g))).map (fun g => g \ {u})
    let lkP_verts : Finset (Fin N₂) :=
      Finset.univ.filter (fun w : Fin N₂ => ∃ s ∈ lkP_edges, w ∈ s)
    have hEt_eq_lkP : E_t_of t₁ = lkP_edges.map (fun s => s.image vMap) := by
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
      have hy_ne_v₀ : y ≠ v₀ :=
        fun h => hy_not_xv₀ (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
      have hy_C : y ∈ C_ann := by
        by_contra hy_not
        have hy_out : (⟨y, hy_not⟩ : {w : Fin K₁.n // w ∉ C_ann}) ∈ outC_of t₁ :=
          (houtC_mem ⟨y, hy_not⟩).mpr hy_t
        rw [h_out] at hy_out
        exact hy_ne_x (congrArg Subtype.val (List.mem_singleton.mp hy_out))
      let b : Fin C_ann.card := C_ann.equivFin ⟨y, hy_C⟩
      have hvb_eq : vOf b = y := hvOf_equiv y hy_C
      have hvb_t : vOf b ∈ zhTetFinset t₁ := hvb_eq.symm ▸ hy_t
      have hb_ne_a : b ≠ a := fun h => hy_ne_v₀ (hvb_eq.symm.trans (congrArg vOf h))
      have ha_σ : a ∈ dTriFinset σ := by
        have ha_inC : a ∈ inC_of t₁ :=
          (hinC_mem a).mpr (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₀)))
        rw [h_in] at ha_inC
        rw [hσ_eq]
        simpa using ha_inC
      have hb_σ : b ∈ dTriFinset σ := by
        have hb_inC : b ∈ inC_of t₁ := (hinC_mem b).mpr hvb_t
        rw [h_in] at hb_inC
        rw [hσ_eq]
        simpa using hb_inC
      have hab_tri := hTriPairDir σ a b ha_σ hb_σ hb_ne_a.symm
      have hab_sym : (a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann := by
        rcases hab_tri with hab_in_σ | hba_in_σ
        · exact Or.inl (List.mem_flatMap.mpr ⟨σ, hσ_mem, hab_in_σ⟩)
        · exact Or.inr (List.mem_flatMap.mpr ⟨σ, hσ_mem, hba_in_σ⟩)
      let ch_ab := cut2epzChCan tris_ann tris₂ ι_surf a b
      obtain ⟨h1_ab, hnd_ab, hch0_ab, hch1_ne_u, hpsi_vb, hrev_ba⟩ :=
        hCornerChain b hab_sym
      have h1_ab' : 1 < ch_ab.length := h1_ab
      have hEx_τ : ∃ τ ∈ P_σ, ({u, ch_ab[1]'h1_ab} : Finset (Fin N₂)) ⊆ dTriFinset τ := by
        rcases hab_tri with hab_in_σ | hba_in_σ
        · have hab_dir : (a, b) ∈ combDirEdges tris_ann :=
            List.mem_flatMap.mpr ⟨σ, hσ_mem, hab_in_σ⟩
          obtain ⟨hlen_ab, _, _, _, hmono_ab, hiff_ab⟩ := hChSpec a b hab_sym
          obtain ⟨τ, ⟨hτ_P, hτ_sub, _⟩, _⟩ :=
            ((hPatch.2.2.1 a b hab_sym ch_ab hlen_ab hnd_ab hmono_ab hiff_ab).2
              hab_dir σ hσ_mem hab_in_σ).1 0 h1_ab
          refine ⟨τ, hτ_P, ?_⟩
          have hch0_ab' : ch_ab[0]'(Nat.zero_lt_of_lt h1_ab) = u := hch0_ab
          change ({ch_ab[0]'(Nat.zero_lt_of_lt h1_ab), ch_ab[1]'h1_ab} : Finset (Fin N₂)) ⊆
            dTriFinset τ at hτ_sub
          rwa [hch0_ab'] at hτ_sub
        · have hba_dir : (b, a) ∈ combDirEdges tris_ann :=
            List.mem_flatMap.mpr ⟨σ, hσ_mem, hba_in_σ⟩
          have hba_sym : (b, a) ∈ combDirEdges tris_ann ∨ (a, b) ∈ combDirEdges tris_ann :=
            Or.inl hba_dir
          let ch_ba := cut2epzChCan tris_ann tris₂ ι_surf b a
          obtain ⟨hlen_ba, hnd_ba, _, _, hmono_ba, hiff_ba⟩ := hChSpec b a hba_sym
          have hlen_ba' : 2 ≤ ch_ba.length := hlen_ba
          have hrev_ba' : ch_ba = ch_ab.reverse := hrev_ba
          have hlen_eq : ch_ba.length = ch_ab.length := by rw [hrev_ba', List.length_reverse]
          have hk_ba : (ch_ba.length - 2) + 1 < ch_ba.length := by omega
          obtain ⟨τ, ⟨hτ_P, hτ_sub, _⟩, _⟩ :=
            ((hPatch.2.2.1 b a hba_sym ch_ba hlen_ba hnd_ba hmono_ba hiff_ba).2
              hba_dir σ hσ_mem hba_in_σ).1 (ch_ba.length - 2) hk_ba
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
      have hc_Et : s.image vMap ∈ E_t_of t₁ := by
        rw [hEt_eq_lkP]
        exact List.mem_map_of_mem hs
      have hc_lk : s.image vMap ∈ lkEdges := hEt_sub_lkEdges t₁ ht₁ (s.image vMap) hc_Et
      exact Relation.ReflTransGen.head
        ⟨s.image vMap, hc_lk, Finset.mem_image_of_mem vMap hz₁_s,
          Finset.mem_image_of_mem vMap hz₂_s⟩ ih

  
  have hPerTet : ∀ t₁ ∈ K₁.tets, ({x.1, v₀} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ →
      let s_K := zhTetFinset t₁ \ {x.1, v₀}
      (∀ y ∈ s_K, ψ y ∈ lkVerts) ∧
      (∀ y₁ ∈ s_K, ∀ y₂ ∈ s_K, Relation.ReflTransGen R' (ψ y₁) (ψ y₂)) ∧
      (∀ c ∈ E_t_of t₁, ∀ q ∈ c, ∃ y ∈ VK, Relation.ReflTransGen R' q (ψ y)) := by
    intro t₁ ht₁ hsub s_K
    obtain ⟨hsK_card2, hct_ge1, hct_le3⟩ := hTetBounds t₁ ht₁ hsub
    have hsK_card2' : s_K.card = 2 := hsK_card2
    have hsK_in_lkK : s_K ∈ lkK :=
      List.mem_map.mpr ⟨t₁, List.mem_filter.mpr ⟨ht₁, decide_eq_true hsub⟩, rfl⟩
    have hsK_sub_VK : s_K ⊆ VK := fun y hy =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, s_K, hsK_in_lkK, hy⟩
    have hct_cases : (zhTetFinset t₁ ∩ C_ann).card = 1 ∨
        (zhTetFinset t₁ ∩ C_ann).card = 2 ∨
        (zhTetFinset t₁ ∩ C_ann).card = 3 := by omega
    rcases hct_cases with h1 | h2 | h3
    · have hEt : E_t_of t₁ = [s_K.image ψ] := hEmit_ct1 t₁ ht₁ hsub h1
      have hc_lk : s_K.image ψ ∈ lkEdges :=
        hEt_sub_lkEdges t₁ ht₁ (s_K.image ψ) (by rw [hEt]; exact List.mem_cons_self)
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
    · have hEt : E_t_of t₁ = [s_K.image ψ] := hEmit_ct2 t₁ ht₁ hsub h2
      have hc_lk : s_K.image ψ ∈ lkEdges :=
        hEt_sub_lkEdges t₁ ht₁ (s_K.image ψ) (by rw [hEt]; exact List.mem_cons_self)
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
    · obtain ⟨hMem3, hFan3⟩ := hEmit_ct3 t₁ ht₁ hsub h3
      refine ⟨?_, ?_, ?_⟩
      · intro y hy
        obtain ⟨c, hc_Et, hψ_c⟩ := hMem3 y hy
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ (ψ y), c, hEt_sub_lkEdges t₁ ht₁ c hc_Et, hψ_c⟩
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

  have hPushWalkK : ∀ {y₁ y₂ : Fin K₁.n},
      Relation.ReflTransGen (fun z₁ z₂ => ∃ s ∈ lkK, z₁ ∈ s ∧ z₂ ∈ s) y₁ y₂ →
      Relation.ReflTransGen R' (ψ y₁) (ψ y₂) := by
    intro y₁ y₂ hwalk
    refine Relation.ReflTransGen.head_induction_on hwalk Relation.ReflTransGen.refl ?_
    intro z₁ z₂ hstep _ ih
    rcases hstep with ⟨s, hs, hz₁, hz₂⟩
    rcases List.mem_map.mp hs with ⟨t₁, ht_flt, rfl⟩
    obtain ⟨ht₁, hsub_dec⟩ := List.mem_filter.mp ht_flt
    have hseg := (hPerTet t₁ ht₁ (of_decide_eq_true hsub_dec)).2.1 z₁ hz₁ z₂ hz₂
    exact hseg.trans ih

  refine ⟨?_, ?_⟩
  · obtain ⟨y_star, hy_star⟩ := hVK_conn.1
    obtain ⟨s, hs, hy_s⟩ := (Finset.mem_filter.mp hy_star).2
    rcases List.mem_map.mp hs with ⟨t₁, ht_flt, rfl⟩
    obtain ⟨ht₁, hsub_dec⟩ := List.mem_filter.mp ht_flt
    exact ⟨ψ y_star, (hPerTet t₁ ht₁ (of_decide_eq_true hsub_dec)).1 y_star hy_s⟩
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


theorem cut2epzl_all_edge_links_conn : ∀ (W₁₁ M₁_ext K₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (T_K1_m T_K1_p S_mid_1 : Set (Fin K₁.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ s₂ : ℝ)
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (X₀_1 : Finset (Fin K₁.n))
      (ψ_1 y₂_1 : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ))
      (h_1 : Fin K₁.n → ℝ)
      (C_ann : Finset (Fin K₁.n))
      (tris_ann : List (CombTri C_ann.card))
      (cyc_m cyc_p : List (Fin C_ann.card))
      (z_m : Fin (cyc_m.length + 1) → ℝ)
      (z_p : Fin (cyc_p.length + 1) → ℝ)
      (m_sph : ℕ)
      (S_sph : Fin m_sph → PBTCCombSurf2)
      (ι_sph : (j : Fin m_sph) → Fin (S_sph j).n → Fin K₁.n)
      (N₂ : ℕ)
      (tris₂ : List (CombTri N₂))
      (cyc₂_m cyc₂_p : List (Fin N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C_ann.card → ℝ))
      (pFund : Fin N₂ → ℝ × ℝ),
      IsCut2EPreparedTerminalState W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K₁ ι_K₁ T_K1_m T_K1_p S_mid_1 v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1 s₂
        C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph →
      IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p
        N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund →
      IsCut2EPAnnulusPatchSpec tris_ann cyc_m cyc_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      IsCut2EPZCarrierSpec K₁ X₀_1 C_ann tris_ann N₂ tris₂ ι_surf →
      IsCut2EPZBaseComplexSpec K₁ C_ann tris_ann N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      (let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
       ∀ v₁ v₂ : Fin K'.n, v₁ ≠ v₂ →
         (∃ t' ∈ K'.tets, ({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t') →
         (let lkEdges := (K'.tets.filter (fun t' =>
            decide (({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t'))).map
            (fun t' => zhTetFinset t' \ {v₁, v₂})
          let lkVerts := Finset.univ.filter (fun q : Fin K'.n => ∃ s ∈ lkEdges, q ∈ s)
          IsSimpleGraphConn lkVerts lkEdges)) :=
by
  intro W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
    g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
    C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
    N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
    hPrep hRef hPatch hCarr hBase
  clear hBase
  
  let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
  have hvAnn_inj : Function.Injective vAnn :=
    Subtype.val_injective.comp C_ann.equivFin.symm.injective
  obtain ⟨hProper, _, _, hC_sub, hAnn1, hF_ann_iff,
    _, _, _, _, _, _, _, _, _, hTwoSided_K1, _, hIso_C, _⟩ := hPrep
  obtain ⟨_, _, _, _, _, hFC1,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hNotSubX0, hEdgeFullX0, _⟩ := hProper
  have hTets_nodup : (K₁.tets.map zhTetFinset).Nodup := hFC1.2.1
  have hCard4_K1 : ∀ t₁ ∈ K₁.tets, (zhTetFinset t₁).card = 4 := hFC1.2.2.1
  have hNotSubC : ∀ t₁ ∈ K₁.tets, ¬ (zhTetFinset t₁ ⊆ C_ann) :=
    fun t₁ ht₁ hsub => hNotSubX0 t₁ ht₁ (Finset.Subset.trans hsub hC_sub)

  have hEdgeK₁ : ∀ w₁ w₂ : Fin K₁.n, w₁ ≠ w₂ →
      (∃ t₁ ∈ K₁.tets, ({w₁, w₂} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁) →
      let lkE₁ := (K₁.tets.filter (fun t₁ =>
        decide (({w₁, w₂} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁))).map
        (fun t₁ => zhTetFinset t₁ \ {w₁, w₂})
      let lkV₁ := Finset.univ.filter (fun z : Fin K₁.n => ∃ s ∈ lkE₁, z ∈ s)
      IsSimpleGraphConn lkV₁ lkE₁ := by
    intro w₁ w₂ hw_ne hEx₁
    dsimp only
    rcases hEx₁ with ⟨t₁₀, ht₁₀, hw12_0⟩
    let lkK_1 : List (Finset (Fin K₁.n)) :=
      (K₁.tets.filter (fun t₁ => decide (w₁ ∈ zhTetFinset t₁))).map
        (fun t₁ => zhTetFinset t₁ \ {w₁})
    let lkE₁ : List (Finset (Fin K₁.n)) :=
      (K₁.tets.filter (fun t₁ =>
        decide (({w₁, w₂} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁))).map
        (fun t₁ => zhTetFinset t₁ \ {w₁, w₂})
    have hw₂_mem : w₂ ∈ surf2Verts K₁.n lkK_1 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ w₂, zhTetFinset t₁₀ \ {w₁}, ?_, ?_⟩
      · exact List.mem_map.mpr
          ⟨t₁₀,
            List.mem_filter.mpr ⟨ht₁₀, decide_eq_true (hw12_0 (Finset.mem_insert_self _ _))⟩,
            rfl⟩
      · exact Finset.mem_sdiff.mpr
          ⟨hw12_0 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
            fun h => hw_ne (Finset.mem_singleton.mp h).symm⟩
    have hLk_eq : (lkK_1.filter (fun g => decide (w₂ ∈ g))).map (fun g => g \ {w₂}) = lkE₁ := by
      dsimp only [lkK_1, lkE₁]
      rw [List.filter_map, List.filter_filter, List.map_map]
      dsimp only [Function.comp_def]
      have hFlt : K₁.tets.filter (fun t₁ =>
          decide (w₂ ∈ zhTetFinset t₁ \ {w₁}) && decide (w₁ ∈ zhTetFinset t₁)) =
          K₁.tets.filter (fun t₁ =>
            decide (({w₁, w₂} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁)) := by
        refine List.filter_congr fun t₁ _ => ?_
        by_cases hSub : ({w₁, w₂} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁
        · have hw1_t : w₁ ∈ zhTetFinset t₁ := hSub (Finset.mem_insert_self _ _)
          have hw2_t : w₂ ∈ zhTetFinset t₁ \ {w₁} :=
            Finset.mem_sdiff.mpr
              ⟨hSub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
                fun h => hw_ne (Finset.mem_singleton.mp h).symm⟩
          simp [hSub, hw1_t, hw2_t]
        · by_cases hw2_t : w₂ ∈ zhTetFinset t₁ \ {w₁}
          · have hw1_nt : w₁ ∉ zhTetFinset t₁ := by
              intro hw1_t
              apply hSub
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hw1_t
              · exact (Finset.mem_singleton.mp hz') ▸ (Finset.mem_sdiff.mp hw2_t).1
            simp [hSub, hw2_t, hw1_nt]
          · simp [hSub, hw2_t]
      rw [hFlt]
      refine List.map_congr_left fun t₁ _ => ?_
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hzt, hnw1⟩, hnw2⟩
        exact ⟨hzt, fun h => h.elim hnw1 hnw2⟩
      · rintro ⟨hzt, hnw12⟩
        exact ⟨⟨hzt, fun h => hnw12 (Or.inl h)⟩, fun h => hnw12 (Or.inr h)⟩
    dsimp only [lkK_1] at hLk_eq
    by_cases hBdry₁ : ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ w₁ ∈ f
    · have hDisk := ((hFC1.2.2.2.2.2.2 w₁).2 hBdry₁).1
      have hSub := (hDisk.2.2.2.2.1 w₂ hw₂_mem).1
      rw [hLk_eq] at hSub
      exact hSub
    · have hInt₁ : ∀ f : Finset (Fin K₁.n), K₁.isBdryFace f → w₁ ∉ f :=
        fun f hf hw₁ => hBdry₁ ⟨f, hf, hw₁⟩
      have hSurf := ((hFC1.2.2.2.2.2.2 w₁).1 hInt₁).1
      have hSub := (hSurf.2.2.2.2 w₂ hw₂_mem).1
      rw [hLk_eq] at hSub
      exact hSub

  have hCoarseTri : ∀ t₁ ∈ K₁.tets, ∀ s : Finset (Fin C_ann.card), s.card = 3 →
      s.image vAnn ⊆ zhTetFinset t₁ → ∃ σ ∈ tris_ann, dTriFinset σ = s := by
    intro t₁ ht₁ s hs_card hs_sub
    let f₁ : Finset (Fin K₁.n) := s.image vAnn
    have hf₁_sub_C : f₁ ⊆ C_ann := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
      exact (C_ann.equivFin.symm i).2
    have hf₁_sub_X0 : f₁ ⊆ X₀_1 := Finset.Subset.trans hf₁_sub_C hC_sub
    have hf₁_card : f₁.card = 3 := (Finset.card_image_of_injective s hvAnn_inj).trans hs_card
    have hf₁_surf : f₁ ∈ fc1SurfTris K₁ X₀_1 :=
      List.mem_filter.mpr
        ⟨Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨hf₁_sub_X0, hf₁_card⟩),
          decide_eq_true ⟨t₁, ht₁, hs_sub⟩⟩
    have hf₁_ann : f₁ ∈ (fc1SurfTris K₁ X₀_1).filter (fun f => decide (f ⊆ C_ann)) :=
      List.mem_filter.mpr ⟨hf₁_surf, decide_eq_true hf₁_sub_C⟩
    obtain ⟨σ, hσ_mem, hf₁_eq⟩ := (hF_ann_iff f₁).mp hf₁_ann
    have hImg_σ : (dTriFinset σ).image vAnn = {vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} := by
      simp only [dTriFinset, Finset.image_insert, Finset.image_singleton]
    have hd_eq : dTriFinset σ = s :=
      Finset.image_injective hvAnn_inj (hImg_σ.trans hf₁_eq.symm)
    exact ⟨σ, hσ_mem, hd_eq⟩

  have hCoarseEdge : ∀ t₁ ∈ K₁.tets, ∀ a b : Fin C_ann.card, a ≠ b →
      ({vAnn a, vAnn b} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ →
      (a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann := by
    intro t₁ ht₁ a b hab_ne he_sub_t
    have hvab_ne : vAnn a ≠ vAnn b := fun h => hab_ne (hvAnn_inj h)
    let e₁ : Finset (Fin K₁.n) := {vAnn a, vAnn b}
    have he_card : e₁.card = 2 := Finset.card_pair hvab_ne
    have he_sub_C : e₁ ⊆ C_ann := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact (C_ann.equivFin.symm a).2
      · rw [Finset.mem_singleton.mp hz']
        exact (C_ann.equivFin.symm b).2
    have he_sub_X0 : e₁ ⊆ X₀_1 := Finset.Subset.trans he_sub_C hC_sub
    have he_surf : e₁ ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀_1) :=
      hEdgeFullX0 e₁ he_card he_sub_X0 ⟨t₁, ht₁, he_sub_t⟩
    obtain ⟨f₁, hf₁_surf, he_sub_f₁⟩ := (Finset.mem_filter.mp he_surf).2.2
    have hf₁_sub_X0 : f₁ ⊆ X₀_1 :=
      (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf₁_surf).1)).1
    obtain ⟨t_f, ht_f, hf₁_sub_tf⟩ := of_decide_eq_true (List.mem_filter.mp hf₁_surf).2
    have hva_f₁ : vAnn a ∈ f₁ := he_sub_f₁ (Finset.mem_insert_self _ _)
    have hNonemp : (zhTetFinset t_f ∩ C_ann).Nonempty :=
      ⟨vAnn a, Finset.mem_inter.mpr ⟨hf₁_sub_tf hva_f₁, (C_ann.equivFin.symm a).2⟩⟩
    have hIso := hIso_C t_f ht_f hNonemp
    have hf₁_sub_C : f₁ ⊆ C_ann := by
      intro z hz
      have hz_inter : z ∈ zhTetFinset t_f ∩ X₀_1 :=
        Finset.mem_inter.mpr ⟨hf₁_sub_tf hz, hf₁_sub_X0 hz⟩
      rw [hIso] at hz_inter
      exact (Finset.mem_inter.mp hz_inter).2
    have hf₁_ann : f₁ ∈ (fc1SurfTris K₁ X₀_1).filter (fun f => decide (f ⊆ C_ann)) :=
      List.mem_filter.mpr ⟨hf₁_surf, decide_eq_true hf₁_sub_C⟩
    obtain ⟨σ, hσ_mem, rfl⟩ := (hF_ann_iff f₁).mp hf₁_ann
    have hva_σ : vAnn a ∈ ({vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} : Finset (Fin K₁.n)) := hva_f₁
    have hvb_σ : vAnn b ∈ ({vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} : Finset (Fin K₁.n)) :=
      he_sub_f₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have ha_3 : a = σ.1 ∨ a = σ.2.1 ∨ a = σ.2.2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hva_σ
      rcases hva_σ with h | h | h
      · exact Or.inl (hvAnn_inj h)
      · exact Or.inr (Or.inl (hvAnn_inj h))
      · exact Or.inr (Or.inr (hvAnn_inj h))
    have hb_3 : b = σ.1 ∨ b = σ.2.1 ∨ b = σ.2.2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvb_σ
      rcases hvb_σ with h | h | h
      · exact Or.inl (hvAnn_inj h)
      · exact Or.inr (Or.inl (hvAnn_inj h))
      · exact Or.inr (Or.inr (hvAnn_inj h))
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

  have hCoarseWing : ∀ σ ∈ tris_ann, ∃ t₁ ∈ K₁.tets,
      (dTriFinset σ).image vAnn ⊆ zhTetFinset t₁ := by
    intro σ hσ
    let f_σ : Finset (Fin K₁.n) := (dTriFinset σ).image vAnn
    have hf_eq : f_σ = {vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} := by
      simp only [f_σ, dTriFinset, Finset.image_insert, Finset.image_singleton]
    have hf_ann : f_σ ∈ (fc1SurfTris K₁ X₀_1).filter (fun f => decide (f ⊆ C_ann)) :=
      (hF_ann_iff f_σ).mpr ⟨σ, hσ, hf_eq⟩
    have hf_surf : f_σ ∈ fc1SurfTris K₁ X₀_1 := (List.mem_filter.mp hf_ann).1
    obtain ⟨t_pos, ht_pos, hsub_pos, _⟩ := (hTwoSided_K1 f_σ hf_surf).2.2
    exact ⟨t_pos, ht_pos, hsub_pos⟩

  clear hFC1 hNotSubX0 hEdgeFullX0 hC_sub hF_ann_iff hTwoSided_K1 hIso_C

  let K' : ZHCombMan3 := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
  obtain ⟨_, _, _, hCarrTet⟩ := hCarr
  have hPiEmb : ∀ y : {w : Fin K₁.n // w ∉ C_ann},
      fc1tpzPi C_ann N₂ ι_surf (Pi.single (fc1tpzEmbOut C_ann N₂ y) (1 : ℝ)) =
        Pi.single y.1 (1 : ℝ) := by
    intro y
    change (Fintype.linearCombination ℝ (fc1tpzVertVec C_ann N₂ ι_surf))
      (Pi.single (Fin.castAdd N₂ ((fc1tpzOutFinset C_ann).equivFin
        ⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y.1, y.2⟩⟩)) (1 : ℝ)) =
      Pi.single y.1 (1 : ℝ)
    rw [Fintype.linearCombination_apply_single, one_smul]
    dsimp only [fc1tpzVertVec, fc1tpzNOut]
    rw [Fin.addCases_left, (fc1tpzOutFinset C_ann).equivFin.symm_apply_apply]

  have hPiVMap : ∀ (u : Fin N₂) (i : Fin C_ann.card),
      fc1tpzPi C_ann N₂ ι_surf (Pi.single (fc1tpzVMap C_ann N₂ u) (1 : ℝ)) (vAnn i) =
        ι_surf (Pi.single u 1) i := by
    intro u i
    change (Fintype.linearCombination ℝ (fc1tpzVertVec C_ann N₂ ι_surf))
      (Pi.single (Fin.natAdd (fc1tpzNOut C_ann) u) (1 : ℝ)) (vAnn i) =
      ι_surf (Pi.single u 1) i
    rw [Fintype.linearCombination_apply_single, one_smul]
    dsimp only [fc1tpzVertVec, fc1tpzNOut]
    rw [Fin.addCases_right]
    dsimp only [fc1tEmbedSub, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp only [Pi.smul_apply, smul_eq_mul, vAnn, Pi.single_eq_same, mul_one]
    · intro j _ hji
      have hne : (C_ann.equivFin.symm j).1 ≠ vAnn i := fun h => hji (hvAnn_inj h)
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne.symm, mul_zero]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))

  have hSingleMemCarr : ∀ (q : Fin K'.n) (S : Finset (Fin K'.n)),
      q ∈ S → Pi.single q (1 : ℝ) ∈ zhSimplexCarrier K'.n S := by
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

  have hParentSupp : ∀ t' ∈ K'.tets, ∃ t₁ ∈ K₁.tets,
      t' ∈ cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ ∧
      (∀ y : {w : Fin K₁.n // w ∉ C_ann},
        fc1tpzEmbOut C_ann N₂ y ∈ zhTetFinset t' → y.1 ∈ zhTetFinset t₁) ∧
      (∀ u : Fin N₂,
        fc1tpzVMap C_ann N₂ u ∈ zhTetFinset t' →
        ∀ i : Fin C_ann.card, 0 < ι_surf (Pi.single u 1) i →
          vAnn i ∈ zhTetFinset t₁) := by
    intro t' ht'
    obtain ⟨t₁, ht₁, ht'_em, _, _, hSub_pi⟩ := hCarrTet t' ht'
    refine ⟨t₁, ht₁, ht'_em, ?_, ?_⟩
    · intro y hy_in
      have hmem := hSub_pi
        (Set.mem_image_of_mem _ (hSingleMemCarr _ (zhTetFinset t') hy_in))
      by_contra hnot
      have hzero := (congrFun (hPiEmb y) y.1).symm.trans (hmem.2.2 y.1 hnot)
      rw [Pi.single_eq_same] at hzero
      exact one_ne_zero hzero
    · intro u hu_in i hi_pos
      have hmem := hSub_pi
        (Set.mem_image_of_mem _ (hSingleMemCarr _ (zhTetFinset t') hu_in))
      by_contra hnot
      have hzero : ι_surf (Pi.single u 1) i = 0 :=
        (hPiVMap u i).symm.trans (hmem.2.2 (vAnn i) hnot)
      exact (ne_of_gt hi_pos) hzero

  clear hCarrTet hPiEmb hPiVMap hSingleMemCarr hvAnn_inj

  have hParentOut : ∀ t' ∈ K'.tets, ∃ t₁ ∈ K₁.tets,
      t' ∈ cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ ∧
      ∀ y : {w : Fin K₁.n // w ∉ C_ann},
        fc1tpzEmbOut C_ann N₂ y ∈ zhTetFinset t' → y.1 ∈ zhTetFinset t₁ :=
    fun t' ht' =>
      let ⟨t₁, ht₁, hem, hout, _⟩ := hParentSupp t' ht'
      ⟨t₁, ht₁, hem, hout⟩

  have hParentVMap : ∀ t' ∈ K'.tets, ∃ t₁ ∈ K₁.tets,
      t' ∈ cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ ∧
      ∀ u : Fin N₂,
        fc1tpzVMap C_ann N₂ u ∈ zhTetFinset t' →
        ∀ i : Fin C_ann.card, 0 < ι_surf (Pi.single u 1) i →
          vAnn i ∈ zhTetFinset t₁ :=
    fun t' ht' =>
      let ⟨t₁, ht₁, hem, _, hvmap⟩ := hParentSupp t' ht'
      ⟨t₁, ht₁, hem, hvmap⟩

  
  let lkEOf : Finset (Fin K'.n) → List (Finset (Fin K'.n)) := fun S =>
    (K'.tets.filter (fun t' => decide (S ⊆ zhTetFinset t'))).map (fun t' => zhTetFinset t' \ S)
  let lkVOf : Finset (Fin K'.n) → Finset (Fin K'.n) := fun S =>
    Finset.univ.filter (fun q : Fin K'.n => ∃ s ∈ lkEOf S, q ∈ s)

  have hSplitVert : ∀ v : Fin K'.n,
      (∃ x : {w : Fin K₁.n // w ∉ C_ann}, v = fc1tpzEmbOut C_ann N₂ x) ∨
      (∃ u : Fin N₂, v = fc1tpzVMap C_ann N₂ u) := by
    intro v
    by_cases hv : v.val < fc1tpzNOut C_ann
    · left
      let j : Fin (fc1tpzOutFinset C_ann).card := ⟨v.val, hv⟩
      let y := (fc1tpzOutFinset C_ann).equivFin.symm j
      have hy_not : y.1 ∉ C_ann := (Finset.mem_sdiff.mp y.2).2
      let x : {w : Fin K₁.n // w ∉ C_ann} := ⟨y.1, hy_not⟩
      refine ⟨x, ?_⟩
      apply Fin.ext
      have hx_eq :
          (⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩ :
            ↥(fc1tpzOutFinset C_ann)) = y := Subtype.ext rfl
      have hj_eq : (fc1tpzOutFinset C_ann).equivFin y = j :=
        (fc1tpzOutFinset C_ann).equivFin.apply_symm_apply j
      change v.val = (Fin.castAdd N₂ ((fc1tpzOutFinset C_ann).equivFin
        ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩)).val
      rw [hx_eq, hj_eq, Fin.val_castAdd]
    · right
      have hv_lt : v.val < fc1tpzNOut C_ann + N₂ := v.isLt
      let u : Fin N₂ := ⟨v.val - fc1tpzNOut C_ann, by omega⟩
      refine ⟨u, ?_⟩
      apply Fin.ext
      change v.val = (Fin.natAdd (fc1tpzNOut C_ann) u).val
      rw [Fin.val_natAdd]
      dsimp only [u]
      omega

  have hMixed : ∀ (x : {w : Fin K₁.n // w ∉ C_ann}) (u : Fin N₂),
      (∃ t' ∈ K'.tets,
        ({fc1tpzEmbOut C_ann N₂ x, fc1tpzVMap C_ann N₂ u} : Finset (Fin K'.n)) ⊆
          zhTetFinset t') →
      IsSimpleGraphConn (lkVOf {fc1tpzEmbOut C_ann N₂ x, fc1tpzVMap C_ann N₂ u})
        (lkEOf {fc1tpzEmbOut C_ann N₂ x, fc1tpzVMap C_ann N₂ u}) := by
    intro x u hEx
    by_cases hCorner : ∃ a : Fin C_ann.card, ι_surf (Pi.single u 1) = Pi.single a 1
    · rcases hCorner with ⟨a, ha⟩
      exact cut2epzle_mixed_corner_edge_link_conn K₁ C_ann tris_ann cyc_m cyc_p z_m z_p
        N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
        hCard4_K1 hEdgeK₁ hAnn1 hCoarseEdge hCoarseTri hRef hPatch hParentSupp x u a ha hEx
    · exact cut2epzle_mixed_noncorner_edge_link_conn K₁ C_ann tris_ann cyc_m cyc_p z_m z_p
        N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
        hTets_nodup hCard4_K1 hAnn1 hCoarseTri hRef hPatch hParentSupp x u hCorner hEx

  dsimp only
  intro v₁ v₂
  rcases hSplitVert v₁ with ⟨x₁, rfl⟩ | ⟨u₁, rfl⟩ <;>
    rcases hSplitVert v₂ with ⟨x₂, rfl⟩ | ⟨u₂, rfl⟩
  · intro hv_ne hEx
    have hx_ne : x₁ ≠ x₂ := fun h => hv_ne (congrArg (fc1tpzEmbOut C_ann N₂) h)
    exact cut2epzle_outside_edge_link_conn K₁ C_ann tris_ann cyc_m cyc_p z_m z_p
      N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
      hCard4_K1 hEdgeK₁ hCoarseEdge hRef hParentOut x₁ x₂ hx_ne hEx
  · intro _ hEx
    exact hMixed x₁ u₂ hEx
  · intro _ hEx
    have hPair :
        ({fc1tpzVMap C_ann N₂ u₁, fc1tpzEmbOut C_ann N₂ x₂} : Finset (Fin K'.n)) =
          {fc1tpzEmbOut C_ann N₂ x₂, fc1tpzVMap C_ann N₂ u₁} :=
      Finset.pair_comm _ _
    have hEx' : ∃ t' ∈ K'.tets,
        ({fc1tpzEmbOut C_ann N₂ x₂, fc1tpzVMap C_ann N₂ u₁} : Finset (Fin K'.n)) ⊆
          zhTetFinset t' := by
      rcases hEx with ⟨t', ht', hsub⟩
      exact ⟨t', ht', hPair ▸ hsub⟩
    change IsSimpleGraphConn
      (lkVOf {fc1tpzVMap C_ann N₂ u₁, fc1tpzEmbOut C_ann N₂ x₂})
      (lkEOf {fc1tpzVMap C_ann N₂ u₁, fc1tpzEmbOut C_ann N₂ x₂})
    rw [hPair]
    exact hMixed x₂ u₁ hEx'
  · intro hv_ne hEx
    have hu_ne : u₁ ≠ u₂ := fun h => hv_ne (congrArg (fc1tpzVMap C_ann N₂) h)
    exact cut2epzle_ann_edge_link_conn K₁ C_ann tris_ann cyc_m cyc_p z_m z_p
      N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
      hCard4_K1 hNotSubC hEdgeK₁ hAnn1 hCoarseEdge hCoarseTri hCoarseWing
      hRef hPatch hParentVMap u₁ u₂ hu_ne hEx


theorem cut2epzlo_patch_disk_face_count : ∀ {N₁ : ℕ} (tris_ann : List (CombTri N₁))
      (cyc_m cyc_p : List (Fin N₁))
      (z_m : Fin (cyc_m.length + 1) → ℝ)
      (z_p : Fin (cyc_p.length + 1) → ℝ)
      (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (cyc₂_m cyc₂_p : List (Fin N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ))
      (pFund : Fin N₂ → ℝ × ℝ),
      IsCut2EOriAnnulus2 N₁ tris_ann cyc_m cyc_p →
      IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p
        N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund →
      IsCut2EPAnnulusPatchSpec tris_ann cyc_m cyc_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      (let supp : Fin N₂ → Finset (Fin N₁) := fun u =>
         @Finset.filter (Fin N₁) (fun i => 0 < ι_surf (Pi.single u 1) i)
           (Classical.decPred _) Finset.univ
       (∀ u : Fin N₂, 1 ≤ (supp u).card ∧ (supp u).card ≤ 3 ∧
         ∀ A : Finset (Fin N₁),
           ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ A ↔ supp u ⊆ A) ∧
       (∀ i : Fin N₁,
         (Finset.univ.filter (fun u : Fin N₂ => supp u = {i})).card = 1) ∧
       (∀ a b : Fin N₁,
         ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) →
         let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
         2 ≤ ch.length ∧
         ch.Nodup ∧
         (∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) 1) = Pi.single a 1) ∧
         (∀ hL : ch.length - 1 < ch.length,
           ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single b 1) ∧
         (∀ u : Fin N₂, supp u ⊆ {a, b} ↔ u ∈ ch) ∧
         (Finset.univ.filter (fun u : Fin N₂ => supp u = {a, b})).card + 2 = ch.length) ∧
       (∀ σ ∈ tris_ann,
         let P_σ := cut2epPatchTris σ tris₂ ι_surf
         let V_int := Finset.univ.filter (fun u : Fin N₂ => supp u = dTriFinset σ)
         (∀ u : Fin N₂,
           u ∈ surf2Verts N₂ (P_σ.map dTriFinset) ↔ supp u ⊆ dTriFinset σ) ∧
         P_σ.length = 1 + 2 * V_int.card +
           ∑ e₀ ∈ (dTriFinset σ).powersetCard 2,
             (Finset.univ.filter (fun u : Fin N₂ => supp u = e₀)).card)) :=
by
  intro N₁ tris_ann cyc_m cyc_p z_m z_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
    hAnn₁ hRef hPatch supp
  have hPiSingle_cl : ∀ {m : ℕ} (u : Fin m) (r : ℝ),
      @Pi.single (Fin m) (fun _ => ℝ) _ (fun p q => Classical.propDecidable (p = q)) u r =
        Pi.single u r :=
    fun u r => congrArg (fun inst => @Pi.single _ (fun _ => ℝ) _ inst u r) (Subsingleton.elim _ _)
  have hPair_cl : ∀ {m : ℕ} (a b : Fin m),
      @insert (Fin m) (Finset (Fin m))
        (@Finset.instInsert (Fin m) (fun p q => Classical.propDecidable (p = q))) a {b} =
        ({a, b} : Finset (Fin m)) := by
    intro m a b
    ext z
    simp
  have hmem_supp : ∀ (u : Fin N₂) (i : Fin N₁), i ∈ supp u ↔ 0 < ι_surf (Pi.single u 1) i := by
    intro u i
    exact ⟨fun h => ((@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ i).mp h).2,
      fun h => (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ i).mpr ⟨Finset.mem_univ i, h⟩⟩
  have hPiSingleInCarr : ∀ {m : ℕ} (s : Finset (Fin m)) (v : Fin m),
      v ∈ s → Pi.single v (1 : ℝ) ∈ simplexCarrier m s := by
    intro m s v hvs
    refine ⟨?_, ?_, ?_⟩
    · intro j
      by_cases hjv : j = v
      · subst hjv; rw [Pi.single_eq_same]; norm_num
      · rw [Pi.single_eq_of_ne hjv]
    · rw [Finset.sum_eq_single v (fun j _ hj => Pi.single_eq_of_ne hj 1)
        (fun h => False.elim (h (Finset.mem_univ v))), Pi.single_eq_same]
    · intro j hj
      have hjv : j ≠ v := fun h => hj (h ▸ hvs)
      exact Pi.single_eq_of_ne hjv 1
  have hVertInTri2 : ∀ u : Fin N₂, ∃ τ₀ ∈ tris₂, u ∈ dTriFinset τ₀ := by
    intro u
    have hu_univ : u ∈ (Finset.univ : Finset (Fin N₂)) := Finset.mem_univ u
    rw [← hRef.1.2.2.2.2.1] at hu_univ
    rcases (Finset.mem_filter.mp hu_univ).2 with ⟨f, hf_map, huf⟩
    rcases List.mem_map.mp hf_map with ⟨τ₀, hτ₀, rfl⟩
    exact ⟨τ₀, hτ₀, huf⟩
  
  have hSuppProps : ∀ u : Fin N₂,
      1 ≤ (supp u).card ∧ (supp u).card ≤ 3 ∧
        ∀ A : Finset (Fin N₁),
          ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ A ↔ supp u ⊆ A := by
    intro u
    obtain ⟨τ₀, hτ₀, hu_τ₀⟩ := hVertInTri2 u
    obtain ⟨σ₀, _, hτ₀_carr, _⟩ := hRef.2.2.2.2.1 τ₀ hτ₀
    obtain ⟨hp_nn, hp_sum, hp_zero⟩ := hτ₀_carr u hu_τ₀
    have hIff : ∀ A : Finset (Fin N₁),
        ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ A ↔ supp u ⊆ A := by
      intro A
      constructor
      · intro hA i hi
        have hpos : 0 < ι_surf (Pi.single u 1) i := (hmem_supp u i).mp hi
        by_contra hiA
        have hz : ι_surf (Pi.single u 1) i = 0 := hA.2.2 i hiA
        linarith
      · intro hsub
        refine ⟨hp_nn, hp_sum, fun i hiA => ?_⟩
        have hnis : i ∉ supp u := fun his => hiA (hsub his)
        have hnlt : ¬ (0 < ι_surf (Pi.single u 1) i) := fun hlt => hnis ((hmem_supp u i).mpr hlt)
        have hnn : 0 ≤ ι_surf (Pi.single u 1) i := hp_nn i
        linarith
    have hsub_σ₀ : supp u ⊆ dTriFinset σ₀ :=
      (hIff (dTriFinset σ₀)).mp ⟨hp_nn, hp_sum, hp_zero⟩
    have hcard_σ₀ : (dTriFinset σ₀).card ≤ 3 := by
      dsimp only [dTriFinset]
      calc ({σ₀.1, σ₀.2.1, σ₀.2.2} : Finset (Fin N₁)).card
          ≤ ({σ₀.2.1, σ₀.2.2} : Finset (Fin N₁)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({σ₀.2.2} : Finset (Fin N₁)).card + 1 + 1 := by
            gcongr
            exact Finset.card_insert_le _ _
        _ = 3 := by rw [Finset.card_singleton]
    have hle3 : (supp u).card ≤ 3 := le_trans (Finset.card_le_card hsub_σ₀) hcard_σ₀
    have hge1 : 1 ≤ (supp u).card := by
      by_contra hlt1
      have hc0 : (supp u).card = 0 := by omega
      have hemp : supp u = ∅ := Finset.card_eq_zero.mp hc0
      have hcarr_emp : ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ ∅ :=
        (hIff ∅).mpr (by rw [hemp])
      have hall0 : ∀ i : Fin N₁, ι_surf (Pi.single u 1) i = 0 :=
        fun i => hcarr_emp.2.2 i (Finset.notMem_empty i)
      have hsum0 : (∑ i : Fin N₁, ι_surf (Pi.single u 1) i) = 0 :=
        Finset.sum_eq_zero (fun i _ => hall0 i)
      linarith
    exact ⟨hge1, hle3, hIff⟩
  
  let cornerOf : Fin N₁ → Fin N₂ := fun i => Classical.choose (hRef.2.2.2.1 i).exists
  have hCorner_eval : ∀ i : Fin N₁, ι_surf (Pi.single (cornerOf i) 1) = Pi.single i 1 :=
     fun i => Classical.choose_spec (hRef.2.2.2.1 i).exists
  have hCorner_uniq : ∀ (i : Fin N₁) (u : Fin N₂),
      ι_surf (Pi.single u 1) = Pi.single i 1 → u = cornerOf i :=
    fun i u hu => (hRef.2.2.2.1 i).unique hu (hCorner_eval i)
  have hCorner_inj : Function.Injective cornerOf := by
    intro i₁ i₂ heq
    by_contra hne
    have hpi : (Pi.single i₁ (1 : ℝ) : Fin N₁ → ℝ) = Pi.single i₂ 1 := by
      rw [← hCorner_eval i₁, heq, hCorner_eval i₂]
    have hv := congrFun hpi i₁
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hv
    linarith
  have hSuppCorner : ∀ i : Fin N₁, supp (cornerOf i) = {i} := by
    intro i
    ext j
    rw [hmem_supp, hCorner_eval i, Finset.mem_singleton]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  have hSuppSubSingle : ∀ (u : Fin N₂) (i : Fin N₁), supp u ⊆ {i} ↔ u = cornerOf i := by
    intro u i
    constructor
    · intro hsub
      have hcarr : ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ {i} :=
        ((hSuppProps u).2.2 {i}).mpr hsub
      have hzero : ∀ j : Fin N₁, j ≠ i → ι_surf (Pi.single u 1) j = 0 :=
        fun j hji => hcarr.2.2 j (by simp [hji])
      have hval_i : ι_surf (Pi.single u 1) i = 1 := by
        have hsum := hcarr.2.1
        rw [Finset.sum_eq_single i (fun j _ hji => hzero j hji)
          (fun h => False.elim (h (Finset.mem_univ i)))] at hsum
        exact hsum
      have heq_pi : ι_surf (Pi.single u 1) = Pi.single i 1 := by
        ext j
        by_cases hji : j = i
        · subst hji; rw [hval_i, Pi.single_eq_same]
        · rw [hzero j hji, Pi.single_eq_of_ne hji]
      exact hCorner_uniq i u heq_pi
    · rintro rfl
      rw [hSuppCorner i]
  have hSuppEqSingle : ∀ (u : Fin N₂) (i : Fin N₁), supp u = {i} ↔ u = cornerOf i := by
    intro u i
    constructor
    · intro heq
      exact (hSuppSubSingle u i).mp (heq ▸ Finset.Subset.rfl)
    · rintro rfl
      exact hSuppCorner i
  have hSuppSing : ∀ i : Fin N₁,
      (Finset.univ.filter (fun u : Fin N₂ => supp u = {i})).card = 1 := by
    intro i
    have hset : Finset.univ.filter (fun u : Fin N₂ => supp u = {i}) = {cornerOf i} := by
      ext u
      simp [hSuppEqSingle]
    rw [hset, Finset.card_singleton]
  
  have hDirEdgeNe : ∀ {x y : Fin N₁}, (x, y) ∈ combDirEdges tris_ann → x ≠ y := by
    intro x y hxy
    rcases List.mem_flatMap.mp hxy with ⟨σ, hσ, hmem⟩
    obtain ⟨h12, h23, h31⟩ := hAnn₁.2.2.2.1 σ hσ
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h12
    · exact h23
    · exact h31
  have hChCanFull : ∀ (a b : Fin N₁),
      ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) →
      let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
      let F₂_std := tris₂.map dTriFinset
      a ≠ b ∧
      2 ≤ ch.length ∧
      ch.Nodup ∧
      (∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) 1) = Pi.single a 1) ∧
      (∀ hL : ch.length - 1 < ch.length,
        ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single b 1) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
        let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
        let u₁ := ch[k + 1]'hk
        ι_surf (Pi.single u₀ 1) b < ι_surf (Pi.single u₁ 1) b ∧
        ((a, b) ∈ combDirEdges tris_ann → (u₀, u₁) ∈ combDirEdges tris₂)) ∧
      (∀ u : Fin N₂, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ {a, b} ↔ u ∈ ch) ∧
      (∀ e ∈ surf2Edges N₂ F₂_std,
        (∀ u ∈ e, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ {a, b}) →
        ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
          e = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk}) ∧
      (∀ u : Fin N₂, supp u ⊆ {a, b} ↔ u ∈ ch) ∧
      (Finset.univ.filter (fun u : Fin N₂ => supp u = {a, b})).card + 2 = ch.length := by
    intro a b hab_or
    have hab_ne : a ≠ b := by
      rcases hab_or with h1 | h2
      · exact hDirEdgeNe h1
      · exact (hDirEdgeNe h2).symm
    let F₂_std := tris₂.map dTriFinset
    let Q_std : List (Fin N₂) → Prop := fun ch =>
      2 ≤ ch.length ∧
      ch.Nodup ∧
      (∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) 1) = Pi.single a 1) ∧
      (∀ hL : ch.length - 1 < ch.length,
        ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single b 1) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
        let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
        let u₁ := ch[k + 1]'hk
        ι_surf (Pi.single u₀ 1) b < ι_surf (Pi.single u₁ 1) b ∧
        ((a, b) ∈ combDirEdges tris_ann → (u₀, u₁) ∈ combDirEdges tris₂)) ∧
      (∀ u : Fin N₂, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ {a, b} ↔ u ∈ ch) ∧
      (∀ e ∈ surf2Edges N₂ F₂_std,
        (∀ u ∈ e, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ {a, b}) →
        ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
          e = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk})
    have hRaw : Q_std (cut2epzChCan tris_ann tris₂ ι_surf a b) := by
      dsimp only [cut2epzChCan]
      split_ifs with hEx
      · refine (fun {P : List (Fin N₂) → Prop} (h : ∃ ch, P ch)
            (hImp : ∀ ch, P ch → Q_std ch) =>
            hImp (Classical.choose h) (Classical.choose_spec h)) hEx ?_
        intro ch₁ h1
        simp only [hPiSingle_cl, hPair_cl] at h1
        exact h1
      · exfalso
        apply hEx
        obtain ⟨ch₀, h0⟩ := hRef.2.2.2.2.2.1 a b hab_or
        refine ⟨ch₀, ?_⟩
        simp only [hPiSingle_cl, hPair_cl]
        exact h0
    dsimp only [Q_std] at hRaw
    dsimp only
    obtain ⟨hch_len, hch_nd, hch_first, hch_last, hch_step, hch_mem, hch_edge⟩ := hRaw
    let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
    have hch_supp : ∀ u : Fin N₂, supp u ⊆ {a, b} ↔ u ∈ ch :=
      fun u => ((hSuppProps u).2.2 {a, b}).symm.trans (hch_mem u)
    let S_ab := Finset.univ.filter (fun u : Fin N₂ => supp u = {a, b})
    have hCardPair : ({a, b} : Finset (Fin N₁)).card = 2 := Finset.card_pair hab_ne
    have hToFinset : ch.toFinset = insert (cornerOf a) (insert (cornerOf b) S_ab) := by
      ext u
      simp only [List.mem_toFinset, Finset.mem_insert, S_ab, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hu_ch
        have hsub : supp u ⊆ {a, b} := (hch_supp u).mpr hu_ch
        have hle2 : (supp u).card ≤ 2 := hCardPair ▸ Finset.card_le_card hsub
        have hge1 : 1 ≤ (supp u).card := (hSuppProps u).1
        rcases (by omega : (supp u).card = 1 ∨ (supp u).card = 2) with hc1 | hc2
        · obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hc1
          have hc_in : c ∈ ({a, b} : Finset (Fin N₁)) := by
            have : {c} ⊆ ({a, b} : Finset (Fin N₁)) := hc ▸ hsub
            exact Finset.singleton_subset_iff.mp this
          have hu_eq : u = cornerOf c := (hSuppEqSingle u c).mp hc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc_in
          rcases hc_in with rfl | rfl
          · exact Or.inl hu_eq
          · exact Or.inr (Or.inl hu_eq)
        · right; right
          exact Finset.eq_of_subset_of_card_le hsub (by rw [hCardPair, hc2])
      · rintro (rfl | rfl | hu_eq)
        · exact (hch_supp (cornerOf a)).mp (by
            rw [hSuppCorner a, Finset.singleton_subset_iff]
            exact Finset.mem_insert_self a {b})
        · exact (hch_supp (cornerOf b)).mp (by
            rw [hSuppCorner b, Finset.singleton_subset_iff]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        · exact (hch_supp u).mp (hu_eq ▸ Finset.Subset.rfl)
    have hcb_not : cornerOf b ∉ S_ab := by
      intro hmem
      have heq : supp (cornerOf b) = {a, b} := (Finset.mem_filter.mp hmem).2
      have hc1 : (supp (cornerOf b)).card = 1 := by
        rw [hSuppCorner b, Finset.card_singleton]
      rw [heq, hCardPair] at hc1
      omega
    have hca_not : cornerOf a ∉ insert (cornerOf b) S_ab := by
      intro hmem
      rcases Finset.mem_insert.mp hmem with heq_ab | hmem_S
      · exact hab_ne (hCorner_inj heq_ab)
      · have heq : supp (cornerOf a) = {a, b} := (Finset.mem_filter.mp hmem_S).2
        have hc1 : (supp (cornerOf a)).card = 1 := by
          rw [hSuppCorner a, Finset.card_singleton]
        rw [heq, hCardPair] at hc1
        omega
    have hCardEq : S_ab.card + 2 = ch.length := by
      have h1 : ch.toFinset.card = ch.length := List.toFinset_card_of_nodup hch_nd
      rw [hToFinset, Finset.card_insert_of_notMem hca_not,
        Finset.card_insert_of_notMem hcb_not] at h1
      omega
    exact ⟨hab_ne, hch_len, hch_nd, hch_first, hch_last, hch_step, hch_mem,
      hch_edge, hch_supp, hCardEq⟩
  have hChConj3 : ∀ a b : Fin N₁,
      ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) →
      let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
      2 ≤ ch.length ∧
      ch.Nodup ∧
      (∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) 1) = Pi.single a 1) ∧
      (∀ hL : ch.length - 1 < ch.length,
        ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single b 1) ∧
      (∀ u : Fin N₂, supp u ⊆ {a, b} ↔ u ∈ ch) ∧
      (Finset.univ.filter (fun u : Fin N₂ => supp u = {a, b})).card + 2 = ch.length := by
    intro a b hab_or
    obtain ⟨_, hlen, hnd, h0, hL, _, _, _, hsupp, hcard⟩ := hChCanFull a b hab_or
    exact ⟨hlen, hnd, h0, hL, hsupp, hcard⟩
  
  have hPatchConj4 : ∀ σ ∈ tris_ann,
      let P_σ := cut2epPatchTris σ tris₂ ι_surf
      let V_int := Finset.univ.filter (fun u : Fin N₂ => supp u = dTriFinset σ)
      (∀ u : Fin N₂,
        u ∈ surf2Verts N₂ (P_σ.map dTriFinset) ↔ supp u ⊆ dTriFinset σ) ∧
      P_σ.length = 1 + 2 * V_int.card +
        ∑ e₀ ∈ (dTriFinset σ).powersetCard 2,
          (Finset.univ.filter (fun u : Fin N₂ => supp u = e₀)).card := by
    intro σ hσ
    let P_σ := cut2epPatchTris σ tris₂ ι_surf
    let P_std := P_σ.map dTriFinset
    let F₂_std := tris₂.map dTriFinset
    let V_P := surf2Verts N₂ P_std
    let E_P := surf2Edges N₂ P_std
    let B_P := surf2BdryEdges N₂ P_std
    let V_int := Finset.univ.filter (fun u : Fin N₂ => supp u = dTriFinset σ)
    let E₀_σ := (dTriFinset σ).powersetCard 2
    let S₂ := ∑ e₀ ∈ E₀_σ, (Finset.univ.filter (fun u : Fin N₂ => supp u = e₀)).card
    have hP_in_tris2 : ∀ τ ∈ P_σ,
        τ ∈ tris₂ ∧
          ∀ v ∈ dTriFinset τ, ι_surf (Pi.single v 1) ∈ zhSimplexCarrier N₁ (dTriFinset σ) := by
      intro τ hτ
      dsimp only [P_σ, cut2epPatchTris] at hτ
      rcases List.mem_filter.mp hτ with ⟨hτ_2, hdec⟩
      have hall := @of_decide_eq_true _ (Classical.propDecidable _) hdec
      simp only [hPiSingle_cl] at hall
      exact ⟨hτ_2, hall⟩
    have hPVerts : ∀ u : Fin N₂, u ∈ V_P ↔ supp u ⊆ dTriFinset σ := by
      intro u
      rw [← (hSuppProps u).2.2 (dTriFinset σ)]
      constructor
      · intro hu
        rcases (Finset.mem_filter.mp hu).2 with ⟨f, hf_P, huf⟩
        rcases List.mem_map.mp hf_P with ⟨τ, hτ_P, rfl⟩
        exact (hP_in_tris2 τ hτ_P).2 u huf
      · intro hu_carr
        have hImgEq : ι_surf '' (surf2Carrier N₂ P_std) = zhSimplexCarrier N₁ (dTriFinset σ) :=
          (hPatch.2.1 σ hσ).2.2.1
        have hu_img : ι_surf (Pi.single u 1) ∈ ι_surf '' (surf2Carrier N₂ P_std) := by
          rwa [hImgEq]
        rcases hu_img with ⟨w, hw_P, hw_eq⟩
        rcases hw_P with ⟨f, hf_P, hw_f⟩
        rcases List.mem_map.mp hf_P with ⟨τ, hτ_P, rfl⟩
        have hτ_2 : τ ∈ tris₂ := (hP_in_tris2 τ hτ_P).1
        have hw_F2 : w ∈ surf2Carrier N₂ F₂_std :=
          ⟨dTriFinset τ, List.mem_map_of_mem hτ_2, hw_f⟩
        obtain ⟨τ₀, hτ₀, hu_τ₀⟩ := hVertInTri2 u
        have hu_F2 : Pi.single u 1 ∈ surf2Carrier N₂ F₂_std :=
          ⟨dTriFinset τ₀, List.mem_map_of_mem hτ₀, hPiSingleInCarr (dTriFinset τ₀) u hu_τ₀⟩
        have hw_single : w = Pi.single u 1 := hRef.2.1 hw_F2 hu_F2 hw_eq
        rw [hw_single] at hw_f
        have hu_in_τ : u ∈ dTriFinset τ := by
          by_contra hnu
          have hz := hw_f.2.2 u hnu
          rw [Pi.single_eq_same] at hz
          linarith
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, dTriFinset τ, hf_P, hu_in_τ⟩
    obtain ⟨hσ12, hσ23, hσ31⟩ := hAnn₁.2.2.2.1 σ hσ
    have hσ_card : (dTriFinset σ).card = 3 := by
      dsimp only [dTriFinset]
      have hnot1 : σ.1 ∉ ({σ.2.1, σ.2.2} : Finset (Fin N₁)) := by
        simp [hσ12, hσ31.symm]
      rw [Finset.card_insert_of_notMem hnot1, Finset.card_pair hσ23]
    have hE0_card : E₀_σ.card = 3 := by
      dsimp only [E₀_σ]
      rw [Finset.card_powersetCard, hσ_card]
      decide
    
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
        rcases (by omega : (supp u).card = 1 ∨ (supp u).card = 2 ∨ (supp u).card = 3) with
          hc1 | hc2 | hc3
        · exact Or.inl (Or.inl ⟨hu, hc1⟩)
        · exact Or.inl (Or.inr ⟨hu, hc2⟩)
        · exact Or.inr ⟨hu, hc3⟩
      · rintro ((⟨hu, _⟩ | ⟨hu, _⟩) | ⟨hu, _⟩) <;> exact hu
    have hDisj12 : Disjoint V₁ V₂ := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have c1 := (Finset.mem_filter.mp hu1).2
      have c2 := (Finset.mem_filter.mp hu2).2
      omega
    have hDisj12_3 : Disjoint (V₁ ∪ V₂) V₃ := by
      rw [Finset.disjoint_left]
      intro u hu12 hu3
      have c3 := (Finset.mem_filter.mp hu3).2
      rcases Finset.mem_union.mp hu12 with hu1 | hu2
      · have c1 := (Finset.mem_filter.mp hu1).2; omega
      · have c2 := (Finset.mem_filter.mp hu2).2; omega
    have hV1_eq : V₁ = (dTriFinset σ).image cornerOf := by
      ext u
      simp only [V₁, Finset.mem_filter, Finset.mem_image, hPVerts]
      constructor
      · rintro ⟨hsub, hc1⟩
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc1
        have hi_in : i ∈ dTriFinset σ := Finset.singleton_subset_iff.mp (hi ▸ hsub)
        exact ⟨i, hi_in, ((hSuppEqSingle u i).mp hi).symm⟩
      · rintro ⟨i, hi_in, rfl⟩
        rw [hSuppCorner i]
        exact ⟨Finset.singleton_subset_iff.mpr hi_in, Finset.card_singleton i⟩
    have hV1_card : V₁.card = 3 := by
      rw [hV1_eq, Finset.card_image_of_injective _ hCorner_inj, hσ_card]
    have hV2_eq : V₂ = E₀_σ.biUnion (fun e₀ => Finset.univ.filter (fun u : Fin N₂ => supp u = e₀)) := by
      ext u
      simp only [V₂, E₀_σ, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powersetCard,
        Finset.mem_univ, true_and, hPVerts]
      constructor
      · rintro ⟨hsub, hc2⟩
        exact ⟨supp u, ⟨hsub, hc2⟩, rfl⟩
      · rintro ⟨e₀, ⟨hsub, hc2⟩, rfl⟩
        exact ⟨hsub, hc2⟩
    have hV2_card : V₂.card = S₂ := by
      rw [hV2_eq]
      refine Finset.card_biUnion ?_
      intro e₁ _ e₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro u hu1 hu2
      exact hne (((Finset.mem_filter.mp hu1).2).symm.trans ((Finset.mem_filter.mp hu2).2))
    have hV3_eq : V₃ = V_int := by
      ext u
      simp only [V₃, V_int, Finset.mem_filter, Finset.mem_univ, true_and, hPVerts]
      constructor
      · rintro ⟨hsub, hc3⟩
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hσ_card, hc3])
      · intro heq
        exact ⟨heq ▸ Finset.Subset.rfl, heq ▸ hσ_card⟩
    have hVP_card : V_P.card = 3 + S₂ + V_int.card := by
      rw [hVP_union, Finset.card_union_of_disjoint hDisj12_3,
        Finset.card_union_of_disjoint hDisj12, hV1_card, hV2_card, hV3_eq]
    
    obtain ⟨_, hDisk, _, hP_bdry⟩ := hPatch.2.1 σ hσ
    change IsCombDisk2 N₂ P_std at hDisk
    have hBdrySupp : ∀ e ∈ B_P, e.biUnion supp ∈ E₀_σ := by
      intro e he
      obtain ⟨he_edge, x, hx_σ, y, hy_σ, hxy_ne, he_xy⟩ := (hP_bdry e).mp he
      have he_card2 : e.card = 2 := (Finset.mem_filter.mp he_edge).2.1
      obtain ⟨u₀, u₁, hu01_ne, rfl⟩ := Finset.card_eq_two.mp he_card2
      let U_e := ({u₀, u₁} : Finset (Fin N₂)).biUnion supp
      have hU_sub_xy : U_e ⊆ ({x, y} : Finset (Fin N₁)) :=
        Finset.biUnion_subset.mpr (fun u hu =>
          ((hSuppProps u).2.2 {x, y}).mp (he_xy u hu))
      have hxy_sub_σ : ({x, y} : Finset (Fin N₁)) ⊆ dTriFinset σ := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hx_σ
        · rw [Finset.mem_singleton.mp hz']; exact hy_σ
      have hU_sub_σ : U_e ⊆ dTriFinset σ := hU_sub_xy.trans hxy_sub_σ
      have hU_le2 : U_e.card ≤ 2 :=
        Finset.card_pair hxy_ne ▸ Finset.card_le_card hU_sub_xy
      have hu0_sub_U : supp u₀ ⊆ U_e :=
        Finset.subset_biUnion_of_mem supp (Finset.mem_insert_self u₀ {u₁})
      have hu1_sub_U : supp u₁ ⊆ U_e :=
        Finset.subset_biUnion_of_mem supp (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁))
      have hU_ge1 : 1 ≤ U_e.card :=
        le_trans (hSuppProps u₀).1 (Finset.card_le_card hu0_sub_U)
      have hU_ne1 : U_e.card ≠ 1 := by
        intro hc1
        obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hc1
        have hu0_c : u₀ = cornerOf c := (hSuppSubSingle u₀ c).mp (hc ▸ hu0_sub_U)
        have hu1_c : u₁ = cornerOf c := (hSuppSubSingle u₁ c).mp (hc ▸ hu1_sub_U)
        exact hu01_ne (hu0_c.trans hu1_c.symm)
      have hU_card2 : U_e.card = 2 := by omega
      exact Finset.mem_powersetCard.mpr ⟨hU_sub_σ, hU_card2⟩
    have hBP_fiber_card : ∀ e₀ ∈ E₀_σ,
        (B_P.filter (fun e => e.biUnion supp = e₀)).card =
          (Finset.univ.filter (fun u : Fin N₂ => supp u = e₀)).card + 1 := by
      intro e₀ he₀
      obtain ⟨he₀_sub, he₀_card⟩ := Finset.mem_powersetCard.mp he₀
      obtain ⟨p, q, hpq_ne, rfl⟩ := Finset.card_eq_two.mp he₀_card
      have hp_mem : p = σ.1 ∨ p = σ.2.1 ∨ p = σ.2.2 := by
        have := he₀_sub (Finset.mem_insert_self p {q})
        simpa [dTriFinset] using this
      have hq_mem : q = σ.1 ∨ q = σ.2.1 ∨ q = σ.2.2 := by
        have := he₀_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
        simpa [dTriFinset] using this
      have hex_ori : ∃ a b : Fin N₁,
          (a, b) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] ∧
          ({p, q} : Finset (Fin N₁)) = {a, b} := by
        rcases hp_mem with rfl | rfl | rfl <;> rcases hq_mem with rfl | rfl | rfl
        · exact False.elim (hpq_ne rfl)
        · exact ⟨σ.1, σ.2.1, by simp, rfl⟩
        · exact ⟨σ.2.2, σ.1, by simp, Finset.pair_comm _ _⟩
        · exact ⟨σ.1, σ.2.1, by simp, Finset.pair_comm _ _⟩
        · exact False.elim (hpq_ne rfl)
        · exact ⟨σ.2.1, σ.2.2, by simp, rfl⟩
        · exact ⟨σ.2.2, σ.1, by simp, rfl⟩
        · exact ⟨σ.2.1, σ.2.2, by simp, Finset.pair_comm _ _⟩
        · exact False.elim (hpq_ne rfl)
      obtain ⟨a, b, hab_dir, hpq_eq⟩ := hex_ori
      rw [hpq_eq]
      have hab_comb : (a, b) ∈ combDirEdges tris_ann :=
        List.mem_flatMap.mpr ⟨σ, hσ, hab_dir⟩
      have ha_in_σ : a ∈ dTriFinset σ := by
        have : a ∈ ({p, q} : Finset (Fin N₁)) := hpq_eq ▸ Finset.mem_insert_self a {b}
        exact he₀_sub this
      have hb_in_σ : b ∈ dTriFinset σ := by
        have : b ∈ ({p, q} : Finset (Fin N₁)) :=
          hpq_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        exact he₀_sub this
      obtain ⟨hab_ne, hch_len, hch_nd, _, _, hch_step, hch_mem, hch_edge, hch_supp, hch_card⟩ :=
        hChCanFull a b (Or.inl hab_comb)
      let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
      have hPatchEdge :=
        ((hPatch.2.2.1 a b (Or.inl hab_comb) ch hch_len hch_nd hch_step hch_mem).2
          hab_comb σ hσ hab_dir).1
      let segFn : Fin (ch.length - 1) → Finset (Fin N₂) := fun k =>
        {ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
         ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)}
      have hSegInj : Function.Injective segFn := by
        intro k₁ k₂ hEq
        apply Fin.ext
        rcases lt_trichotomy k₁.val k₂.val with hlt | heq | hgt
        · exfalso
          have hmem : ch[k₁.val]'(Nat.lt_of_lt_of_le k₁.isLt (Nat.sub_le _ _)) ∈ segFn k₂ := by
            rw [← hEq]
            exact Finset.mem_insert_self _ _
          simp only [segFn, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h_eq0 | h_eq1
          · have := (List.Nodup.getElem_inj_iff hch_nd).mp h_eq0
            omega
          · have := (List.Nodup.getElem_inj_iff hch_nd).mp h_eq1
            omega
        · exact heq
        · exfalso
          have hmem : ch[k₂.val]'(Nat.lt_of_lt_of_le k₂.isLt (Nat.sub_le _ _)) ∈ segFn k₁ := by
            rw [hEq]
            exact Finset.mem_insert_self _ _
          simp only [segFn, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h_eq0 | h_eq1
          · have := (List.Nodup.getElem_inj_iff hch_nd).mp h_eq0
            omega
          · have := (List.Nodup.getElem_inj_iff hch_nd).mp h_eq1
            omega
      have hFibEq : B_P.filter (fun e => e.biUnion supp = {a, b}) = Finset.univ.image segFn := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨he_B, he_supp⟩
          have he_EP : e ∈ E_P := (hP_bdry e).mp he_B |>.1
          rcases (Finset.mem_filter.mp he_EP).2 with ⟨he_card2, f, hf_P, hef⟩
          rcases List.mem_map.mp hf_P with ⟨τ, hτ_P, rfl⟩
          have he_F2 : e ∈ surf2Edges N₂ F₂_std :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_card2, dTriFinset τ,
              List.mem_map_of_mem (hP_in_tris2 τ hτ_P).1, hef⟩
          have he_carr : ∀ u ∈ e, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ {a, b} := by
            intro u hu
            have hsub : supp u ⊆ {a, b} :=
              he_supp ▸ Finset.subset_biUnion_of_mem supp hu
            exact ((hSuppProps u).2.2 {a, b}).mpr hsub
          obtain ⟨k, hk, rfl⟩ := hch_edge e he_F2 he_carr
          exact ⟨⟨k, Nat.lt_sub_of_add_lt hk⟩, rfl⟩
        · rintro ⟨k, rfl⟩
          have hk0 : k.val < ch.length := Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)
          have hk1 : k.val + 1 < ch.length := Nat.add_lt_of_lt_sub k.isLt
          have hu_ne : ch[k.val]'hk0 ≠ ch[k.val + 1]'hk1 := by
            intro hEq
            have := (List.Nodup.getElem_inj_iff hch_nd).mp hEq
            omega
          obtain ⟨τ, ⟨hτ_P, hseg_sub, _⟩, _⟩ := hPatchEdge k.val hk1
          have hseg_EP : segFn k ∈ E_P :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hu_ne,
              dTriFinset τ, List.mem_map_of_mem hτ_P, hseg_sub⟩
          have hseg_carr : ∀ u ∈ segFn k,
              ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ {a, b} := by
            intro u hu
            simp only [segFn, Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · exact (hch_mem _).mpr (List.getElem_mem hk0)
            · exact (hch_mem _).mpr (List.getElem_mem hk1)
          have hseg_B : segFn k ∈ B_P :=
            (hP_bdry (segFn k)).mpr ⟨hseg_EP, a, ha_in_σ, b, hb_in_σ, hab_ne, hseg_carr⟩
          have hseg_U_card : ((segFn k).biUnion supp).card = 2 :=
            (Finset.mem_powersetCard.mp (hBdrySupp (segFn k) hseg_B)).2
          have hseg_U_sub : (segFn k).biUnion supp ⊆ {a, b} :=
            Finset.biUnion_subset.mpr (fun u hu =>
              ((hSuppProps u).2.2 {a, b}).mp (hseg_carr u hu))
          have hseg_U_eq : (segFn k).biUnion supp = {a, b} :=
            Finset.eq_of_subset_of_card_le hseg_U_sub
              (by rw [Finset.card_pair hab_ne, hseg_U_card])
          exact ⟨hseg_B, hseg_U_eq⟩
      rw [hFibEq, Finset.card_image_of_injective _ hSegInj, Finset.card_fin]
      dsimp only [ch] at hch_len hch_card ⊢
      omega
    have hBP_eq_biUnion :
        B_P = E₀_σ.biUnion (fun e₀ => B_P.filter (fun e => e.biUnion supp = e₀)) := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro he
        exact ⟨e.biUnion supp, hBdrySupp e he, he, rfl⟩
      · rintro ⟨_, _, he, _⟩
        exact he
    have hBP_card : B_P.card = S₂ + 3 := by
      have hDisjFib :
          (↑E₀_σ : Set (Finset (Fin N₁))).PairwiseDisjoint
            (fun e₀ => B_P.filter (fun e => e.biUnion supp = e₀)) := by
        intro e₁ _ e₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro e he1 he2
        exact hne (((Finset.mem_filter.mp he1).2).symm.trans ((Finset.mem_filter.mp he2).2))
      rw [hBP_eq_biUnion, Finset.card_biUnion hDisjFib,
        Finset.sum_congr rfl hBP_fiber_card, Finset.sum_add_distrib,
        Finset.sum_const, hE0_card, smul_eq_mul]
    
    let S_inc : ℕ := ∑ f ∈ P_std.toFinset, ∑ e ∈ E_P, if e ⊆ f then 1 else 0
    have hSinc_row : S_inc = 3 * P_std.length := by
      have hEachF : ∀ f ∈ P_std.toFinset, (∑ e ∈ E_P, if e ⊆ f then (1 : ℕ) else 0) = 3 := by
        intro f hf_fin
        have hf_mem : f ∈ P_std := List.mem_toFinset.mp hf_fin
        have hf_card : f.card = 3 := hDisk.2.2.1 f hf_mem
        rw [Finset.sum_boole, Nat.cast_id]
        have hFiltEq : E_P.filter (fun e => e ⊆ f) = f.powersetCard 2 := by
          ext e
          simp only [E_P, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨he2, _⟩, hef⟩
            exact ⟨hef, he2⟩
          · rintro ⟨hef, he2⟩
            exact ⟨⟨he2, f, hf_mem, hef⟩, hef⟩
        rw [hFiltEq, Finset.card_powersetCard, hf_card]
        decide
      dsimp only [S_inc]
      rw [Finset.sum_congr rfl hEachF, Finset.sum_const, smul_eq_mul,
        List.toFinset_card_of_nodup hDisk.2.1]
      omega
    have hSinc_col : S_inc + B_P.card = 2 * E_P.card := by
      have hColSwap : S_inc = ∑ e ∈ E_P, ∑ f ∈ P_std.toFinset, if e ⊆ f then (1 : ℕ) else 0 :=
        Finset.sum_comm
      have hBP_sum : B_P.card = ∑ e ∈ E_P, if e ∈ B_P then (1 : ℕ) else 0 := by
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext e
        simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨(Finset.mem_filter.mp h).1, h⟩, fun h => h.2⟩
      have hEachE : ∀ e ∈ E_P,
          (∑ f ∈ P_std.toFinset, if e ⊆ f then (1 : ℕ) else 0) +
            (if e ∈ B_P then 1 else 0) = 2 := by
        intro e he
        rw [Finset.sum_boole, Nat.cast_id]
        have hFiltToFin :
            (P_std.filter (fun f => decide (e ⊆ f))).toFinset =
              P_std.toFinset.filter (fun f => e ⊆ f) := by
          ext f
          simp
        have hCardLen :
            (P_std.toFinset.filter (fun f => e ⊆ f)).card =
              (P_std.filter (fun f => decide (e ⊆ f))).length := by
          rw [← hFiltToFin]
          exact List.toFinset_card_of_nodup (hDisk.2.1.filter _)
        rw [hCardLen]
        have hMult := hDisk.2.2.2.1 e he
        by_cases heB : e ∈ B_P
        · have h1 : (P_std.filter (fun f => decide (e ⊆ f))).length = 1 :=
            (Finset.mem_filter.mp heB).2
          simp [heB, h1]
        · have hne1 : (P_std.filter (fun f => decide (e ⊆ f))).length ≠ 1 :=
            fun h1 => heB (Finset.mem_filter.mpr ⟨he, h1⟩)
          rcases hMult with h1 | h2
          · exact False.elim (hne1 h1)
          · simp only [heB, ↓reduceIte, add_zero]
            exact h2
      rw [hColSwap, hBP_sum, ← Finset.sum_add_distrib,
        Finset.sum_congr rfl hEachE, Finset.sum_const, smul_eq_mul]
      omega
    have hDblCount : 3 * P_std.length + B_P.card = 2 * E_P.card := by
      rw [← hSinc_row]
      exact hSinc_col
    have hEuler_P : (V_P.card : ℤ) - (E_P.card : ℤ) + (P_std.length : ℤ) = 1 :=
      hDisk.2.2.2.2.2.2.2.2
    have hLen_P : P_std.length = P_σ.length := List.length_map dTriFinset
    refine ⟨hPVerts, ?_⟩
    change P_σ.length = 1 + 2 * V_int.card + S₂
    omega
  exact ⟨hSuppProps, hSuppSing, hChConj3, hPatchConj4⟩


theorem cut2epzlo_star_local_link_decomp : ∀ (K₁ : ZHCombMan3)
      (C_ann : Finset (Fin K₁.n))
      (tris_ann : List (CombTri C_ann.card))
      (cyc_m cyc_p : List (Fin C_ann.card))
      (z_m : Fin (cyc_m.length + 1) → ℝ)
      (z_p : Fin (cyc_p.length + 1) → ℝ)
      (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (cyc₂_m cyc₂_p : List (Fin N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C_ann.card → ℝ))
      (pFund : Fin N₂ → ℝ × ℝ),
      IsCut2EOriAnnulus2 C_ann.card tris_ann cyc_m cyc_p →
      IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p
        N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund →
      IsCut2EPAnnulusPatchSpec tris_ann cyc_m cyc_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      (∀ t₁ ∈ K₁.tets, (zhTetFinset t₁).card = 4 ∧ ¬ (zhTetFinset t₁ ⊆ C_ann)) →
      (∀ a b : Fin C_ann.card, a ≠ b →
        (∃ t₁ ∈ K₁.tets,
          ({(C_ann.equivFin.symm a).1, (C_ann.equivFin.symm b).1} : Finset (Fin K₁.n)) ⊆
            zhTetFinset t₁) →
        ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann)) →
      (∀ s : Finset (Fin C_ann.card), s.card = 3 →
        (∃ t₁ ∈ K₁.tets, s.image (fun i => (C_ann.equivFin.symm i).1) ⊆ zhTetFinset t₁) →
        ∃ σ ∈ tris_ann, dTriFinset σ = s) →
      ∀ (x : {w : Fin K₁.n // w ∉ C_ann})
        (t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
        t₁ ∈ K₁.tets →
        (let N' := fc1tpzNOut C_ann + N₂
         let v : Fin N' := fc1tpzEmbOut C_ann N₂ x
         let vMap := fc1tpzVMap C_ann N₂
         let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
         let supp : Fin N₂ → Finset (Fin C_ann.card) := fun u =>
           @Finset.filter (Fin C_ann.card) (fun i => 0 < ι_surf (Pi.single u 1) i)
             (Classical.decPred _) Finset.univ
         let em_v := ((cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁).filter
           (fun t' => decide (v ∈ zhTetFinset t'))).map (fun t' => zhTetFinset t' \ {v})
         (x.1 ∉ zhTetFinset t₁ → em_v = []) ∧
         (x.1 ∈ zhTetFinset t₁ →
           let g := zhTetFinset t₁ \ {x.1}
           let I_g := Finset.univ.filter (fun i : Fin C_ann.card => vAnn i ∈ g)
           (∀ y : {z : Fin K₁.n // z ∉ C_ann},
             (∃ g' ∈ em_v, fc1tpzEmbOut C_ann N₂ y ∈ g') ↔ y.1 ∈ g) ∧
           (∀ u : Fin N₂, (∃ g' ∈ em_v, vMap u ∈ g') ↔ supp u ⊆ I_g) ∧
           (∀ q₁ q₂ : Fin N',
             (∃ g'₁ ∈ em_v, q₁ ∈ g'₁) → (∃ g'₂ ∈ em_v, q₂ ∈ g'₂) →
             Relation.ReflTransGen (fun a b => ∃ g' ∈ em_v, a ∈ g' ∧ b ∈ g') q₁ q₂) ∧
           ((I_g.card ≤ 1 → em_v.length = 1) ∧
            (∀ hne : I_g.Nonempty, I_g.card = 2 →
              em_v.length =
                (cut2epzChCan tris_ann tris₂ ι_surf (I_g.min' hne) (I_g.max' hne)).length - 1) ∧
            (I_g.card = 3 →
              ∃ σ ∈ tris_ann, dTriFinset σ = I_g ∧
                em_v.length = (cut2epPatchTris σ tris₂ ι_surf).length)))) :=
by
  intro K₁ C_ann tris_ann cyc_m cyc_p z_m z_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
    _hOriAnn hRef hPatch hTet hEdge hFace x t₁ ht₁
    N' v vMap vAnn supp em_v
  let emb_out := fc1tpzEmbOut C_ann N₂
  have hPiSingle_propDec : ∀ {m : ℕ} (u : Fin m) (r : ℝ),
      @Pi.single (Fin m) (fun _ => ℝ) _ (fun a b => Classical.propDecidable (a = b)) u r =
        Pi.single u r := by
    intro m u r
    ext j
    by_cases h : j = u <;> simp only [Pi.single_apply, h, ↓reduceIte]
  have hInsert_propDec : ∀ {m : ℕ} (a : Fin m) (s : Finset (Fin m)),
      @insert (Fin m) (Finset (Fin m))
        (@Finset.instInsert (Fin m) (fun x y => Classical.propDecidable (x = y))) a s =
      insert a s := by
    intro m a s
    ext j
    simp only [@Finset.mem_insert _ (fun x y => Classical.propDecidable (x = y)),
      Finset.mem_insert]
  have hBoolIte_propDec : ∀ {α : Type} (b : Bool) (p q : α),
      @ite α (b = true) (Classical.propDecidable _) p q = if b then p else q := by
    intro α b p q
    cases b
    · exact @if_neg (false = true) (Classical.propDecidable _) (fun h => Bool.noConfusion h) α p q
    · exact @if_pos (true = true) (Classical.propDecidable _) rfl α p q
  have hvAnn_inj : Function.Injective vAnn := by
    intro i₁ i₂ h
    exact C_ann.equivFin.symm.injective (Subtype.ext h)
  have hvAnn_mem : ∀ i : Fin C_ann.card, vAnn i ∈ C_ann :=
    fun i => (C_ann.equivFin.symm i).2
  have hvAnn_equiv : ∀ (z : Fin K₁.n) (hz : z ∈ C_ann),
      vAnn (C_ann.equivFin ⟨z, hz⟩) = z := by
    intro z hz
    dsimp only [vAnn]
    rw [C_ann.equivFin.symm_apply_apply]
  have hemb_inj : Function.Injective emb_out := by
    intro y₁ y₂ h
    let s₁ : ↥(fc1tpzOutFinset C_ann) :=
      ⟨y₁.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y₁.1, y₁.2⟩⟩
    let s₂ : ↥(fc1tpzOutFinset C_ann) :=
      ⟨y₂.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y₂.1, y₂.2⟩⟩
    have hval : (emb_out y₁).val = (emb_out y₂).val := congrArg Fin.val h
    have h1 : (fc1tpzOutFinset C_ann).equivFin s₁ = (fc1tpzOutFinset C_ann).equivFin s₂ :=
      Fin.ext hval
    have h2 : s₁ = s₂ := (fc1tpzOutFinset C_ann).equivFin.injective h1
    exact Subtype.ext (congrArg (fun z : ↥(fc1tpzOutFinset C_ann) => z.1) h2)
  have hvMap_inj : Function.Injective vMap := by
    intro u₁ u₂ h
    have hval := congrArg Fin.val h
    dsimp only [vMap, fc1tpzVMap] at hval
    rw [Fin.val_natAdd, Fin.val_natAdd] at hval
    exact Fin.ext (by omega)
  have hemb_ne_vMap : ∀ (y : {w : Fin K₁.n // w ∉ C_ann}) (u : Fin N₂),
      emb_out y ≠ vMap u := by
    intro y u hEq
    have hlt : (emb_out y).val < fc1tpzNOut C_ann := Fin.castAdd_lt N₂ _
    have hge : fc1tpzNOut C_ann ≤ (vMap u).val := by
      dsimp only [vMap, fc1tpzVMap]
      rw [Fin.val_natAdd]
      omega
    rw [hEq] at hlt
    omega
  have hPiSingle_mem_carr : ∀ {m : ℕ} (u : Fin m) (f : Finset (Fin m)),
      Pi.single u (1 : ℝ) ∈ simplexCarrier m f ↔ u ∈ f := by
    intro m u f
    let e_u : Fin m → ℝ := Pi.single u 1
    change e_u ∈ simplexCarrier m f ↔ u ∈ f
    constructor
    · intro hw
      by_contra hnot
      have h0 : e_u u = 0 := hw.2.2 u hnot
      dsimp only [e_u] at h0
      rw [Pi.single_eq_same] at h0
      exact one_ne_zero h0
    · intro hu_in
      refine ⟨fun j => ?_, ?_, fun j hj_not => ?_⟩
      · dsimp only [e_u]
        by_cases hju : j = u
        · subst hju; rw [Pi.single_eq_same]; exact zero_le_one
        · rw [Pi.single_eq_of_ne hju]
      · calc ∑ j : Fin m, e_u j
            = e_u u :=
              Finset.sum_eq_single u
                (fun j _ hju => by dsimp only [e_u]; exact Pi.single_eq_of_ne hju 1)
                (fun h => absurd (Finset.mem_univ u) h)
          _ = 1 := by dsimp only [e_u]; exact Pi.single_eq_same u 1
      · have hju : j ≠ u := fun h => hj_not (h ▸ hu_in)
        dsimp only [e_u]
        exact Pi.single_eq_of_ne hju 1
  have hu_ex_tri2 : ∀ u : Fin N₂, ∃ τ₀ ∈ tris₂, u ∈ dTriFinset τ₀ := by
    intro u
    have hVerts2 : surf2Verts N₂ (tris₂.map dTriFinset) = Finset.univ := hRef.1.2.2.2.2.1
    have hu_mem : u ∈ surf2Verts N₂ (tris₂.map dTriFinset) := by
      rw [hVerts2]; exact Finset.mem_univ u
    rcases Finset.mem_filter.mp hu_mem with ⟨_, f₀, hf₀_map, hu_f₀⟩
    rcases List.mem_map.mp hf₀_map with ⟨τ₀, hτ₀, rfl⟩
    exact ⟨τ₀, hτ₀, hu_f₀⟩
  have hP_conn : ∀ σ ∈ tris_ann,
      let P_std := (cut2epPatchTris σ tris₂ ι_surf).map dTriFinset
      IsSimpleGraphConn (surf2Verts N₂ P_std) P_std :=
    fun σ hσ => ((hPatch.2.1 σ hσ).2.1).2.2.2.2.2.1
  have hP_verts : ∀ σ ∈ tris_ann, ∀ u : Fin N₂,
      u ∈ surf2Verts N₂ ((cut2epPatchTris σ tris₂ ι_surf).map dTriFinset) ↔
        ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card (dTriFinset σ) := by
    intro σ hσ u
    let P_σ := cut2epPatchTris σ tris₂ ι_surf
    let P_std := P_σ.map dTriFinset
    change u ∈ surf2Verts N₂ P_std ↔
      ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card (dTriFinset σ)
    constructor
    · intro hu_v
      rcases Finset.mem_filter.mp hu_v with ⟨_, f, hf_P, hu_f⟩
      rcases List.mem_map.mp hf_P with ⟨τ, hτ_P, rfl⟩
      have hτ_dec := (List.mem_filter.mp hτ_P).2
      have hτ_all := @of_decide_eq_true _ (Classical.propDecidable _) hτ_dec
      have hu_prop := hτ_all u hu_f
      simpa only [hPiSingle_propDec] using hu_prop
    · intro hp_in
      have hImg : ι_surf '' (surf2Carrier N₂ P_std) =
          zhSimplexCarrier C_ann.card (dTriFinset σ) := (hPatch.2.1 σ hσ).2.2.1
      rw [← hImg] at hp_in
      rcases hp_in with ⟨w, hw_P, hw_eq⟩
      have hw_F2 : w ∈ surf2Carrier N₂ (tris₂.map dTriFinset) := by
        rcases hw_P with ⟨f, hf_P, hw_f⟩
        rcases List.mem_map.mp hf_P with ⟨τ, hτ_P, rfl⟩
        exact ⟨dTriFinset τ, List.mem_map.mpr ⟨τ, (List.mem_filter.mp hτ_P).1, rfl⟩, hw_f⟩
      have hu_F2 : Pi.single u (1 : ℝ) ∈ surf2Carrier N₂ (tris₂.map dTriFinset) := by
        obtain ⟨τ₀, hτ₀, hu_τ₀⟩ := hu_ex_tri2 u
        exact ⟨dTriFinset τ₀, List.mem_map.mpr ⟨τ₀, hτ₀, rfl⟩,
          (hPiSingle_mem_carr u (dTriFinset τ₀)).mpr hu_τ₀⟩
      have hw_single : w = Pi.single u 1 := hRef.2.1 hw_F2 hu_F2 hw_eq
      rw [hw_single] at hw_P
      rcases hw_P with ⟨f, hf_P, hu_f_carr⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ u, f, hf_P, (hPiSingle_mem_carr u f).mp hu_f_carr⟩
  have hSupp_mem : ∀ (u : Fin N₂) (i : Fin C_ann.card),
      i ∈ supp u ↔ 0 < ι_surf (Pi.single u 1) i := by
    intro u i
    dsimp only [supp]
    rw [@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ i]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩
  have hPu_bary : ∀ u : Fin N₂,
      (∀ i : Fin C_ann.card, 0 ≤ ι_surf (Pi.single u 1) i) ∧
      (∑ i : Fin C_ann.card, ι_surf (Pi.single u 1) i = 1) := by
    intro u
    obtain ⟨τ₀, hτ₀, hu_τ₀⟩ := hu_ex_tri2 u
    obtain ⟨σ₀, _, hτ₀_carr, _⟩ := hRef.2.2.2.2.1 τ₀ hτ₀
    have hp := hτ₀_carr u hu_τ₀
    exact ⟨hp.1, hp.2.1⟩
  have hSupp_iff : ∀ (u : Fin N₂) (A : Finset (Fin C_ann.card)),
      ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card A ↔ supp u ⊆ A := by
    intro u A
    constructor
    · intro hp i hi_supp
      have hpos : 0 < ι_surf (Pi.single u 1) i := (hSupp_mem u i).mp hi_supp
      by_contra hi_notA
      have h0 : ι_surf (Pi.single u 1) i = 0 := hp.2.2 i hi_notA
      linarith
    · intro hsub
      obtain ⟨hnonneg, hsum⟩ := hPu_bary u
      refine ⟨hnonneg, hsum, fun i hi_notA => ?_⟩
      have hi_not_supp : i ∉ supp u := fun hi => hi_notA (hsub hi)
      have hnot_pos : ¬ (0 < ι_surf (Pi.single u 1) i) :=
        fun hp => hi_not_supp ((hSupp_mem u i).mpr hp)
      linarith [hnonneg i]
  have hSupp_ne : ∀ u : Fin N₂, (supp u).Nonempty := by
    intro u
    by_contra hnot
    have hsub : supp u ⊆ ∅ := fun i hi => False.elim (hnot ⟨i, hi⟩)
    have hp := (hSupp_iff u ∅).mpr hsub
    have hsum1 : ∑ i : Fin C_ann.card, ι_surf (Pi.single u 1) i = 1 := hp.2.1
    have hsum0 : ∑ i : Fin C_ann.card, ι_surf (Pi.single u 1) i = 0 :=
      Finset.sum_eq_zero fun i _ => hp.2.2 i (by simp)
    linarith
  let cornerOf : Fin C_ann.card → Fin N₂ :=
    fun a => Classical.choose (hRef.2.2.2.1 a).exists
  have hCorner_eq : ∀ a : Fin C_ann.card,
      ι_surf (Pi.single (cornerOf a) 1) = Pi.single a 1 :=
    fun a => Classical.choose_spec (hRef.2.2.2.1 a).exists
  have hCorner_uniq : ∀ (a : Fin C_ann.card) (u : Fin N₂),
      ι_surf (Pi.single u 1) = Pi.single a 1 → u = cornerOf a :=
    fun a u hu => (hRef.2.2.2.1 a).unique hu (hCorner_eq a)
  have hCorner_inj : Function.Injective cornerOf := by
    intro a b hab
    have heq : (Pi.single a (1 : ℝ) : Fin C_ann.card → ℝ) = Pi.single b 1 := by
      rw [← hCorner_eq a, hab, hCorner_eq b]
    have hval : (Pi.single a (1 : ℝ) : Fin C_ann.card → ℝ) a =
        (Pi.single b (1 : ℝ) : Fin C_ann.card → ℝ) a := congrFun heq a
    rw [Pi.single_eq_same] at hval
    by_contra hne
    rw [Pi.single_eq_of_ne hne] at hval
    exact one_ne_zero hval
  have hSupp_sub_sing : ∀ (u : Fin N₂) (a : Fin C_ann.card),
      supp u ⊆ {a} ↔ u = cornerOf a := by
    intro u a
    constructor
    · intro hsub
      have hp := (hSupp_iff u {a}).mpr hsub
      have hpu_eq : ι_surf (Pi.single u 1) = Pi.single a 1 := by
        ext j
        by_cases hja : j = a
        · subst hja
          rw [Pi.single_eq_same]
          exact (Finset.sum_eq_single j
            (fun k _ hkj => hp.2.2 k (fun hk => hkj (Finset.mem_singleton.mp hk)))
            (fun h => absurd (Finset.mem_univ j) h)).symm.trans hp.2.1
        · rw [Pi.single_eq_of_ne hja]
          exact hp.2.2 j (fun hj => hja (Finset.mem_singleton.mp hj))
      exact hCorner_uniq a u hpu_eq
    · rintro rfl
      intro i hi
      rw [Finset.mem_singleton]
      have hpos : 0 < ι_surf (Pi.single (cornerOf a) 1) i := (hSupp_mem (cornerOf a) i).mp hi
      rw [hCorner_eq a] at hpos
      by_contra hia
      rw [Pi.single_eq_of_ne hia] at hpos
      exact lt_irrefl (0 : ℝ) hpos
  let mapV : Fin K₁.n → Fin N' := fun z =>
    if hz : z ∈ C_ann then vMap (cornerOf (C_ann.equivFin ⟨z, hz⟩)) else emb_out ⟨z, hz⟩
  have hmapV_out : ∀ y : {w : Fin K₁.n // w ∉ C_ann}, mapV y.1 = emb_out y := by
    intro y
    dsimp only [mapV]
    rw [dif_neg y.2]
  have hmapV_x : mapV x.1 = v := hmapV_out x
  have hmapV_vAnn : ∀ i : Fin C_ann.card, mapV (vAnn i) = vMap (cornerOf i) := by
    intro i
    dsimp only [mapV]
    rw [dif_pos (hvAnn_mem i)]
    have hsub : (⟨vAnn i, hvAnn_mem i⟩ : ↥C_ann) = C_ann.equivFin.symm i :=
      Subtype.ext rfl
    rw [hsub, C_ann.equivFin.apply_symm_apply]
  have hmapV_inj : Function.Injective mapV := by
    intro z₁ z₂ hEq
    dsimp only [mapV] at hEq
    by_cases hz₁ : z₁ ∈ C_ann <;> by_cases hz₂ : z₂ ∈ C_ann
    · rw [dif_pos hz₁, dif_pos hz₂] at hEq
      have h1 := hvMap_inj hEq
      have h2 := hCorner_inj h1
      have h3 := C_ann.equivFin.injective h2
      exact congrArg Subtype.val h3
    · rw [dif_pos hz₁, dif_neg hz₂] at hEq
      exact absurd hEq.symm (hemb_ne_vMap ⟨z₂, hz₂⟩ _)
    · rw [dif_neg hz₁, dif_pos hz₂] at hEq
      exact absurd hEq (hemb_ne_vMap ⟨z₁, hz₁⟩ _)
    · rw [dif_neg hz₁, dif_neg hz₂] at hEq
      exact congrArg Subtype.val (hemb_inj hEq)
  have hMapVOpt_eq : ∀ z : Fin K₁.n,
      fc1tpzMapVOpt C_ann N₂ ι_surf z = some (mapV z) := by
    intro z
    unfold fc1tpzMapVOpt
    by_cases hz : z ∈ C_ann
    · rw [@dif_pos _ (Classical.propDecidable _) hz]
      let a : Fin C_ann.card := C_ann.equivFin ⟨z, hz⟩
      let p_z : Fin N₂ → Bool := fun u =>
        @decide (ι_surf (@Pi.single (Fin N₂) (fun _ => ℝ) _
          (fun x y => Classical.propDecidable (x = y)) u 1) =
          @Pi.single (Fin C_ann.card) (fun _ => ℝ) _
          (fun x y => Classical.propDecidable (x = y)) a 1) (Classical.propDecidable _)
      have hp_z : ∀ u : Fin N₂,
          p_z u = true ↔ ι_surf (Pi.single u 1) = Pi.single a 1 := by
        intro u
        dsimp only [p_z]
        simp only [hPiSingle_propDec, decide_eq_true_eq]
      change ((List.finRange N₂).find? p_z).map (fc1tpzVMap C_ann N₂) = some (mapV z)
      cases hfind : (List.finRange N₂).find? p_z with
      | none =>
        have hnone := (List.find?_eq_none.mp hfind) (cornerOf a) (List.mem_finRange _)
        have htrue : p_z (cornerOf a) = true := (hp_z (cornerOf a)).mpr (hCorner_eq a)
        rw [htrue] at hnone
        simp at hnone
      | some u =>
        have hu_eq : ι_surf (Pi.single u 1) = Pi.single a 1 :=
          (hp_z u).mp (List.find?_some hfind)
        have hu_cor : u = cornerOf a := hCorner_uniq a u hu_eq
        dsimp only [Option.map, mapV]
        rw [dif_pos hz, hu_cor]
    · rw [@dif_neg _ (Classical.propDecidable _) hz]
      dsimp only [mapV]
      rw [dif_neg hz]
  let p_in : Fin C_ann.card → Bool :=
    fun i => @decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁) (Classical.propDecidable _)
  let inC : List (Fin C_ann.card) := (List.finRange C_ann.card).filter p_in
  let f_out : Fin K₁.n → Option {w : Fin K₁.n // w ∉ C_ann} :=
    fun w => @dite _ (w ∈ zhTetFinset t₁ ∧ w ∉ C_ann) (Classical.propDecidable _)
      (fun hw => some ⟨w, hw.2⟩) (fun _ => none)
  let outC : List {w : Fin K₁.n // w ∉ C_ann} := (List.finRange K₁.n).filterMap f_out
  have hp_in : ∀ i : Fin C_ann.card, p_in i = true ↔ vAnn i ∈ zhTetFinset t₁ :=
    fun _ => ⟨fun h => @of_decide_eq_true _ (Classical.propDecidable _) h,
              fun h => @decide_eq_true _ (Classical.propDecidable _) h⟩
  have hinC_nodup : inC.Nodup := (List.nodup_finRange C_ann.card).filter p_in
  have hinC_pw : inC.Pairwise (· < ·) := (List.pairwise_lt_finRange C_ann.card).filter p_in
  have hinC_mem : ∀ i : Fin C_ann.card, i ∈ inC ↔ vAnn i ∈ zhTetFinset t₁ := by
    intro i
    rw [List.mem_filter, hp_in]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange i, h⟩⟩
  have hinC_finset : (inC.map vAnn).toFinset = zhTetFinset t₁ ∩ C_ann := by
    ext z
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_inter]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(hinC_mem i).mp hi, hvAnn_mem i⟩
    · rintro ⟨hz_tet, hz_c⟩
      refine ⟨C_ann.equivFin ⟨z, hz_c⟩, ?_, hvAnn_equiv z hz_c⟩
      rw [hinC_mem, hvAnn_equiv z hz_c]
      exact hz_tet
  have hinC_len : inC.length = (zhTetFinset t₁ ∩ C_ann).card := by
    rw [← hinC_finset, List.toFinset_card_of_nodup (hinC_nodup.map hvAnn_inj), List.length_map]
  have hf_out_pos : ∀ {w : Fin K₁.n} (hw : w ∈ zhTetFinset t₁ ∧ w ∉ C_ann),
      f_out w = some ⟨w, hw.2⟩ :=
    fun hw => @dif_pos _ (Classical.propDecidable _) hw _ _ _
  have hf_out_neg : ∀ {w : Fin K₁.n}, ¬ (w ∈ zhTetFinset t₁ ∧ w ∉ C_ann) → f_out w = none :=
    fun h => @dif_neg _ (Classical.propDecidable _) h _ _ _
  have hf_out_some : ∀ {w : Fin K₁.n} {y : {z : Fin K₁.n // z ∉ C_ann}},
      f_out w = some y → w = y.1 ∧ y.1 ∈ zhTetFinset t₁ := by
    intro w y h
    by_cases hw : w ∈ zhTetFinset t₁ ∧ w ∉ C_ann
    · rw [hf_out_pos hw] at h
      have hy : (⟨w, hw.2⟩ : {z : Fin K₁.n // z ∉ C_ann}) = y := Option.some.inj h
      have hval : w = y.1 := congrArg Subtype.val hy
      exact ⟨hval, hval ▸ hw.1⟩
    · rw [hf_out_neg hw] at h
      cases h
  have houtC_mem : ∀ y : {w : Fin K₁.n // w ∉ C_ann},
      y ∈ outC ↔ y.1 ∈ zhTetFinset t₁ := by
    intro y
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨w, _, hw⟩
      exact (hf_out_some hw).2
    · intro hy_in
      exact ⟨y.1, List.mem_finRange y.1, hf_out_pos ⟨hy_in, y.2⟩⟩
  have houtC_nodup_aux : ∀ l : List (Fin K₁.n), l.Nodup → (l.filterMap f_out).Nodup := by
    intro l hl
    induction l with
    | nil => exact List.nodup_nil
    | cons a tl ih =>
      rcases List.nodup_cons.mp hl with ⟨ha_not, htl⟩
      cases hfa : f_out a with
      | none =>
        simp only [List.filterMap_cons, hfa]
        exact ih htl
      | some y =>
        simp only [List.filterMap_cons, hfa, List.nodup_cons]
        refine ⟨fun hm => ?_, ih htl⟩
        rcases List.mem_filterMap.mp hm with ⟨b, hb_tl, hfb⟩
        have ha_eq : a = y.1 := (hf_out_some hfa).1
        have hb_eq : b = y.1 := (hf_out_some hfb).1
        exact ha_not ((hb_eq.trans ha_eq.symm) ▸ hb_tl)
  have houtC_nodup : outC.Nodup :=
    houtC_nodup_aux (List.finRange K₁.n) (List.nodup_finRange K₁.n)
  have houtC_finset : (outC.map Subtype.val).toFinset = zhTetFinset t₁ \ C_ann := by
    ext z
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_sdiff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(houtC_mem y).mp hy, y.2⟩
    · rintro ⟨hz_tet, hz_not⟩
      exact ⟨⟨z, hz_not⟩, (houtC_mem ⟨z, hz_not⟩).mpr hz_tet, rfl⟩
  have houtC_len : outC.length = (zhTetFinset t₁ \ C_ann).card := by
    rw [← houtC_finset, List.toFinset_card_of_nodup (houtC_nodup.map Subtype.val_injective),
      List.length_map]
  have hsum_len : inC.length + outC.length = 4 := by
    rw [hinC_len, houtC_len, Finset.card_inter_add_card_sdiff, (hTet t₁ ht₁).1]
  have hinC_ne4 : inC.length ≠ 4 := by
    intro h4
    have hout0 : (zhTetFinset t₁ \ C_ann).card = 0 := by omega
    have hsub : zhTetFinset t₁ ⊆ C_ann :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hout0)
    exact (hTet t₁ ht₁).2 hsub
  have hIg_eq_inC : x.1 ∈ zhTetFinset t₁ →
      Finset.univ.filter (fun i : Fin C_ann.card => vAnn i ∈ zhTetFinset t₁ \ {x.1}) =
        inC.toFinset := by
    intro _
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_singleton, List.mem_toFinset, hinC_mem]
    exact ⟨fun h => h.1, fun h => ⟨h, fun hEq => x.2 (hEq ▸ hvAnn_mem i)⟩⟩
  have hSlotCase :
      inC.length ≤ 1 →
      cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ =
        [(mapV t₁.1, mapV t₁.2.1, mapV t₁.2.2.1, mapV t₁.2.2.2)] →
      (x.1 ∉ zhTetFinset t₁ → em_v = []) ∧
      (x.1 ∈ zhTetFinset t₁ →
        let g := zhTetFinset t₁ \ {x.1}
        let I_g := Finset.univ.filter (fun i : Fin C_ann.card => vAnn i ∈ g)
        (∀ y : {z : Fin K₁.n // z ∉ C_ann},
          (∃ g' ∈ em_v, fc1tpzEmbOut C_ann N₂ y ∈ g') ↔ y.1 ∈ g) ∧
        (∀ u : Fin N₂, (∃ g' ∈ em_v, vMap u ∈ g') ↔ supp u ⊆ I_g) ∧
        (∀ q₁ q₂ : Fin N',
          (∃ g'₁ ∈ em_v, q₁ ∈ g'₁) → (∃ g'₂ ∈ em_v, q₂ ∈ g'₂) →
          Relation.ReflTransGen (fun a b => ∃ g' ∈ em_v, a ∈ g' ∧ b ∈ g') q₁ q₂) ∧
        ((I_g.card ≤ 1 → em_v.length = 1) ∧
         (∀ hne : I_g.Nonempty, I_g.card = 2 →
           em_v.length =
             (cut2epzChCan tris_ann tris₂ ι_surf (I_g.min' hne) (I_g.max' hne)).length - 1) ∧
         (I_g.card = 3 →
           ∃ σ ∈ tris_ann, dTriFinset σ = I_g ∧
             em_v.length = (cut2epPatchTris σ tris₂ ι_surf).length))) := by
    intro hle1_in hemit
    let t'_slot := (mapV t₁.1, mapV t₁.2.1, mapV t₁.2.2.1, mapV t₁.2.2.2)
    have ht'_fin : zhTetFinset t'_slot = (zhTetFinset t₁).image mapV := by
      dsimp only [t'_slot, zhTetFinset]
      simp only [Finset.image_insert, Finset.image_singleton]
    have hv_mem_iff : v ∈ zhTetFinset t'_slot ↔ x.1 ∈ zhTetFinset t₁ := by
      rw [ht'_fin, ← hmapV_x]
      exact hmapV_inj.mem_finset_image
    constructor
    · intro hx_not
      have hv_not : v ∉ zhTetFinset t'_slot := fun hv => hx_not (hv_mem_iff.mp hv)
      have hdec : decide (v ∈ zhTetFinset t'_slot) = false := decide_eq_false hv_not
      dsimp only [em_v]
      rw [hemit]
      change (([t'_slot].filter (fun t' => decide (v ∈ zhTetFinset t'))).map
        (fun t' => zhTetFinset t' \ {v})) = []
      simp only [List.filter_cons, hdec, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
        List.map_nil]
    · intro hx_in g I_g
      have hv_in : v ∈ zhTetFinset t'_slot := hv_mem_iff.mpr hx_in
      have hdec : decide (v ∈ zhTetFinset t'_slot) = true := decide_eq_true hv_in
      have hem_v_eq : em_v = [g.image mapV] := by
        dsimp only [em_v]
        rw [hemit]
        change (([t'_slot].filter (fun t' => decide (v ∈ zhTetFinset t'))).map
          (fun t' => zhTetFinset t' \ {v})) = [g.image mapV]
        simp only [List.filter_cons, hdec, ↓reduceIte, List.filter_nil, List.map_cons,
          List.map_nil]
        congr 1
        rw [ht'_fin]
        dsimp only [g]
        rw [Finset.image_sdiff _ _ hmapV_inj, Finset.image_singleton, hmapV_x]
      have hIg_card : I_g.card ≤ 1 := by
        have hIg_eq : I_g = inC.toFinset := hIg_eq_inC hx_in
        rw [hIg_eq, List.toFinset_card_of_nodup hinC_nodup]
        exact hle1_in
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro y
        rw [hem_v_eq]
        simp only [List.mem_singleton, exists_eq_left]
        change emb_out y ∈ g.image mapV ↔ y.1 ∈ g
        rw [← hmapV_out y]
        exact hmapV_inj.mem_finset_image
      · intro u
        rw [hem_v_eq]
        simp only [List.mem_singleton, exists_eq_left]
        constructor
        · intro hu_img
          rcases Finset.mem_image.mp hu_img with ⟨z, hz_g, hmap_eq⟩
          have hz_c : z ∈ C_ann := by
            by_contra hz_not
            have hout_z : mapV z = emb_out ⟨z, hz_not⟩ := hmapV_out ⟨z, hz_not⟩
            rw [hout_z] at hmap_eq
            exact hemb_ne_vMap ⟨z, hz_not⟩ u hmap_eq
          let i : Fin C_ann.card := C_ann.equivFin ⟨z, hz_c⟩
          have hvAnn_i : vAnn i = z := hvAnn_equiv z hz_c
          have hmap_i : mapV z = vMap (cornerOf i) := by
            rw [← hvAnn_i]
            exact hmapV_vAnn i
          rw [hmap_i] at hmap_eq
          have hu_cor : u = cornerOf i := (hvMap_inj hmap_eq).symm
          have hsub_i : supp u ⊆ {i} := (hSupp_sub_sing u i).mpr hu_cor
          have hi_Ig : i ∈ I_g :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvAnn_i.symm ▸ hz_g⟩
          exact hsub_i.trans (Finset.singleton_subset_iff.mpr hi_Ig)
        · intro hsub
          obtain ⟨i, hi_supp⟩ := hSupp_ne u
          have hi_Ig : i ∈ I_g := hsub hi_supp
          have hv_g : vAnn i ∈ g := (Finset.mem_filter.mp hi_Ig).2
          have hsing_eq : ({i} : Finset (Fin C_ann.card)) = I_g :=
            Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hi_Ig)
              (by simpa only [Finset.card_singleton] using hIg_card)
          rw [← hsing_eq] at hsub
          have hu_cor : u = cornerOf i := (hSupp_sub_sing u i).mp hsub
          rw [hu_cor, ← hmapV_vAnn i]
          exact Finset.mem_image_of_mem mapV hv_g
      · intro q₁ q₂ hq₁ hq₂
        rw [hem_v_eq] at hq₁ hq₂ ⊢
        rcases hq₁ with ⟨g'₁, hg'₁, hq₁_in⟩
        rcases hq₂ with ⟨g'₂, hg'₂, hq₂_in⟩
        rw [List.mem_singleton.mp hg'₁] at hq₁_in
        rw [List.mem_singleton.mp hg'₂] at hq₂_in
        exact Relation.ReflTransGen.single
          ⟨g.image mapV, List.mem_singleton.mpr rfl, hq₁_in, hq₂_in⟩
      · intro _
        rw [hem_v_eq, List.length_singleton]
      · intro _ h2
        omega
      · intro h3
        omega
  rcases hin : inC with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | ⟨i₃, tl⟩⟩⟩⟩
  · 
    have hout_len4 : outC.length = 4 := by simp [hin] at hsum_len; omega
    rcases hout : outC with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | _⟩⟩⟩⟩ <;>
      try (simp [hout] at hout_len4; done)
    refine hSlotCase (by simp [hin]) ?_
    unfold cut2epzEmitTet
    dsimp only
    rw [show (List.finRange C_ann.card).filter _ = inC from rfl,
        show (List.finRange K₁.n).filterMap _ = outC from rfl,
        hin, hout]
    dsimp only
    rw [hMapVOpt_eq t₁.1, hMapVOpt_eq t₁.2.1, hMapVOpt_eq t₁.2.2.1, hMapVOpt_eq t₁.2.2.2]
  · 
    have hout_len3 : outC.length = 3 := by simp [hin] at hsum_len; omega
    rcases hout : outC with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩⟩ <;>
      try (simp [hout] at hout_len3; done)
    refine hSlotCase (by simp [hin]) ?_
    unfold cut2epzEmitTet
    dsimp only
    rw [show (List.finRange C_ann.card).filter _ = inC from rfl,
        show (List.finRange K₁.n).filterMap _ = outC from rfl,
        hin, hout]
    dsimp only
    rw [hMapVOpt_eq t₁.1, hMapVOpt_eq t₁.2.1, hMapVOpt_eq t₁.2.2.1, hMapVOpt_eq t₁.2.2.2]
  · 
    have hout_len2 : outC.length = 2 := by simp [hin] at hsum_len; omega
    rcases hout : outC with _ | ⟨x_a, _ | ⟨x_b, _ | _⟩⟩ <;>
      try (simp [hout] at hout_len2; done)
    have hpw_2 := hin ▸ hinC_pw
    have hi₀₁ : i₀ < i₁ := (List.pairwise_cons.mp hpw_2).1 i₁ (by simp)
    have hab_ne : i₀ ≠ i₁ := ne_of_lt hi₀₁
    have hnd_out := hout ▸ houtC_nodup
    have hx_ab_ne : x_a ≠ x_b := (List.nodup_cons.mp hnd_out).1 ∘ List.mem_singleton.mpr
    let va : Fin K₁.n := vAnn i₀
    let vb : Fin K₁.n := vAnn i₁
    have hva_tet : va ∈ zhTetFinset t₁ := (hinC_mem i₀).mp (by rw [hin]; simp)
    have hvb_tet : vb ∈ zhTetFinset t₁ := (hinC_mem i₁).mp (by rw [hin]; simp)
    have hvab_sub : ({va, vb} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hva_tet
      · rw [Finset.mem_singleton.mp hz']
        exact hvb_tet
    have h_ab_or : (i₀, i₁) ∈ combDirEdges tris_ann ∨ (i₁, i₀) ∈ combDirEdges tris_ann :=
      hEdge i₀ i₁ hab_ne ⟨t₁, ht₁, hvab_sub⟩
    let ch := cut2epzChCan tris_ann tris₂ ι_surf i₀ i₁
    have hch_props : 2 ≤ ch.length ∧ (∀ u : Fin N₂, supp u ⊆ {i₀, i₁} ↔ u ∈ ch) := by
      obtain ⟨ch₀, hch₀⟩ := hRef.2.2.2.2.2.1 i₀ i₁ h_ab_or
      have h_ex_propDec : ∃ ch' : List (Fin N₂),
          letI := Classical.propDecidable
          let F₂_std := tris₂.map dTriFinset
          2 ≤ ch'.length ∧
          ch'.Nodup ∧
          (∀ h0 : 0 < ch'.length, ι_surf (Pi.single (ch'[0]'h0) 1) = Pi.single i₀ 1) ∧
          (∀ hL : ch'.length - 1 < ch'.length,
            ι_surf (Pi.single (ch'[ch'.length - 1]'hL) 1) = Pi.single i₁ 1) ∧
          (∀ k : ℕ, ∀ hk : k + 1 < ch'.length,
            let u₀ := ch'[k]'(Nat.lt_of_succ_lt hk)
            let u₁ := ch'[k + 1]'hk
            ι_surf (Pi.single u₀ 1) i₁ < ι_surf (Pi.single u₁ 1) i₁ ∧
            ((i₀, i₁) ∈ combDirEdges tris_ann → (u₀, u₁) ∈ combDirEdges tris₂)) ∧
          (∀ u : Fin N₂, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {i₀, i₁} ↔ u ∈ ch') ∧
          (∀ e ∈ surf2Edges N₂ F₂_std,
            (∀ u ∈ e, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {i₀, i₁}) →
            ∃ k : ℕ, ∃ hk : k + 1 < ch'.length,
              e = {ch'[k]'(Nat.lt_of_succ_lt hk), ch'[k + 1]'hk}) := by
        refine ⟨ch₀, ?_⟩
        simp only [hPiSingle_propDec, hInsert_propDec]
        exact hch₀
      have hch_def : ch = Classical.choose h_ex_propDec := by
        dsimp only [ch, cut2epzChCan]
        exact @dif_pos _ (Classical.propDecidable _) h_ex_propDec _ _ _
      have hspec := Classical.choose_spec h_ex_propDec
      rw [← hch_def] at hspec
      refine ⟨hspec.1, fun u => ?_⟩
      have h6 := hspec.2.2.2.2.2.1 u
      simp only [hPiSingle_propDec, hInsert_propDec] at h6
      exact (hSupp_iff u {i₀, i₁}).symm.trans h6
    obtain ⟨hch_len, hch_supp⟩ := hch_props
    let w₀ : {w : Fin K₁.n // w ∉ C_ann} :=
      if zhTetHasOrientedFace t₁ x_b.1 va vb then x_a else x_b
    let w₁ : {w : Fin K₁.n // w ∉ C_ann} :=
      if zhTetHasOrientedFace t₁ x_b.1 va vb then x_b else x_a
    have hw_or : ∀ y : {w : Fin K₁.n // w ∉ C_ann},
        (y = w₀ ∨ y = w₁) ↔ (y = x_a ∨ y = x_b) := by
      intro y
      dsimp only [w₀, w₁]
      cases zhTetHasOrientedFace t₁ x_b.1 va vb <;> simp [or_comm]
    have hw_ne : w₀ ≠ w₁ := by
      dsimp only [w₀, w₁]
      cases zhTetHasOrientedFace t₁ x_b.1 va vb
      · exact hx_ab_ne.symm
      · exact hx_ab_ne
    have hemit : cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ =
        (List.finRange (ch.length - 1)).map (fun k =>
          (emb_out w₀, emb_out w₁,
           vMap (ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
           vMap (ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)))) := by
      unfold cut2epzEmitTet
      dsimp only
      rw [show (List.finRange C_ann.card).filter _ = inC from rfl,
          show (List.finRange K₁.n).filterMap _ = outC from rfl,
          hin, hout]
      dsimp only
      simp only [hBoolIte_propDec]
      rfl
    constructor
    · intro hx_not
      have hx_not_out : x ∉ outC := fun hx_o => hx_not ((houtC_mem x).mp hx_o)
      have hx_ne_xa : x ≠ x_a := fun h => hx_not_out (by rw [hout, h]; simp)
      have hx_ne_xb : x ≠ x_b := fun h => hx_not_out (by rw [hout, h]; simp)
      dsimp only [em_v]
      rw [hemit]
      suffices hfilt :
          ((List.finRange (ch.length - 1)).map (fun k =>
            (emb_out w₀, emb_out w₁,
             vMap (ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
             vMap (ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt))))).filter
            (fun t' => decide (v ∈ zhTetFinset t')) = [] by
        rw [hfilt, List.map_nil]
      rw [List.filter_eq_nil_iff]
      intro t' ht' hdec
      have hv_in : v ∈ zhTetFinset t' := of_decide_eq_true hdec
      rcases List.mem_map.mp ht' with ⟨k, _, rfl⟩
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_in
      rcases hv_in with h0 | h1 | h2 | h3
      · have hx_w : x = w₀ := hemb_inj h0
        rcases (hw_or x).mp (Or.inl hx_w) with hxa | hxb
        · exact hx_ne_xa hxa
        · exact hx_ne_xb hxb
      · have hx_w : x = w₁ := hemb_inj h1
        rcases (hw_or x).mp (Or.inr hx_w) with hxa | hxb
        · exact hx_ne_xa hxa
        · exact hx_ne_xb hxb
      · exact hemb_ne_vMap x _ h2
      · exact hemb_ne_vMap x _ h3
    · intro hx_in g I_g
      have hIg_pair : I_g = {i₀, i₁} := by
        have h1 : I_g = inC.toFinset := hIg_eq_inC hx_in
        rw [h1, hin]
        ext j
        simp
      have hIg_card : I_g.card = 2 := by
        rw [hIg_pair, Finset.card_pair hab_ne]
      have hx_out : x ∈ outC := (houtC_mem x).mpr hx_in
      have hx_ab : x = x_a ∨ x = x_b := by
        rw [hout] at hx_out
        simpa using hx_out
      have hx_w01 : x = w₀ ∨ x = w₁ := (hw_or x).mpr hx_ab
      let x_oth : {w : Fin K₁.n // w ∉ C_ann} := if x = w₀ then w₁ else w₀
      have hx_oth_ne : x ≠ x_oth := by
        dsimp only [x_oth]
        by_cases hxw : x = w₀
        · rw [if_pos hxw, hxw]; exact hw_ne
        · rw [if_neg hxw]
          rcases hx_w01 with h0 | h1
          · exact absurd h0 hxw
          · rw [h1]; exact hw_ne.symm
      have hw_x_or : ∀ y : {w : Fin K₁.n // w ∉ C_ann},
          (y = w₀ ∨ y = w₁) ↔ (y = x ∨ y = x_oth) := by
        intro y
        dsimp only [x_oth]
        by_cases hxw : x = w₀
        · rw [if_pos hxw, hxw]
        · rw [if_neg hxw]
          rcases hx_w01 with h0 | h1
          · exact absurd h0 hxw
          · rw [h1]; exact or_comm
      have hemb_or : ∀ q : Fin N',
          (q = emb_out w₀ ∨ q = emb_out w₁) ↔ (q = v ∨ q = emb_out x_oth) := by
        intro q
        constructor
        · rintro (rfl | rfl)
          · rcases (hw_x_or w₀).mp (Or.inl rfl) with hw | hw
            · exact Or.inl (congrArg emb_out hw)
            · exact Or.inr (congrArg emb_out hw)
          · rcases (hw_x_or w₁).mp (Or.inr rfl) with hw | hw
            · exact Or.inl (congrArg emb_out hw)
            · exact Or.inr (congrArg emb_out hw)
        · rintro (rfl | rfl)
          · rcases (hw_x_or x).mpr (Or.inl rfl) with hw | hw
            · exact Or.inl (congrArg emb_out hw)
            · exact Or.inr (congrArg emb_out hw)
          · rcases (hw_x_or x_oth).mpr (Or.inr rfl) with hw | hw
            · exact Or.inl (congrArg emb_out hw)
            · exact Or.inr (congrArg emb_out hw)
      have hy_g_iff : ∀ y : {z : Fin K₁.n // z ∉ C_ann}, y.1 ∈ g ↔ y = x_oth := by
        intro y
        dsimp only [g]
        rw [Finset.mem_sdiff, Finset.mem_singleton, ← houtC_mem y, hout]
        have hy_ne : ¬ y.1 = x.1 ↔ y ≠ x :=
          ⟨fun h heq => h (congrArg Subtype.val heq),
           fun h hval => h (Subtype.ext hval)⟩
        rw [hy_ne]
        have hy_mem : y ∈ ([x_a, x_b] : List _) ↔ (y = x ∨ y = x_oth) := by
          rw [List.mem_cons, List.mem_singleton]
          exact (hw_or y).symm.trans (hw_x_or y)
        rw [hy_mem]
        constructor
        · rintro ⟨rfl | rfl, hne⟩
          · exact absurd rfl hne
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl, hx_oth_ne.symm⟩
      let face_k : Fin (ch.length - 1) → Finset (Fin N') := fun k =>
        {emb_out x_oth,
         vMap (ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
         vMap (ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt))}
      have htet_k_eq : ∀ k : Fin (ch.length - 1),
          zhTetFinset
            (emb_out w₀, emb_out w₁,
             vMap (ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
             vMap (ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt))) =
            insert v (face_k k) := by
        intro k
        ext q
        simp only [zhTetFinset, face_k, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h0 | h1 | h2 | h3)
          · rcases (hemb_or q).mp (Or.inl h0) with hv_q | hoth_q
            · exact Or.inl hv_q
            · exact Or.inr (Or.inl hoth_q)
          · rcases (hemb_or q).mp (Or.inr h1) with hv_q | hoth_q
            · exact Or.inl hv_q
            · exact Or.inr (Or.inl hoth_q)
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr h3))
        · rintro (hv_q | hoth_q | h2 | h3)
          · rcases (hemb_or q).mpr (Or.inl hv_q) with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
          · rcases (hemb_or q).mpr (Or.inr hoth_q) with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr h3))
      have hv_not_face_k : ∀ k : Fin (ch.length - 1), v ∉ face_k k := by
        intro k hv_fk
        simp only [face_k, Finset.mem_insert, Finset.mem_singleton] at hv_fk
        rcases hv_fk with hoth | hu0 | hu1
        · exact hx_oth_ne (hemb_inj hoth)
        · exact hemb_ne_vMap x _ hu0
        · exact hemb_ne_vMap x _ hu1
      have hem_v_eq : em_v = (List.finRange (ch.length - 1)).map face_k := by
        dsimp only [em_v]
        rw [hemit]
        have hfilt_self :
            ((List.finRange (ch.length - 1)).map (fun k =>
              (emb_out w₀, emb_out w₁,
               vMap (ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
               vMap (ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt))))).filter
              (fun t' => decide (v ∈ zhTetFinset t')) =
            (List.finRange (ch.length - 1)).map (fun k =>
              (emb_out w₀, emb_out w₁,
               vMap (ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
               vMap (ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)))) := by
          rw [List.filter_eq_self]
          intro t' ht'
          rcases List.mem_map.mp ht' with ⟨k, _, rfl⟩
          rw [htet_k_eq k]
          exact decide_eq_true (Finset.mem_insert_self v (face_k k))
        rw [hfilt_self, List.map_map]
        refine List.map_congr_left fun k _ => ?_
        simp only [Function.comp_apply, htet_k_eq k, Finset.sdiff_singleton_eq_erase,
          Finset.erase_insert (hv_not_face_k k)]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro y
        rw [hem_v_eq, hy_g_iff y]
        constructor
        · rintro ⟨g', hg', hy_in⟩
          rcases List.mem_map.mp hg' with ⟨k, _, rfl⟩
          simp only [face_k, Finset.mem_insert, Finset.mem_singleton] at hy_in
          rcases hy_in with hoth | hu0 | hu1
          · exact hemb_inj hoth
          · exact absurd hu0 (hemb_ne_vMap y _)
          · exact absurd hu1 (hemb_ne_vMap y _)
        · rintro rfl
          let k₀ : Fin (ch.length - 1) := ⟨0, by omega⟩
          exact ⟨face_k k₀, List.mem_map.mpr ⟨k₀, List.mem_finRange k₀, rfl⟩,
            Finset.mem_insert_self (emb_out x_oth) _⟩
      · intro u
        rw [hem_v_eq, hIg_pair, hch_supp u]
        constructor
        · rintro ⟨g', hg', hu_in⟩
          rcases List.mem_map.mp hg' with ⟨k, _, rfl⟩
          simp only [face_k, Finset.mem_insert, Finset.mem_singleton] at hu_in
          rcases hu_in with hoth | hu0 | hu1
          · exact absurd hoth.symm (hemb_ne_vMap x_oth u)
          · rw [hvMap_inj hu0]
            exact List.getElem_mem _
          · rw [hvMap_inj hu1]
            exact List.getElem_mem _
        · intro hu_ch
          rcases List.mem_iff_getElem.mp hu_ch with ⟨r, hr, hget⟩
          by_cases hr1 : r + 1 < ch.length
          · let k : Fin (ch.length - 1) := ⟨r, Nat.lt_sub_of_add_lt hr1⟩
            refine ⟨face_k k, List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩, ?_⟩
            simp only [face_k, Finset.mem_insert, Finset.mem_singleton]
            exact Or.inr (Or.inl (congrArg vMap hget.symm))
          · have hr_last : r = ch.length - 1 := by omega
            let k : Fin (ch.length - 1) := ⟨ch.length - 2, by omega⟩
            have hk1 : k.val + 1 = r := by dsimp only [k]; omega
            refine ⟨face_k k, List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩, ?_⟩
            simp only [face_k, Finset.mem_insert, Finset.mem_singleton]
            right; right
            have hidx : ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt) = u := by
              simpa only [hk1] using hget
            exact congrArg vMap hidx.symm
      · intro q₁ q₂ hq₁ hq₂
        rcases hq₁ with ⟨g'₁, hg'₁, hq₁_in⟩
        rcases hq₂ with ⟨g'₂, hg'₂, hq₂_in⟩
        have hoth_in₁ : emb_out x_oth ∈ g'₁ := by
          rw [hem_v_eq] at hg'₁
          rcases List.mem_map.mp hg'₁ with ⟨k₁, _, rfl⟩
          exact Finset.mem_insert_self (emb_out x_oth) _
        have hoth_in₂ : emb_out x_oth ∈ g'₂ := by
          rw [hem_v_eq] at hg'₂
          rcases List.mem_map.mp hg'₂ with ⟨k₂, _, rfl⟩
          exact Finset.mem_insert_self (emb_out x_oth) _
        exact Relation.ReflTransGen.head ⟨g'₁, hg'₁, hq₁_in, hoth_in₁⟩
          (Relation.ReflTransGen.single ⟨g'₂, hg'₂, hoth_in₂, hq₂_in⟩)
      · intro hle1
        omega
      · intro hne _
        have hi₀_in : i₀ ∈ I_g := by
          rw [hIg_pair]; exact Finset.mem_insert_self i₀ {i₁}
        have hi₁_in : i₁ ∈ I_g := by
          rw [hIg_pair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self i₁)
        have hmin_eq : I_g.min' hne = i₀ := by
          refine le_antisymm (Finset.min'_le I_g i₀ hi₀_in) (Finset.le_min' I_g hne i₀ ?_)
          intro j hj
          rw [hIg_pair] at hj
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact le_rfl
          · rw [Finset.mem_singleton.mp hj']
            exact le_of_lt hi₀₁
        have hmax_eq : I_g.max' hne = i₁ := by
          refine le_antisymm (Finset.max'_le I_g hne i₁ ?_) (Finset.le_max' I_g i₁ hi₁_in)
          intro j hj
          rw [hIg_pair] at hj
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact le_of_lt hi₀₁
          · rw [Finset.mem_singleton.mp hj']
        rw [hem_v_eq, List.length_map, List.length_finRange, hmin_eq, hmax_eq]
      · intro h3
        omega
  · 
    have hout_len1 : outC.length = 1 := by simp [hin] at hsum_len; omega
    rcases hout : outC with _ | ⟨x_w, _ | _⟩ <;>
      try (simp [hout] at hout_len1; done)
    have hpw_3 := hin ▸ hinC_pw
    rcases List.pairwise_cons.mp hpw_3 with ⟨hi₀_lt, hpw_12⟩
    have hi₀₁ : i₀ < i₁ := hi₀_lt i₁ (by simp)
    have hi₀₂ : i₀ < i₂ := hi₀_lt i₂ (by simp)
    have hi₁₂ : i₁ < i₂ := (List.pairwise_cons.mp hpw_12).1 i₂ (by simp)
    let s₃ : Finset (Fin C_ann.card) := {i₀, i₁, i₂}
    have hs₃_card : s₃.card = 3 :=
      Finset.card_eq_three.mpr ⟨i₀, i₁, i₂, ne_of_lt hi₀₁, ne_of_lt hi₀₂, ne_of_lt hi₁₂, rfl⟩
    have hs₃_img : s₃.image vAnn ⊆ zhTetFinset t₁ := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨i, hi_s, rfl⟩
      have hi_inC : i ∈ inC := by
        rw [hin]
        simp only [s₃, Finset.mem_insert, Finset.mem_singleton] at hi_s
        rcases hi_s with rfl | rfl | rfl <;> simp
      exact (hinC_mem i).mp hi_inC
    obtain ⟨σ₀, hσ₀_mem, hσ₀_eq⟩ := hFace s₃ hs₃_card ⟨t₁, ht₁, hs₃_img⟩
    let pred_σ : CombTri C_ann.card → Bool := fun σ =>
      @decide (dTriFinset σ =
        @insert (Fin C_ann.card) (Finset (Fin C_ann.card))
          (@Finset.instInsert (Fin C_ann.card) (fun x y => Classical.propDecidable (x = y)))
          i₀ (@insert (Fin C_ann.card) (Finset (Fin C_ann.card))
            (@Finset.instInsert (Fin C_ann.card) (fun x y => Classical.propDecidable (x = y)))
            i₁ {i₂})) (Classical.propDecidable _)
    have hpred_σ : ∀ σ : CombTri C_ann.card, pred_σ σ = true ↔ dTriFinset σ = s₃ := by
      intro σ
      dsimp only [pred_σ, s₃]
      simp only [hInsert_propDec, decide_eq_true_eq]
    cases hfind : tris_ann.find? pred_σ with
    | none =>
      have hnone := (List.find?_eq_none.mp hfind) σ₀ hσ₀_mem
      have htrue : pred_σ σ₀ = true := (hpred_σ σ₀).mpr hσ₀_eq
      rw [htrue] at hnone
      simp at hnone
    | some σ =>
      have hσ_mem : σ ∈ tris_ann := List.mem_of_find?_eq_some hfind
      have hσ_fin : dTriFinset σ = s₃ := (hpred_σ σ).mp (List.find?_some hfind)
      let posOri : Bool := zhTetHasOrientedFace t₁ (vAnn σ.1) (vAnn σ.2.1) (vAnn σ.2.2)
      let P_σ := cut2epPatchTris σ tris₂ ι_surf
      let P_std := P_σ.map dTriFinset
      let mkT : CombTri N₂ → Fin N' × Fin N' × Fin N' × Fin N' := fun τ =>
        if posOri then
          (emb_out x_w, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
        else
          (emb_out x_w, vMap τ.1, vMap τ.2.2, vMap τ.2.1)
      have hemit : cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ = P_σ.map mkT := by
        unfold cut2epzEmitTet
        dsimp only
        rw [show (List.finRange C_ann.card).filter _ = inC from rfl,
            show (List.finRange K₁.n).filterMap _ = outC from rfl,
            hin, hout]
        dsimp only
        rw [show tris_ann.find? _ = tris_ann.find? pred_σ from rfl, hfind]
        dsimp only
        simp only [hBoolIte_propDec]
        rfl
      have hmkT_fin : ∀ τ : CombTri N₂,
          zhTetFinset (mkT τ) = insert (emb_out x_w) ((dTriFinset τ).image vMap) := by
        intro τ
        dsimp only [mkT]
        cases posOri
        · rw [if_neg (fun h => Bool.noConfusion h)]
          ext q
          simp only [zhTetFinset, dTriFinset, Finset.image_insert, Finset.image_singleton,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (h0 | h1 | h2 | h3)
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Or.inr h2))
            · exact Or.inr (Or.inr (Or.inl h3))
          · rintro (h0 | h1 | h2 | h3)
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Or.inr h2))
            · exact Or.inr (Or.inr (Or.inl h3))
        · rw [if_pos rfl]
          ext q
          simp only [zhTetFinset, dTriFinset, Finset.image_insert, Finset.image_singleton,
            Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx_not
        have hxw_tet : x_w.1 ∈ zhTetFinset t₁ := (houtC_mem x_w).mp (by rw [hout]; simp)
        have hx_ne_xw : x ≠ x_w := fun h => hx_not (h ▸ hxw_tet)
        dsimp only [em_v]
        rw [hemit]
        suffices hfilt :
            (P_σ.map mkT).filter (fun t' => decide (v ∈ zhTetFinset t')) = [] by
          rw [hfilt, List.map_nil]
        rw [List.filter_eq_nil_iff]
        intro t' ht' hdec
        have hv_in : v ∈ zhTetFinset t' := of_decide_eq_true hdec
        rcases List.mem_map.mp ht' with ⟨τ, _, rfl⟩
        rw [hmkT_fin τ, Finset.mem_insert] at hv_in
        rcases hv_in with hxw | hv_img
        · exact hx_ne_xw (hemb_inj hxw)
        · rcases Finset.mem_image.mp hv_img with ⟨u, _, hu_eq⟩
          exact hemb_ne_vMap x u hu_eq.symm
      · intro hx_in g I_g
        have hx_out : x ∈ outC := (houtC_mem x).mpr hx_in
        rw [hout, List.mem_singleton] at hx_out
        have hemb_xw : emb_out x_w = v := congrArg emb_out hx_out.symm
        have hIg_s3 : I_g = s₃ := by
          have h1 : I_g = inC.toFinset := hIg_eq_inC hx_in
          rw [h1, hin]
          ext j
          simp [s₃]
        have hIg_card : I_g.card = 3 := hIg_s3 ▸ hs₃_card
        have hσ_Ig : dTriFinset σ = I_g := hσ_fin.trans hIg_s3.symm
        have hv_not_img : ∀ f : Finset (Fin N₂), v ∉ f.image vMap := by
          intro f hmem
          rcases Finset.mem_image.mp hmem with ⟨u, _, hu_eq⟩
          exact hemb_ne_vMap x u hu_eq.symm
        have hem_v_eq : em_v = P_std.map (fun f => f.image vMap) := by
          dsimp only [em_v, P_std]
          rw [hemit]
          have hfilt_self :
              (P_σ.map mkT).filter (fun t' => decide (v ∈ zhTetFinset t')) = P_σ.map mkT := by
            rw [List.filter_eq_self]
            intro t' ht'
            rcases List.mem_map.mp ht' with ⟨τ, _, rfl⟩
            rw [hmkT_fin τ, hemb_xw]
            exact decide_eq_true (Finset.mem_insert_self v _)
          rw [hfilt_self, List.map_map, List.map_map]
          refine List.map_congr_left fun τ _ => ?_
          simp only [Function.comp_apply, hmkT_fin τ, hemb_xw,
            Finset.sdiff_singleton_eq_erase, Finset.erase_insert (hv_not_img (dTriFinset τ))]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro y
          rw [hem_v_eq]
          constructor
          · rintro ⟨g', hg', hy_in⟩
            rcases List.mem_map.mp hg' with ⟨f, _, rfl⟩
            rcases Finset.mem_image.mp hy_in with ⟨u, _, hu_eq⟩
            exact absurd hu_eq.symm (hemb_ne_vMap y u)
          · intro hy_g
            dsimp only [g] at hy_g
            rcases Finset.mem_sdiff.mp hy_g with ⟨hy_tet, hy_ne⟩
            have hy_out : y ∈ outC := (houtC_mem y).mpr hy_tet
            rw [hout, List.mem_singleton] at hy_out
            have hy_x : y = x := hy_out.trans hx_out.symm
            exact False.elim (hy_ne (Finset.mem_singleton.mpr (congrArg Subtype.val hy_x)))
        · intro u
          rw [hem_v_eq, ← hσ_Ig, ← hSupp_iff u (dTriFinset σ), ← hP_verts σ hσ_mem u]
          change (∃ g' ∈ P_std.map (fun f => f.image vMap), vMap u ∈ g') ↔
            u ∈ surf2Verts N₂ P_std
          simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map]
          constructor
          · rintro ⟨_, ⟨f, hf_P, rfl⟩, hu_img⟩
            exact ⟨f, hf_P, hvMap_inj.mem_finset_image.mp hu_img⟩
          · rintro ⟨f, hf_P, hu_f⟩
            exact ⟨f.image vMap, ⟨f, hf_P, rfl⟩, Finset.mem_image_of_mem vMap hu_f⟩
        · intro q₁ q₂ hq₁ hq₂
          rcases hq₁ with ⟨g'₁, hg'₁, hq₁_in⟩
          rcases hq₂ with ⟨g'₂, hg'₂, hq₂_in⟩
          rw [hem_v_eq] at hg'₁ hg'₂
          rcases List.mem_map.mp hg'₁ with ⟨f₁, hf₁_P, rfl⟩
          rcases List.mem_map.mp hg'₂ with ⟨f₂, hf₂_P, rfl⟩
          rcases Finset.mem_image.mp hq₁_in with ⟨u₁, hu₁_f, rfl⟩
          rcases Finset.mem_image.mp hq₂_in with ⟨u₂, hu₂_f, rfl⟩
          have hu₁_V : u₁ ∈ surf2Verts N₂ P_std :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, f₁, hf₁_P, hu₁_f⟩
          have hu₂_V : u₂ ∈ surf2Verts N₂ P_std :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ u₂, f₂, hf₂_P, hu₂_f⟩
          have h_lift_rel : ∀ a b : Fin N₂,
              Relation.ReflTransGen (fun x₁ x₂ => ∃ f ∈ P_std, x₁ ∈ f ∧ x₂ ∈ f) a b →
              Relation.ReflTransGen (fun q_a q_b => ∃ g' ∈ em_v, q_a ∈ g' ∧ q_b ∈ g')
                (vMap a) (vMap b) := by
            intro a b hrel
            induction hrel using Relation.ReflTransGen.head_induction_on with
            | refl => exact Relation.ReflTransGen.refl
            | @head a₀ a₁ hstep _ ih =>
              rcases hstep with ⟨f, hf_P, ha₀_f, ha₁_f⟩
              have hf_em : f.image vMap ∈ em_v := by
                rw [hem_v_eq]
                exact List.mem_map.mpr ⟨f, hf_P, rfl⟩
              exact Relation.ReflTransGen.head
                ⟨f.image vMap, hf_em, Finset.mem_image_of_mem vMap ha₀_f,
                 Finset.mem_image_of_mem vMap ha₁_f⟩ ih
          exact h_lift_rel u₁ u₂ ((hP_conn σ hσ_mem).2 u₁ hu₁_V u₂ hu₂_V)
        · intro hle1
          omega
        · intro _ h2
          omega
        · intro _
          refine ⟨σ, hσ_mem, hσ_Ig, ?_⟩
          rw [hem_v_eq, List.length_map]
          dsimp only [P_std]
          rw [List.length_map]
  · 
    have hge4 : 4 ≤ inC.length := by simp [hin]
    omega

