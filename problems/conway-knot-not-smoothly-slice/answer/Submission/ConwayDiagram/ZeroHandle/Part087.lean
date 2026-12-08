import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part086

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1tpzb_type03_type30_and_bdry : ∀ (W₁₁ : ZHCombMan3)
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
       (∀ f' : Finset (Fin K'.n), f'.card = 3 → (f' ∩ C'₁).card = 0 →
         ((∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') →
           (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 ∨
           (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2) ∧
         (∀ t'₁ ∈ K'.tets, ∀ t'₂ ∈ K'.tets, t'₁ ≠ t'₂ → ∀ a b c : Fin K'.n,
           ({a, b, c} : Finset (Fin K'.n)) = f' →
           ¬ (zhTetHasOrientedFace t'₁ a b c = true ∧ zhTetHasOrientedFace t'₂ a b c = true))) ∧
       (∀ f' : Finset (Fin K'.n), f'.card = 3 → (f' ∩ C'₁).card = 3 →
         ((∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') →
           (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2) ∧
         (∀ t'₁ ∈ K'.tets, ∀ t'₂ ∈ K'.tets, t'₁ ≠ t'₂ → ∀ a b c : Fin K'.n,
           ({a, b, c} : Finset (Fin K'.n)) = f' →
           ¬ (zhTetHasOrientedFace t'₁ a b c = true ∧ zhTetHasOrientedFace t'₂ a b c = true))) ∧
       (∀ f' : Finset (Fin K'.n), (f' ∩ C'₁).card = 0 →
         (K'.isBdryFace f' ↔
           ∃ (f : Finset (Fin K.n)) (hf_disj : ∀ v ∈ f, v ∉ C₁),
             K.isBdryFace f ∧
             f' = f.attach.image (fun v => fc1tpzEmbOut C₁ N₂ ⟨v.1, hf_disj v.1 v.2⟩)))) :=
by
  intro W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop C₁ tris_ori N₂ tris₂ ι_surf
    hState hSel hRef hPatch
  obtain ⟨hFC1, _, _, _, _, _, _, _, _, _, _, hNoSubX0, _, _, _, _, _, hCollarX0, _, _, _⟩ := hState
  obtain ⟨_, hK_nodup_finset, hK_card4, _, hK_mult, hK_orient, _⟩ := hFC1
  obtain ⟨_, hC1_sub_X0, _, _, _, hOri1, hNodup1, hF1_iff, hSelPos, _, _, _, _, _, _⟩ := hSel
  have hOri1_nodup : tris_ori.Nodup := hOri1.2.2.1
  have hOri1_dist : ∀ σ ∈ tris_ori, σ.1 ≠ σ.2.1 ∧ σ.2.1 ≠ σ.2.2 ∧ σ.2.2 ≠ σ.1 := hOri1.2.2.2.1
  obtain ⟨hOri2, hNodup2, _, _, hCorner, _, _⟩ := hRef
  have hOri2_nodup : tris₂.Nodup := hOri2.2.2.1
  have hOri2_dist : ∀ τ ∈ tris₂, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1 := hOri2.2.2.2.1
  have hPatchUniq : ∀ τ ∈ tris₂, ∃! σ : CombTri C₁.card,
      σ ∈ tris_ori ∧ τ ∈ fc1tpPatchTris σ tris₂ ι_surf := hPatch.1
  have hNoSubC1 : ∀ t ∈ K.tets, ¬ (zhTetFinset t ⊆ C₁) :=
    fun t ht hsub => hNoSubX0 t ht (hsub.trans hC1_sub_X0)
  have hCollar : ∀ σ ∈ tris_ori,
      let vOf : Fin C₁.card → Fin K.n := fun i => (C₁.equivFin.symm i).1
      let f_σ : Finset (Fin K.n) := {vOf σ.1, vOf σ.2.1, vOf σ.2.2}
      ∃ t_pos ∈ K.tets, ∃ t_neg ∈ K.tets,
        t_pos ≠ t_neg ∧
        f_σ ⊆ zhTetFinset t_pos ∧
        f_σ ⊆ zhTetFinset t_neg ∧
        zhTetHasOrientedFace t_pos (vOf σ.1) (vOf σ.2.1) (vOf σ.2.2) = true := by
    intro σ hσ
    dsimp only
    let vOf₀ : Fin C₁.card → Fin K.n := fun i => (C₁.equivFin.symm i).1
    let f_σ : Finset (Fin K.n) := {vOf₀ σ.1, vOf₀ σ.2.1, vOf₀ σ.2.2}
    obtain ⟨t_pos, ht_pos, hf_pos, hside_pos, hori_pos⟩ := hSelPos σ hσ
    have hf_F1 : f_σ ∈ (fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₁)) :=
      (hF1_iff f_σ).mpr ⟨σ, hσ, rfl⟩
    have hf_surf : f_σ ∈ fc1SurfTris K X₀ := (List.mem_filter.mp hf_F1).1
    obtain ⟨t_neg, ht_neg, hf_neg, hside_neg⟩ := (hCollarX0 f_σ hf_surf).1
    have hf_sub_C1 : f_σ ⊆ C₁ := of_decide_eq_true (List.mem_filter.mp hf_F1).2
    have ht_pn_ne : t_pos ≠ t_neg := by
      intro heq
      obtain ⟨u, hu_tet, hu_not_C1⟩ := Finset.not_subset.mp (hNoSubC1 t_pos ht_pos)
      have hu_not_f : u ∉ f_σ := fun hu_f => hu_not_C1 (hf_sub_C1 hu_f)
      have hu_sdiff : u ∈ zhTetFinset t_pos \ f_σ := Finset.mem_sdiff.mpr ⟨hu_tet, hu_not_f⟩
      have h1 : σ_side u = 1 := hside_pos u hu_sdiff
      have hm1 : σ_side u = -1 := hside_neg u (heq ▸ hu_sdiff)
      omega
    exact ⟨t_pos, ht_pos, t_neg, ht_neg, ht_pn_ne, hf_pos, hf_neg, hori_pos⟩

  dsimp only [fc1tpzMan, ZHCombMan3.isBdryFace]

  
  have hEvenSet : ∀ {m : ℕ} (x y z a b c : Fin m),
      zhEvenCycle3 x y z a b c = true →
      ({a, b, c} : Finset (Fin m)) = {x, y, z} := by
    intro m x y z a b c hcy
    unfold zhEvenCycle3 at hcy
    rcases of_decide_eq_true hcy with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rfl
    · ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

  have hOriSub' : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m) (a b c : Fin m),
      zhTetHasOrientedFace t a b c = true →
      ({a, b, c} : Finset (Fin m)) ⊆ zhTetFinset t := by
    intro m t a b c ho
    have ho' : zhEvenCycle3 t.2.1 t.2.2.1 t.2.2.2 a b c = true ∨
        zhEvenCycle3 t.1 t.2.2.2 t.2.2.1 a b c = true ∨
        zhEvenCycle3 t.1 t.2.1 t.2.2.2 a b c = true ∨
        zhEvenCycle3 t.1 t.2.2.1 t.2.1 a b c = true := by
      simpa only [zhTetHasOrientedFace, Bool.or_eq_true, or_assoc] using ho
    rcases ho' with hc | hc | hc | hc
    · rw [hEvenSet _ _ _ a b c hc]
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> simp [zhTetFinset]
    · rw [hEvenSet _ _ _ a b c hc]
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> simp [zhTetFinset]
    · rw [hEvenSet _ _ _ a b c hc]
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> simp [zhTetFinset]
    · rw [hEvenSet _ _ _ a b c hc]
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> simp [zhTetFinset]

  let N_out : ℕ := fc1tpzNOut C₁
  let N' : ℕ := fc1tpzNOut C₁ + N₂
  let tets' := K.tets.flatMap (fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf)
  let embOut : {w : Fin K.n // w ∉ C₁} → Fin N' := fc1tpzEmbOut C₁ N₂
  let vMap : Fin N₂ → Fin N' := fc1tpzVMap C₁ N₂
  let C'₁ : Finset (Fin N') := Finset.univ.image vMap
  let vOf : Fin C₁.card → Fin K.n := fun i => (C₁.equivFin.symm i).1
  have hK_nodup : K.tets.Nodup := List.Nodup.of_map zhTetFinset hK_nodup_finset

  
  have hEmbOut_lt : ∀ x : {w : Fin K.n // w ∉ C₁}, (embOut x).val < N_out :=
    fun x => Fin.castAdd_lt N₂ _
  have hEmbOut_inj : Function.Injective embOut := by
    intro x₁ x₂ h
    have h1 := Fin.castAdd_injective N_out N₂ h
    have h2 := (fc1tpzOutFinset C₁).equivFin.injective h1
    have hval : x₁.1 = x₂.1 := congrArg (·.1) h2
    exact Subtype.ext hval
  have hVMap_val : ∀ u : Fin N₂, (vMap u).val = N_out + u.val :=
    fun u => Fin.val_natAdd N_out u
  have hVMap_inj : Function.Injective vMap :=
    Fin.natAdd_injective N₂ N_out
  have hMemC'1_iff : ∀ y : Fin N', y ∈ C'₁ ↔ N_out ≤ y.val := by
    intro y
    constructor
    · intro hy
      rcases Finset.mem_image.mp hy with ⟨u, _, rfl⟩
      rw [hVMap_val]
      omega
    · intro hge
      have hy_lt : y.val < N_out + N₂ := y.isLt
      let u : Fin N₂ := ⟨y.val - N_out, by omega⟩
      have hu_eq : vMap u = y := by
        apply Fin.ext
        rw [hVMap_val]
        dsimp only [u]
        omega
      rw [← hu_eq]
      exact Finset.mem_image_of_mem vMap (Finset.mem_univ u)
  have hEmbOut_not_C'1 : ∀ x : {w : Fin K.n // w ∉ C₁}, embOut x ∉ C'₁ := by
    intro x hx
    have hge := (hMemC'1_iff (embOut x)).mp hx
    have hlt := hEmbOut_lt x
    omega
  have hEmbOut_ne_vMap : ∀ (x : {w : Fin K.n // w ∉ C₁}) (u : Fin N₂), embOut x ≠ vMap u := by
    intro x u heq
    exact hEmbOut_not_C'1 x (heq ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ u))
  have hVOf_inj : Function.Injective vOf := by
    intro i₁ i₂ h
    exact C₁.equivFin.symm.injective (Subtype.ext h)
  have hVOf_mem : ∀ i : Fin C₁.card, vOf i ∈ C₁ :=
    fun i => (C₁.equivFin.symm i).2

  
  have hLiftCard : ∀ (f : Finset (Fin K.n)) (hf_disj : ∀ v ∈ f, v ∉ C₁),
      (f.attach.image (fun v => embOut ⟨v.1, hf_disj v.1 v.2⟩)).card = f.card := by
    intro f hf_disj
    have hinj : Function.Injective (fun v : {w : Fin K.n // w ∈ f} =>
        embOut ⟨v.1, hf_disj v.1 v.2⟩) := by
      intro v₁ v₂ h
      have hval : v₁.1 = v₂.1 := congrArg (·.1) (hEmbOut_inj h)
      exact Subtype.ext hval
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]

  have hPullbackOut : ∀ f' : Finset (Fin N'), (f' ∩ C'₁).card = 0 →
      ∃ (f : Finset (Fin K.n)) (hf_disj : ∀ v ∈ f, v ∉ C₁),
        f' = f.attach.image (fun v => embOut ⟨v.1, hf_disj v.1 v.2⟩) ∧
        f.card = f'.card := by
    intro f' h0
    have hempty : f' ∩ C'₁ = ∅ := Finset.card_eq_zero.mp h0
    have hlt_f' : ∀ y ∈ f', y.val < N_out := by
      intro y hy
      by_contra hge
      have hy_C : y ∈ C'₁ := (hMemC'1_iff y).mpr (Nat.le_of_not_lt hge)
      have hy_inter : y ∈ f' ∩ C'₁ := Finset.mem_inter.mpr ⟨hy, hy_C⟩
      rw [hempty] at hy_inter
      exact Finset.notMem_empty y hy_inter
    let unEmb : {y : Fin N' // y ∈ f'} → Fin K.n :=
      fun y => ((fc1tpzOutFinset C₁).equivFin.symm ⟨y.1.val, hlt_f' y.1 y.2⟩).1
    let f : Finset (Fin K.n) := f'.attach.image unEmb
    have hf_disj : ∀ v ∈ f, v ∉ C₁ := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨y, _, rfl⟩
      have hmem := ((fc1tpzOutFinset C₁).equivFin.symm ⟨y.1.val, hlt_f' y.1 y.2⟩).2
      exact (Finset.mem_sdiff.mp hmem).2
    have hRound : ∀ y : {z : Fin N' // z ∈ f'},
        embOut ⟨unEmb y, hf_disj (unEmb y)
          (Finset.mem_image_of_mem unEmb (Finset.mem_attach f' y))⟩ = y.1 := by
      intro y
      let s := (fc1tpzOutFinset C₁).equivFin.symm ⟨y.1.val, hlt_f' y.1 y.2⟩
      have hs_eq : (⟨unEmb y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          hf_disj (unEmb y) (Finset.mem_image_of_mem unEmb (Finset.mem_attach f' y))⟩⟩ :
          ↥(fc1tpzOutFinset C₁)) = s := Subtype.ext rfl
      change Fin.castAdd N₂ ((fc1tpzOutFinset C₁).equivFin _) = y.1
      rw [hs_eq, Equiv.apply_symm_apply]
      apply Fin.ext
      exact Fin.val_castAdd N₂ _
    have hf'_eq : f' = f.attach.image (fun v => embOut ⟨v.1, hf_disj v.1 v.2⟩) := by
      ext z
      constructor
      · intro hz
        let y : {q : Fin N' // q ∈ f'} := ⟨z, hz⟩
        have hun : unEmb y ∈ f := Finset.mem_image_of_mem unEmb (Finset.mem_attach f' y)
        refine Finset.mem_image.mpr ⟨⟨unEmb y, hun⟩, Finset.mem_attach _ _, ?_⟩
        exact hRound y
      · intro hz
        rcases Finset.mem_image.mp hz with ⟨v, _, rfl⟩
        rcases Finset.mem_image.mp v.2 with ⟨y, _, hy_eq⟩
        have hv_eq : (⟨v.1, hf_disj v.1 v.2⟩ : {w : Fin K.n // w ∉ C₁}) =
            ⟨unEmb y, hf_disj (unEmb y)
              (Finset.mem_image_of_mem unEmb (Finset.mem_attach f' y))⟩ :=
          Subtype.ext hy_eq.symm
        rw [hv_eq, hRound y]
        exact y.2
    refine ⟨f, hf_disj, hf'_eq, ?_⟩
    rw [hf'_eq, hLiftCard f hf_disj]

  
  have hSingEq : ∀ {m : ℕ} (inst₁ inst₂ : DecidableEq (Fin m)) (x : Fin m),
      @Pi.single (Fin m) (fun _ => ℝ) _ inst₁ x (1 : ℝ) =
        @Pi.single (Fin m) (fun _ => ℝ) _ inst₂ x (1 : ℝ) := by
    intro m inst₁ inst₂ x
    have hinst : inst₁ = inst₂ := Subsingleton.elim _ _
    subst hinst
    rfl
  have hMapV_ex : ∀ v : Fin K.n, ∃ q : Fin N',
      fc1tpzMapVOpt C₁ N₂ ι_surf v = some q ∧
      (∀ hv : v ∉ C₁, q = embOut ⟨v, hv⟩) ∧
      (∀ hv : v ∈ C₁, ∃ u : Fin N₂,
        q = vMap u ∧
        ι_surf (Pi.single u (1 : ℝ)) = Pi.single (C₁.equivFin ⟨v, hv⟩) (1 : ℝ)) := by
    intro v
    by_cases hv : v ∈ C₁
    · let p : Fin N₂ → Bool :=
        letI := Classical.propDecidable
        fun u => decide (ι_surf (Pi.single u 1) = Pi.single (C₁.equivFin ⟨v, hv⟩) 1)
      have hp_iff : ∀ u : Fin N₂,
          p u = true ↔
            ι_surf (Pi.single u (1 : ℝ)) = Pi.single (C₁.equivFin ⟨v, hv⟩) (1 : ℝ) := by
        intro u
        dsimp only [p]
        constructor
        · intro h
          have h' := @of_decide_eq_true _ (Classical.propDecidable _) h
          rwa [hSingEq _ (inferInstance : DecidableEq (Fin N₂)) u,
               hSingEq _ (inferInstance : DecidableEq (Fin C₁.card)) (C₁.equivFin ⟨v, hv⟩)] at h'
        · intro h
          refine @decide_eq_true _ (Classical.propDecidable _) ?_
          rwa [hSingEq _ (inferInstance : DecidableEq (Fin N₂)) u,
               hSingEq _ (inferInstance : DecidableEq (Fin C₁.card)) (C₁.equivFin ⟨v, hv⟩)]
      have hne_none : (List.finRange N₂).find? p ≠ none := by
        intro hnone
        obtain ⟨u₀, hu₀, _⟩ := hCorner (C₁.equivFin ⟨v, hv⟩)
        exact ((List.find?_eq_none.mp hnone) u₀ (List.mem_finRange u₀)) ((hp_iff u₀).mpr hu₀)
      cases hfd : (List.finRange N₂).find? p with
      | none => exact False.elim (hne_none hfd)
      | some u_v =>
        have hp : ι_surf (Pi.single u_v (1 : ℝ)) = Pi.single (C₁.equivFin ⟨v, hv⟩) (1 : ℝ) :=
          (hp_iff u_v).mp (List.find?_some hfd)
        refine ⟨vMap u_v, ?_, fun hnot => False.elim (hnot hv), fun _ => ⟨u_v, rfl, hp⟩⟩
        unfold fc1tpzMapVOpt
        rw [@dif_pos (v ∈ C₁) (Classical.propDecidable _) hv]
        change ((List.finRange N₂).find? p).map vMap = _
        rw [hfd]
        rfl
    · refine ⟨embOut ⟨v, hv⟩, ?_, fun _ => rfl, fun hin => False.elim (hv hin)⟩
      unfold fc1tpzMapVOpt
      rw [@dif_neg (v ∈ C₁) (Classical.propDecidable _) hv]

  let mapV : Fin K.n → Fin N' := fun v => Classical.choose (hMapV_ex v)
  have hMapV_opt : ∀ v : Fin K.n, fc1tpzMapVOpt C₁ N₂ ι_surf v = some (mapV v) :=
    fun v => (Classical.choose_spec (hMapV_ex v)).1
  have hMapV_out : ∀ (v : Fin K.n) (hv : v ∉ C₁), mapV v = embOut ⟨v, hv⟩ :=
    fun v => (Classical.choose_spec (hMapV_ex v)).2.1
  have hMapV_in : ∀ (v : Fin K.n) (hv : v ∈ C₁), ∃ u : Fin N₂,
      mapV v = vMap u ∧
      ι_surf (Pi.single u (1 : ℝ)) = Pi.single (C₁.equivFin ⟨v, hv⟩) (1 : ℝ) :=
    fun v => (Classical.choose_spec (hMapV_ex v)).2.2
  have hMapV_inj : Function.Injective mapV := by
    intro v₁ v₂ heq
    by_cases hv₁ : v₁ ∈ C₁ <;> by_cases hv₂ : v₂ ∈ C₁
    · obtain ⟨u₁, hu₁_eq, hu₁_ev⟩ := hMapV_in v₁ hv₁
      obtain ⟨u₂, hu₂_eq, hu₂_ev⟩ := hMapV_in v₂ hv₂
      have hu12 : u₁ = u₂ := hVMap_inj (hu₁_eq.symm.trans (heq.trans hu₂_eq))
      subst hu12
      have hpi := hu₁_ev.symm.trans hu₂_ev
      have hval := congrFun hpi (C₁.equivFin ⟨v₁, hv₁⟩)
      rw [Pi.single_eq_same] at hval
      have hi_eq : C₁.equivFin ⟨v₁, hv₁⟩ = C₁.equivFin ⟨v₂, hv₂⟩ := by
        by_contra hne
        rw [Pi.single_eq_of_ne hne] at hval
        exact one_ne_zero hval
      exact congrArg (·.1) (C₁.equivFin.injective hi_eq)
    · obtain ⟨u₁, hu₁_eq, _⟩ := hMapV_in v₁ hv₁
      have h₂ := hMapV_out v₂ hv₂
      exact False.elim (hEmbOut_ne_vMap ⟨v₂, hv₂⟩ u₁ (h₂.symm.trans (heq.symm.trans hu₁_eq)))
    · obtain ⟨u₂, hu₂_eq, _⟩ := hMapV_in v₂ hv₂
      have h₁ := hMapV_out v₁ hv₁
      exact False.elim (hEmbOut_ne_vMap ⟨v₁, hv₁⟩ u₂ (h₁.symm.trans (heq.trans hu₂_eq)))
    · have h₁ := hMapV_out v₁ hv₁
      have h₂ := hMapV_out v₂ hv₂
      exact congrArg (·.1) (hEmbOut_inj (h₁.symm.trans (heq.trans h₂)))

  let mapTet : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) →
      (Fin N' × Fin N' × Fin N' × Fin N') :=
    fun t => (mapV t.1, mapV t.2.1, mapV t.2.2.1, mapV t.2.2.2)
  have hMapTet_finset : ∀ t, zhTetFinset (mapTet t) = (zhTetFinset t).image mapV := by
    intro t
    ext y
    simp only [zhTetFinset, mapTet, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨t.1, Or.inl rfl, rfl⟩
      · exact ⟨t.2.1, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨t.2.2.1, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨t.2.2.2, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
    · rintro ⟨a, rfl | rfl | rfl | rfl, rfl⟩ <;> tauto

  
  let inC_of (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) : List (Fin C₁.card) :=
    letI := Classical.propDecidable
    (List.finRange C₁.card).filter (fun i =>
      decide ((C₁.equivFin.symm i).1 ∈ zhTetFinset t))
  let outC_of (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) : List {w : Fin K.n // w ∉ C₁} :=
    letI := Classical.propDecidable
    (List.finRange K.n).filterMap (fun w =>
      if hw : w ∈ zhTetFinset t ∧ w ∉ C₁ then some ⟨w, hw.2⟩ else none)

  have hMemInC : ∀ t i, i ∈ inC_of t ↔ vOf i ∈ zhTetFinset t := by
    intro t i
    dsimp only [inC_of]
    rw [List.mem_filter]
    exact ⟨fun h => @of_decide_eq_true _ (Classical.propDecidable _) h.2,
           fun h => ⟨List.mem_finRange i, @decide_eq_true _ (Classical.propDecidable _) h⟩⟩
  have hNodupInC : ∀ t, (inC_of t).Nodup :=
    fun t => (List.nodup_finRange C₁.card).filter _
  have hLenInC : ∀ t, (inC_of t).length = (zhTetFinset t ∩ C₁).card := by
    intro t
    rw [← List.toFinset_card_of_nodup (hNodupInC t)]
    let g : {v : Fin K.n // v ∈ zhTetFinset t ∩ C₁} → Fin C₁.card :=
      fun v => C₁.equivFin ⟨v.1, (Finset.mem_inter.mp v.2).2⟩
    have hg_inj : Function.Injective g := by
      intro v₁ v₂ h
      have hval : v₁.1 = v₂.1 := congrArg (·.1) (C₁.equivFin.injective h)
      exact Subtype.ext hval
    have hEq : (inC_of t).toFinset = (zhTetFinset t ∩ C₁).attach.image g := by
      ext i
      rw [List.mem_toFinset, hMemInC]
      constructor
      · intro hi
        have hmem_inter : vOf i ∈ zhTetFinset t ∩ C₁ := Finset.mem_inter.mpr ⟨hi, hVOf_mem i⟩
        refine Finset.mem_image.mpr ⟨⟨vOf i, hmem_inter⟩, Finset.mem_attach _ _, ?_⟩
        dsimp only [g, vOf]
        exact Equiv.apply_symm_apply _ i
      · intro hi
        rcases Finset.mem_image.mp hi with ⟨v, _, rfl⟩
        dsimp only [g, vOf]
        rw [Equiv.symm_apply_apply]
        exact (Finset.mem_inter.mp v.2).1
    rw [hEq, Finset.card_image_of_injective _ hg_inj, Finset.card_attach]

  have hMemOutC : ∀ t (x : {w : Fin K.n // w ∉ C₁}), x ∈ outC_of t ↔ x.1 ∈ zhTetFinset t := by
    intro t x
    dsimp only [outC_of]
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨w, _, hw_eq⟩
      by_cases hw : w ∈ zhTetFinset t ∧ w ∉ C₁
      · rw [@dif_pos _ (Classical.propDecidable _) hw] at hw_eq
        have hx : (⟨w, hw.2⟩ : {w : Fin K.n // w ∉ C₁}) = x := Option.some.inj hw_eq
        exact hx ▸ hw.1
      · rw [@dif_neg _ (Classical.propDecidable _) hw] at hw_eq
        cases hw_eq
    · intro hx
      refine ⟨x.1, List.mem_finRange x.1, ?_⟩
      have hw : x.1 ∈ zhTetFinset t ∧ x.1 ∉ C₁ := ⟨hx, x.2⟩
      rw [@dif_pos _ (Classical.propDecidable _) hw]
  have hNodupOutC : ∀ t, (outC_of t).Nodup := by
    intro t
    dsimp only [outC_of]
    refine (List.nodup_finRange K.n).filterMap ?_
    intro w₁ w₂ x hw₁ hw₂
    rw [Option.mem_def] at hw₁ hw₂
    have h₁ : w₁ = x.1 := by
      by_cases h : w₁ ∈ zhTetFinset t ∧ w₁ ∉ C₁
      · rw [@dif_pos _ (Classical.propDecidable _) h] at hw₁
        exact congrArg (·.1) (Option.some.inj hw₁)
      · rw [@dif_neg _ (Classical.propDecidable _) h] at hw₁
        cases hw₁
    have h₂ : w₂ = x.1 := by
      by_cases h : w₂ ∈ zhTetFinset t ∧ w₂ ∉ C₁
      · rw [@dif_pos _ (Classical.propDecidable _) h] at hw₂
        exact congrArg (·.1) (Option.some.inj hw₂)
      · rw [@dif_neg _ (Classical.propDecidable _) h] at hw₂
        cases hw₂
    exact h₁.trans h₂.symm
  have hLenOutC : ∀ t, (outC_of t).length = (zhTetFinset t \ C₁).card := by
    intro t
    rw [← List.toFinset_card_of_nodup (hNodupOutC t)]
    have hEq : (outC_of t).toFinset.image Subtype.val = zhTetFinset t \ C₁ := by
      ext w
      simp only [Finset.mem_image, List.mem_toFinset, hMemOutC, Finset.mem_sdiff]
      exact ⟨fun ⟨x, hx, hval⟩ => ⟨hval ▸ hx, hval ▸ x.2⟩,
             fun ⟨hw_tet, hw_out⟩ => ⟨⟨w, hw_out⟩, hw_tet, rfl⟩⟩
    rw [← hEq, Finset.card_image_of_injective _ Subtype.val_injective]
  have hLenSum4 : ∀ t ∈ K.tets, (inC_of t).length + (outC_of t).length = 4 := by
    intro t ht
    rw [hLenInC t, hLenOutC t, Finset.card_inter_add_card_sdiff, hK_card4 t ht]

  
  have hEmitCases : ∀ t : Fin K.n × Fin K.n × Fin K.n × Fin K.n,
      (inC_of t = [] ∧ fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t = [mapTet t]) ∨
      ((∃ i₀, inC_of t = [i₀]) ∧ fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t = [mapTet t]) ∨
      (∃ a b x_a x_b, inC_of t = [a, b] ∧ outC_of t = [x_a, x_b] ∧
        ∀ t' ∈ fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t,
          ∃ w₀ w₁ u₀ u₁, (w₀ = x_a ∨ w₀ = x_b) ∧ (w₁ = x_a ∨ w₁ = x_b) ∧
            t' = (embOut w₀, embOut w₁, vMap u₀, vMap u₁)) ∨
      (∃ i₀ i₁ i₂ w, inC_of t = [i₀, i₁, i₂] ∧ outC_of t = [w] ∧
        fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t =
          (letI := Classical.propDecidable
           match tris_ori.find? (fun σ =>
             decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C₁.card)))) with
           | some σ =>
               let posOri := zhTetHasOrientedFace t (vOf σ.1) (vOf σ.2.1) (vOf σ.2.2)
               (fc1tpPatchTris σ tris₂ ι_surf).map (fun τ =>
                 if posOri then (embOut w, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
                 else (embOut w, vMap τ.1, vMap τ.2.2, vMap τ.2.1))
           | none => [])) ∨
      fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t = [] := by
    intro t
    rcases h_in : inC_of t with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | ⟨i₃, tl_in⟩⟩⟩⟩
    · rcases h_out : outC_of t with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | tl_out⟩⟩⟩⟩
      · right; right; right; right; dsimp only [inC_of, outC_of] at h_in h_out; unfold fc1tpzEmitTet; dsimp only; rw [h_in, h_out]
      · right; right; right; right; dsimp only [inC_of, outC_of] at h_in h_out; unfold fc1tpzEmitTet; dsimp only; rw [h_in, h_out]
      · right; right; right; right; dsimp only [inC_of, outC_of] at h_in h_out; unfold fc1tpzEmitTet; dsimp only; rw [h_in, h_out]
      · right; right; right; right; dsimp only [inC_of, outC_of] at h_in h_out; unfold fc1tpzEmitTet; dsimp only; rw [h_in, h_out]
      · left
        refine ⟨rfl, ?_⟩
        dsimp only [inC_of, outC_of] at h_in h_out
        unfold fc1tpzEmitTet; dsimp only
        rw [h_in, h_out, hMapV_opt t.1, hMapV_opt t.2.1,
            hMapV_opt t.2.2.1, hMapV_opt t.2.2.2]
      · right; right; right; right; dsimp only [inC_of, outC_of] at h_in h_out; unfold fc1tpzEmitTet; dsimp only; rw [h_in, h_out]
    · rcases h_out : outC_of t with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | tl_out⟩⟩⟩
      · right; right; right; right; dsimp only [inC_of, outC_of] at h_in h_out; unfold fc1tpzEmitTet; dsimp only; rw [h_in, h_out]
      · right; right; right; right; dsimp only [inC_of, outC_of] at h_in h_out; unfold fc1tpzEmitTet; dsimp only; rw [h_in, h_out]
      · right; right; right; right; dsimp only [inC_of, outC_of] at h_in h_out; unfold fc1tpzEmitTet; dsimp only; rw [h_in, h_out]
      · right; left
        refine ⟨⟨i₀, rfl⟩, ?_⟩
        dsimp only [inC_of, outC_of] at h_in h_out
        unfold fc1tpzEmitTet; dsimp only
        rw [h_in, h_out, hMapV_opt t.1, hMapV_opt t.2.1,
            hMapV_opt t.2.2.1, hMapV_opt t.2.2.2]
      · right; right; right; right; dsimp only [inC_of, outC_of] at h_in h_out; unfold fc1tpzEmitTet; dsimp only; rw [h_in, h_out]
    · rcases h_out : outC_of t with _ | ⟨x_a, _ | ⟨x_b, _ | tl_out⟩⟩
      · right; right; right; right; dsimp only [inC_of, outC_of] at h_in h_out; unfold fc1tpzEmitTet; dsimp only; rw [h_in, h_out]
      · right; right; right; right; dsimp only [inC_of, outC_of] at h_in h_out; unfold fc1tpzEmitTet; dsimp only; rw [h_in, h_out]
      · right; right; left
        refine ⟨i₀, i₁, x_a, x_b, rfl, rfl, ?_⟩
        intro t' ht'
        dsimp only [inC_of, outC_of] at h_in h_out
        unfold fc1tpzEmitTet at ht'
        dsimp only at ht'
        rw [h_in, h_out] at ht'
        dsimp only at ht'
        rcases List.mem_map.mp ht' with ⟨k, _, rfl⟩
        refine ⟨_, _, _, _, ?_, ?_, rfl⟩
        · cases zhTetHasOrientedFace t x_b.1 (C₁.equivFin.symm i₀).1 (C₁.equivFin.symm i₁).1 <;> simp
        · cases zhTetHasOrientedFace t x_b.1 (C₁.equivFin.symm i₀).1 (C₁.equivFin.symm i₁).1 <;> simp
      · right; right; right; right; dsimp only [inC_of, outC_of] at h_in h_out; unfold fc1tpzEmitTet; dsimp only; rw [h_in, h_out]
    · rcases h_out : outC_of t with _ | ⟨w, _ | tl_out⟩
      · right; right; right; right; dsimp only [inC_of, outC_of] at h_in h_out; unfold fc1tpzEmitTet; dsimp only; rw [h_in, h_out]
      · right; right; right; left
        refine ⟨i₀, i₁, i₂, w, rfl, rfl, ?_⟩
        dsimp only [inC_of, outC_of] at h_in h_out
        unfold fc1tpzEmitTet; dsimp only
        rw [h_in, h_out]
        dsimp only
        cases (letI := Classical.propDecidable
          tris_ori.find? (fun σ =>
            decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C₁.card))))) <;> rfl
      · right; right; right; right; dsimp only [inC_of, outC_of] at h_in h_out; unfold fc1tpzEmitTet; dsimp only; rw [h_in, h_out]
    · right; right; right; right; dsimp only [inC_of] at h_in; unfold fc1tpzEmitTet; dsimp only; rw [h_in]

  
  have hFilterFlatMapLen : ∀ {α β : Type} (xs : List α) (g : α → List β)
      (p : α → Bool) (q : β → Bool),
      (∀ x ∈ xs, p x = true → ((g x).filter q).length = 1) →
      (∀ x ∈ xs, p x = false → ((g x).filter q).length = 0) →
      ((xs.flatMap g).filter q).length = (xs.filter p).length := by
    intro α β xs g p q
    induction xs with
    | nil => intros; simp
    | cons x tl ih =>
      intro h1 h0
      have hx_mem : x ∈ x :: tl := List.mem_cons_self
      have htl : ∀ y ∈ tl, y ∈ x :: tl := fun y hy => List.mem_cons_of_mem x hy
      rw [List.flatMap_cons, List.filter_append, List.length_append, List.filter_cons,
          ih (fun y hy => h1 y (htl y hy)) (fun y hy => h0 y (htl y hy))]
      cases hp : p x
      · rw [h0 x hx_mem hp]; simp
      · rw [h1 x hx_mem hp]; simp [Nat.add_comm]

  have hTetSetArm4 : ∀ (w : {x : Fin K.n // x ∉ C₁}) (b : Bool)
      {inst : Decidable (b = true)} (τ : CombTri N₂),
      zhTetFinset (@ite _ (b = true) inst
        (embOut w, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
        (embOut w, vMap τ.1, vMap τ.2.2, vMap τ.2.1)) =
        insert (embOut w) ((dTriFinset τ).image vMap) := by
    intro w b inst τ
    cases b
    · ext z
      simp only [Bool.false_eq_true, ↓reduceIte, zhTetFinset, dTriFinset,
        Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton]
      tauto
    · ext z
      simp only [↓reduceIte, zhTetFinset, dTriFinset,
        Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton]

  
  have hBackOut : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
      (t' : Fin N' × Fin N' × Fin N' × Fin N'),
      t' ∈ fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t →
      ∀ x : {w : Fin K.n // w ∉ C₁}, embOut x ∈ zhTetFinset t' → x.1 ∈ zhTetFinset t := by
    intro t t' ht' x hx
    rcases hEmitCases t with ⟨_, hEq⟩ | ⟨_, hEq⟩ | ⟨a, b, x_a, x_b, _, h_out, hMem3⟩ |
        ⟨i₀, i₁, i₂, w, _, h_out, hEq4⟩ | hNil
    · rw [hEq, List.mem_singleton] at ht'
      subst ht'
      rw [← hMapV_out x.1 x.2, hMapTet_finset, Finset.mem_image] at hx
      rcases hx with ⟨v, hv, hv_eq⟩
      exact hMapV_inj hv_eq ▸ hv
    · rw [hEq, List.mem_singleton] at ht'
      subst ht'
      rw [← hMapV_out x.1 x.2, hMapTet_finset, Finset.mem_image] at hx
      rcases hx with ⟨v, hv, hv_eq⟩
      exact hMapV_inj hv_eq ▸ hv
    · obtain ⟨w₀, w₁, u₀, u₁, hw₀, hw₁, rfl⟩ := hMem3 t' ht'
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx
      have hxa : x_a.1 ∈ zhTetFinset t := (hMemOutC t x_a).mp (by rw [h_out]; simp)
      have hxb : x_b.1 ∈ zhTetFinset t := (hMemOutC t x_b).mp (by rw [h_out]; simp)
      rcases hx with h0 | h1 | h2 | h3
      · have hxw : x = w₀ := hEmbOut_inj h0
        subst hxw
        rcases hw₀ with rfl | rfl <;> assumption
      · have hxw : x = w₁ := hEmbOut_inj h1
        subst hxw
        rcases hw₁ with rfl | rfl <;> assumption
      · exact False.elim (hEmbOut_ne_vMap x u₀ h2)
      · exact False.elim (hEmbOut_ne_vMap x u₁ h3)
    · rw [hEq4] at ht'
      dsimp only at ht'
      have hw_tet : w.1 ∈ zhTetFinset t := (hMemOutC t w).mp (by rw [h_out]; simp)
      cases hfd : (letI := Classical.propDecidable
        tris_ori.find? (fun σ =>
          decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C₁.card))))) with
      | none => rw [hfd] at ht'; cases ht'
      | some σ =>
        rw [hfd] at ht'
        rcases List.mem_map.mp ht' with ⟨τ, _, rfl⟩
        rw [hTetSetArm4 w (zhTetHasOrientedFace t (vOf σ.1) (vOf σ.2.1) (vOf σ.2.2)) τ] at hx
        rcases Finset.mem_insert.mp hx with h0 | hy_im
        · exact (hEmbOut_inj h0) ▸ hw_tet
        · rcases Finset.mem_image.mp hy_im with ⟨u, _, hu_eq⟩
          exact False.elim (hEmbOut_ne_vMap x u hu_eq.symm)
    · rw [hNil] at ht'; cases ht'

  have hOutRegime : ∀ (f : Finset (Fin K.n)) (hf3 : f.card = 3) (hf_disj : ∀ v ∈ f, v ∉ C₁),
      let f' := f.attach.image (fun v => embOut ⟨v.1, hf_disj v.1 v.2⟩)
      (tets'.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length =
        (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length ∧
      (∀ t'₁ ∈ tets', ∀ t'₂ ∈ tets', t'₁ ≠ t'₂ → ∀ a b c : Fin N',
        ({a, b, c} : Finset (Fin N')) = f' →
        ¬ (zhTetHasOrientedFace t'₁ a b c = true ∧ zhTetHasOrientedFace t'₂ a b c = true)) := by
    intro f hf3 hf_disj f'
    have hf'_mapV : f' = f.image mapV := by
      ext z
      simp only [f', Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, hv, hMapV_out v (hf_disj v hv)⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, hv, (hMapV_out v (hf_disj v hv)).symm⟩
    have hEmitOutSub : ∀ t ∈ K.tets, f ⊆ zhTetFinset t →
        fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t = [mapTet t] := by
      intro t ht hf_sub
      have hf_sdiff : f ⊆ zhTetFinset t \ C₁ :=
        fun v hv => Finset.mem_sdiff.mpr ⟨hf_sub hv, hf_disj v hv⟩
      have hout_ge3 : 3 ≤ (outC_of t).length := by
        rw [hLenOutC t, ← hf3]
        exact Finset.card_le_card hf_sdiff
      have hsum := hLenSum4 t ht
      have hin_le1 : (inC_of t).length ≤ 1 := by omega
      rcases h_in : inC_of t with _ | ⟨i₀, _ | tl_in⟩
      · rw [h_in] at hsum
        rcases h_out : outC_of t with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | tl_out⟩⟩⟩⟩
        · rw [h_out] at hsum; simp at hsum
        · rw [h_out] at hsum; simp at hsum
        · rw [h_out] at hsum; simp at hsum
        · rw [h_out] at hsum; simp at hsum
        · dsimp only [inC_of, outC_of] at h_in h_out
          unfold fc1tpzEmitTet; dsimp only
          rw [h_in, h_out, hMapV_opt t.1, hMapV_opt t.2.1, hMapV_opt t.2.2.1, hMapV_opt t.2.2.2]
        · rw [h_out] at hsum; simp at hsum
      · rw [h_in] at hsum
        rcases h_out : outC_of t with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | tl_out⟩⟩⟩
        · rw [h_out] at hsum; simp at hsum
        · rw [h_out] at hsum; simp at hsum
        · rw [h_out] at hsum; simp at hsum
        · dsimp only [inC_of, outC_of] at h_in h_out
          unfold fc1tpzEmitTet; dsimp only
          rw [h_in, h_out, hMapV_opt t.1, hMapV_opt t.2.1, hMapV_opt t.2.2.1, hMapV_opt t.2.2.2]
        · rw [h_out] at hsum; simp at hsum; omega
      · rw [h_in] at hin_le1; simp at hin_le1
    have hEmitOutNSub : ∀ t, ¬ (f ⊆ zhTetFinset t) →
        ∀ t' ∈ fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t, ¬ (f' ⊆ zhTetFinset t') := by
      intro t hnsub t' ht' hf'_sub
      apply hnsub
      intro v hv
      have hmem' : embOut ⟨v, hf_disj v hv⟩ ∈ f' :=
        Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩
      exact hBackOut t t' ht' ⟨v, hf_disj v hv⟩ (hf'_sub hmem')
    refine ⟨?_, ?_⟩
    · refine hFilterFlatMapLen K.tets (fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf)
        (fun t => decide (f ⊆ zhTetFinset t))
        (fun t' => decide (f' ⊆ zhTetFinset t')) ?_ ?_
      · intro t ht hdec
        have hf_sub : f ⊆ zhTetFinset t := of_decide_eq_true hdec
        rw [hEmitOutSub t ht hf_sub]
        have hf'_sub : f' ⊆ zhTetFinset (mapTet t) := by
          rw [hf'_mapV, hMapTet_finset]
          exact Finset.image_subset_image hf_sub
        simp [hf'_sub]
      · intro t _ hdec
        have hnsub : ¬ (f ⊆ zhTetFinset t) := fun hs => by
          rw [decide_eq_true hs] at hdec; cases hdec
        have hnil : ((fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t).filter
            (fun t' => decide (f' ⊆ zhTetFinset t'))) = [] := by
          rw [List.filter_eq_nil_iff]
          intro t' ht' hdec'
          exact hEmitOutNSub t hnsub t' ht' (of_decide_eq_true hdec')
        rw [hnil]; rfl
    · intro t'₁ ht'₁ t'₂ ht'₂ hne' a b c habc ⟨ho₁, ho₂⟩
      have hf'_sub₁ : f' ⊆ zhTetFinset t'₁ := habc ▸ hOriSub' t'₁ a b c ho₁
      have hf'_sub₂ : f' ⊆ zhTetFinset t'₂ := habc ▸ hOriSub' t'₂ a b c ho₂
      rcases List.mem_flatMap.mp ht'₁ with ⟨t₁, ht₁, ht'₁_em⟩
      rcases List.mem_flatMap.mp ht'₂ with ⟨t₂, ht₂, ht'₂_em⟩
      have hf_sub₁ : f ⊆ zhTetFinset t₁ := by
        by_contra hns
        exact hEmitOutNSub t₁ hns t'₁ ht'₁_em hf'_sub₁
      have hf_sub₂ : f ⊆ zhTetFinset t₂ := by
        by_contra hns
        exact hEmitOutNSub t₂ hns t'₂ ht'₂_em hf'_sub₂
      rw [hEmitOutSub t₁ ht₁ hf_sub₁, List.mem_singleton] at ht'₁_em
      rw [hEmitOutSub t₂ ht₂ hf_sub₂, List.mem_singleton] at ht'₂_em
      subst ht'₁_em; subst ht'₂_em
      have hne12 : t₁ ≠ t₂ := fun h => hne' (h ▸ rfl)
      have ha_mem : a ∈ f.image mapV := hf'_mapV ▸ habc ▸ by simp
      have hb_mem : b ∈ f.image mapV := hf'_mapV ▸ habc ▸ by simp
      have hc_mem : c ∈ f.image mapV := hf'_mapV ▸ habc ▸ by simp
      rcases Finset.mem_image.mp ha_mem with ⟨a₀, _, rfl⟩
      rcases Finset.mem_image.mp hb_mem with ⟨b₀, _, rfl⟩
      rcases Finset.mem_image.mp hc_mem with ⟨c₀, _, rfl⟩
      have hEvenMapV : ∀ x y z u v w : Fin K.n,
          zhEvenCycle3 (mapV x) (mapV y) (mapV z) (mapV u) (mapV v) (mapV w) =
            zhEvenCycle3 x y z u v w := by
        intro x y z u v w
        unfold zhEvenCycle3
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
        simp only [hMapV_inj.eq_iff]
      have hOriMapTet : ∀ t : Fin K.n × Fin K.n × Fin K.n × Fin K.n,
          zhTetHasOrientedFace (mapTet t) (mapV a₀) (mapV b₀) (mapV c₀) =
            zhTetHasOrientedFace t a₀ b₀ c₀ := by
        intro t
        unfold zhTetHasOrientedFace
        dsimp only [mapTet]
        rw [hEvenMapV, hEvenMapV, hEvenMapV, hEvenMapV]
      rw [hOriMapTet t₁] at ho₁
      rw [hOriMapTet t₂] at ho₂
      exact hK_orient t₁ ht₁ t₂ ht₂ hne12 a₀ b₀ c₀ ⟨ho₁, ho₂⟩

  
  have hTorusRegime : ∀ f' : Finset (Fin N'), f'.card = 3 → (f' ∩ C'₁).card = 3 →
      ((∃ t' ∈ tets', f' ⊆ zhTetFinset t') →
        (tets'.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2) ∧
      (∀ t'₁ ∈ tets', ∀ t'₂ ∈ tets', t'₁ ≠ t'₂ → ∀ a b c : Fin N',
        ({a, b, c} : Finset (Fin N')) = f' →
        ¬ (zhTetHasOrientedFace t'₁ a b c = true ∧ zhTetHasOrientedFace t'₂ a b c = true)) := by
    intro f' hf'3 hf'C
    have hf'_inter : f' ∩ C'₁ = f' :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hf'_sub_C'1 : f' ⊆ C'₁ := by
      rw [← hf'_inter]; exact Finset.inter_subset_right
    have hf'_ne : f'.Nonempty := Finset.card_pos.mp (by omega)
    have hArm4Extract : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
        (t' : Fin N' × Fin N' × Fin N' × Fin N'),
        t' ∈ fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t →
        f' ⊆ zhTetFinset t' →
        ∃ σ_t ∈ tris_ori, ∃ τ_t ∈ fc1tpPatchTris σ_t tris₂ ι_surf,
          f' = (dTriFinset τ_t).image vMap ∧
          ({vOf σ_t.1, vOf σ_t.2.1, vOf σ_t.2.2} : Finset (Fin K.n)) ⊆ zhTetFinset t := by
      intro t t' ht' hf'_sub
      rcases hEmitCases t with ⟨h_in0, hEq⟩ | ⟨⟨i₀, h_in1⟩, hEq⟩ |
          ⟨a, b, x_a, x_b, _, _, hMem3⟩ | ⟨i₀, i₁, i₂, w, h_in3, _, hEq4⟩ | hNil
      · exfalso
        rw [hEq, List.mem_singleton] at ht'
        subst ht'
        obtain ⟨y₀, hy₀⟩ := hf'_ne
        have hy₀_mem := hf'_sub hy₀
        rw [hMapTet_finset, Finset.mem_image] at hy₀_mem
        rcases hy₀_mem with ⟨v, hv_tet, rfl⟩
        by_cases hv : v ∈ C₁
        · have hi_mem : C₁.equivFin ⟨v, hv⟩ ∈ inC_of t := by
            rw [hMemInC]
            dsimp only [vOf]
            rw [Equiv.symm_apply_apply]
            exact hv_tet
          rw [h_in0] at hi_mem
          cases hi_mem
        · exact hEmbOut_not_C'1 ⟨v, hv⟩ (hMapV_out v hv ▸ hf'_sub_C'1 hy₀)
      · exfalso
        rw [hEq, List.mem_singleton] at ht'
        subst ht'
        have hf'_sub1 : f' ⊆ {mapV (vOf i₀)} := by
          intro y hy
          have hy_mem := hf'_sub hy
          rw [hMapTet_finset, Finset.mem_image] at hy_mem
          rcases hy_mem with ⟨v, hv_tet, rfl⟩
          by_cases hv : v ∈ C₁
          · have hi_mem : C₁.equivFin ⟨v, hv⟩ ∈ inC_of t := by
              rw [hMemInC]
              dsimp only [vOf]
              rw [Equiv.symm_apply_apply]
              exact hv_tet
            rw [h_in1, List.mem_singleton] at hi_mem
            have hv_eq : v = vOf i₀ := by
              dsimp only [vOf]
              rw [← hi_mem, Equiv.symm_apply_apply]
            rw [hv_eq]
            exact Finset.mem_singleton_self _
          · exact False.elim (hEmbOut_not_C'1 ⟨v, hv⟩ (hMapV_out v hv ▸ hf'_sub_C'1 hy))
        have hle1 : f'.card ≤ ({mapV (vOf i₀)} : Finset (Fin N')).card :=
          Finset.card_le_card hf'_sub1
        rw [Finset.card_singleton] at hle1
        omega
      · exfalso
        obtain ⟨w₀, w₁, u₀, u₁, _, _, rfl⟩ := hMem3 t' ht'
        have hf'_sub2 : f' ⊆ {vMap u₀, vMap u₁} := by
          intro y hy
          have hy_tet := hf'_sub hy
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy_tet ⊢
          rcases hy_tet with rfl | rfl | h2 | h3
          · exact False.elim (hEmbOut_not_C'1 w₀ (hf'_sub_C'1 hy))
          · exact False.elim (hEmbOut_not_C'1 w₁ (hf'_sub_C'1 hy))
          · exact Or.inl h2
          · exact Or.inr h3
        have hle2 : f'.card ≤ 2 :=
          (Finset.card_le_card hf'_sub2).trans Finset.card_le_two
        omega
      · rw [hEq4] at ht'
        have hTriple : (letI := Classical.propDecidable
            ({i₀, i₁, i₂} : Finset (Fin C₁.card))) = {i₀, i₁, i₂} := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        dsimp only at ht'
        cases hfd : (letI := Classical.propDecidable
          tris_ori.find? (fun σ =>
            decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C₁.card))))) with
        | none => rw [hfd] at ht'; cases ht'
        | some σ_t =>
          rw [hfd] at ht'
          dsimp only at ht'
          have hσ_mem : σ_t ∈ tris_ori := List.mem_of_find?_eq_some hfd
          have hfd_some := List.find?_some hfd
          have hσ_set : dTriFinset σ_t = {i₀, i₁, i₂} :=
            (@of_decide_eq_true _ (Classical.propDecidable _) hfd_some).trans hTriple
          rcases List.mem_map.mp ht' with ⟨τ_t, hτ_patch, rfl⟩
          have hf'_sub_τ : f' ⊆ (dTriFinset τ_t).image vMap := by
            intro y hy
            have hy_tet := hf'_sub hy
            rw [hTetSetArm4 w (zhTetHasOrientedFace t (vOf σ_t.1) (vOf σ_t.2.1) (vOf σ_t.2.2)) τ_t] at hy_tet
            rcases Finset.mem_insert.mp hy_tet with rfl | hy_im
            · exact False.elim (hEmbOut_not_C'1 w (hf'_sub_C'1 hy))
            · exact hy_im
          have hcard_le3 : ((dTriFinset τ_t).image vMap).card ≤ 3 :=
            Finset.card_image_le.trans Finset.card_le_three
          have hf'_eq : f' = (dTriFinset τ_t).image vMap :=
            Finset.eq_of_subset_of_card_le hf'_sub_τ (by omega)
          refine ⟨σ_t, hσ_mem, τ_t, hτ_patch, hf'_eq, ?_⟩
          intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          have hj_in : ∃ j : Fin C₁.card, j ∈ dTriFinset σ_t ∧ v = vOf j := by
            rcases hv with rfl | rfl | rfl
            · exact ⟨σ_t.1, by simp [dTriFinset], rfl⟩
            · exact ⟨σ_t.2.1, by simp [dTriFinset], rfl⟩
            · exact ⟨σ_t.2.2, by simp [dTriFinset], rfl⟩
          rcases hj_in with ⟨j, hj_set, rfl⟩
          rw [← hMemInC t j, h_in3]
          rw [hσ_set] at hj_set
          simpa only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
            List.not_mem_nil, or_false] using hj_set
      · rw [hNil] at ht'; cases ht'

    have hRealized : (∃ t'₀ ∈ tets', f' ⊆ zhTetFinset t'₀) →
        ∃ (τ : CombTri N₂) (w_pos w_neg : {x : Fin K.n // x ∉ C₁}),
          τ ∈ tris₂ ∧
          (tets'.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2 ∧
          ∀ t' ∈ tets', f' ⊆ zhTetFinset t' →
            t' = (embOut w_pos, vMap τ.1, vMap τ.2.1, vMap τ.2.2) ∨
            t' = (embOut w_neg, vMap τ.1, vMap τ.2.2, vMap τ.2.1) := by
      rintro ⟨t'₀, ht'₀, hf'_sub₀⟩
      rcases List.mem_flatMap.mp ht'₀ with ⟨t₀_K, _, ht'₀_em⟩
      obtain ⟨σ, hσ, τ, hτ_patch, hf'_eq, _⟩ := hArm4Extract t₀_K t'₀ ht'₀_em hf'_sub₀
      have hτ_mem : τ ∈ tris₂ := (List.mem_filter.mp hτ_patch).1
      have hTauUniq : ∀ τ' ∈ tris₂, (dTriFinset τ').image vMap = f' → τ' = τ := by
        intro τ' hτ' hEq'
        have hSetEq : dTriFinset τ' = dTriFinset τ :=
          Finset.image_injective hVMap_inj (hEq'.trans hf'_eq)
        exact (List.nodup_map_iff_inj_on hOri2_nodup).mp hNodup2 τ' hτ' τ hτ_mem hSetEq
      have hSigUniq : ∀ σ' ∈ tris_ori, τ ∈ fc1tpPatchTris σ' tris₂ ι_surf → σ' = σ := by
        intro σ' hσ' hτ_σ'
        exact (hPatchUniq τ hτ_mem).unique ⟨hσ', hτ_σ'⟩ ⟨hσ, hτ_patch⟩
      let f_σ : Finset (Fin K.n) := {vOf σ.1, vOf σ.2.1, vOf σ.2.2}
      obtain ⟨t_pos, ht_pos, t_neg, ht_neg, ht_pn_ne, hf_pos, hf_neg, hori_pos⟩ := hCollar σ hσ
      have hori_neg : zhTetHasOrientedFace t_neg (vOf σ.1) (vOf σ.2.1) (vOf σ.2.2) = false := by
        rw [Bool.eq_false_iff]
        intro hori_n
        exact hK_orient t_pos ht_pos t_neg ht_neg ht_pn_ne _ _ _ ⟨hori_pos, hori_n⟩
      obtain ⟨hσ12, hσ23, hσ31⟩ := hOri1_dist σ hσ
      have hf_σ_card3 : f_σ.card = 3 := by
        have hne12 : vOf σ.1 ≠ vOf σ.2.1 := fun h => hσ12 (hVOf_inj h)
        have hne23 : vOf σ.2.1 ≠ vOf σ.2.2 := fun h => hσ23 (hVOf_inj h)
        have hne13 : vOf σ.1 ≠ vOf σ.2.2 := fun h => hσ31 (hVOf_inj h).symm
        have hnot1 : vOf σ.1 ∉ ({vOf σ.2.1, vOf σ.2.2} : Finset (Fin K.n)) := by
          simp [hne12, hne13]
        dsimp only [f_σ]
        rw [Finset.card_insert_of_notMem hnot1, Finset.card_pair hne23]
      have hf_σ_sub_C1 : f_σ ⊆ C₁ := by
        intro v hv
        simp only [f_σ, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> exact hVOf_mem _
      have hKTetOnlyTwo : ∀ t ∈ K.tets, f_σ ⊆ zhTetFinset t → t = t_pos ∨ t = t_neg := by
        let L_K := K.tets.filter (fun t => decide (f_σ ⊆ zhTetFinset t))
        have hLK_nodup : L_K.Nodup := hK_nodup.filter _
        have hLK_len : L_K.length = 1 ∨ L_K.length = 2 :=
          hK_mult f_σ hf_σ_card3 ⟨t_pos, ht_pos, hf_pos⟩
        have hLK_card_le : L_K.toFinset.card ≤ 2 := by
          rw [List.toFinset_card_of_nodup hLK_nodup]
          omega
        have hPairSub : ({t_pos, t_neg} : Finset _) ⊆ L_K.toFinset := by
          intro x hx
          rw [List.mem_toFinset]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact List.mem_filter.mpr ⟨ht_pos, decide_eq_true hf_pos⟩
          · exact List.mem_filter.mpr ⟨ht_neg, decide_eq_true hf_neg⟩
        have hPairEq : ({t_pos, t_neg} : Finset _) = L_K.toFinset :=
          Finset.eq_of_subset_of_card_le hPairSub
            (hLK_card_le.trans (Finset.card_pair ht_pn_ne).symm.le)
        intro t ht hf_t
        have ht_mem : t ∈ L_K.toFinset :=
          List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht, decide_eq_true hf_t⟩)
        rw [← hPairEq] at ht_mem
        simpa only [Finset.mem_insert, Finset.mem_singleton] using ht_mem

      have hCollarEval : ∀ t ∈ K.tets, f_σ ⊆ zhTetFinset t →
          ∃ w_t : {x : Fin K.n // x ∉ C₁},
            ((fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t).filter
              (fun t' => decide (f' ⊆ zhTetFinset t'))) =
            [if zhTetHasOrientedFace t (vOf σ.1) (vOf σ.2.1) (vOf σ.2.2) then
               (embOut w_t, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
             else
               (embOut w_t, vMap τ.1, vMap τ.2.2, vMap τ.2.1)] := by
        intro t ht hf_t
        have hf_inter : f_σ ⊆ zhTetFinset t ∩ C₁ :=
          fun v hv => Finset.mem_inter.mpr ⟨hf_t hv, hf_σ_sub_C1 hv⟩
        have hge3 : 3 ≤ (zhTetFinset t ∩ C₁).card :=
          hf_σ_card3 ▸ Finset.card_le_card hf_inter
        have hlt4 : (zhTetFinset t ∩ C₁).card < 4 := by
          by_contra hge4
          have heq_all : zhTetFinset t ∩ C₁ = zhTetFinset t :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left
              (by rw [hK_card4 t ht]; omega)
          apply hNoSubC1 t ht
          rw [← heq_all]
          exact Finset.inter_subset_right
        have hcard_in3 : (zhTetFinset t ∩ C₁).card = 3 := by omega
        have hinter_eq : zhTetFinset t ∩ C₁ = f_σ :=
          (Finset.eq_of_subset_of_card_le hf_inter (by omega)).symm
        have hlen_in3 : (inC_of t).length = 3 := (hLenInC t).trans hcard_in3
        have hlen_out1 : (outC_of t).length = 1 := by
          have hs := hLenSum4 t ht; omega
        rcases h_in : inC_of t with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | tl_in⟩⟩⟩
        · rw [h_in] at hlen_in3; simp at hlen_in3
        · rw [h_in] at hlen_in3; simp at hlen_in3
        · rw [h_in] at hlen_in3; simp at hlen_in3
        · rcases h_out : outC_of t with _ | ⟨w_t, _ | tl_out⟩
          · rw [h_out] at hlen_out1; simp at hlen_out1
          · refine ⟨w_t, ?_⟩
            have hset_σ : dTriFinset σ = {i₀, i₁, i₂} := by
              ext j
              have hj_iff : j ∈ ({i₀, i₁, i₂} : Finset _) ↔ j ∈ inC_of t := by
                rw [h_in]
                simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
                  List.not_mem_nil, or_false]
              rw [hj_iff, hMemInC t j]
              have hv_iff : vOf j ∈ zhTetFinset t ↔ vOf j ∈ zhTetFinset t ∩ C₁ :=
                ⟨fun h => Finset.mem_inter.mpr ⟨h, hVOf_mem j⟩,
                 fun h => (Finset.mem_inter.mp h).1⟩
              rw [hv_iff, hinter_eq]
              simp only [dTriFinset, f_σ, Finset.mem_insert, Finset.mem_singleton, hVOf_inj.eq_iff]
            let q_ori : CombTri C₁.card → Bool :=
              letI := Classical.propDecidable
              fun σ' => decide (dTriFinset σ' = ({i₀, i₁, i₂} : Finset (Fin C₁.card)))
            have hTriple : (letI := Classical.propDecidable
                ({i₀, i₁, i₂} : Finset (Fin C₁.card))) = {i₀, i₁, i₂} := by
              ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            have hq_iff : ∀ σ' : CombTri C₁.card,
                q_ori σ' = true ↔ dTriFinset σ' = {i₀, i₁, i₂} := by
              intro σ'
              dsimp only [q_ori]
              exact ⟨fun h => (@of_decide_eq_true _ (Classical.propDecidable _) h).trans hTriple,
                     fun h => @decide_eq_true _ (Classical.propDecidable _) (h.trans hTriple.symm)⟩
            have hfd_eq : tris_ori.find? q_ori = some σ := by
              cases hfd : tris_ori.find? q_ori with
              | none =>
                exfalso
                exact ((List.find?_eq_none.mp hfd) σ hσ) ((hq_iff σ).mpr hset_σ)
              | some σ' =>
                have hσ'_mem : σ' ∈ tris_ori := List.mem_of_find?_eq_some hfd
                have hσ'_set : dTriFinset σ' = {i₀, i₁, i₂} :=
                  (hq_iff σ').mp (List.find?_some hfd)
                have hinj := (List.nodup_map_iff_inj_on hOri1_nodup).mp hNodup1
                exact congrArg some (hinj σ' hσ'_mem σ hσ (hσ'_set.trans hset_σ.symm))
            let b_t := zhTetHasOrientedFace t (vOf σ.1) (vOf σ.2.1) (vOf σ.2.2)
            let emitOf : CombTri N₂ → (Fin N' × Fin N' × Fin N' × Fin N') :=
              fun τ' =>
                if b_t then (embOut w_t, vMap τ'.1, vMap τ'.2.1, vMap τ'.2.2)
                else (embOut w_t, vMap τ'.1, vMap τ'.2.2, vMap τ'.2.1)
            have hEmit_t : fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t =
                (fc1tpPatchTris σ tris₂ ι_surf).map emitOf := by
              dsimp only [inC_of, outC_of] at h_in h_out
              unfold fc1tpzEmitTet
              dsimp only
              rw [h_in, h_out]
              dsimp only
              have hfd_eq' : (letI := Classical.propDecidable
                  tris_ori.find? (fun σ' =>
                    decide (dTriFinset σ' = ({i₀, i₁, i₂} : Finset (Fin C₁.card))))) = some σ :=
                hfd_eq
              rw [hfd_eq']
              dsimp only
              refine List.map_congr_left (fun τ' _ => ?_)
              dsimp only [emitOf, b_t, vOf, embOut, vMap]
              by_cases hb : zhTetHasOrientedFace t (C₁.equivFin.symm σ.1).1
                (C₁.equivFin.symm σ.2.1).1 (C₁.equivFin.symm σ.2.2).1 = true
              · rw [@if_pos _ (Classical.propDecidable _) hb, if_pos hb]
              · rw [@if_neg _ (Classical.propDecidable _) hb, if_neg hb]
            rw [hEmit_t, List.filter_map]
            have hFilterPatch : (fc1tpPatchTris σ tris₂ ι_surf).filter
                ((fun t' => decide (f' ⊆ zhTetFinset t')) ∘ emitOf) =
                (fc1tpPatchTris σ tris₂ ι_surf).filter (fun τ' => decide (τ' = τ)) := by
              refine List.filter_congr ?_
              intro τ' hτ'_p
              have hτ'_mem : τ' ∈ tris₂ := (List.mem_filter.mp hτ'_p).1
              rw [Function.comp_apply, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
              constructor
              · intro hsub
                rw [hTetSetArm4 w_t b_t τ'] at hsub
                have hf'_sub_τ' : f' ⊆ (dTriFinset τ').image vMap := by
                  intro y hy
                  rcases Finset.mem_insert.mp (hsub hy) with rfl | hy_im
                  · exact False.elim (hEmbOut_not_C'1 w_t (hf'_sub_C'1 hy))
                  · exact hy_im
                have hcard_le3 : ((dTriFinset τ').image vMap).card ≤ 3 :=
                  Finset.card_image_le.trans Finset.card_le_three
                have hEq' : f' = (dTriFinset τ').image vMap :=
                  Finset.eq_of_subset_of_card_le hf'_sub_τ' (by omega)
                exact hTauUniq τ' hτ'_mem hEq'.symm
              · intro hEq_τ
                rw [hEq_τ, hTetSetArm4 w_t b_t τ, ← hf'_eq]
                exact Finset.subset_insert _ _
            have hNodupFilterSing : ∀ (L : List (CombTri N₂)), L.Nodup → τ ∈ L →
                L.filter (fun τ' => decide (τ' = τ)) = [τ] := by
              intro L
              induction L with
              | nil => intro _ h; cases h
              | cons y tl ih =>
                intro hnd hmem
                obtain ⟨hy_not, hnd_tl⟩ := List.nodup_cons.mp hnd
                rcases List.mem_cons.mp hmem with rfl | htl_mem
                · simp only [List.filter_cons, decide_true, ↓reduceIte]
                  have htl_nil : tl.filter (fun τ' => decide (τ' = τ)) = [] := by
                    rw [List.filter_eq_nil_iff]
                    intro z hz hdec
                    exact hy_not ((of_decide_eq_true hdec) ▸ hz)
                  rw [htl_nil]
                · have hne : y ≠ τ := fun heq => hy_not (heq ▸ htl_mem)
                  rw [List.filter_cons_of_neg (by simp [hne]), ih hnd_tl htl_mem]
            have hPatchNodup : (fc1tpPatchTris σ tris₂ ι_surf).Nodup := by
              unfold fc1tpPatchTris
              exact hOri2_nodup.filter _
            rw [hFilterPatch, hNodupFilterSing _ hPatchNodup hτ_patch]
            rfl
          · rw [h_out] at hlen_out1; simp at hlen_out1
        · rw [h_in] at hlen_in3; simp at hlen_in3

      obtain ⟨w_pos, hFil_pos⟩ := hCollarEval t_pos ht_pos hf_pos
      obtain ⟨w_neg, hFil_neg⟩ := hCollarEval t_neg ht_neg hf_neg
      change _ = [if zhTetHasOrientedFace t_pos (vOf σ.1) (vOf σ.2.1) (vOf σ.2.2) then _ else _] at hFil_pos
      change _ = [if zhTetHasOrientedFace t_neg (vOf σ.1) (vOf σ.2.1) (vOf σ.2.2) then _ else _] at hFil_neg
      rw [hori_pos] at hFil_pos
      rw [hori_neg] at hFil_neg
      simp only [↓reduceIte, Bool.false_eq_true] at hFil_pos hFil_neg
      have hFilOther : ∀ t ∈ K.tets, t ≠ t_pos → t ≠ t_neg →
          ((fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t).filter
            (fun t' => decide (f' ⊆ zhTetFinset t'))) = [] := by
        intro t ht hne_p hne_n
        rw [List.filter_eq_nil_iff]
        intro t' ht' hdec
        obtain ⟨σ_t, hσ_t, τ_t, hτ_t, hf'_t, hf_σ_t⟩ :=
          hArm4Extract t t' ht' (of_decide_eq_true hdec)
        have hτ_t_mem : τ_t ∈ tris₂ := (List.mem_filter.mp hτ_t).1
        have hτ_eq : τ_t = τ := hTauUniq τ_t hτ_t_mem hf'_t.symm
        subst hτ_eq
        have hσ_eq : σ_t = σ := hSigUniq σ_t hσ_t hτ_t
        subst hσ_eq
        rcases hKTetOnlyTwo t ht hf_σ_t with rfl | rfl
        · exact hne_p rfl
        · exact hne_n rfl

      refine ⟨τ, w_pos, w_neg, hτ_mem, ?_, ?_⟩
      · have hLenEq := hFilterFlatMapLen K.tets (fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf)
            (fun t => decide (t = t_pos ∨ t = t_neg))
            (fun t' => decide (f' ⊆ zhTetFinset t'))
            (fun t ht hdec => by
              rcases of_decide_eq_true hdec with rfl | rfl
              · rw [hFil_pos]; rfl
              · rw [hFil_neg]; rfl)
            (fun t ht hdec => by
              have hnot : ¬ (t = t_pos ∨ t = t_neg) := fun h => by
                rw [decide_eq_true h] at hdec; cases hdec
              rw [hFilOther t ht (fun h => hnot (Or.inl h)) (fun h => hnot (Or.inr h))]
              rfl)
        dsimp only [tets']
        rw [hLenEq]
        let L₂ := K.tets.filter (fun t => decide (t = t_pos ∨ t = t_neg))
        change L₂.length = 2
        rw [← List.toFinset_card_of_nodup (hK_nodup.filter _)]
        have hL2Set : L₂.toFinset = {t_pos, t_neg} := by
          ext t
          simp only [L₂, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
            Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => by
            rcases h with rfl | rfl
            · exact ⟨ht_pos, Or.inl rfl⟩
            · exact ⟨ht_neg, Or.inr rfl⟩⟩
        rw [hL2Set, Finset.card_pair ht_pn_ne]
      · intro t' ht' hf'_sub
        rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
        have hmem_fil : t' ∈ (fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t).filter
            (fun q => decide (f' ⊆ zhTetFinset q)) :=
          List.mem_filter.mpr ⟨ht'_em, decide_eq_true hf'_sub⟩
        by_cases htp : t = t_pos
        · subst htp
          rw [hFil_pos, List.mem_singleton] at hmem_fil
          exact Or.inl hmem_fil
        · by_cases htn : t = t_neg
          · subst htn
            rw [hFil_neg, List.mem_singleton] at hmem_fil
            exact Or.inr hmem_fil
          · rw [hFilOther t ht htp htn] at hmem_fil
            cases hmem_fil

    refine ⟨fun hEx => ?_, ?_⟩
    · obtain ⟨_, _, _, _, hlen2, _⟩ := hRealized hEx
      exact hlen2
    · intro t'₁ ht'₁ t'₂ ht'₂ hne' a b c habc ⟨ho₁, ho₂⟩
      have hf'_sub₁ : f' ⊆ zhTetFinset t'₁ := habc ▸ hOriSub' t'₁ a b c ho₁
      have hf'_sub₂ : f' ⊆ zhTetFinset t'₂ := habc ▸ hOriSub' t'₂ a b c ho₂
      obtain ⟨τ, w_pos, w_neg, hτ_mem, _, hCases⟩ := hRealized ⟨t'₁, ht'₁, hf'_sub₁⟩
      have hc₁ := hCases t'₁ ht'₁ hf'_sub₁
      have hc₂ := hCases t'₂ ht'₂ hf'_sub₂
      let t'_pos := (embOut w_pos, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
      let t'_neg := (embOut w_neg, vMap τ.1, vMap τ.2.2, vMap τ.2.1)
      have hBoth : zhTetHasOrientedFace t'_pos a b c = true ∧
          zhTetHasOrientedFace t'_neg a b c = true := by
        rcases hc₁ with h1 | h1 <;> rcases hc₂ with h2 | h2
        · exact False.elim (hne' (h1.trans h2.symm))
        · rw [h1] at ho₁; rw [h2] at ho₂; exact ⟨ho₁, ho₂⟩
        · rw [h2] at ho₂; rw [h1] at ho₁; exact ⟨ho₂, ho₁⟩
        · exact False.elim (hne' (h1.trans h2.symm))
      have hSlot0Red : ∀ (x₀ u₀ u₁ u₂ : Fin N'),
          x₀ ∉ ({a, b, c} : Finset (Fin N')) →
          zhTetHasOrientedFace (x₀, u₀, u₁, u₂) a b c = true →
          zhEvenCycle3 u₀ u₁ u₂ a b c = true := by
        intro x₀ u₀ u₁ u₂ hx₀ ho
        have ho' : zhEvenCycle3 u₀ u₁ u₂ a b c = true ∨
            zhEvenCycle3 x₀ u₂ u₁ a b c = true ∨
            zhEvenCycle3 x₀ u₀ u₂ a b c = true ∨
            zhEvenCycle3 x₀ u₁ u₀ a b c = true := by
          simpa only [zhTetHasOrientedFace, Bool.or_eq_true, or_assoc] using ho
        rcases ho' with h0 | h1 | h2 | h3
        · exact h0
        · exfalso; apply hx₀; rw [hEvenSet _ _ _ a b c h1]; simp
        · exfalso; apply hx₀; rw [hEvenSet _ _ _ a b c h2]; simp
        · exfalso; apply hx₀; rw [hEvenSet _ _ _ a b c h3]; simp
      have hw_pos_not : embOut w_pos ∉ ({a, b, c} : Finset (Fin N')) := by
        rw [habc]
        exact fun hm => hEmbOut_not_C'1 w_pos (hf'_sub_C'1 hm)
      have hw_neg_not : embOut w_neg ∉ ({a, b, c} : Finset (Fin N')) := by
        rw [habc]
        exact fun hm => hEmbOut_not_C'1 w_neg (hf'_sub_C'1 hm)
      have hEv_pos := hSlot0Red (embOut w_pos) (vMap τ.1) (vMap τ.2.1) (vMap τ.2.2) hw_pos_not hBoth.1
      have hEv_neg := hSlot0Red (embOut w_neg) (vMap τ.1) (vMap τ.2.2) (vMap τ.2.1) hw_neg_not hBoth.2
      obtain ⟨hd12, hd23, hd31⟩ := hOri2_dist τ hτ_mem
      have hU12 : vMap τ.1 ≠ vMap τ.2.1 := fun h => hd12 (hVMap_inj h)
      have hU23 : vMap τ.2.1 ≠ vMap τ.2.2 := fun h => hd23 (hVMap_inj h)
      have hU31 : vMap τ.2.2 ≠ vMap τ.1 := fun h => hd31 (hVMap_inj h)
      unfold zhEvenCycle3 at hEv_pos hEv_neg
      rcases of_decide_eq_true hEv_pos with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        rcases of_decide_eq_true hEv_neg with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exact hU23 e2
      · exact hU31 e1.symm
      · exact hU12 e2.symm
      · exact hU12 e1.symm
      · exact hU23 e1
      · exact hU31 e2
      · exact hU31 e1
      · exact hU12 e3.symm
      · exact hU23 e1.symm

  
  refine ⟨?_, hTorusRegime, ?_⟩
  · intro f' hf'3 h0
    obtain ⟨f, hf_disj, hf'_eq, hcard_eq⟩ := hPullbackOut f' h0
    have hf3 : f.card = 3 := hcard_eq.trans hf'3
    obtain ⟨hLenEq, hOriOut⟩ := hOutRegime f hf3 hf_disj
    dsimp only [tets'] at hLenEq hOriOut
    rw [← hf'_eq] at hLenEq hOriOut
    refine ⟨fun ⟨t', ht', hf'_sub⟩ => ?_, hOriOut⟩
    have hmem' : t' ∈ (K.tets.flatMap (fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf)).filter
        (fun q => decide (f' ⊆ zhTetFinset q)) :=
      List.mem_filter.mpr ⟨ht', decide_eq_true hf'_sub⟩
    have hpos' : 0 < ((K.tets.flatMap (fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf)).filter
        (fun q => decide (f' ⊆ zhTetFinset q))).length :=
      List.length_pos_of_mem hmem'
    have hposK : 0 < (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length :=
      hLenEq ▸ hpos'
    have hExK : ∃ t ∈ K.tets, f ⊆ zhTetFinset t := by
      cases hL : K.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
      | nil => rw [hL] at hposK; simp at hposK
      | cons t tl =>
        have hm : t ∈ K.tets.filter (fun q => decide (f ⊆ zhTetFinset q)) := by
          rw [hL]; exact List.mem_cons_self
        rcases List.mem_filter.mp hm with ⟨ht, hsub⟩
        exact ⟨t, ht, of_decide_eq_true hsub⟩
    rw [hLenEq]
    exact hK_mult f hf3 hExK
  · intro f' h0
    constructor
    · rintro ⟨hf'3, hlen1'⟩
      obtain ⟨f, hf_disj, hf'_eq, hcard_eq⟩ := hPullbackOut f' h0
      have hf3 : f.card = 3 := hcard_eq.trans hf'3
      obtain ⟨hLenEq, _⟩ := hOutRegime f hf3 hf_disj
      dsimp only [tets'] at hLenEq
      rw [← hf'_eq] at hLenEq
      exact ⟨f, hf_disj, ⟨hf3, hLenEq.symm.trans hlen1'⟩, hf'_eq⟩
    · rintro ⟨f, hf_disj, ⟨hf3, hlen1⟩, hf'_eq⟩
      have hf'3 : f'.card = 3 := by
        rw [hf'_eq, hLiftCard f hf_disj, hf3]
      obtain ⟨hLenEq, _⟩ := hOutRegime f hf3 hf_disj
      dsimp only [tets'] at hLenEq
      rw [← hf'_eq] at hLenEq
      exact ⟨hf'3, hLenEq.trans hlen1⟩


theorem fc1tpzb_type12_faces_mult_and_orient : ∀ (W₁₁ : ZHCombMan3)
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
       ∀ f' : Finset (Fin K'.n), f'.card = 3 → (f' ∩ C'₁).card = 1 →
         ((∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') →
           (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2) ∧
         (∀ t'₁ ∈ K'.tets, ∀ t'₂ ∈ K'.tets, t'₁ ≠ t'₂ → ∀ a b c : Fin K'.n,
           ({a, b, c} : Finset (Fin K'.n)) = f' →
           ¬ (zhTetHasOrientedFace t'₁ a b c = true ∧ zhTetHasOrientedFace t'₂ a b c = true))) :=
by
  intro W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop C₁ tris_ori N₂ tris₂ ι_surf
    hState hSel hRef _hPatch
  let N_out : ℕ := fc1tpzNOut C₁
  let emb_out : {w : Fin K.n // w ∉ C₁} → Fin (N_out + N₂) := fc1tpzEmbOut C₁ N₂
  let vMap : Fin N₂ → Fin (N_out + N₂) := fc1tpzVMap C₁ N₂
  let C'₁ : Finset (Fin (N_out + N₂)) := Finset.univ.image vMap
  let tets' : List (Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂)) :=
    K.tets.flatMap (fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf)
  let vOf : Fin C₁.card → Fin K.n := fun i => (C₁.equivFin.symm i).1
  change ∀ f' : Finset (Fin (N_out + N₂)), f'.card = 3 → (f' ∩ C'₁).card = 1 →
    ((∃ t' ∈ tets', f' ⊆ zhTetFinset t') →
      (tets'.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2) ∧
    (∀ t'₁ ∈ tets', ∀ t'₂ ∈ tets', t'₁ ≠ t'₂ → ∀ a b c : Fin (N_out + N₂),
      ({a, b, c} : Finset (Fin (N_out + N₂))) = f' →
      ¬ (zhTetHasOrientedFace t'₁ a b c = true ∧ zhTetHasOrientedFace t'₂ a b c = true))

  
  have hPiSingleCl : ∀ {m : ℕ} (i : Fin m) (r : ℝ),
      @Pi.single (Fin m) (fun _ => ℝ) _ (fun x y => Classical.propDecidable (x = y)) i r =
        Pi.single i r := by
    intro m i r; congr; exact Subsingleton.elim _ _
  have hInsertCl : ∀ {m : ℕ} (x : Fin m) (s : Finset (Fin m)),
      @insert (Fin m) (Finset (Fin m))
        (@Finset.instInsert (Fin m) (fun u v => Classical.propDecidable (u = v))) x s =
        insert x s := by
    intro m x s; congr; exact Subsingleton.elim _ _

  
  have hInj_emb : Function.Injective emb_out := by
    intro x y hxy
    have h1 := Fin.castAdd_injective N_out N₂ hxy
    have h2 := (fc1tpzOutFinset C₁).equivFin.injective h1
    have hval : x.1 = y.1 := congrArg (fun z : {w : Fin K.n // w ∈ fc1tpzOutFinset C₁} => z.1) h2
    exact Subtype.ext hval
  have hInj_vMap : Function.Injective vMap :=
    Fin.natAdd_injective N₂ N_out
  have hInj_vOf : Function.Injective vOf := by
    intro i j hij
    exact C₁.equivFin.symm.injective (Subtype.ext hij)
  have hvOf_mem : ∀ i : Fin C₁.card, vOf i ∈ C₁ :=
    fun i => (C₁.equivFin.symm i).2
  have hEmb_lt : ∀ x : {w : Fin K.n // w ∉ C₁}, (emb_out x).val < N_out :=
    fun x => Fin.castAdd_lt N₂ _
  have hvMap_ge : ∀ z : Fin N₂, N_out ≤ (vMap z).val := by
    intro z
    change N_out ≤ (Fin.natAdd N_out z).val
    rw [Fin.val_natAdd]
    omega
  have hEmb_ne_vMap : ∀ (x : {w : Fin K.n // w ∉ C₁}) (z : Fin N₂), emb_out x ≠ vMap z := by
    intro x z heq
    have h1 := hEmb_lt x
    have h2 := hvMap_ge z
    rw [heq] at h1
    omega
  have hOutLift : ∀ q : Fin (N_out + N₂), q ∉ C'₁ →
      ∃ x : {w : Fin K.n // w ∉ C₁}, emb_out x = q := by
    intro q hq
    have hlt : q.val < N_out := by
      by_contra hge
      let u : Fin N₂ := ⟨q.val - N_out, by have := q.isLt; omega⟩
      have hv : vMap u = q := by
        apply Fin.ext
        change (Fin.natAdd N_out u).val = q.val
        rw [Fin.val_natAdd]
        dsimp only [u]
        omega
      exact hq (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hv⟩)
    let z_sub := (fc1tpzOutFinset C₁).equivFin.symm ⟨q.val, hlt⟩
    have hz_not : z_sub.1 ∉ C₁ := (Finset.mem_sdiff.mp z_sub.2).2
    refine ⟨⟨z_sub.1, hz_not⟩, ?_⟩
    have hsub_eq : (⟨z_sub.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z_sub.1, hz_not⟩⟩ :
        {w : Fin K.n // w ∈ fc1tpzOutFinset C₁}) = z_sub := Subtype.ext rfl
    have hfin_eq : (fc1tpzOutFinset C₁).equivFin
        ⟨z_sub.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z_sub.1, hz_not⟩⟩ = ⟨q.val, hlt⟩ := by
      rw [hsub_eq]
      exact (fc1tpzOutFinset C₁).equivFin.apply_symm_apply ⟨q.val, hlt⟩
    dsimp only [emb_out, fc1tpzEmbOut]
    rw [hfin_eq]
    exact Fin.ext rfl

  
  have hOriInj : ∀ {m₁ m₂ : ℕ} (φ : Fin m₁ → Fin m₂),
      Function.Injective φ →
      ∀ (v₀ v₁ v₂ v₃ p q r : Fin m₁),
      zhTetHasOrientedFace (φ v₀, φ v₁, φ v₂, φ v₃) (φ p) (φ q) (φ r) =
        zhTetHasOrientedFace (v₀, v₁, v₂, v₃) p q r := by
    intro m₁ m₂ φ hφ v₀ v₁ v₂ v₃ p q r
    have hEv : ∀ x y z a b c : Fin m₁,
        zhEvenCycle3 (φ x) (φ y) (φ z) (φ a) (φ b) (φ c) = zhEvenCycle3 x y z a b c := by
      intro x y z a b c
      apply Bool.eq_iff_iff.mpr
      simp only [zhEvenCycle3, decide_eq_true_eq, hφ.eq_iff]
    simp only [zhTetHasOrientedFace, hEv]

  have hOriSub : ∀ (m : ℕ) (t : Fin m × Fin m × Fin m × Fin m) (a b c : Fin m),
      zhTetHasOrientedFace t a b c = true →
      ({a, b, c} : Finset (Fin m)) ⊆ zhTetFinset t := by
    intro m t a b c ho
    have hEvenSet : ∀ x y z : Fin m,
        zhEvenCycle3 x y z a b c = true →
        ({a, b, c} : Finset (Fin m)) = {x, y, z} := by
      intro x y z hcy
      unfold zhEvenCycle3 at hcy
      rcases of_decide_eq_true hcy with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rfl
      · ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have ho' : zhEvenCycle3 t.2.1 t.2.2.1 t.2.2.2 a b c = true ∨
        zhEvenCycle3 t.1 t.2.2.2 t.2.2.1 a b c = true ∨
        zhEvenCycle3 t.1 t.2.1 t.2.2.2 a b c = true ∨
        zhEvenCycle3 t.1 t.2.2.1 t.2.1 a b c = true := by
      simpa only [zhTetHasOrientedFace, Bool.or_eq_true, or_assoc] using ho
    rcases ho' with hc0 | hc1 | hc2 | hc3
    · rw [hEvenSet _ _ _ hc0]; intro w hw; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto
    · rw [hEvenSet _ _ _ hc1]; intro w hw; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto
    · rw [hEvenSet _ _ _ hc2]; intro w hw; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto
    · rw [hEvenSet _ _ _ hc3]; intro w hw; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto

  have hWallCancel5 : ∀ p₅ q₅ r₅ : Fin 5,
      ¬ (zhTetHasOrientedFace ((0 : Fin 5), 1, 2, 3) p₅ q₅ r₅ = true ∧
         zhTetHasOrientedFace ((0 : Fin 5), 1, 3, 4) p₅ q₅ r₅ = true) := by
    decide

  have hCoset4 : ∀ (i_xa i_xb i_a i_b : Fin 4),
      i_xa ≠ i_xb → i_xa ≠ i_a → i_xa ≠ i_b →
      i_xb ≠ i_a → i_xb ≠ i_b → i_a ≠ i_b →
      ∀ (jp jq jr : Fin 4),
      let w := if zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i_xb i_a i_b = true
               then (i_xa, i_xb) else (i_xb, i_xa)
      zhTetHasOrientedFace (w.1, w.2, i_a, i_b) jp jq jr =
        zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) jp jq jr := by
    intro i_xa i_xb i_a i_b h01 h02 h03 h12 h13 h23
    fin_cases i_xa <;> fin_cases i_xb <;> fin_cases i_a <;> fin_cases i_b
    all_goals first | contradiction | decide

  
  have hBaryAll : ∀ z : Fin N₂,
      (∀ i : Fin C₁.card, 0 ≤ ι_surf (Pi.single z 1) i) ∧
      (∑ i : Fin C₁.card, ι_surf (Pi.single z 1) i = 1) := by
    intro z
    obtain ⟨us, _, _, hus3, hPerm⟩ := hRef.1.2.2.2.2.2.2.1 z
    have hpos : 0 < us.length := by omega
    let idx0 : Fin us.length := ⟨0, hpos⟩
    let arr0 : Fin N₂ × Fin N₂ :=
      (us[idx0.val]'idx0.isLt, us[(idx0.val + 1) % us.length]'(Nat.mod_lt _ hpos))
    have harr_rhs : arr0 ∈ (List.finRange us.length).map (fun i =>
        (us[i.val]'i.isLt, us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) :=
      List.mem_map.mpr ⟨idx0, List.mem_finRange idx0, rfl⟩
    have harr_lhs : arr0 ∈ combLinkArrows tris₂ z := hPerm.mem_iff.mpr harr_rhs
    rcases List.mem_filterMap.mp harr_lhs with ⟨τ₀, hτ₀_mem, hτ₀_opt⟩
    have hz_in_τ₀ : z ∈ dTriFinset τ₀ := by
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]
      split_ifs at hτ₀_opt with h1 h2 h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    obtain ⟨σ₀, _, hσ₀_carr, _⟩ := hRef.2.2.2.2.2.1 τ₀ hτ₀_mem
    have hcarr := hσ₀_carr z hz_in_τ₀
    exact ⟨hcarr.1, hcarr.2.1⟩

  
  let cornerOf : Fin C₁.card → Fin N₂ := fun i => Classical.choose (hRef.2.2.2.2.1 i)
  have hCorner_eq : ∀ i : Fin C₁.card, ι_surf (Pi.single (cornerOf i) 1) = Pi.single i 1 :=
    fun i => (Classical.choose_spec (hRef.2.2.2.2.1 i)).1
  have hCorner_uniq : ∀ (i : Fin C₁.card) (z : Fin N₂),
      ι_surf (Pi.single z 1) = Pi.single i 1 → z = cornerOf i :=
    fun i z hz => (Classical.choose_spec (hRef.2.2.2.2.1 i)).2 z hz
  have hInj_corner : Function.Injective cornerOf := by
    intro i j hij
    have h1 : (Pi.single i (1 : ℝ) : Fin C₁.card → ℝ) i =
        (Pi.single j (1 : ℝ) : Fin C₁.card → ℝ) i := by
      rw [← hCorner_eq i, ← hCorner_eq j, hij]
    by_contra hne
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h1
    norm_num at h1

  let mapV : Fin K.n → Fin (N_out + N₂) := fun v =>
    if hv : v ∈ C₁ then vMap (cornerOf (C₁.equivFin ⟨v, hv⟩)) else emb_out ⟨v, hv⟩
  have hmapV_out : ∀ x : {w : Fin K.n // w ∉ C₁}, mapV x.1 = emb_out x := by
    intro x
    dsimp only [mapV]
    split_ifs with hv
    · exact absurd hv x.2
    · rfl
  have hmapV_in : ∀ i : Fin C₁.card, mapV (vOf i) = vMap (cornerOf i) := by
    intro i
    dsimp only [mapV]
    split_ifs with hv
    · have hsub : (⟨vOf i, hv⟩ : {w : Fin K.n // w ∈ C₁}) = C₁.equivFin.symm i := Subtype.ext rfl
      rw [hsub, C₁.equivFin.apply_symm_apply]
    · exact absurd (hvOf_mem i) hv
  have hInj_mapV : Function.Injective mapV := by
    intro v₁ v₂ h12
    dsimp only [mapV] at h12
    split_ifs at h12 with hv₁ hv₂
    · have hc := hInj_corner (hInj_vMap h12)
      exact congrArg Subtype.val (C₁.equivFin.injective hc)
    · exact absurd h12.symm (hEmb_ne_vMap _ _)
    · exact absurd h12 (hEmb_ne_vMap _ _)
    · exact congrArg Subtype.val (hInj_emb h12)
  have hMapVOpt : ∀ v : Fin K.n, fc1tpzMapVOpt C₁ N₂ ι_surf v = some (mapV v) := by
    intro v
    unfold fc1tpzMapVOpt
    dsimp only [mapV]
    split_ifs with hv
    · let i := C₁.equivFin ⟨v, hv⟩
      let p : Fin N₂ → Bool := fun z =>
        @decide (ι_surf (@Pi.single (Fin N₂) _ _ (fun x y => Classical.propDecidable (x = y)) z 1) =
          @Pi.single (Fin C₁.card) _ _ (fun x y => Classical.propDecidable (x = y)) i 1)
          (Classical.propDecidable _)
      change ((List.finRange N₂).find? p).map vMap = some (vMap (cornerOf i))
      have hp_iff : ∀ z : Fin N₂, p z = true ↔ ι_surf (Pi.single z 1) = Pi.single i 1 := by
        intro z
        dsimp only [p]
        rw [@decide_eq_true_eq _ (Classical.propDecidable _), hPiSingleCl, hPiSingleCl]
      cases hfind : (List.finRange N₂).find? p with
      | none =>
        exfalso
        have hnone := (List.find?_eq_none.mp hfind) (cornerOf i) (List.mem_finRange (cornerOf i))
        exact hnone ((hp_iff (cornerOf i)).mpr (hCorner_eq i))
      | some z₀ =>
        have hz₀ : z₀ = cornerOf i := hCorner_uniq i z₀ ((hp_iff z₀).mp (List.find?_some hfind))
        simp only [Option.map_some, hz₀]
    · rfl

  have hChCanNeNil : ∀ (a' b' : Fin C₁.card),
      fc1tpzChCan tris₂ ι_surf a' b' ≠ [] →
      ∀ z ∈ fc1tpzChCan tris₂ ι_surf a' b',
        ι_surf (Pi.single z 1) ∈ simplexCarrier C₁.card {a', b'} := by
    intro a' b' hne z hz
    let ch := fc1tpzChCan tris₂ ι_surf a' b'
    change ch ≠ [] at hne
    change z ∈ ch at hz
    have hdef : ch = fc1tpzChCan tris₂ ι_surf a' b' := rfl
    dsimp only [fc1tpzChCan] at hdef
    split_ifs at hdef with h
    · have hSpec := Classical.choose_spec h
      rw [← hdef] at hSpec
      simp only [hPiSingleCl, hInsertCl] at hSpec
      exact (hSpec.2.2.2.2.2.1 z).mpr hz
    · exact absurd hdef hne

  have hChCanOfEdge : ∀ (a' b' : Fin C₁.card),
      (a', b') ∈ combDirEdges tris_ori →
      let ch := fc1tpzChCan tris₂ ι_surf a' b'
      2 ≤ ch.length ∧
      ch.Nodup ∧
      (∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) 1) = Pi.single a' 1) ∧
      (∀ hL : ch.length - 1 < ch.length,
        ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single b' 1) ∧
      (∀ z : Fin N₂, ι_surf (Pi.single z 1) ∈ simplexCarrier C₁.card {a', b'} ↔ z ∈ ch) := by
    intro a' b' hde
    let ch := fc1tpzChCan tris₂ ι_surf a' b'
    show 2 ≤ ch.length ∧ ch.Nodup ∧
      (∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) 1) = Pi.single a' 1) ∧
      (∀ hL : ch.length - 1 < ch.length,
        ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single b' 1) ∧
      (∀ z : Fin N₂, ι_surf (Pi.single z 1) ∈ simplexCarrier C₁.card {a', b'} ↔ z ∈ ch)
    have hdef : ch = fc1tpzChCan tris₂ ι_surf a' b' := rfl
    dsimp only [fc1tpzChCan] at hdef
    split_ifs at hdef with h
    · have hSpec := Classical.choose_spec h
      rw [← hdef] at hSpec
      simp only [hPiSingleCl, hInsertCl] at hSpec
      exact ⟨hSpec.1, hSpec.2.1, hSpec.2.2.1, hSpec.2.2.2.1, hSpec.2.2.2.2.2.1⟩
    · exfalso
      apply h
      simpa only [hPiSingleCl, hInsertCl] using hRef.2.2.2.2.2.2 a' b' hde

  
  rcases hState with ⟨hCombK, _, _, _, _, _, _, _, _, _, _, hNoSubX0, _, hStarX0, _⟩
  rcases hCombK with ⟨_, hNodupK, hCard4K, _, hMultK, hOrientK, _⟩
  rcases hSel with ⟨_, hC1_sub_X0, _, _, _, hOri1, _, hF1_iff, _, _, _, hFullE, _⟩
  have hNodupTets : K.tets.Nodup := List.Nodup.of_map zhTetFinset hNodupK
  have hFinsetInj : ∀ t₁ ∈ K.tets, ∀ t₂ ∈ K.tets,
      zhTetFinset t₁ = zhTetFinset t₂ → t₁ = t₂ :=
    fun t₁ ht₁ t₂ ht₂ heq => (List.nodup_map_iff_inj_on hNodupTets).mp hNodupK t₁ ht₁ t₂ ht₂ heq
  have hDirSymm := hOri1.2.2.2.2.2.1
  have hDirEdge : ∀ t ∈ K.tets, ∀ i j : Fin C₁.card,
      i < j → vOf i ∈ zhTetFinset t → vOf j ∈ zhTetFinset t →
      (i, j) ∈ combDirEdges tris_ori := by
    intro t ht i j hij hvi hvj
    have hij_ne : i ≠ j := ne_of_lt hij
    have hv_ne : vOf i ≠ vOf j := fun h => hij_ne (hInj_vOf h)
    let e : Finset (Fin K.n) := {vOf i, vOf j}
    have he_card : e.card = 2 := Finset.card_pair hv_ne
    have he_C1 : e ⊆ C₁ := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hvOf_mem i
      · rw [Finset.mem_singleton.mp hw']; exact hvOf_mem j
    have he_t : e ⊆ zhTetFinset t := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hvi
      · rw [Finset.mem_singleton.mp hw']; exact hvj
    have he_surf := hFullE e he_card he_C1 ⟨t, ht, he_t⟩
    rcases (Finset.mem_filter.mp he_surf).2.2 with ⟨f, hf_F1, he_sub_f⟩
    rcases (hF1_iff f).mp hf_F1 with ⟨τ, hτ, rfl⟩
    have hi_in : vOf i ∈ ({vOf τ.1, vOf τ.2.1, vOf τ.2.2} : Finset (Fin K.n)) :=
      he_sub_f (Finset.mem_insert_self _ _)
    have hj_in : vOf j ∈ ({vOf τ.1, vOf τ.2.1, vOf τ.2.2} : Finset (Fin K.n)) :=
      he_sub_f (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    simp only [Finset.mem_insert, Finset.mem_singleton, hInj_vOf.eq_iff] at hi_in hj_in
    have hmem_fwd : ∀ x y : Fin C₁.card,
        (x = τ.1 ∧ y = τ.2.1) ∨ (x = τ.2.1 ∧ y = τ.2.2) ∨ (x = τ.2.2 ∧ y = τ.1) →
        (x, y) ∈ combDirEdges tris_ori := by
      intro x y hxy
      refine List.mem_flatMap.mpr ⟨τ, hτ, ?_⟩
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    rcases hi_in with rfl | rfl | rfl <;> rcases hj_in with rfl | rfl | rfl
    · exact absurd rfl hij_ne
    · exact hmem_fwd _ _ (Or.inl ⟨rfl, rfl⟩)
    · exact hDirSymm (_, _) (hmem_fwd _ _ (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    · exact hDirSymm (_, _) (hmem_fwd _ _ (Or.inl ⟨rfl, rfl⟩))
    · exact absurd rfl hij_ne
    · exact hmem_fwd _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact hmem_fwd _ _ (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact hDirSymm (_, _) (hmem_fwd _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact absurd rfl hij_ne

  
  let inC_of : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) → List (Fin C₁.card) :=
    fun t => (List.finRange C₁.card).filter (fun i =>
      @decide (vOf i ∈ zhTetFinset t) (Classical.propDecidable _))
  let outC_of : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) → List {w : Fin K.n // w ∉ C₁} :=
    fun t => (List.finRange K.n).filterMap (fun w =>
      @dite (Option {w : Fin K.n // w ∉ C₁}) (w ∈ zhTetFinset t ∧ w ∉ C₁)
        (Classical.propDecidable _) (fun hw => some ⟨w, hw.2⟩) (fun _ => none))

  have hMem_inC : ∀ t i, i ∈ inC_of t ↔ vOf i ∈ zhTetFinset t := by
    intro t i
    dsimp only [inC_of]
    rw [List.mem_filter, @decide_eq_true_eq _ (Classical.propDecidable _)]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange i, h⟩⟩
  have hNodup_inC : ∀ t, (inC_of t).Nodup :=
    fun t => (List.nodup_finRange C₁.card).filter _
  have hSort_inC : ∀ t, List.Pairwise (· < ·) (inC_of t) :=
    fun t => (List.pairwise_lt_finRange C₁.card).filter _
  have hMem_outC : ∀ t (x : {w : Fin K.n // w ∉ C₁}), x ∈ outC_of t ↔ x.1 ∈ zhTetFinset t := by
    intro t x
    dsimp only [outC_of]
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨w, _, hw_eq⟩
      split_ifs at hw_eq with hw
      cases hw_eq
      exact hw.1
    · intro hx
      refine ⟨x.1, List.mem_finRange x.1, ?_⟩
      have hx_cond : x.1 ∈ zhTetFinset t ∧ x.1 ∉ C₁ := ⟨hx, x.2⟩
      split_ifs
      rfl
  have hNodup_outC : ∀ t, (outC_of t).Nodup := by
    intro t
    dsimp only [outC_of]
    refine (List.nodup_finRange K.n).filterMap ?_
    intro w₁ w₂ x h1 h2
    split_ifs at h1 h2 <;> simp at h1 h2
    have hw1 : w₁ = x.1 := congrArg Subtype.val h1
    have hw2 : w₂ = x.1 := congrArg Subtype.val h2
    exact hw1.trans hw2.symm
  have hLen_inC_outC : ∀ t, (inC_of t).length + (outC_of t).length = (zhTetFinset t).card := by
    intro t
    have hin_eq : (inC_of t).toFinset.image vOf = zhTetFinset t ∩ C₁ := by
      ext w
      simp only [Finset.mem_image, List.mem_toFinset, hMem_inC, Finset.mem_inter]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨hi, hvOf_mem i⟩
      · rintro ⟨hwt, hwC⟩
        refine ⟨C₁.equivFin ⟨w, hwC⟩, ?_, ?_⟩
        · have hv : vOf (C₁.equivFin ⟨w, hwC⟩) = w :=
            congrArg Subtype.val (C₁.equivFin.symm_apply_apply ⟨w, hwC⟩)
          rw [hv]; exact hwt
        · exact congrArg Subtype.val (C₁.equivFin.symm_apply_apply ⟨w, hwC⟩)
    have hout_eq : (outC_of t).toFinset.image Subtype.val = zhTetFinset t \ C₁ := by
      ext w
      simp only [Finset.mem_image, List.mem_toFinset, hMem_outC, Finset.mem_sdiff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hx, x.2⟩
      · rintro ⟨hwt, hwC⟩
        exact ⟨⟨w, hwC⟩, hwt, rfl⟩
    have hin_len : (inC_of t).length = (zhTetFinset t ∩ C₁).card := by
      rw [← List.toFinset_card_of_nodup (hNodup_inC t),
          ← Finset.card_image_of_injective _ hInj_vOf, hin_eq]
    have hout_len : (outC_of t).length = (zhTetFinset t \ C₁).card := by
      rw [← List.toFinset_card_of_nodup (hNodup_outC t),
          ← Finset.card_image_of_injective _ Subtype.val_injective, hout_eq]
    rw [hin_len, hout_len]
    exact Finset.card_inter_add_card_sdiff (zhTetFinset t) C₁

  have hEmitEq : ∀ t : Fin K.n × Fin K.n × Fin K.n × Fin K.n,
      fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t =
        match inC_of t, outC_of t with
        | [], [_, _, _, _] => [(mapV t.1, mapV t.2.1, mapV t.2.2.1, mapV t.2.2.2)]
        | [_], [_, _, _] => [(mapV t.1, mapV t.2.1, mapV t.2.2.1, mapV t.2.2.2)]
        | [a, b], [x_a, x_b] =>
            let va := vOf a
            let vb := vOf b
            let w₀ := if zhTetHasOrientedFace t x_b.1 va vb = true then x_a else x_b
            let w₁ := if zhTetHasOrientedFace t x_b.1 va vb = true then x_b else x_a
            let ch := fc1tpzChCan tris₂ ι_surf a b
            (List.finRange (ch.length - 1)).map (fun k =>
              let u₀ := ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
              let u₁ := ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
              (emb_out w₀, emb_out w₁, vMap u₀, vMap u₁))
        | [i₀, i₁, i₂], [w] =>
            match tris_ori.find? (fun σ =>
              @decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C₁.card)))
                (Classical.propDecidable _)) with
            | some σ =>
                let v₀ := vOf σ.1
                let v₁ := vOf σ.2.1
                let v₂ := vOf σ.2.2
                let posOri := zhTetHasOrientedFace t v₀ v₁ v₂
                (fc1tpPatchTris σ tris₂ ι_surf).map (fun τ =>
                  if posOri = true then
                    (emb_out w, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
                  else
                    (emb_out w, vMap τ.1, vMap τ.2.2, vMap τ.2.1))
            | none => []
        | _, _ => [] := by
    intro t
    dsimp only [fc1tpzEmitTet, inC_of, outC_of, vOf, emb_out, vMap]
    rcases (List.finRange C₁.card).filter (fun i =>
        @decide ((C₁.equivFin.symm i).1 ∈ zhTetFinset t) (Classical.propDecidable _)) with
      _ | ⟨i0, _ | ⟨i1, _ | ⟨i2, _ | _⟩⟩⟩ <;>
      rcases (List.finRange K.n).filterMap (fun w =>
        @dite (Option {w : Fin K.n // w ∉ C₁}) (w ∈ zhTetFinset t ∧ w ∉ C₁)
          (Classical.propDecidable _) (fun hw => some ⟨w, hw.2⟩) (fun _ => none)) with
        _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | _⟩⟩⟩⟩
    all_goals try dsimp only
    all_goals try rfl
    all_goals try rw [hMapVOpt t.1, hMapVOpt t.2.1, hMapVOpt t.2.2.1, hMapVOpt t.2.2.2]
    · by_cases h : zhTetHasOrientedFace t w1.1 (C₁.equivFin.symm i0).1
          (C₁.equivFin.symm i1).1 = true <;>
        simp only [h, ↓reduceIte]
    · have hDecIff : ∀ (P : Prop) (d : Decidable P), @decide P d = true ↔ P :=
        fun P d => ⟨@of_decide_eq_true P d, @decide_eq_true P d⟩
      have ho :
          tris_ori.find? (fun σ =>
            @decide (dTriFinset σ =
              @insert (Fin C₁.card) (Finset (Fin C₁.card))
                (@Finset.instInsert (Fin C₁.card) (fun u v => Classical.propDecidable (u = v))) i0
                (@insert (Fin C₁.card) (Finset (Fin C₁.card))
                  (@Finset.instInsert (Fin C₁.card) (fun u v => Classical.propDecidable (u = v))) i1
                  {i2}))
              (Classical.propDecidable _)) =
          tris_ori.find? (fun σ =>
            @decide (dTriFinset σ = ({i0, i1, i2} : Finset (Fin C₁.card)))
              (Classical.propDecidable _)) := by
        congr 1
        funext σ
        apply Bool.eq_iff_iff.mpr
        rw [hDecIff, hDecIff, hInsertCl, hInsertCl]
      rw [ho]
      cases tris_ori.find? (fun σ =>
          @decide (dTriFinset σ = ({i0, i1, i2} : Finset (Fin C₁.card)))
            (Classical.propDecidable _)) with
      | none => rfl
      | some σ =>
        dsimp only
        by_cases h : zhTetHasOrientedFace t (C₁.equivFin.symm σ.1).1
            (C₁.equivFin.symm σ.2.1).1 (C₁.equivFin.symm σ.2.2).1 = true <;>
          { simp only [h, Bool.false_eq_true, ↓reduceIte]; try rfl }

  have hMapTetFinset : ∀ t : Fin K.n × Fin K.n × Fin K.n × Fin K.n,
      zhTetFinset (mapV t.1, mapV t.2.1, mapV t.2.2.1, mapV t.2.2.2) =
        (zhTetFinset t).image mapV := by
    intro t
    ext q
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨t.1, Or.inl rfl, rfl⟩
      · exact ⟨t.2.1, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨t.2.2.1, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨t.2.2.2, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
    · rintro ⟨v, rfl | rfl | rfl | rfl, rfl⟩ <;> tauto

  
  have hFlatMapUniqueTwo : ∀ {α β : Type _} (L : List α) (emit : α → List β) (P : β → Bool)
      (a_star : α),
      L.Nodup → a_star ∈ L →
      ((emit a_star).filter P).length = 2 →
      (∀ a ∈ L, a ≠ a_star → ∀ b ∈ emit a, P b = false) →
      ((L.flatMap emit).filter P).length = 2 := by
    intro α β L emit P a_star hnd hmem htwo hzero
    induction L with
    | nil => cases hmem
    | cons hd tl ih =>
      rcases List.nodup_cons.mp hnd with ⟨hd_not_tl, hnd_tl⟩
      rw [List.flatMap_cons, List.filter_append, List.length_append]
      by_cases heq : hd = a_star
      · subst heq
        have hnil : (tl.flatMap emit).filter P = [] := by
          rw [List.filter_eq_nil_iff]
          intro b hb
          rcases List.mem_flatMap.mp hb with ⟨a, ha_tl, hb_a⟩
          have hne : a ≠ hd := fun h => hd_not_tl (h ▸ ha_tl)
          rw [hzero a (List.mem_cons_of_mem hd ha_tl) hne b hb_a]
          decide
        rw [htwo, hnil, List.length_nil]
      · have ha_tl : a_star ∈ tl := by
          rcases List.mem_cons.mp hmem with h1 | h2
          · exact absurd h1.symm heq
          · exact h2
        have hhd_nil : (emit hd).filter P = [] := by
          rw [List.filter_eq_nil_iff]
          intro b hb
          rw [hzero hd List.mem_cons_self heq b hb]
          decide
        rw [hhd_nil, List.length_nil, Nat.zero_add]
        exact ih hnd_tl ha_tl (fun a ha hne => hzero a (List.mem_cons_of_mem hd ha) hne)

  have hFlatMapLenEq : ∀ {α β : Type _} (L : List α) (emit : α → List β)
      (P : α → Bool) (Q : β → Bool),
      (∀ a ∈ L, P a = false → ((emit a).filter Q).length = 0) →
      (∀ a ∈ L, P a = true → ((emit a).filter Q).length = 1) →
      ((L.flatMap emit).filter Q).length = (L.filter P).length := by
    intro α β L emit P Q h0 h1
    induction L with
    | nil => rfl
    | cons hd tl ih =>
      rw [List.flatMap_cons, List.filter_append, List.length_append, List.filter_cons]
      have ih' := ih (fun a ha => h0 a (List.mem_cons_of_mem hd ha))
                     (fun a ha => h1 a (List.mem_cons_of_mem hd ha))
      cases hP : P hd
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [h0 hd List.mem_cons_self hP, Nat.zero_add, ih']
      · simp only [↓reduceIte, List.length_cons]
        rw [h1 hd List.mem_cons_self hP, ih']
        omega

  
  intro f' hf'3 hf'1
  
  rcases Finset.card_eq_one.mp hf'1 with ⟨q_u, hqu_eq⟩
  have hqu_C'1 : q_u ∈ C'₁ :=
    (Finset.mem_inter.mp (hqu_eq ▸ Finset.mem_singleton_self q_u)).2
  rcases Finset.mem_image.mp hqu_C'1 with ⟨u, _, rfl⟩
  have hsdiff_card : (f' \ C'₁).card = 2 := by
    have hsum := Finset.card_inter_add_card_sdiff f' C'₁
    omega
  rcases Finset.card_eq_two.mp hsdiff_card with ⟨q₀, q₁, hq_ne, hq_sdiff⟩
  have hq0_not : q₀ ∉ C'₁ :=
    (Finset.mem_sdiff.mp (hq_sdiff ▸ Finset.mem_insert_self q₀ {q₁})).2
  have hq1_not : q₁ ∉ C'₁ :=
    (Finset.mem_sdiff.mp
      (hq_sdiff ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₁))).2
  obtain ⟨x₀, hx₀_eq⟩ := hOutLift q₀ hq0_not
  obtain ⟨x₁, hx₁_eq⟩ := hOutLift q₁ hq1_not
  have hx01_ne : x₀ ≠ x₁ := by
    intro h
    apply hq_ne
    rw [← hx₀_eq, ← hx₁_eq, h]
  have hf'_eq : f' = ({emb_out x₀, emb_out x₁, vMap u} : Finset (Fin (N_out + N₂))) := by
    have hunion := (Finset.sdiff_union_inter f' C'₁).symm
    rw [hq_sdiff, hqu_eq, ← hx₀_eq, ← hx₁_eq] at hunion
    rw [hunion]
    ext z
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto

  
  let p_u : Fin C₁.card → ℝ := ι_surf (Pi.single u 1)
  let S_u : Finset (Fin C₁.card) := Finset.univ.filter (fun i : Fin C₁.card => 0 < p_u i)
  have hp_nn : ∀ i : Fin C₁.card, 0 ≤ p_u i := (hBaryAll u).1
  have hp_sum : ∑ i : Fin C₁.card, p_u i = 1 := (hBaryAll u).2
  have hSu_carr_iff : ∀ A : Finset (Fin C₁.card),
      p_u ∈ simplexCarrier C₁.card A ↔ S_u ⊆ A := by
    intro A
    constructor
    · intro hA i hi
      have hpos : 0 < p_u i := (Finset.mem_filter.mp hi).2
      by_contra hiA
      have hz := hA.2.2 i hiA
      linarith
    · intro hsub
      refine ⟨hp_nn, hp_sum, fun i hiA => ?_⟩
      have hiS : i ∉ S_u := fun hs => hiA (hsub hs)
      have hle : ¬ (0 < p_u i) := by
        intro hpos
        exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
      linarith [hp_nn i]
  have hSu_pos_card : 1 ≤ S_u.card := by
    by_contra hlt
    have hempty : S_u = ∅ := Finset.card_eq_zero.mp (by omega)
    have hcarr : p_u ∈ simplexCarrier C₁.card ∅ :=
      (hSu_carr_iff ∅).mpr (by rw [hempty])
    have hall0 : ∀ i : Fin C₁.card, p_u i = 0 :=
      fun i => hcarr.2.2 i (by simp)
    have hsum0 : ∑ i : Fin C₁.card, p_u i = 0 :=
      Finset.sum_eq_zero (fun i _ => hall0 i)
    linarith

  
  have hEmitBack : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
      (t' : Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂)),
      t' ∈ fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t →
      f' ⊆ zhTetFinset t' →
      (∃ a' : Fin C₁.card, S_u = {a'} ∧
        ({x₀.1, x₁.1, vOf a'} : Finset (Fin K.n)) ⊆ zhTetFinset t) ∨
      (∃ a' b' : Fin C₁.card, S_u ⊆ {a', b'} ∧
        ({x₀.1, x₁.1, vOf a', vOf b'} : Finset (Fin K.n)) ⊆ zhTetFinset t) := by
    intro t t' ht'_emit hf'_sub
    rw [hEmitEq t] at ht'_emit
    rw [hf'_eq] at hf'_sub
    have hx0_in' : emb_out x₀ ∈ zhTetFinset t' :=
      hf'_sub (Finset.mem_insert_self _ _)
    have hx1_in' : emb_out x₁ ∈ zhTetFinset t' :=
      hf'_sub (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hu_in' : vMap u ∈ zhTetFinset t' :=
      hf'_sub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hNotNil : ∀ {α : Type _} {x : α}, x ∈ ([] : List α) → False := by
      intro α x h; cases h
    rcases hin : inC_of t with _ | ⟨a', _ | ⟨b', _ | ⟨c', _ | _⟩⟩⟩ <;>
      rcases hout : outC_of t with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, _ | ⟨y₃, _ | _⟩⟩⟩⟩
    all_goals rw [hin, hout] at ht'_emit
    all_goals try { dsimp only at ht'_emit; exact False.elim (hNotNil ht'_emit) }
    
    · exfalso
      dsimp only at ht'_emit
      have ht'_eq := List.mem_singleton.mp ht'_emit
      rw [ht'_eq, hMapTetFinset t] at hu_in'
      rcases Finset.mem_image.mp hu_in' with ⟨v, hvt, hv_map⟩
      dsimp only [mapV] at hv_map
      split_ifs at hv_map with hvC
      · have hi_mem : C₁.equivFin ⟨v, hvC⟩ ∈ inC_of t := by
          rw [hMem_inC]
          have hv_eq : vOf (C₁.equivFin ⟨v, hvC⟩) = v :=
            congrArg Subtype.val (C₁.equivFin.symm_apply_apply ⟨v, hvC⟩)
          rwa [hv_eq]
        rw [hin] at hi_mem
        cases hi_mem
      · exact hEmb_ne_vMap ⟨v, hvC⟩ u hv_map
    
    · left
      dsimp only at ht'_emit
      have ht'_eq := List.mem_singleton.mp ht'_emit
      rw [ht'_eq, hMapTetFinset t] at hx0_in' hx1_in' hu_in'
      have hx0_t : x₀.1 ∈ zhTetFinset t := by
        rw [← hmapV_out x₀] at hx0_in'
        rcases Finset.mem_image.mp hx0_in' with ⟨v, hvt, hveq⟩
        rwa [← hInj_mapV hveq]
      have hx1_t : x₁.1 ∈ zhTetFinset t := by
        rw [← hmapV_out x₁] at hx1_in'
        rcases Finset.mem_image.mp hx1_in' with ⟨v, hvt, hveq⟩
        rwa [← hInj_mapV hveq]
      rcases Finset.mem_image.mp hu_in' with ⟨v, hvt, hv_map⟩
      have hvC : v ∈ C₁ := by
        by_contra hnv
        have hm : mapV v = emb_out ⟨v, hnv⟩ := hmapV_out ⟨v, hnv⟩
        rw [hm] at hv_map
        exact hEmb_ne_vMap ⟨v, hnv⟩ u hv_map
      have hi_mem : C₁.equivFin ⟨v, hvC⟩ ∈ inC_of t := by
        rw [hMem_inC]
        have hv_eq : vOf (C₁.equivFin ⟨v, hvC⟩) = v :=
          congrArg Subtype.val (C₁.equivFin.symm_apply_apply ⟨v, hvC⟩)
        rwa [hv_eq]
      rw [hin] at hi_mem
      have hi_eq : C₁.equivFin ⟨v, hvC⟩ = a' := List.mem_singleton.mp hi_mem
      have hv_eq : v = vOf a' := by
        rw [← hi_eq]
        exact (congrArg Subtype.val (C₁.equivFin.symm_apply_apply ⟨v, hvC⟩)).symm
      rw [hv_eq, hmapV_in a'] at hv_map
      have hu_eq : u = cornerOf a' := (hInj_vMap hv_map).symm
      have hpu_eq : p_u = Pi.single a' 1 := by
        dsimp only [p_u]
        rw [hu_eq, hCorner_eq a']
      have hSu_sub : S_u ⊆ {a'} := by
        refine (hSu_carr_iff {a'}).mp ⟨hp_nn, hp_sum, fun i hi => ?_⟩
        have hne : i ≠ a' := by simpa only [Finset.mem_singleton] using hi
        rw [hpu_eq, Pi.single_eq_of_ne hne]
      have hSu_eq : S_u = {a'} := by
        apply Finset.eq_of_subset_of_card_le hSu_sub
        rw [Finset.card_singleton]
        exact hSu_pos_card
      refine ⟨a', hSu_eq, ?_⟩
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hx0_t
      · exact hx1_t
      · rwa [← hv_eq]
    
    · right
      dsimp only at ht'_emit
      let w₀ := if zhTetHasOrientedFace t y₁.1 (vOf a') (vOf b') = true then y₀ else y₁
      let w₁ := if zhTetHasOrientedFace t y₁.1 (vOf a') (vOf b') = true then y₁ else y₀
      let ch := fc1tpzChCan tris₂ ι_surf a' b'
      rcases List.mem_map.mp ht'_emit with ⟨k, _, hk_eq⟩
      have hch_ne : ch ≠ [] := by
        intro hnil
        have hklt : k.val < ch.length - 1 := k.isLt
        rw [hnil] at hklt
        simp at hklt
      rw [← hk_eq] at hx0_in' hx1_in' hu_in'
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx0_in' hx1_in' hu_in'
      have hw0_t : w₀.1 ∈ zhTetFinset t := by
        apply (hMem_outC t w₀).mp
        rw [hout]
        dsimp only [w₀]; split_ifs <;> simp
      have hw1_t : w₁.1 ∈ zhTetFinset t := by
        apply (hMem_outC t w₁).mp
        rw [hout]
        dsimp only [w₁]; split_ifs <;> simp
      have hx0_t : x₀.1 ∈ zhTetFinset t := by
        rcases hx0_in' with h | h | h | h
        · rw [hInj_emb h]; exact hw0_t
        · rw [hInj_emb h]; exact hw1_t
        · exact absurd h (hEmb_ne_vMap _ _)
        · exact absurd h (hEmb_ne_vMap _ _)
      have hx1_t : x₁.1 ∈ zhTetFinset t := by
        rcases hx1_in' with h | h | h | h
        · rw [hInj_emb h]; exact hw0_t
        · rw [hInj_emb h]; exact hw1_t
        · exact absurd h (hEmb_ne_vMap _ _)
        · exact absurd h (hEmb_ne_vMap _ _)
      have hu_ch : u ∈ ch := by
        rcases hu_in' with h | h | h | h
        · exact absurd h.symm (hEmb_ne_vMap _ _)
        · exact absurd h.symm (hEmb_ne_vMap _ _)
        · rw [hInj_vMap h]; exact List.getElem_mem _
        · rw [hInj_vMap h]; exact List.getElem_mem _
      have hSu_sub : S_u ⊆ {a', b'} :=
        (hSu_carr_iff {a', b'}).mp (hChCanNeNil a' b' hch_ne u hu_ch)
      have hva'_t : vOf a' ∈ zhTetFinset t :=
        (hMem_inC t a').mp (by rw [hin]; simp)
      have hvb'_t : vOf b' ∈ zhTetFinset t :=
        (hMem_inC t b').mp (by rw [hin]; simp)
      refine ⟨a', b', hSu_sub, ?_⟩
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact hx0_t
      · exact hx1_t
      · exact hva'_t
      · exact hvb'_t
    
    · exfalso
      dsimp only at ht'_emit
      cases hfind : tris_ori.find? (fun σ =>
          @decide (dTriFinset σ = ({a', b', c'} : Finset (Fin C₁.card)))
            (Classical.propDecidable _)) with
      | none =>
        rw [hfind] at ht'_emit
        cases ht'_emit
      | some σ =>
        rw [hfind] at ht'_emit
        rcases List.mem_map.mp ht'_emit with ⟨τ, _, hτ_eq⟩
        have hx0_y0 : x₀ = y₀ := by
          rw [← hτ_eq] at hx0_in'
          split_ifs at hx0_in' <;>
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx0_in' <;>
            (rcases hx0_in' with h | h | h | h;
             · exact hInj_emb h
             · exact absurd h (hEmb_ne_vMap _ _)
             · exact absurd h (hEmb_ne_vMap _ _)
             · exact absurd h (hEmb_ne_vMap _ _))
        have hx1_y0 : x₁ = y₀ := by
          rw [← hτ_eq] at hx1_in'
          split_ifs at hx1_in' <;>
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx1_in' <;>
            (rcases hx1_in' with h | h | h | h;
             · exact hInj_emb h
             · exact absurd h (hEmb_ne_vMap _ _)
             · exact absurd h (hEmb_ne_vMap _ _)
             · exact absurd h (hEmb_ne_vMap _ _))
        exact hx01_ne (hx0_y0.trans hx1_y0.symm)

  
  have hPillarChain : ∀ (a b : Fin C₁.card),
      a < b → S_u = {a, b} →
      (∃ t' ∈ tets', f' ⊆ zhTetFinset t') →
      (tets'.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2 ∧
      (∀ t'₁ ∈ tets', ∀ t'₂ ∈ tets', t'₁ ≠ t'₂ → ∀ p q r : Fin (N_out + N₂),
        ({p, q, r} : Finset (Fin (N_out + N₂))) = f' →
        ¬ (zhTetHasOrientedFace t'₁ p q r = true ∧ zhTetHasOrientedFace t'₂ p q r = true)) := by
    intro a b hab hSu_ab hEx
    have hab_ne : a ≠ b := ne_of_lt hab
    have hSu_card2 : S_u.card = 2 := by
      rw [hSu_ab]
      exact Finset.card_pair hab_ne
    let Q : Finset (Fin K.n) := {x₀.1, x₁.1, vOf a, vOf b}
    have hQ_card : Q.card = 4 := by
      have hx0_ne_x1 : x₀.1 ≠ x₁.1 := fun h => hx01_ne (Subtype.ext h)
      have hx0_ne_va : x₀.1 ≠ vOf a := fun h => x₀.2 (h ▸ hvOf_mem a)
      have hx0_ne_vb : x₀.1 ≠ vOf b := fun h => x₀.2 (h ▸ hvOf_mem b)
      have hx1_ne_va : x₁.1 ≠ vOf a := fun h => x₁.2 (h ▸ hvOf_mem a)
      have hx1_ne_vb : x₁.1 ≠ vOf b := fun h => x₁.2 (h ▸ hvOf_mem b)
      have hva_ne_vb : vOf a ≠ vOf b := fun h => hab_ne (hInj_vOf h)
      dsimp only [Q]
      rw [Finset.card_insert_of_notMem (by simp [hx0_ne_x1, hx0_ne_va, hx0_ne_vb]),
          Finset.card_insert_of_notMem (by simp [hx1_ne_va, hx1_ne_vb]),
          Finset.card_insert_of_notMem (by simp [hva_ne_vb]),
          Finset.card_singleton]
    have hPinParent : ∀ t ∈ K.tets, ∀ t' ∈ fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t,
        f' ⊆ zhTetFinset t' → zhTetFinset t = Q := by
      intro t ht t' ht' hf'_sub
      rcases hEmitBack t t' ht' hf'_sub with ⟨a', hSu1, _⟩ | ⟨a', b', hSu_sub, ht_sub⟩
      · exfalso
        have hc1 : S_u.card = 1 := by rw [hSu1, Finset.card_singleton]
        omega
      · rw [hSu_ab] at hSu_sub
        have ha_in : a = a' ∨ a = b' := by
          simpa only [Finset.mem_insert, Finset.mem_singleton] using
            hSu_sub (Finset.mem_insert_self a {b})
        have hb_in : b = a' ∨ b = b' := by
          simpa only [Finset.mem_insert, Finset.mem_singleton] using
            hSu_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        have hQ_sub : Q ⊆ zhTetFinset t := by
          intro w hw
          simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl
          · exact ht_sub (by simp)
          · exact ht_sub (by simp)
          · rcases ha_in with rfl | rfl <;> exact ht_sub (by simp)
          · rcases hb_in with rfl | rfl <;> exact ht_sub (by simp)
        exact (Finset.eq_of_subset_of_card_le hQ_sub (by rw [hCard4K t ht, hQ_card])).symm

    
    rcases hEx with ⟨t'_ex, ht'_ex_mem, hf'_ex_sub⟩
    rcases List.mem_flatMap.mp ht'_ex_mem with ⟨t_star, ht_star_mem, ht'_ex_emit⟩
    have hQ_star : zhTetFinset t_star = Q := hPinParent t_star ht_star_mem t'_ex ht'_ex_emit hf'_ex_sub
    have hin_toFinset : (inC_of t_star).toFinset = {a, b} := by
      ext i
      simp only [List.mem_toFinset, hMem_inC, hQ_star, Q, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h | h)
        · exact absurd (h ▸ hvOf_mem i) x₀.2
        · exact absurd (h ▸ hvOf_mem i) x₁.2
        · exact Or.inl (hInj_vOf h)
        · exact Or.inr (hInj_vOf h)
      · rintro (rfl | rfl) <;> tauto
    have hin_len : (inC_of t_star).length = 2 := by
      rw [← List.toFinset_card_of_nodup (hNodup_inC t_star), hin_toFinset]
      exact Finset.card_pair hab_ne
    have hin_star : inC_of t_star = [a, b] := by
      have hsort := hSort_inC t_star
      rcases hin_eq : inC_of t_star with _ | ⟨i₀, _ | ⟨i₁, _ | _⟩⟩
      · rw [hin_eq] at hin_len; cases hin_len
      · rw [hin_eq] at hin_len; cases hin_len
      · rw [hin_eq] at hsort hin_toFinset
        have hi01 : i₀ < i₁ := (List.pairwise_cons.mp hsort).1 i₁ (List.mem_singleton_self _)
        have ha_mem : a = i₀ ∨ a = i₁ := by
          have hm : a ∈ ([i₀, i₁] : List (Fin C₁.card)).toFinset := by
            rw [hin_toFinset]; simp
          simpa only [List.mem_toFinset, List.mem_cons, List.mem_nil_iff, or_false] using hm
        have hb_mem : b = i₀ ∨ b = i₁ := by
          have hm : b ∈ ([i₀, i₁] : List (Fin C₁.card)).toFinset := by
            rw [hin_toFinset]; simp
          simpa only [List.mem_toFinset, List.mem_cons, List.mem_nil_iff, or_false] using hm
        rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
        · exact absurd rfl hab_ne
        · rfl
        · exfalso; exact lt_asymm hab hi01
        · exact absurd rfl hab_ne
      · rw [hin_eq] at hin_len; simp at hin_len
    have hout_toFinset : (outC_of t_star).toFinset = {x₀, x₁} := by
      ext x
      simp only [List.mem_toFinset, hMem_outC, hQ_star, Q, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h | h)
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Subtype.ext h)
        · exact absurd (h ▸ hvOf_mem a) x.2
        · exact absurd (h ▸ hvOf_mem b) x.2
      · rintro (rfl | rfl) <;> tauto
    have hout_len : (outC_of t_star).length = 2 := by
      rw [← List.toFinset_card_of_nodup (hNodup_outC t_star), hout_toFinset]
      exact Finset.card_pair hx01_ne
    have hout_ex : ∃ x_a x_b : {w : Fin K.n // w ∉ C₁},
        outC_of t_star = [x_a, x_b] ∧ x_a ≠ x_b ∧
        ({x_a, x_b} : Finset {w : Fin K.n // w ∉ C₁}) = {x₀, x₁} := by
      have hnd := hNodup_outC t_star
      rcases hout_eq : outC_of t_star with _ | ⟨x_a, _ | ⟨x_b, _ | _⟩⟩
      · rw [hout_eq] at hout_len; cases hout_len
      · rw [hout_eq] at hout_len; cases hout_len
      · rw [hout_eq] at hnd hout_toFinset
        have hne_ab : x_a ≠ x_b := by
          intro h; exact (List.nodup_cons.mp hnd).1 (by simp [h])
        refine ⟨x_a, x_b, rfl, hne_ab, ?_⟩
        ext x
        have hiff := Finset.ext_iff.mp hout_toFinset x
        simpa only [List.mem_toFinset, List.mem_cons, List.mem_nil_iff, or_false,
          Finset.mem_insert, Finset.mem_singleton] using hiff
      · rw [hout_eq] at hout_len; simp at hout_len
    rcases hout_ex with ⟨x_a, x_b, hout_star, hxab_ne, hxab_set⟩

    
    have hde_ab : (a, b) ∈ combDirEdges tris_ori :=
      hDirEdge t_star ht_star_mem a b hab
        (by rw [hQ_star]; simp [Q]) (by rw [hQ_star]; simp [Q])
    let ch := fc1tpzChCan tris₂ ι_surf a b
    obtain ⟨hch_len2, hch_nd, hch_0, hch_L, hch_mem_iff⟩ := hChCanOfEdge a b hde_ab
    change 2 ≤ ch.length at hch_len2
    change ch.Nodup at hch_nd
    have hGetEq : ∀ (i j : ℕ) (hi : i < ch.length) (hj : j < ch.length),
        i = j → ch[i]'hi = ch[j]'hj := by
      intro i j hi hj hij; subst hij; rfl
    have hu_in_ch : u ∈ ch :=
      (hch_mem_iff u).mp ((hSu_carr_iff {a, b}).mpr (by rw [hSu_ab]))
    obtain ⟨k₀, hk₀, huk₀⟩ := List.mem_iff_getElem.mp hu_in_ch
    have ha_Su : a ∈ S_u := by rw [hSu_ab]; simp
    have hb_Su : b ∈ S_u := by rw [hSu_ab]; simp
    have hpos_pa : 0 < p_u a := (Finset.mem_filter.mp ha_Su).2
    have hpos_pb : 0 < p_u b := (Finset.mem_filter.mp hb_Su).2
    have hk₀_pos : 0 < k₀ := by
      by_contra hk0
      have hk0_eq : k₀ = 0 := by omega
      have h0 : 0 < ch.length := by omega
      have hu0 : ch[0]'h0 = u := (hGetEq 0 k₀ h0 hk₀ hk0_eq.symm).trans huk₀
      have hpb0 : p_u b = 0 := by
        dsimp only [p_u]
        rw [← hu0, hch_0 h0, Pi.single_eq_of_ne hab_ne.symm]
      linarith
    have hk₀_lt : k₀ + 1 < ch.length := by
      by_contra hkL
      have hkL_eq : k₀ = ch.length - 1 := by omega
      have hL : ch.length - 1 < ch.length := by omega
      have huL : ch[ch.length - 1]'hL = u := (hGetEq (ch.length - 1) k₀ hL hk₀ hkL_eq.symm).trans huk₀
      have hpa0 : p_u a = 0 := by
        dsimp only [p_u]
        rw [← huL, hch_L hL, Pi.single_eq_of_ne hab_ne]
      linarith

    
    let w₀ := if zhTetHasOrientedFace t_star x_b.1 (vOf a) (vOf b) = true then x_a else x_b
    let w₁ := if zhTetHasOrientedFace t_star x_b.1 (vOf a) (vOf b) = true then x_b else x_a
    have hw01_ne : w₀ ≠ w₁ := by
      dsimp only [w₀, w₁]
      split_ifs
      · exact hxab_ne
      · exact hxab_ne.symm
    have hw01_set : ({w₀, w₁} : Finset {w : Fin K.n // w ∉ C₁}) = {x₀, x₁} := by
      rw [← hxab_set]
      dsimp only [w₀, w₁]
      split_ifs
      · rfl
      · exact Finset.pair_comm x_b x_a
    have hemb_w01 : ({emb_out w₀, emb_out w₁} : Finset (Fin (N_out + N₂))) =
        {emb_out x₀, emb_out x₁} := by
      have himg := congrArg (fun s => s.image emb_out) hw01_set
      simpa only [Finset.image_insert, Finset.image_singleton] using himg
    let g : Fin (ch.length - 1) →
        Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂) := fun k =>
      (emb_out w₀, emb_out w₁,
       vMap (ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
       vMap (ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)))
    have hEmit_star : fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t_star =
        (List.finRange (ch.length - 1)).map g := by
      rw [hEmitEq t_star, hin_star, hout_star]
    let idx₁ : Fin (ch.length - 1) := ⟨k₀ - 1, by omega⟩
    let idx₂ : Fin (ch.length - 1) := ⟨k₀, by omega⟩
    have hidx_ne : idx₁ ≠ idx₂ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp only [idx₁, idx₂] at hv
      omega
    have hg_iff : ∀ k : Fin (ch.length - 1),
        f' ⊆ zhTetFinset (g k) ↔ (k = idx₁ ∨ k = idx₂) := by
      intro k
      rw [hf'_eq]
      constructor
      · intro hsub
        have hu_gk : vMap u ∈ zhTetFinset (g k) :=
          hsub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        dsimp only [g, zhTetFinset] at hu_gk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_gk
        rcases hu_gk with h | h | h | h
        · exact absurd h.symm (hEmb_ne_vMap _ _)
        · exact absurd h.symm (hEmb_ne_vMap _ _)
        · have hk_val : k₀ = k.val := by
            apply (List.Nodup.getElem_inj_iff hch_nd).mp
            rw [huk₀]
            exact hInj_vMap h
          exact Or.inr (Fin.ext hk_val.symm)
        · have hk_val : k₀ = k.val + 1 := by
            apply (List.Nodup.getElem_inj_iff hch_nd).mp
            rw [huk₀]
            exact hInj_vMap h
          exact Or.inl (Fin.ext (by dsimp only [idx₁]; omega))
      · intro hkx
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        have hpair : z = emb_out x₀ ∨ z = emb_out x₁ → z ∈ zhTetFinset (g k) := by
          intro hz_out
          have hz_mem : z ∈ ({emb_out x₀, emb_out x₁} : Finset (Fin (N_out + N₂))) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]; exact hz_out
          rw [← hemb_w01] at hz_mem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
          dsimp only [g, zhTetFinset]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto
        rcases hz with rfl | rfl | rfl
        · exact hpair (Or.inl rfl)
        · exact hpair (Or.inr rfl)
        · dsimp only [g, zhTetFinset]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hkx with rfl | rfl
          · right; right; right
            rw [← huk₀]
            exact congrArg vMap (hGetEq k₀ (idx₁.val + 1) hk₀ _ (by dsimp only [idx₁]; omega))
          · right; right; left
            rw [← huk₀]

    constructor
    · 
      let P_f : (Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂)) → Bool :=
        fun t' => decide (f' ⊆ zhTetFinset t')
      change ((K.tets.flatMap (fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf)).filter P_f).length = 2
      refine hFlatMapUniqueTwo K.tets (fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf) P_f t_star
        hNodupTets ht_star_mem ?_ ?_
      · rw [hEmit_star, List.filter_map, List.length_map]
        let F_k := (List.finRange (ch.length - 1)).filter (P_f ∘ g)
        change F_k.length = 2
        have hnd_Fk : F_k.Nodup := (List.nodup_finRange _).filter _
        have hset_Fk : F_k.toFinset = {idx₁, idx₂} := by
          ext k
          simp only [F_k, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
            Function.comp_apply, P_f, decide_eq_true_eq, hg_iff, Finset.mem_insert,
            Finset.mem_singleton]
        rw [← List.toFinset_card_of_nodup hnd_Fk, hset_Fk]
        exact Finset.card_pair hidx_ne
      · intro t ht hne_t t' ht'
        dsimp only [P_f]
        rw [Bool.eq_false_iff]
        intro htrue
        have hQ_t := hPinParent t ht t' ht' (of_decide_eq_true htrue)
        exact hne_t (hFinsetInj t ht t_star ht_star_mem (hQ_t.trans hQ_star.symm))
    · 
      intro t'₁ ht'₁ t'₂ ht'₂ hne12 p q r hpqr ⟨ho₁, ho₂⟩
      have hsub₁ : f' ⊆ zhTetFinset t'₁ := hpqr ▸ hOriSub (N_out + N₂) t'₁ p q r ho₁
      have hsub₂ : f' ⊆ zhTetFinset t'₂ := hpqr ▸ hOriSub (N_out + N₂) t'₂ p q r ho₂
      rcases List.mem_flatMap.mp ht'₁ with ⟨t₁, ht₁, ht'₁_emit⟩
      rcases List.mem_flatMap.mp ht'₂ with ⟨t₂, ht₂, ht'₂_emit⟩
      have ht₁_eq : t₁ = t_star :=
        hFinsetInj t₁ ht₁ t_star ht_star_mem
          ((hPinParent t₁ ht₁ t'₁ ht'₁_emit hsub₁).trans hQ_star.symm)
      have ht₂_eq : t₂ = t_star :=
        hFinsetInj t₂ ht₂ t_star ht_star_mem
          ((hPinParent t₂ ht₂ t'₂ ht'₂_emit hsub₂).trans hQ_star.symm)
      rw [ht₁_eq, hEmit_star] at ht'₁_emit
      rw [ht₂_eq, hEmit_star] at ht'₂_emit
      rcases List.mem_map.mp ht'₁_emit with ⟨k₁, _, rfl⟩
      rcases List.mem_map.mp ht'₂_emit with ⟨k₂, _, rfl⟩
      have hk₁_or := (hg_iff k₁).mp hsub₁
      have hk₂_or := (hg_iff k₂).mp hsub₂
      have hk12_ne : k₁ ≠ k₂ := fun h => hne12 (congrArg g h)
      have hk_pair : (k₁ = idx₁ ∧ k₂ = idx₂) ∨ (k₁ = idx₂ ∧ k₂ = idx₁) := by
        rcases hk₁_or with rfl | rfl <;> rcases hk₂_or with rfl | rfl
        · exact absurd rfl hk12_ne
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hk12_ne

      let c_prev : Fin (N_out + N₂) := vMap (ch[k₀ - 1]'(by omega))
      let c_mid  : Fin (N_out + N₂) := vMap (ch[k₀]'hk₀)
      let c_next : Fin (N_out + N₂) := vMap (ch[k₀ + 1]'hk₀_lt)
      let idx5 : Fin 5 → Fin (N_out + N₂) := ![emb_out w₀, emb_out w₁, c_prev, c_mid, c_next]
      have hc_pm : c_prev ≠ c_mid := by
        intro h
        have hi := (List.Nodup.getElem_inj_iff hch_nd).mp (hInj_vMap h)
        omega
      have hc_pn : c_prev ≠ c_next := by
        intro h
        have hi := (List.Nodup.getElem_inj_iff hch_nd).mp (hInj_vMap h)
        omega
      have hc_mn : c_mid ≠ c_next := by
        intro h
        have hi := (List.Nodup.getElem_inj_iff hch_nd).mp (hInj_vMap h)
        omega
      have hInj5 : Function.Injective idx5 := by
        intro i j hij
        fin_cases i <;> fin_cases j
        all_goals dsimp only [idx5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_succ] at hij
        · rfl
        · exact absurd (hInj_emb hij) hw01_ne
        · exact absurd hij (hEmb_ne_vMap _ _)
        · exact absurd hij (hEmb_ne_vMap _ _)
        · exact absurd hij (hEmb_ne_vMap _ _)
        · exact absurd (hInj_emb hij.symm) hw01_ne
        · rfl
        · exact absurd hij (hEmb_ne_vMap _ _)
        · exact absurd hij (hEmb_ne_vMap _ _)
        · exact absurd hij (hEmb_ne_vMap _ _)
        · exact absurd hij.symm (hEmb_ne_vMap _ _)
        · exact absurd hij.symm (hEmb_ne_vMap _ _)
        · rfl
        · exact absurd hij hc_pm
        · exact absurd hij hc_pn
        · exact absurd hij.symm (hEmb_ne_vMap _ _)
        · exact absurd hij.symm (hEmb_ne_vMap _ _)
        · exact absurd hij.symm hc_pm
        · rfl
        · exact absurd hij hc_mn
        · exact absurd hij.symm (hEmb_ne_vMap _ _)
        · exact absurd hij.symm (hEmb_ne_vMap _ _)
        · exact absurd hij.symm hc_pn
        · exact absurd hij.symm hc_mn
        · rfl

      have hg1_eq : g idx₁ = (idx5 0, idx5 1, idx5 2, idx5 3) := by
        dsimp only [g, idx5, c_prev, c_mid, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_succ]
        have h3 : ch[idx₁.val + 1]'(Nat.add_lt_of_lt_sub idx₁.isLt) = ch[k₀]'hk₀ :=
          hGetEq (idx₁.val + 1) k₀ _ hk₀ (by dsimp only [idx₁]; omega)
        rw [h3]
        rfl
      have hg2_eq : g idx₂ = (idx5 0, idx5 1, idx5 3, idx5 4) := by
        dsimp only [g, idx5, c_mid, c_next, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_succ]
        rfl
      have hf'_idx5 : ∀ z ∈ f', ∃ j : Fin 5, idx5 j = z := by
        intro z hz
        rw [hf'_eq] at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · have hm : emb_out x₀ ∈ ({emb_out w₀, emb_out w₁} : Finset (Fin (N_out + N₂))) := by
            rw [hemb_w01]; simp
          rcases Finset.mem_insert.mp hm with h | h
          · exact ⟨0, h.symm⟩
          · exact ⟨1, (Finset.mem_singleton.mp h).symm⟩
        · have hm : emb_out x₁ ∈ ({emb_out w₀, emb_out w₁} : Finset (Fin (N_out + N₂))) := by
            rw [hemb_w01]; simp
          rcases Finset.mem_insert.mp hm with h | h
          · exact ⟨0, h.symm⟩
          · exact ⟨1, (Finset.mem_singleton.mp h).symm⟩
        · refine ⟨3, ?_⟩
          dsimp only [idx5, c_mid]
          exact congrArg vMap huk₀
      obtain ⟨p₅, hp₅⟩ := hf'_idx5 p (hpqr ▸ Finset.mem_insert_self _ _)
      obtain ⟨q₅, hq₅⟩ := hf'_idx5 q (hpqr ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      obtain ⟨r₅, hr₅⟩ := hf'_idx5 r
        (hpqr ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have hboth : zhTetHasOrientedFace (g idx₁) p q r = true ∧
          zhTetHasOrientedFace (g idx₂) p q r = true := by
        rcases hk_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨ho₁, ho₂⟩
        · exact ⟨ho₂, ho₁⟩
      rw [hg1_eq, hg2_eq, ← hp₅, ← hq₅, ← hr₅, hOriInj idx5 hInj5, hOriInj idx5 hInj5] at hboth
      exact hWallCancel5 p₅ q₅ r₅ hboth

  
  have hPillarCorner : ∀ (a : Fin C₁.card),
      S_u = {a} →
      (∃ t' ∈ tets', f' ⊆ zhTetFinset t') →
      (tets'.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2 ∧
      (∀ t'₁ ∈ tets', ∀ t'₂ ∈ tets', t'₁ ≠ t'₂ → ∀ p q r : Fin (N_out + N₂),
        ({p, q, r} : Finset (Fin (N_out + N₂))) = f' →
        ¬ (zhTetHasOrientedFace t'₁ p q r = true ∧ zhTetHasOrientedFace t'₂ p q r = true)) := by
    intro a hSu_a hEx
    
    have hpu_carr : p_u ∈ simplexCarrier C₁.card {a} :=
      (hSu_carr_iff {a}).mpr (by rw [hSu_a])
    have hpu_zero : ∀ i : Fin C₁.card, i ≠ a → p_u i = 0 :=
      fun i hi => hpu_carr.2.2 i (by simpa only [Finset.mem_singleton] using hi)
    have hpu_one : p_u a = 1 := by
      have hsum_single := Finset.sum_eq_single a
        (fun i _ hi => hpu_zero i hi)
        (fun ha_abs => absurd (Finset.mem_univ a) ha_abs)
      linarith
    have hpu_eq : p_u = Pi.single a 1 := by
      funext i
      by_cases hi : i = a
      · subst hi; rw [hpu_one, Pi.single_eq_same]
      · rw [hpu_zero i hi, Pi.single_eq_of_ne hi]
    have hu_eq : u = cornerOf a := hCorner_uniq a u hpu_eq
    let F : Finset (Fin K.n) := {x₀.1, x₁.1, vOf a}
    have hF_card : F.card = 3 := by
      have hx0_ne_x1 : x₀.1 ≠ x₁.1 := fun h => hx01_ne (Subtype.ext h)
      have hx0_ne_va : x₀.1 ≠ vOf a := fun h => x₀.2 (h ▸ hvOf_mem a)
      have hx1_ne_va : x₁.1 ≠ vOf a := fun h => x₁.2 (h ▸ hvOf_mem a)
      dsimp only [F]
      rw [Finset.card_insert_of_notMem (by simp [hx0_ne_x1, hx0_ne_va]),
          Finset.card_insert_of_notMem (by simp [hx1_ne_va]),
          Finset.card_singleton]
    have hf'_img : f' = F.image mapV := by
      rw [hf'_eq]
      dsimp only [F]
      simp only [Finset.image_insert, Finset.image_singleton, hmapV_out x₀, hmapV_out x₁,
        hmapV_in a, ← hu_eq]

    
    have hCaseA : ∀ t ∈ K.tets, ¬ (F ⊆ zhTetFinset t) →
        ∀ t' ∈ fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t, ¬ (f' ⊆ zhTetFinset t') := by
      intro t _ hnotF t' ht' hf'_sub
      apply hnotF
      rcases hEmitBack t t' ht' hf'_sub with ⟨a', hSu_a', ht_sub⟩ | ⟨a', b', hSu_ab', ht_sub⟩
      · have ha_eq : a = a' := Finset.singleton_injective (hSu_a.symm.trans hSu_a')
        subst ha_eq
        exact ht_sub
      · rw [hSu_a] at hSu_ab'
        have ha_mem := hSu_ab' (Finset.mem_singleton_self a)
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
        intro w hw
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact ht_sub (by simp)
        · exact ht_sub (by simp)
        · rcases ha_mem with rfl | rfl <;> exact ht_sub (by simp)

    
    have hCaseB : ∀ t ∈ K.tets, F ⊆ zhTetFinset t →
        ∃ t'_t : Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂),
          ((fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t).filter
            (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 ∧
          (∀ t' ∈ fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t,
            f' ⊆ zhTetFinset t' → t' = t'_t) ∧
          (∀ p ∈ F, ∀ q ∈ F, ∀ r ∈ F,
            zhTetHasOrientedFace t'_t (mapV p) (mapV q) (mapV r) =
              zhTetHasOrientedFace t p q r) := by
      intro t ht hF_sub
      have ht_card4 : (zhTetFinset t).card = 4 := hCard4K t ht
      have hlen_sum : (inC_of t).length + (outC_of t).length = 4 :=
        (hLen_inC_outC t).trans ht_card4
      have ha_inC : a ∈ inC_of t :=
        (hMem_inC t a).mpr (hF_sub (by simp [F]))
      have hin_ge1 : 1 ≤ (inC_of t).length := List.length_pos_of_mem ha_inC
      have hx0_outC : x₀ ∈ outC_of t := (hMem_outC t x₀).mpr (hF_sub (by simp [F]))
      have hx1_outC : x₁ ∈ outC_of t := (hMem_outC t x₁).mpr (hF_sub (by simp [F]))
      have hout_ge2 : 2 ≤ (outC_of t).length := by
        rw [← List.toFinset_card_of_nodup (hNodup_outC t)]
        have hsub_pair : ({x₀, x₁} : Finset {w : Fin K.n // w ∉ C₁}) ⊆ (outC_of t).toFinset := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simpa only [List.mem_toFinset]
        exact le_trans (by rw [Finset.card_pair hx01_ne]) (Finset.card_le_card hsub_pair)
      have hin_12 : (inC_of t).length = 1 ∨ (inC_of t).length = 2 := by omega
      rcases hin_12 with hin1 | hin2
      · 
        have hout3 : (outC_of t).length = 3 := by omega
        rcases hin_eq : inC_of t with _ | ⟨a', _ | _⟩
        · rw [hin_eq] at hin1; cases hin1
        · rcases hout_eq : outC_of t with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, _ | _⟩⟩⟩
          · rw [hout_eq] at hout3; cases hout3
          · rw [hout_eq] at hout3; cases hout3
          · rw [hout_eq] at hout3; cases hout3
          · let t'_t : Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂) :=
              (mapV t.1, mapV t.2.1, mapV t.2.2.1, mapV t.2.2.2)
            have hEmit1 : fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t = [t'_t] := by
              rw [hEmitEq t, hin_eq, hout_eq]
            have hf'_sub_t' : f' ⊆ zhTetFinset t'_t := by
              rw [hf'_img, hMapTetFinset t]
              exact Finset.image_subset_image hF_sub
            refine ⟨t'_t, ?_, ?_, ?_⟩
            · rw [hEmit1, List.filter_cons, if_pos (decide_eq_true hf'_sub_t'), List.filter_nil]
              rfl
            · intro t' ht' _
              rw [hEmit1] at ht'
              exact List.mem_singleton.mp ht'
            · intro p _ q _ r _
              exact hOriInj mapV hInj_mapV t.1 t.2.1 t.2.2.1 t.2.2.2 p q r
          · rw [hout_eq] at hout3; simp at hout3
        · rw [hin_eq] at hin1; simp at hin1
      · 
        have hout2 : (outC_of t).length = 2 := by omega
        have hsort := hSort_inC t
        have hnd_out := hNodup_outC t
        rcases hin_eq : inC_of t with _ | ⟨a', _ | ⟨b', _ | _⟩⟩
        · rw [hin_eq] at hin2; cases hin2
        · rw [hin_eq] at hin2; cases hin2
        · rcases hout_eq : outC_of t with _ | ⟨x_a, _ | ⟨x_b, _ | _⟩⟩
          · rw [hout_eq] at hout2; cases hout2
          · rw [hout_eq] at hout2; cases hout2
          · rw [hin_eq] at hsort ha_inC
            rw [hout_eq] at hnd_out hx0_outC hx1_outC
            have ha'b' : a' < b' :=
              (List.pairwise_cons.mp hsort).1 b' (List.mem_singleton_self _)
            have hab'_ne : a' ≠ b' := ne_of_lt ha'b'
            have hxab_ne : x_a ≠ x_b := by
              intro h; exact (List.nodup_cons.mp hnd_out).1 (by simp [h])
            have hxab_set : ({x_a, x_b} : Finset {w : Fin K.n // w ∉ C₁}) = {x₀, x₁} := by
              apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
              · intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · simpa only [List.mem_cons, List.mem_nil_iff, or_false, Finset.mem_insert,
                    Finset.mem_singleton] using hx0_outC
                · simpa only [List.mem_cons, List.mem_nil_iff, or_false, Finset.mem_insert,
                    Finset.mem_singleton] using hx1_outC
              · rw [Finset.card_pair hxab_ne, Finset.card_pair hx01_ne]
            have hva'_t : vOf a' ∈ zhTetFinset t :=
              (hMem_inC t a').mp (by rw [hin_eq]; simp)
            have hvb'_t : vOf b' ∈ zhTetFinset t :=
              (hMem_inC t b').mp (by rw [hin_eq]; simp)
            have hxa_t : x_a.1 ∈ zhTetFinset t :=
              (hMem_outC t x_a).mp (by rw [hout_eq]; simp)
            have hxb_t : x_b.1 ∈ zhTetFinset t :=
              (hMem_outC t x_b).mp (by rw [hout_eq]; simp)

            
            let idx_t : Fin 4 → Fin K.n := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
            have hImg_idxt : (Finset.univ : Finset (Fin 4)).image idx_t = zhTetFinset t := by
              ext v
              constructor
              · rintro hv
                rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
                fin_cases j <;> simp [idx_t, zhTetFinset]
              · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
                rintro (rfl | rfl | rfl | rfl)
                · exact Finset.mem_image_of_mem idx_t (Finset.mem_univ 0)
                · exact Finset.mem_image_of_mem idx_t (Finset.mem_univ 1)
                · exact Finset.mem_image_of_mem idx_t (Finset.mem_univ 2)
                · exact Finset.mem_image_of_mem idx_t (Finset.mem_univ 3)
            have hInj_idxt : Function.Injective idx_t := by
              have hinjOn : Set.InjOn idx_t ↑(Finset.univ : Finset (Fin 4)) := by
                apply Finset.injOn_of_card_image_eq
                rw [hImg_idxt, ht_card4]
                rfl
              exact fun j₁ j₂ h => hinjOn (Finset.mem_univ j₁) (Finset.mem_univ j₂) h
            obtain ⟨i_xa, _, h_ixa⟩ := Finset.mem_image.mp (hImg_idxt.symm ▸ hxa_t)
            obtain ⟨i_xb, _, h_ixb⟩ := Finset.mem_image.mp (hImg_idxt.symm ▸ hxb_t)
            obtain ⟨i_a, _, h_ia⟩ := Finset.mem_image.mp (hImg_idxt.symm ▸ hva'_t)
            obtain ⟨i_b, _, h_ib⟩ := Finset.mem_image.mp (hImg_idxt.symm ▸ hvb'_t)
            have h_xa_xb : i_xa ≠ i_xb := fun h =>
              hxab_ne (Subtype.ext (h_ixa.symm.trans ((congrArg idx_t h).trans h_ixb)))
            have h_xa_a : i_xa ≠ i_a := fun h =>
              x_a.2 ((h_ixa.symm.trans ((congrArg idx_t h).trans h_ia)) ▸ hvOf_mem a')
            have h_xa_b : i_xa ≠ i_b := fun h =>
              x_a.2 ((h_ixa.symm.trans ((congrArg idx_t h).trans h_ib)) ▸ hvOf_mem b')
            have h_xb_a : i_xb ≠ i_a := fun h =>
              x_b.2 ((h_ixb.symm.trans ((congrArg idx_t h).trans h_ia)) ▸ hvOf_mem a')
            have h_xb_b : i_xb ≠ i_b := fun h =>
              x_b.2 ((h_ixb.symm.trans ((congrArg idx_t h).trans h_ib)) ▸ hvOf_mem b')
            have h_a_b : i_a ≠ i_b := fun h =>
              hab'_ne (hInj_vOf (h_ia.symm.trans ((congrArg idx_t h).trans h_ib)))
            have hUniv4 : ∀ j : Fin 4, j = i_xa ∨ j = i_xb ∨ j = i_a ∨ j = i_b := by
              let S4 : Finset (Fin 4) := {i_xa, i_xb, i_a, i_b}
              have hS4_card : S4.card = 4 := by
                dsimp only [S4]
                rw [Finset.card_insert_of_notMem (by simp [h_xa_xb, h_xa_a, h_xa_b]),
                    Finset.card_insert_of_notMem (by simp [h_xb_a, h_xb_b]),
                    Finset.card_insert_of_notMem (by simp [h_a_b]),
                    Finset.card_singleton]
              have hS4_eq : S4 = Finset.univ :=
                Finset.eq_of_subset_of_card_le (Finset.subset_univ S4) (by rw [hS4_card]; rfl)
              intro j
              have hj : j ∈ S4 := by rw [hS4_eq]; exact Finset.mem_univ j
              simpa only [S4, Finset.mem_insert, Finset.mem_singleton] using hj

            
            have hOri_t_std : zhTetHasOrientedFace t x_b.1 (vOf a') (vOf b') =
                zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i_xb i_a i_b := by
              have ht_tup : t = (idx_t 0, idx_t 1, idx_t 2, idx_t 3) := rfl
              rw [ht_tup, ← h_ixb, ← h_ia, ← h_ib]
              exact hOriInj idx_t hInj_idxt 0 1 2 3 i_xb i_a i_b
            let b_ori : Bool := zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i_xb i_a i_b
            let w₀ := if zhTetHasOrientedFace t x_b.1 (vOf a') (vOf b') = true then x_a else x_b
            let w₁ := if zhTetHasOrientedFace t x_b.1 (vOf a') (vOf b') = true then x_b else x_a
            let i_w0 : Fin 4 := if b_ori = true then i_xa else i_xb
            let i_w1 : Fin 4 := if b_ori = true then i_xb else i_xa
            have h_idx_w0 : idx_t i_w0 = w₀.1 := by
              dsimp only [i_w0, w₀, b_ori]
              rw [hOri_t_std]
              split_ifs
              · exact h_ixa
              · exact h_ixb
            have h_idx_w1 : idx_t i_w1 = w₁.1 := by
              dsimp only [i_w1, w₁, b_ori]
              rw [hOri_t_std]
              split_ifs
              · exact h_ixb
              · exact h_ixa
            have hi_w0_ne_a : i_w0 ≠ i_a := by dsimp only [i_w0]; split_ifs; exact h_xa_a; exact h_xb_a
            have hi_w0_ne_b : i_w0 ≠ i_b := by dsimp only [i_w0]; split_ifs; exact h_xa_b; exact h_xb_b
            have hi_w1_ne_a : i_w1 ≠ i_a := by dsimp only [i_w1]; split_ifs; exact h_xb_a; exact h_xa_a
            have hi_w1_ne_b : i_w1 ≠ i_b := by dsimp only [i_w1]; split_ifs; exact h_xb_b; exact h_xa_b
            have hw01_set : ({w₀, w₁} : Finset {w : Fin K.n // w ∉ C₁}) = {x₀, x₁} := by
              rw [← hxab_set]
              dsimp only [w₀, w₁]
              split_ifs
              · rfl
              · exact Finset.pair_comm x_b x_a
            have hemb_w01 : ({emb_out w₀, emb_out w₁} : Finset (Fin (N_out + N₂))) =
                {emb_out x₀, emb_out x₁} := by
              have himg := congrArg (fun s => s.image emb_out) hw01_set
              simpa only [Finset.image_insert, Finset.image_singleton] using himg

            
            have hde_a'b' : (a', b') ∈ combDirEdges tris_ori :=
              hDirEdge t ht a' b' ha'b' hva'_t hvb'_t
            let ch := fc1tpzChCan tris₂ ι_surf a' b'
            obtain ⟨hch_len2, hch_nd, hch_0, hch_L, _⟩ := hChCanOfEdge a' b' hde_a'b'
            change 2 ≤ ch.length at hch_len2
            change ch.Nodup at hch_nd
            have hGetEq : ∀ (i j : ℕ) (hi : i < ch.length) (hj : j < ch.length),
                i = j → ch[i]'hi = ch[j]'hj := by
              intro i j hi hj hij; subst hij; rfl
            have h0_lt : 0 < ch.length := by omega
            have hL_lt : ch.length - 1 < ch.length := by omega
            have hch0_corner : ch[0]'h0_lt = cornerOf a' :=
              hCorner_uniq a' (ch[0]'h0_lt) (hch_0 h0_lt)
            have hchL_corner : ch[ch.length - 1]'hL_lt = cornerOf b' :=
              hCorner_uniq b' (ch[ch.length - 1]'hL_lt) (hch_L hL_lt)
            let g : Fin (ch.length - 1) →
                Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂) := fun k =>
              (emb_out w₀, emb_out w₁,
               vMap (ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
               vMap (ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)))
            have hEmit2 : fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t =
                (List.finRange (ch.length - 1)).map g := by
              rw [hEmitEq t, hin_eq, hout_eq]
            have hg_sub_iff : ∀ k : Fin (ch.length - 1),
                f' ⊆ zhTetFinset (g k) ↔
                  (u = ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)) ∨
                   u = ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)) := by
              intro k
              rw [hf'_eq]
              constructor
              · intro hsub
                have hu_gk : vMap u ∈ zhTetFinset (g k) :=
                  hsub (Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
                dsimp only [g, zhTetFinset] at hu_gk
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu_gk
                rcases hu_gk with h | h | h | h
                · exact absurd h.symm (hEmb_ne_vMap _ _)
                · exact absurd h.symm (hEmb_ne_vMap _ _)
                · exact Or.inl (hInj_vMap h)
                · exact Or.inr (hInj_vMap h)
              · intro hu_or z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                have hpair : z = emb_out x₀ ∨ z = emb_out x₁ → z ∈ zhTetFinset (g k) := by
                  intro hz_out
                  have hz_mem : z ∈ ({emb_out x₀, emb_out x₁} : Finset (Fin (N_out + N₂))) := by
                    simp only [Finset.mem_insert, Finset.mem_singleton]; exact hz_out
                  rw [← hemb_w01] at hz_mem
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
                  dsimp only [g, zhTetFinset]
                  simp only [Finset.mem_insert, Finset.mem_singleton]
                  tauto
                rcases hz with rfl | rfl | rfl
                · exact hpair (Or.inl rfl)
                · exact hpair (Or.inr rfl)
                · dsimp only [g, zhTetFinset]
                  simp only [Finset.mem_insert, Finset.mem_singleton]
                  rcases hu_or with h0 | h1
                  · exact Or.inr (Or.inr (Or.inl (congrArg vMap h0)))
                  · exact Or.inr (Or.inr (Or.inr (congrArg vMap h1)))

            
            have ha_cases : a = a' ∨ a = b' := by
              simpa only [List.mem_cons, List.mem_nil_iff, or_false] using ha_inC
            rcases ha_cases with rfl | rfl
            · 
              let k_star : Fin (ch.length - 1) := ⟨0, by omega⟩
              have hk_iff : ∀ k : Fin (ch.length - 1),
                  f' ⊆ zhTetFinset (g k) ↔ k = k_star := by
                intro k
                rw [hg_sub_iff k, hu_eq, ← hch0_corner]
                constructor
                · rintro (h | h)
                  · exact Fin.ext ((List.Nodup.getElem_inj_iff hch_nd).mp h).symm
                  · have h1 := (List.Nodup.getElem_inj_iff hch_nd).mp h
                    omega
                · rintro rfl
                  exact Or.inl rfl
              let ψ₀ : Fin 4 → Fin (N_out + N₂) := fun j =>
                if j = i_b then vMap (ch[1]'(by omega)) else mapV (idx_t j)
              have hch01_ne : ch[0]'h0_lt ≠ ch[1]'(by omega) := by
                intro h
                have hi := (List.Nodup.getElem_inj_iff hch_nd).mp h
                omega
              have hInj_ψ₀ : Function.Injective ψ₀ := by
                intro j₁ j₂ h12
                dsimp only [ψ₀] at h12
                split_ifs at h12 with hb1 hb2
                · exact hb1.trans hb2.symm
                · exfalso
                  rcases hUniv4 j₂ with rfl | rfl | rfl | rfl
                  · rw [h_ixa, hmapV_out x_a] at h12
                    exact hEmb_ne_vMap x_a _ h12.symm
                  · rw [h_ixb, hmapV_out x_b] at h12
                    exact hEmb_ne_vMap x_b _ h12.symm
                  · rw [h_ia, hmapV_in a, ← hch0_corner] at h12
                    exact hch01_ne (hInj_vMap h12).symm
                  · exact hb2 rfl
                · exfalso
                  rcases hUniv4 j₁ with rfl | rfl | rfl | rfl
                  · rw [h_ixa, hmapV_out x_a] at h12
                    exact hEmb_ne_vMap x_a _ h12
                  · rw [h_ixb, hmapV_out x_b] at h12
                    exact hEmb_ne_vMap x_b _ h12
                  · rw [h_ia, hmapV_in a, ← hch0_corner] at h12
                    exact hch01_ne (hInj_vMap h12)
                  · exact hb1 rfl
                · exact hInj_idxt (hInj_mapV h12)
              have hgk_ψ₀ : g k_star = (ψ₀ i_w0, ψ₀ i_w1, ψ₀ i_a, ψ₀ i_b) := by
                dsimp only [g, k_star, ψ₀]
                rw [if_neg hi_w0_ne_b, if_neg hi_w1_ne_b, if_neg h_a_b, if_pos rfl,
                    h_idx_w0, hmapV_out w₀, h_idx_w1, hmapV_out w₁,
                    h_ia, hmapV_in a, ← hch0_corner]
              have hF_lift0 : ∀ v ∈ F, ∃ jv : Fin 4, idx_t jv = v ∧ ψ₀ jv = mapV v := by
                intro v hv
                simp only [F, Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl
                · have hx0_ab : x₀ ∈ ({x_a, x_b} : Finset {w : Fin K.n // w ∉ C₁}) := by
                    rw [hxab_set]; simp
                  rcases Finset.mem_insert.mp hx0_ab with hx | hx
                  · refine ⟨i_xa, h_ixa.trans (congrArg Subtype.val hx.symm), ?_⟩
                    dsimp only [ψ₀]; rw [if_neg h_xa_b, h_ixa, hx]
                  · have hx' := Finset.mem_singleton.mp hx
                    refine ⟨i_xb, h_ixb.trans (congrArg Subtype.val hx'.symm), ?_⟩
                    dsimp only [ψ₀]; rw [if_neg h_xb_b, h_ixb, hx']
                · have hx1_ab : x₁ ∈ ({x_a, x_b} : Finset {w : Fin K.n // w ∉ C₁}) := by
                    rw [hxab_set]; simp
                  rcases Finset.mem_insert.mp hx1_ab with hx | hx
                  · refine ⟨i_xa, h_ixa.trans (congrArg Subtype.val hx.symm), ?_⟩
                    dsimp only [ψ₀]; rw [if_neg h_xa_b, h_ixa, hx]
                  · have hx' := Finset.mem_singleton.mp hx
                    refine ⟨i_xb, h_ixb.trans (congrArg Subtype.val hx'.symm), ?_⟩
                    dsimp only [ψ₀]; rw [if_neg h_xb_b, h_ixb, hx']
                · refine ⟨i_a, h_ia, ?_⟩
                  dsimp only [ψ₀]; rw [if_neg h_a_b, h_ia]
              refine ⟨g k_star, ?_, ?_, ?_⟩
              · rw [hEmit2, List.filter_map, List.length_map]
                let F_k := (List.finRange (ch.length - 1)).filter
                  ((fun t' => decide (f' ⊆ zhTetFinset t')) ∘ g)
                change F_k.length = 1
                have hnd_Fk : F_k.Nodup := (List.nodup_finRange _).filter _
                have hset_Fk : F_k.toFinset = {k_star} := by
                  ext k
                  simp only [F_k, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
                    Function.comp_apply, decide_eq_true_eq, hk_iff, Finset.mem_singleton]
                rw [← List.toFinset_card_of_nodup hnd_Fk, hset_Fk, Finset.card_singleton]
              · intro t' ht' hf'_sub
                rw [hEmit2] at ht'
                rcases List.mem_map.mp ht' with ⟨k, _, rfl⟩
                exact congrArg g ((hk_iff k).mp hf'_sub)
              · intro p hp q hq r hr
                obtain ⟨jp, hjp_idx, hjp_ψ⟩ := hF_lift0 p hp
                obtain ⟨jq, hjq_idx, hjq_ψ⟩ := hF_lift0 q hq
                obtain ⟨jr, hjr_idx, hjr_ψ⟩ := hF_lift0 r hr
                have ht_tup : t = (idx_t 0, idx_t 1, idx_t 2, idx_t 3) := rfl
                rw [hgk_ψ₀, ← hjp_ψ, ← hjq_ψ, ← hjr_ψ, hOriInj ψ₀ hInj_ψ₀]
                have hcos := hCoset4 i_xa i_xb i_a i_b h_xa_xb h_xa_a h_xa_b h_xb_a h_xb_b h_a_b
                  jp jq jr
                dsimp only at hcos
                have hw_eq : (i_w0, i_w1, i_a, i_b) =
                    ((if zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i_xb i_a i_b = true
                      then (i_xa, i_xb) else (i_xb, i_xa)).1,
                     (if zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i_xb i_a i_b = true
                      then (i_xa, i_xb) else (i_xb, i_xa)).2, i_a, i_b) := by
                  dsimp only [i_w0, i_w1, b_ori]
                  split_ifs <;> rfl
                rw [hw_eq, hcos, ht_tup, ← hjp_idx, ← hjq_idx, ← hjr_idx]
                exact (hOriInj idx_t hInj_idxt 0 1 2 3 jp jq jr).symm
            · 
              let k_star : Fin (ch.length - 1) := ⟨ch.length - 2, by omega⟩
              have hk_iff : ∀ k : Fin (ch.length - 1),
                  f' ⊆ zhTetFinset (g k) ↔ k = k_star := by
                intro k
                rw [hg_sub_iff k, hu_eq, ← hchL_corner]
                constructor
                · rintro (h | h)
                  · have h1 := (List.Nodup.getElem_inj_iff hch_nd).mp h
                    have hklt := k.isLt
                    omega
                  · have h1 := (List.Nodup.getElem_inj_iff hch_nd).mp h
                    exact Fin.ext (by dsimp only [k_star]; omega)
                · rintro rfl
                  right
                  exact hGetEq (ch.length - 1) (k_star.val + 1) hL_lt _
                    (by dsimp only [k_star]; omega)
              let ψ_L : Fin 4 → Fin (N_out + N₂) := fun j =>
                if j = i_a then vMap (ch[ch.length - 2]'(by omega)) else mapV (idx_t j)
              have hchLL_ne : ch[ch.length - 2]'(by omega) ≠ ch[ch.length - 1]'hL_lt := by
                intro h
                have hi := (List.Nodup.getElem_inj_iff hch_nd).mp h
                omega
              have hInj_ψL : Function.Injective ψ_L := by
                intro j₁ j₂ h12
                dsimp only [ψ_L] at h12
                split_ifs at h12 with ha1 ha2
                · exact ha1.trans ha2.symm
                · exfalso
                  rcases hUniv4 j₂ with rfl | rfl | rfl | rfl
                  · rw [h_ixa, hmapV_out x_a] at h12
                    exact hEmb_ne_vMap x_a _ h12.symm
                  · rw [h_ixb, hmapV_out x_b] at h12
                    exact hEmb_ne_vMap x_b _ h12.symm
                  · exact ha2 rfl
                  · rw [h_ib, hmapV_in a, ← hchL_corner] at h12
                    exact hchLL_ne (hInj_vMap h12)
                · exfalso
                  rcases hUniv4 j₁ with rfl | rfl | rfl | rfl
                  · rw [h_ixa, hmapV_out x_a] at h12
                    exact hEmb_ne_vMap x_a _ h12
                  · rw [h_ixb, hmapV_out x_b] at h12
                    exact hEmb_ne_vMap x_b _ h12
                  · exact ha1 rfl
                  · rw [h_ib, hmapV_in a, ← hchL_corner] at h12
                    exact hchLL_ne (hInj_vMap h12).symm
                · exact hInj_idxt (hInj_mapV h12)
              have hgk_ψL : g k_star = (ψ_L i_w0, ψ_L i_w1, ψ_L i_a, ψ_L i_b) := by
                dsimp only [g, ψ_L]
                rw [if_neg hi_w0_ne_a, if_neg hi_w1_ne_a, if_pos rfl, if_neg h_a_b.symm,
                    h_idx_w0, hmapV_out w₀, h_idx_w1, hmapV_out w₁,
                    h_ib, hmapV_in a, ← hchL_corner]
                have hlast : ch[k_star.val + 1]'(Nat.add_lt_of_lt_sub k_star.isLt) =
                    ch[ch.length - 1]'hL_lt :=
                  hGetEq (k_star.val + 1) (ch.length - 1) _ hL_lt (by dsimp only [k_star]; omega)
                rw [hlast]
              have hF_liftL : ∀ v ∈ F, ∃ jv : Fin 4, idx_t jv = v ∧ ψ_L jv = mapV v := by
                intro v hv
                simp only [F, Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl
                · have hx0_ab : x₀ ∈ ({x_a, x_b} : Finset {w : Fin K.n // w ∉ C₁}) := by
                    rw [hxab_set]; simp
                  rcases Finset.mem_insert.mp hx0_ab with hx | hx
                  · refine ⟨i_xa, h_ixa.trans (congrArg Subtype.val hx.symm), ?_⟩
                    dsimp only [ψ_L]; rw [if_neg h_xa_a, h_ixa, hx]
                  · have hx' := Finset.mem_singleton.mp hx
                    refine ⟨i_xb, h_ixb.trans (congrArg Subtype.val hx'.symm), ?_⟩
                    dsimp only [ψ_L]; rw [if_neg h_xb_a, h_ixb, hx']
                · have hx1_ab : x₁ ∈ ({x_a, x_b} : Finset {w : Fin K.n // w ∉ C₁}) := by
                    rw [hxab_set]; simp
                  rcases Finset.mem_insert.mp hx1_ab with hx | hx
                  · refine ⟨i_xa, h_ixa.trans (congrArg Subtype.val hx.symm), ?_⟩
                    dsimp only [ψ_L]; rw [if_neg h_xa_a, h_ixa, hx]
                  · have hx' := Finset.mem_singleton.mp hx
                    refine ⟨i_xb, h_ixb.trans (congrArg Subtype.val hx'.symm), ?_⟩
                    dsimp only [ψ_L]; rw [if_neg h_xb_a, h_ixb, hx']
                · refine ⟨i_b, h_ib, ?_⟩
                  dsimp only [ψ_L]; rw [if_neg h_a_b.symm, h_ib]
              refine ⟨g k_star, ?_, ?_, ?_⟩
              · rw [hEmit2, List.filter_map, List.length_map]
                let F_k := (List.finRange (ch.length - 1)).filter
                  ((fun t' => decide (f' ⊆ zhTetFinset t')) ∘ g)
                change F_k.length = 1
                have hnd_Fk : F_k.Nodup := (List.nodup_finRange _).filter _
                have hset_Fk : F_k.toFinset = {k_star} := by
                  ext k
                  simp only [F_k, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
                    Function.comp_apply, decide_eq_true_eq, hk_iff, Finset.mem_singleton]
                rw [← List.toFinset_card_of_nodup hnd_Fk, hset_Fk, Finset.card_singleton]
              · intro t' ht' hf'_sub
                rw [hEmit2] at ht'
                rcases List.mem_map.mp ht' with ⟨k, _, rfl⟩
                exact congrArg g ((hk_iff k).mp hf'_sub)
              · intro p hp q hq r hr
                obtain ⟨jp, hjp_idx, hjp_ψ⟩ := hF_liftL p hp
                obtain ⟨jq, hjq_idx, hjq_ψ⟩ := hF_liftL q hq
                obtain ⟨jr, hjr_idx, hjr_ψ⟩ := hF_liftL r hr
                have ht_tup : t = (idx_t 0, idx_t 1, idx_t 2, idx_t 3) := rfl
                rw [hgk_ψL, ← hjp_ψ, ← hjq_ψ, ← hjr_ψ, hOriInj ψ_L hInj_ψL]
                have hcos := hCoset4 i_xa i_xb i_a i_b h_xa_xb h_xa_a h_xa_b h_xb_a h_xb_b h_a_b
                  jp jq jr
                dsimp only at hcos
                have hw_eq : (i_w0, i_w1, i_a, i_b) =
                    ((if zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i_xb i_a i_b = true
                      then (i_xa, i_xb) else (i_xb, i_xa)).1,
                     (if zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i_xb i_a i_b = true
                      then (i_xa, i_xb) else (i_xb, i_xa)).2, i_a, i_b) := by
                  dsimp only [i_w0, i_w1, b_ori]
                  split_ifs <;> rfl
                rw [hw_eq, hcos, ht_tup, ← hjp_idx, ← hjq_idx, ← hjr_idx]
                exact (hOriInj idx_t hInj_idxt 0 1 2 3 jp jq jr).symm
          · rw [hout_eq] at hout2; simp at hout2
        · rw [hin_eq] at hin2; simp at hin2

    
    rcases hEx with ⟨t'_ex, ht'_ex_mem, hf'_ex_sub⟩
    rcases List.mem_flatMap.mp ht'_ex_mem with ⟨t_w, ht_w, ht'_ex_emit⟩
    have hF_tw : F ⊆ zhTetFinset t_w := by
      by_contra hnotF
      exact hCaseA t_w ht_w hnotF t'_ex ht'_ex_emit hf'_ex_sub
    have hNotBdryF : ¬ K.isBdryFace F := by
      intro hBdry
      have hva_tw : vOf a ∈ zhTetFinset t_w := hF_tw (by simp [F])
      have hne_X0 : (zhTetFinset t_w ∩ X₀).Nonempty :=
        ⟨vOf a, Finset.mem_inter.mpr ⟨hva_tw, hC1_sub_X0 (hvOf_mem a)⟩⟩
      exact (hStarX0 t_w ht_w hne_X0).2 (vOf a) hva_tw F hBdry (by simp [F])
    have hMultF2 : (K.tets.filter (fun t => decide (F ⊆ zhTetFinset t))).length = 2 := by
      rcases hMultK F hF_card ⟨t_w, ht_w, hF_tw⟩ with h1 | h2
      · exfalso; exact hNotBdryF ⟨hF_card, h1⟩
      · exact h2

    constructor
    · change ((K.tets.flatMap (fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf)).filter
          (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2
      rw [hFlatMapLenEq K.tets (fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf)
            (fun t => decide (F ⊆ zhTetFinset t))
            (fun t' => decide (f' ⊆ zhTetFinset t')) ?_ ?_]
      · exact hMultF2
      · intro t ht hfalse
        have hnotF : ¬ (F ⊆ zhTetFinset t) := by
          intro hF; rw [decide_eq_true hF] at hfalse; cases hfalse
        have hnil : (fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t).filter
            (fun t' => decide (f' ⊆ zhTetFinset t')) = [] := by
          rw [List.filter_eq_nil_iff]
          intro t' ht' htrue
          exact hCaseA t ht hnotF t' ht' (of_decide_eq_true htrue)
        rw [hnil, List.length_nil]
      · intro t ht htrue
        obtain ⟨_, hlen1, _, _⟩ := hCaseB t ht (of_decide_eq_true htrue)
        exact hlen1
    · intro t'₁ ht'₁ t'₂ ht'₂ hne12 p' q' r' hpqr ⟨ho₁, ho₂⟩
      have hsub₁ : f' ⊆ zhTetFinset t'₁ := hpqr ▸ hOriSub (N_out + N₂) t'₁ p' q' r' ho₁
      have hsub₂ : f' ⊆ zhTetFinset t'₂ := hpqr ▸ hOriSub (N_out + N₂) t'₂ p' q' r' ho₂
      rcases List.mem_flatMap.mp ht'₁ with ⟨t₁, ht₁, ht'₁_emit⟩
      rcases List.mem_flatMap.mp ht'₂ with ⟨t₂, ht₂, ht'₂_emit⟩
      have hF₁ : F ⊆ zhTetFinset t₁ := by
        by_contra hn; exact hCaseA t₁ ht₁ hn t'₁ ht'₁_emit hsub₁
      have hF₂ : F ⊆ zhTetFinset t₂ := by
        by_contra hn; exact hCaseA t₂ ht₂ hn t'₂ ht'₂_emit hsub₂
      obtain ⟨t'_t1, _, huniq₁, hori₁⟩ := hCaseB t₁ ht₁ hF₁
      obtain ⟨t'_t2, _, huniq₂, hori₂⟩ := hCaseB t₂ ht₂ hF₂
      have ht'₁_eq : t'₁ = t'_t1 := huniq₁ t'₁ ht'₁_emit hsub₁
      have ht'₂_eq : t'₂ = t'_t2 := huniq₂ t'₂ ht'₂_emit hsub₂
      have ht12_ne : t₁ ≠ t₂ := by
        intro hEq
        subst hEq
        have hsame : t'_t1 = t'_t2 := by
          rw [← ht'₁_eq]
          exact huniq₂ t'₁ ht'₁_emit hsub₁
        exact hne12 (ht'₁_eq.trans (hsame.trans ht'₂_eq.symm))
      have hp'_mem : p' ∈ F.image mapV := by rw [← hf'_img, ← hpqr]; simp
      have hq'_mem : q' ∈ F.image mapV := by rw [← hf'_img, ← hpqr]; simp
      have hr'_mem : r' ∈ F.image mapV := by rw [← hf'_img, ← hpqr]; simp
      rcases Finset.mem_image.mp hp'_mem with ⟨p, hpF, rfl⟩
      rcases Finset.mem_image.mp hq'_mem with ⟨q, hqF, rfl⟩
      rcases Finset.mem_image.mp hr'_mem with ⟨r, hrF, rfl⟩
      rw [ht'₁_eq, hori₁ p hpF q hqF r hrF] at ho₁
      rw [ht'₂_eq, hori₂ p hpF q hqF r hrF] at ho₂
      exact hOrientK t₁ ht₁ t₂ ht₂ ht12_ne p q r ⟨ho₁, ho₂⟩

  
  have hMain : (∃ t' ∈ tets', f' ⊆ zhTetFinset t') →
      (tets'.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2 ∧
      (∀ t'₁ ∈ tets', ∀ t'₂ ∈ tets', t'₁ ≠ t'₂ → ∀ a b c : Fin (N_out + N₂),
        ({a, b, c} : Finset (Fin (N_out + N₂))) = f' →
        ¬ (zhTetHasOrientedFace t'₁ a b c = true ∧ zhTetHasOrientedFace t'₂ a b c = true)) := by
    intro hEx
    have hSu_12 : S_u.card = 1 ∨ S_u.card = 2 := by
      rcases hEx with ⟨t', ht'_mem, hf'_sub⟩
      rcases List.mem_flatMap.mp ht'_mem with ⟨t, _, ht'_emit⟩
      rcases hEmitBack t t' ht'_emit hf'_sub with ⟨a', hSu1, _⟩ | ⟨a', b', hSu_sub, _⟩
      · left; rw [hSu1, Finset.card_singleton]
      · have hle2 : S_u.card ≤ 2 := by
          have h1 := Finset.card_le_card hSu_sub
          have h2 : ({a', b'} : Finset (Fin C₁.card)).card ≤ ({b'} : Finset (Fin C₁.card)).card + 1 :=
            Finset.card_insert_le a' {b'}
          rw [Finset.card_singleton] at h2
          omega
        omega
    rcases hSu_12 with hc1 | hc2
    · rcases Finset.card_eq_one.mp hc1 with ⟨a, hSu_a⟩
      exact hPillarCorner a hSu_a hEx
    · rcases Finset.card_eq_two.mp hc2 with ⟨a, b, hab_ne, hSu_ab⟩
      rcases lt_or_gt_of_ne hab_ne with hab | hba
      · exact hPillarChain a b hab hSu_ab hEx
      · rw [Finset.pair_comm] at hSu_ab
        exact hPillarChain b a hba hSu_ab hEx

  exact ⟨fun hEx => (hMain hEx).1,
    fun t'₁ ht'₁ t'₂ ht'₂ hne a b c habc ⟨ho₁, ho₂⟩ =>
      (hMain ⟨t'₁, ht'₁, habc ▸ hOriSub (N_out + N₂) t'₁ a b c ho₁⟩).2
        t'₁ ht'₁ t'₂ ht'₂ hne a b c habc ⟨ho₁, ho₂⟩⟩


theorem fc1tpzb_type21_faces_mult_and_orient : ∀ (W₁₁ : ZHCombMan3)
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
       ∀ f' : Finset (Fin K'.n), f'.card = 3 → (f' ∩ C'₁).card = 2 →
         ((∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') →
           (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2) ∧
         (∀ t'₁ ∈ K'.tets, ∀ t'₂ ∈ K'.tets, t'₁ ≠ t'₂ → ∀ a b c : Fin K'.n,
           ({a, b, c} : Finset (Fin K'.n)) = f' →
           ¬ (zhTetHasOrientedFace t'₁ a b c = true ∧ zhTetHasOrientedFace t'₂ a b c = true))) :=
by
  
  have test_s5 :
      (∀ (m N₂ : ℕ) (vMap : Fin N₂ → Fin m) (w' : Fin m) (posOri : Bool)
          (u₀ u₁ : Fin N₂) (τ₁ τ₂ : CombTri N₂),
        Function.Injective vMap →
        (∀ u : Fin N₂, vMap u ≠ w') →
        u₀ ≠ u₁ →
        (τ₁.1 ≠ τ₁.2.1 ∧ τ₁.2.1 ≠ τ₁.2.2 ∧ τ₁.2.2 ≠ τ₁.1) →
        (τ₂.1 ≠ τ₂.2.1 ∧ τ₂.2.1 ≠ τ₂.2.2 ∧ τ₂.2.2 ≠ τ₂.1) →
        dTriFinset τ₁ ≠ dTriFinset τ₂ →
        (u₀, u₁) ∈ [(τ₁.1, τ₁.2.1), (τ₁.2.1, τ₁.2.2), (τ₁.2.2, τ₁.1)] →
        (u₁, u₀) ∈ [(τ₂.1, τ₂.2.1), (τ₂.2.1, τ₂.2.2), (τ₂.2.2, τ₂.1)] →
        let t'₁ := if posOri then (w', vMap τ₁.1, vMap τ₁.2.1, vMap τ₁.2.2)
                   else (w', vMap τ₁.1, vMap τ₁.2.2, vMap τ₁.2.1)
        let t'₂ := if posOri then (w', vMap τ₂.1, vMap τ₂.2.1, vMap τ₂.2.2)
                   else (w', vMap τ₂.1, vMap τ₂.2.2, vMap τ₂.2.1)
        ∀ a' b' c' : Fin m,
          ¬ (zhTetHasOrientedFace t'₁ a' b' c' = true ∧
             zhTetHasOrientedFace t'₂ a' b' c' = true)) ∧
      (∀ (n m : ℕ) (t : Fin n × Fin n × Fin n × Fin n)
          (x_a x_b va vb : Fin n) (x'_a x'_b u'_a u'_b : Fin m),
        (zhTetFinset t).card = 4 →
        zhTetFinset t = {x_a, x_b, va, vb} →
        ({x'_a, x'_b, u'_a, u'_b} : Finset (Fin m)).card = 4 →
        let w'₀ := if zhTetHasOrientedFace t x_b va vb then x'_a else x'_b
        let w'₁ := if zhTetHasOrientedFace t x_b va vb then x'_b else x'_a
        (zhTetHasOrientedFace (w'₀, w'₁, u'_a, u'_b) x'_a u'_a u'_b =
           zhTetHasOrientedFace t x_a va vb ∧
         zhTetHasOrientedFace (w'₀, w'₁, u'_a, u'_b) x'_a u'_b u'_a =
           zhTetHasOrientedFace t x_a vb va) ∧
        (zhTetHasOrientedFace (w'₀, w'₁, u'_a, u'_b) x'_b u'_a u'_b =
           zhTetHasOrientedFace t x_b va vb ∧
         zhTetHasOrientedFace (w'₀, w'₁, u'_a, u'_b) x'_b u'_b u'_a =
           zhTetHasOrientedFace t x_b vb va)) ∧
      (∀ (n m : ℕ) (t : Fin n × Fin n × Fin n × Fin n)
          (w v₀ v₁ v₂ : Fin n) (w' q₀ q₁ q₂ : Fin m),
        (zhTetFinset t).card = 4 →
        zhTetFinset t = {w, v₀, v₁, v₂} →
        ({w', q₀, q₁, q₂} : Finset (Fin m)).card = 4 →
        let t' := if zhTetHasOrientedFace t v₀ v₁ v₂ then (w', q₀, q₁, q₂) else (w', q₀, q₂, q₁)
        ∀ va vb : Fin n, (va, vb) ∈ [(v₀, v₁), (v₁, v₂), (v₂, v₀)] →
        ∀ u'_a u'_b : Fin m, (u'_a, u'_b) ∈ [(q₀, q₁), (q₁, q₂), (q₂, q₀)] →
          zhTetHasOrientedFace t' w' u'_a u'_b = zhTetHasOrientedFace t w va vb ∧
          zhTetHasOrientedFace t' w' u'_b u'_a = zhTetHasOrientedFace t w vb va) ∧
      (∀ (n m : ℕ) (t₁ t₂ : Fin n × Fin n × Fin n × Fin n)
          (t'₁ t'₂ : Fin m × Fin m × Fin m × Fin m)
          (w va vb : Fin n) (w' u'_a u'_b a' b' c' : Fin m),
        w' ≠ u'_a → w' ≠ u'_b → u'_a ≠ u'_b →
        ({a', b', c'} : Finset (Fin m)) = {w', u'_a, u'_b} →
        zhTetHasOrientedFace t'₁ w' u'_a u'_b = zhTetHasOrientedFace t₁ w va vb →
        zhTetHasOrientedFace t'₁ w' u'_b u'_a = zhTetHasOrientedFace t₁ w vb va →
        zhTetHasOrientedFace t'₂ w' u'_a u'_b = zhTetHasOrientedFace t₂ w va vb →
        zhTetHasOrientedFace t'₂ w' u'_b u'_a = zhTetHasOrientedFace t₂ w vb va →
        zhTetHasOrientedFace t'₁ a' b' c' = true →
        zhTetHasOrientedFace t'₂ a' b' c' = true →
        (zhTetHasOrientedFace t₁ w va vb = true ∧ zhTetHasOrientedFace t₂ w va vb = true) ∨
        (zhTetHasOrientedFace t₁ w vb va = true ∧ zhTetHasOrientedFace t₂ w vb va = true)) := by
    have hOriMem : ∀ {k : ℕ} (q : Fin k × Fin k × Fin k × Fin k) (x y z : Fin k),
        zhTetHasOrientedFace q x y z = true → ({x, y, z} : Finset (Fin k)) ⊆ zhTetFinset q := by
      intro k q x y z ho
      have ho' : zhEvenCycle3 q.2.1 q.2.2.1 q.2.2.2 x y z = true ∨
          zhEvenCycle3 q.1 q.2.2.2 q.2.2.1 x y z = true ∨
          zhEvenCycle3 q.1 q.2.1 q.2.2.2 x y z = true ∨
          zhEvenCycle3 q.1 q.2.2.1 q.2.1 x y z = true := by
        simpa only [zhTetHasOrientedFace, Bool.or_eq_true, or_assoc] using ho
      have hEvenSub : ∀ (u v w : Fin k),
          zhEvenCycle3 u v w x y z = true → ({x, y, z} : Finset (Fin k)) = {u, v, w} := by
        intro u v w hc
        unfold zhEvenCycle3 at hc
        rcases of_decide_eq_true hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · rfl
        · ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rcases ho' with hc | hc | hc | hc <;>
        · rw [hEvenSub _ _ _ hc]
          intro p hp
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
          tauto
    have hEvenMap : ∀ {k m : ℕ} (g : Fin k → Fin m), Function.Injective g →
        ∀ u v w x y z : Fin k,
          zhEvenCycle3 (g u) (g v) (g w) (g x) (g y) (g z) = zhEvenCycle3 u v w x y z := by
      intro k m g hg u v w x y z
      unfold zhEvenCycle3
      exact decide_eq_decide.mpr (by simp only [hg.eq_iff])
    have hOriMap : ∀ {k m : ℕ} (g : Fin k → Fin m), Function.Injective g →
        ∀ (q₀ q₁ q₂ q₃ x y z : Fin k),
          zhTetHasOrientedFace (g q₀, g q₁, g q₂, g q₃) (g x) (g y) (g z) =
            zhTetHasOrientedFace (q₀, q₁, q₂, q₃) x y z := by
      intro k m g hg q₀ q₁ q₂ q₃ x y z
      unfold zhTetHasOrientedFace
      simp only [hEvenMap g hg]
    have hCard4Dist : ∀ {α : Type} [DecidableEq α] {x₀ x₁ x₂ x₃ : α},
        ({x₀, x₁, x₂, x₃} : Finset α).card = 4 →
        x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₀ ≠ x₃ ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ := by
      intro α _ x₀ x₁ x₂ x₃ hc
      have hle3 : ∀ a b c : α, ({a, b, c} : Finset α).card ≤ 3 := by
        intro a b c
        have h1 := Finset.card_insert_le a ({b, c} : Finset α)
        have h2 := Finset.card_insert_le b ({c} : Finset α)
        have h3 : ({c} : Finset α).card = 1 := Finset.card_singleton c
        omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro rfl
        have heq : ({x₀, x₀, x₂, x₃} : Finset α) = {x₀, x₂, x₃} := by ext z; simp
        rw [heq] at hc; have := hle3 x₀ x₂ x₃; omega
      · rintro rfl
        have heq : ({x₀, x₁, x₀, x₃} : Finset α) = {x₀, x₁, x₃} := by ext z; simp; tauto
        rw [heq] at hc; have := hle3 x₀ x₁ x₃; omega
      · rintro rfl
        have heq : ({x₀, x₁, x₂, x₀} : Finset α) = {x₀, x₁, x₂} := by ext z; simp; tauto
        rw [heq] at hc; have := hle3 x₀ x₁ x₂; omega
      · rintro rfl
        have heq : ({x₀, x₁, x₁, x₃} : Finset α) = {x₀, x₁, x₃} := by ext z; simp
        rw [heq] at hc; have := hle3 x₀ x₁ x₃; omega
      · rintro rfl
        have heq : ({x₀, x₁, x₂, x₁} : Finset α) = {x₀, x₁, x₂} := by ext z; simp; tauto
        rw [heq] at hc; have := hle3 x₀ x₁ x₂; omega
      · rintro rfl
        have heq : ({x₀, x₁, x₂, x₂} : Finset α) = {x₀, x₁, x₂} := by ext z; simp
        rw [heq] at hc; have := hle3 x₀ x₁ x₂; omega
    have hVec4Inj : ∀ {k : ℕ} {x₀ x₁ x₂ x₃ : Fin k},
        ({x₀, x₁, x₂, x₃} : Finset (Fin k)).card = 4 →
        Function.Injective (![x₀, x₁, x₂, x₃] : Fin 4 → Fin k) := by
      intro k x₀ x₁ x₂ x₃ hc
      have himg : Finset.univ.image (![x₀, x₁, x₂, x₃] : Fin 4 → Fin k) = {x₀, x₁, x₂, x₃} := by
        ext z
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false]
        simp [eq_comm]
      have hcard_eq : (Finset.univ.image (![x₀, x₁, x₂, x₃] : Fin 4 → Fin k)).card =
          (Finset.univ : Finset (Fin 4)).card := by
        rw [himg, hc]; rfl
      have hinj := Finset.injOn_of_card_image_eq hcard_eq
      exact fun i j hij => hinj (Finset.mem_univ i) (Finset.mem_univ j) hij
    have hLiftMem4 : ∀ {k : ℕ} (g : Fin 4 → Fin k) {z : Fin k},
        z ∈ ({g 0, g 1, g 2, g 3} : Finset (Fin k)) → ∃ i : Fin 4, g i = z := by
      intro k g z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · 
      have hFin5 : ∀ (posOri : Bool) (s₁ s₂ : Fin 5 × Fin 5 × Fin 5),
          s₁ ∈ ([((1 : Fin 5), 2, 3), (3, 1, 2), (2, 3, 1)] : List _) →
          s₂ ∈ ([((2 : Fin 5), 1, 4), (4, 2, 1), (1, 4, 2)] : List _) →
          ∀ ia ib ic : Fin 5,
            let q₁ := if posOri then ((0 : Fin 5), s₁.1, s₁.2.1, s₁.2.2) else (0, s₁.1, s₁.2.2, s₁.2.1)
            let q₂ := if posOri then ((0 : Fin 5), s₂.1, s₂.2.1, s₂.2.2) else (0, s₂.1, s₂.2.2, s₂.2.1)
            ¬ (zhTetHasOrientedFace q₁ ia ib ic = true ∧
               zhTetHasOrientedFace q₂ ia ib ic = true) := by
        intro posOri s₁ s₂ hs₁ hs₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs₁ hs₂
        rcases hs₁ with rfl | rfl | rfl <;> rcases hs₂ with rfl | rfl | rfl <;> cases posOri <;> decide
      intro m N₂ vMap w' posOri u₀ u₁ τ₁ τ₂ hvMap hw' hu01 hτ₁ hτ₂ hdNe hdir1 hdir2
        t'₁ t'₂ a' b' c' ⟨ho₁, ho₂⟩
      have hex1 : ∃ z₁ : Fin N₂, z₁ ≠ u₀ ∧ z₁ ≠ u₁ ∧ dTriFinset τ₁ = {u₀, u₁, z₁} ∧
          τ₁ ∈ ([(u₀, u₁, z₁), (z₁, u₀, u₁), (u₁, z₁, u₀)] : List _) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hdir1
        rcases hdir1 with h | h | h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          refine ⟨τ₁.2.2, hτ₁.2.2, hτ₁.2.1.symm, rfl, by simp⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          refine ⟨τ₁.1, hτ₁.1, hτ₁.2.2.symm, ?_, by simp⟩
          ext x; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          refine ⟨τ₁.2.1, hτ₁.2.1, hτ₁.1.symm, ?_, by simp⟩
          ext x; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
      have hex2 : ∃ z₂ : Fin N₂, z₂ ≠ u₀ ∧ z₂ ≠ u₁ ∧ dTriFinset τ₂ = {u₀, u₁, z₂} ∧
          τ₂ ∈ ([(u₁, u₀, z₂), (z₂, u₁, u₀), (u₀, z₂, u₁)] : List _) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hdir2
        rcases hdir2 with h | h | h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          refine ⟨τ₂.2.2, hτ₂.2.1.symm, hτ₂.2.2, ?_, by simp⟩
          ext x; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          refine ⟨τ₂.1, hτ₂.2.2.symm, hτ₂.1, ?_, by simp⟩
          ext x; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          refine ⟨τ₂.2.1, hτ₂.1.symm, hτ₂.2.1, ?_, by simp⟩
          ext x; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
      obtain ⟨z₁, hz10, hz11, hd1, hτ1_cases⟩ := hex1
      obtain ⟨z₂, hz20, hz21, hd2, hτ2_cases⟩ := hex2
      have hz12 : z₁ ≠ z₂ := by
        rintro rfl; exact hdNe (hd1.trans hd2.symm)
      let g₅ : Fin 5 → Fin m := ![w', vMap u₀, vMap u₁, vMap z₁, vMap z₂]
      have hg₅ : Function.Injective g₅ := by
        have himg5 : Finset.univ.image g₅ = {w', vMap u₀, vMap u₁, vMap z₁, vMap z₂} := by
          ext x
          simp only [g₅, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false]
          simp [eq_comm]
        have hcard5 : ({w', vMap u₀, vMap u₁, vMap z₁, vMap z₂} : Finset (Fin m)).card = 5 := by
          rw [Finset.card_insert_of_notMem (by simp [Ne.symm (hw' _)]),
              Finset.card_insert_of_notMem (by simp [hvMap.eq_iff, hu01, hz10.symm, hz20.symm]),
              Finset.card_insert_of_notMem (by simp [hvMap.eq_iff, hz11.symm, hz21.symm]),
              Finset.card_insert_of_notMem (by simp [hvMap.eq_iff, hz12]),
              Finset.card_singleton]
        have hcard_eq5 : (Finset.univ.image g₅).card = (Finset.univ : Finset (Fin 5)).card := by
          rw [himg5, hcard5]; rfl
        have hinj5 := Finset.injOn_of_card_image_eq hcard_eq5
        exact fun i j hij => hinj5 (Finset.mem_univ i) (Finset.mem_univ j) hij
      have hsub1 : ({a', b', c'} : Finset (Fin m)) ⊆ zhTetFinset t'₁ := hOriMem t'₁ a' b' c' ho₁
      have ht'1_sub : zhTetFinset t'₁ ⊆ {g₅ 0, g₅ 1, g₅ 2, g₅ 3} := by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ1_cases
        rcases hτ1_cases with rfl | rfl | rfl <;> cases posOri <;>
          · simp only [t'₁, ↓reduceIte, Bool.false_eq_true, zhTetFinset, g₅,
              Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl | rfl | rfl <;> simp
      have hLift5 : ∀ x : Fin m, x ∈ ({g₅ 0, g₅ 1, g₅ 2, g₅ 3} : Finset (Fin m)) →
          ∃ i : Fin 5, g₅ i = x := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      obtain ⟨ia, rfl⟩ := hLift5 a' (ht'1_sub (hsub1 (by simp)))
      obtain ⟨ib, rfl⟩ := hLift5 b' (ht'1_sub (hsub1 (by simp)))
      obtain ⟨ic, rfl⟩ := hLift5 c' (ht'1_sub (hsub1 (by simp)))
      have hs1 : ∃ s₁ ∈ ([((1 : Fin 5), 2, 3), (3, 1, 2), (2, 3, 1)] : List _),
          let q₁ := if posOri then ((0 : Fin 5), s₁.1, s₁.2.1, s₁.2.2) else (0, s₁.1, s₁.2.2, s₁.2.1)
          t'₁ = (g₅ q₁.1, g₅ q₁.2.1, g₅ q₁.2.2.1, g₅ q₁.2.2.2) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ1_cases
        rcases hτ1_cases with rfl | rfl | rfl
        · refine ⟨(1, 2, 3), by simp, ?_⟩; cases posOri <;> rfl
        · refine ⟨(3, 1, 2), by simp, ?_⟩; cases posOri <;> rfl
        · refine ⟨(2, 3, 1), by simp, ?_⟩; cases posOri <;> rfl
      have hs2 : ∃ s₂ ∈ ([((2 : Fin 5), 1, 4), (4, 2, 1), (1, 4, 2)] : List _),
          let q₂ := if posOri then ((0 : Fin 5), s₂.1, s₂.2.1, s₂.2.2) else (0, s₂.1, s₂.2.2, s₂.2.1)
          t'₂ = (g₅ q₂.1, g₅ q₂.2.1, g₅ q₂.2.2.1, g₅ q₂.2.2.2) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ2_cases
        rcases hτ2_cases with rfl | rfl | rfl
        · refine ⟨(2, 1, 4), by simp, ?_⟩; cases posOri <;> rfl
        · refine ⟨(4, 2, 1), by simp, ?_⟩; cases posOri <;> rfl
        · refine ⟨(1, 4, 2), by simp, ?_⟩; cases posOri <;> rfl
      obtain ⟨s₁, hs₁_mem, ht'1_eq⟩ := hs1
      obtain ⟨s₂, hs₂_mem, ht'2_eq⟩ := hs2
      rw [ht'1_eq, hOriMap g₅ hg₅] at ho₁
      rw [ht'2_eq, hOriMap g₅ hg₅] at ho₂
      exact hFin5 posOri s₁ s₂ hs₁_mem hs₂_mem ia ib ic ⟨ho₁, ho₂⟩
    · 
      have hFin4_c2 : ∀ i₀ i₁ i₂ i₃ : Fin 4,
          i₀ ≠ i₁ → i₀ ≠ i₂ → i₀ ≠ i₃ → i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
          let t₄ := (i₀, i₁, i₂, i₃)
          let w₀ : Fin 4 := if zhTetHasOrientedFace t₄ 1 2 3 then 0 else 1
          let w₁ : Fin 4 := if zhTetHasOrientedFace t₄ 1 2 3 then 1 else 0
          (zhTetHasOrientedFace (w₀, w₁, 2, 3) 0 2 3 = zhTetHasOrientedFace t₄ 0 2 3 ∧
           zhTetHasOrientedFace (w₀, w₁, 2, 3) 0 3 2 = zhTetHasOrientedFace t₄ 0 3 2) ∧
          (zhTetHasOrientedFace (w₀, w₁, 2, 3) 1 2 3 = zhTetHasOrientedFace t₄ 1 2 3 ∧
           zhTetHasOrientedFace (w₀, w₁, 2, 3) 1 3 2 = zhTetHasOrientedFace t₄ 1 3 2) := by
        decide
      intro n m t x_a x_b va vb x'_a x'_b u'_a u'_b hcard_t ht_eq hcard_m
      have hcard_n : ({x_a, x_b, va, vb} : Finset (Fin n)).card = 4 := ht_eq ▸ hcard_t
      let g_n : Fin 4 → Fin n := ![x_a, x_b, va, vb]
      let g_m : Fin 4 → Fin m := ![x'_a, x'_b, u'_a, u'_b]
      have hg_n : Function.Injective g_n := hVec4Inj hcard_n
      have hg_m : Function.Injective g_m := hVec4Inj hcard_m
      have hmem_t : ∀ z ∈ zhTetFinset t, z ∈ ({g_n 0, g_n 1, g_n 2, g_n 3} : Finset (Fin n)) := by
        intro z hz; rw [ht_eq] at hz; exact hz
      obtain ⟨i₀, hi₀⟩ := hLiftMem4 g_n (hmem_t t.1 (by simp [zhTetFinset]))
      obtain ⟨i₁, hi₁⟩ := hLiftMem4 g_n (hmem_t t.2.1 (by simp [zhTetFinset]))
      obtain ⟨i₂, hi₂⟩ := hLiftMem4 g_n (hmem_t t.2.2.1 (by simp [zhTetFinset]))
      obtain ⟨i₃, hi₃⟩ := hLiftMem4 g_n (hmem_t t.2.2.2 (by simp [zhTetFinset]))
      obtain ⟨hd01, hd02, hd03, hd12, hd13, hd23⟩ := hCard4Dist hcard_t
      have hi01 : i₀ ≠ i₁ := fun h => hd01 (hi₀ ▸ hi₁ ▸ congrArg g_n h)
      have hi02 : i₀ ≠ i₂ := fun h => hd02 (hi₀ ▸ hi₂ ▸ congrArg g_n h)
      have hi03 : i₀ ≠ i₃ := fun h => hd03 (hi₀ ▸ hi₃ ▸ congrArg g_n h)
      have hi12 : i₁ ≠ i₂ := fun h => hd12 (hi₁ ▸ hi₂ ▸ congrArg g_n h)
      have hi13 : i₁ ≠ i₃ := fun h => hd13 (hi₁ ▸ hi₃ ▸ congrArg g_n h)
      have hi23 : i₂ ≠ i₃ := fun h => hd23 (hi₂ ▸ hi₃ ▸ congrArg g_n h)
      have ht_map : t = (g_n i₀, g_n i₁, g_n i₂, g_n i₃) :=
        Prod.ext hi₀.symm (Prod.ext hi₁.symm (Prod.ext hi₂.symm hi₃.symm))
      let t₄ := (i₀, i₁, i₂, i₃)
      have hori_eq : ∀ a₄ b₄ c₄ : Fin 4,
          zhTetHasOrientedFace t (g_n a₄) (g_n b₄) (g_n c₄) = zhTetHasOrientedFace t₄ a₄ b₄ c₄ := by
        intro a₄ b₄ c₄
        conv_lhs => rw [ht_map]
        exact hOriMap g_n hg_n i₀ i₁ i₂ i₃ a₄ b₄ c₄
      have h123 : zhTetHasOrientedFace t x_b va vb = zhTetHasOrientedFace t₄ 1 2 3 := hori_eq 1 2 3
      let w₄_0 : Fin 4 := if zhTetHasOrientedFace t₄ 1 2 3 then 0 else 1
      let w₄_1 : Fin 4 := if zhTetHasOrientedFace t₄ 1 2 3 then 1 else 0
      have hw0_eq : (if zhTetHasOrientedFace t x_b va vb then x'_a else x'_b) = g_m w₄_0 := by
        rw [h123]; dsimp only [w₄_0]; cases zhTetHasOrientedFace t₄ 1 2 3 <;> rfl
      have hw1_eq : (if zhTetHasOrientedFace t x_b va vb then x'_b else x'_a) = g_m w₄_1 := by
        rw [h123]; dsimp only [w₄_1]; cases zhTetHasOrientedFace t₄ 1 2 3 <;> rfl
      dsimp only
      rw [hw0_eq, hw1_eq]
      change (zhTetHasOrientedFace (g_m w₄_0, g_m w₄_1, g_m 2, g_m 3) (g_m 0) (g_m 2) (g_m 3) =
                zhTetHasOrientedFace t (g_n 0) (g_n 2) (g_n 3) ∧
              zhTetHasOrientedFace (g_m w₄_0, g_m w₄_1, g_m 2, g_m 3) (g_m 0) (g_m 3) (g_m 2) =
                zhTetHasOrientedFace t (g_n 0) (g_n 3) (g_n 2)) ∧
             (zhTetHasOrientedFace (g_m w₄_0, g_m w₄_1, g_m 2, g_m 3) (g_m 1) (g_m 2) (g_m 3) =
                zhTetHasOrientedFace t (g_n 1) (g_n 2) (g_n 3) ∧
              zhTetHasOrientedFace (g_m w₄_0, g_m w₄_1, g_m 2, g_m 3) (g_m 1) (g_m 3) (g_m 2) =
                zhTetHasOrientedFace t (g_n 1) (g_n 3) (g_n 2))
      simp only [hOriMap g_m hg_m, hori_eq]
      exact hFin4_c2 i₀ i₁ i₂ i₃ hi01 hi02 hi03 hi12 hi13 hi23
    · 
      have hFin4_c3 : ∀ (r s : Fin 4 × Fin 4),
          r ∈ ([((1 : Fin 4), 2), (2, 3), (3, 1)] : List _) →
          s ∈ ([((1 : Fin 4), 2), (2, 3), (3, 1)] : List _) →
          ∀ (i₀ i₁ i₂ i₃ : Fin 4),
            i₀ ≠ i₁ → i₀ ≠ i₂ → i₀ ≠ i₃ → i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
            let t₄ := (i₀, i₁, i₂, i₃)
            let t'₄ : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
              if zhTetHasOrientedFace t₄ 1 2 3 then (0, 1, 2, 3) else (0, 1, 3, 2)
            zhTetHasOrientedFace t'₄ 0 s.1 s.2 = zhTetHasOrientedFace t₄ 0 r.1 r.2 ∧
            zhTetHasOrientedFace t'₄ 0 s.2 s.1 = zhTetHasOrientedFace t₄ 0 r.2 r.1 := by
        intro r s hr hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hs
        rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;> decide
      intro n m t w v₀ v₁ v₂ w' q₀ q₁ q₂ hcard_t ht_eq hcard_m t' va vb hvab u'_a u'_b huab
      have hcard_n : ({w, v₀, v₁, v₂} : Finset (Fin n)).card = 4 := ht_eq ▸ hcard_t
      let g_n : Fin 4 → Fin n := ![w, v₀, v₁, v₂]
      let g_m : Fin 4 → Fin m := ![w', q₀, q₁, q₂]
      have hg_n : Function.Injective g_n := hVec4Inj hcard_n
      have hg_m : Function.Injective g_m := hVec4Inj hcard_m
      have hmem_t : ∀ z ∈ zhTetFinset t, z ∈ ({g_n 0, g_n 1, g_n 2, g_n 3} : Finset (Fin n)) := by
        intro z hz; rw [ht_eq] at hz; exact hz
      obtain ⟨i₀, hi₀⟩ := hLiftMem4 g_n (hmem_t t.1 (by simp [zhTetFinset]))
      obtain ⟨i₁, hi₁⟩ := hLiftMem4 g_n (hmem_t t.2.1 (by simp [zhTetFinset]))
      obtain ⟨i₂, hi₂⟩ := hLiftMem4 g_n (hmem_t t.2.2.1 (by simp [zhTetFinset]))
      obtain ⟨i₃, hi₃⟩ := hLiftMem4 g_n (hmem_t t.2.2.2 (by simp [zhTetFinset]))
      obtain ⟨hd01, hd02, hd03, hd12, hd13, hd23⟩ := hCard4Dist hcard_t
      have hi01 : i₀ ≠ i₁ := fun h => hd01 (hi₀ ▸ hi₁ ▸ congrArg g_n h)
      have hi02 : i₀ ≠ i₂ := fun h => hd02 (hi₀ ▸ hi₂ ▸ congrArg g_n h)
      have hi03 : i₀ ≠ i₃ := fun h => hd03 (hi₀ ▸ hi₃ ▸ congrArg g_n h)
      have hi12 : i₁ ≠ i₂ := fun h => hd12 (hi₁ ▸ hi₂ ▸ congrArg g_n h)
      have hi13 : i₁ ≠ i₃ := fun h => hd13 (hi₁ ▸ hi₃ ▸ congrArg g_n h)
      have hi23 : i₂ ≠ i₃ := fun h => hd23 (hi₂ ▸ hi₃ ▸ congrArg g_n h)
      have ht_map : t = (g_n i₀, g_n i₁, g_n i₂, g_n i₃) :=
        Prod.ext hi₀.symm (Prod.ext hi₁.symm (Prod.ext hi₂.symm hi₃.symm))
      let t₄ := (i₀, i₁, i₂, i₃)
      have hori_eq : ∀ a₄ b₄ c₄ : Fin 4,
          zhTetHasOrientedFace t (g_n a₄) (g_n b₄) (g_n c₄) = zhTetHasOrientedFace t₄ a₄ b₄ c₄ := by
        intro a₄ b₄ c₄
        conv_lhs => rw [ht_map]
        exact hOriMap g_n hg_n i₀ i₁ i₂ i₃ a₄ b₄ c₄
      let t'₄ : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
        if zhTetHasOrientedFace t₄ 1 2 3 then (0, 1, 2, 3) else (0, 1, 3, 2)
      have ht'_map : t' = (g_m t'₄.1, g_m t'₄.2.1, g_m t'₄.2.2.1, g_m t'₄.2.2.2) := by
        dsimp only [t', t'₄]
        have h123 : zhTetHasOrientedFace t v₀ v₁ v₂ = zhTetHasOrientedFace t₄ 1 2 3 := hori_eq 1 2 3
        rw [h123]
        cases zhTetHasOrientedFace t₄ 1 2 3 <;> rfl
      have hr : ∃ r ∈ ([((1 : Fin 4), 2), (2, 3), (3, 1)] : List _),
          va = g_n r.1 ∧ vb = g_n r.2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hvab
        rcases hvab with h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        · exact ⟨(1, 2), by simp, rfl, rfl⟩
        · exact ⟨(2, 3), by simp, rfl, rfl⟩
        · exact ⟨(3, 1), by simp, rfl, rfl⟩
      have hs : ∃ s ∈ ([((1 : Fin 4), 2), (2, 3), (3, 1)] : List _),
          u'_a = g_m s.1 ∧ u'_b = g_m s.2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at huab
        rcases huab with h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        · exact ⟨(1, 2), by simp, rfl, rfl⟩
        · exact ⟨(2, 3), by simp, rfl, rfl⟩
        · exact ⟨(3, 1), by simp, rfl, rfl⟩
      obtain ⟨r, hr_mem, rfl, rfl⟩ := hr
      obtain ⟨s, hs_mem, rfl, rfl⟩ := hs
      change zhTetHasOrientedFace t' (g_m 0) (g_m s.1) (g_m s.2) =
               zhTetHasOrientedFace t (g_n 0) (g_n r.1) (g_n r.2) ∧
             zhTetHasOrientedFace t' (g_m 0) (g_m s.2) (g_m s.1) =
               zhTetHasOrientedFace t (g_n 0) (g_n r.2) (g_n r.1)
      rw [ht'_map]
      simp only [hOriMap g_m hg_m, hori_eq]
      exact hFin4_c3 r s hr_mem hs_mem i₀ i₁ i₂ i₃ hi01 hi02 hi03 hi12 hi13 hi23
    · 
      have hCycOri : ∀ {k : ℕ} (q : Fin k × Fin k × Fin k × Fin k) (x y z : Fin k),
          zhTetHasOrientedFace q y z x = zhTetHasOrientedFace q x y z := by
        intro k q x y z
        have hEvCyc : ∀ u v w : Fin k, zhEvenCycle3 u v w y z x = zhEvenCycle3 u v w x y z := by
          intro u v w
          unfold zhEvenCycle3
          exact decide_eq_decide.mpr (by tauto)
        unfold zhTetHasOrientedFace
        simp only [hEvCyc]
      have hFin3 : ∀ ia ib ic : Fin 3,
          ia ≠ ib → ia ≠ ic → ib ≠ ic →
          (ia, ib, ic) ∈ ([((0 : Fin 3), 1, 2), (1, 2, 0), (2, 0, 1)] : List _) ∨
          (ia, ib, ic) ∈ ([((0 : Fin 3), 2, 1), (2, 1, 0), (1, 0, 2)] : List _) := by
        decide
      intro n m t₁ t₂ t'₁ t'₂ w va vb w' u'_a u'_b a' b' c' hw_a hw_b hab hset
        h1_ab h1_ba h2_ab h2_ba ho₁ ho₂
      have hcard3 : ({a', b', c'} : Finset (Fin m)).card = 3 := by
        rw [hset]
        rw [Finset.card_insert_of_notMem (by simp [hw_a, hw_b]),
            Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
      have hab_ne : a' ≠ b' := by
        rintro rfl
        have heq : ({a', a', c'} : Finset (Fin m)) = {a', c'} := by ext z; simp
        rw [heq] at hcard3
        have := Finset.card_insert_le a' ({c'} : Finset (Fin m))
        have : ({c'} : Finset (Fin m)).card = 1 := Finset.card_singleton c'
        omega
      have hac_ne : a' ≠ c' := by
        rintro rfl
        have heq : ({a', b', a'} : Finset (Fin m)) = {a', b'} := by ext z; simp; tauto
        rw [heq] at hcard3
        have := Finset.card_insert_le a' ({b'} : Finset (Fin m))
        have : ({b'} : Finset (Fin m)).card = 1 := Finset.card_singleton b'
        omega
      have hbc_ne : b' ≠ c' := by
        rintro rfl
        have heq : ({a', b', b'} : Finset (Fin m)) = {a', b'} := by ext z; simp
        rw [heq] at hcard3
        have := Finset.card_insert_le a' ({b'} : Finset (Fin m))
        have : ({b'} : Finset (Fin m)).card = 1 := Finset.card_singleton b'
        omega
      let g₃ : Fin 3 → Fin m := ![w', u'_a, u'_b]
      have hLift3 : ∀ x : Fin m, x ∈ ({w', u'_a, u'_b} : Finset (Fin m)) →
          ∃ i : Fin 3, g₃ i = x := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      obtain ⟨ia, hia⟩ := hLift3 a' (hset ▸ by simp)
      obtain ⟨ib, hib⟩ := hLift3 b' (hset ▸ by simp)
      obtain ⟨ic, hic⟩ := hLift3 c' (hset ▸ by simp)
      have hia_ib : ia ≠ ib := fun h => hab_ne (hia ▸ hib ▸ congrArg g₃ h)
      have hia_ic : ia ≠ ic := fun h => hac_ne (hia ▸ hic ▸ congrArg g₃ h)
      have hib_ic : ib ≠ ic := fun h => hbc_ne (hib ▸ hic ▸ congrArg g₃ h)
      subst hia hib hic
      rcases hFin3 ia ib ic hia_ib hia_ic hib_ic with hev | hod
      · left
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · change zhTetHasOrientedFace t'₁ w' u'_a u'_b = true at ho₁
          change zhTetHasOrientedFace t'₂ w' u'_a u'_b = true at ho₂
          exact ⟨h1_ab ▸ ho₁, h2_ab ▸ ho₂⟩
        · change zhTetHasOrientedFace t'₁ u'_a u'_b w' = true at ho₁
          change zhTetHasOrientedFace t'₂ u'_a u'_b w' = true at ho₂
          rw [hCycOri t'₁ w' u'_a u'_b] at ho₁
          rw [hCycOri t'₂ w' u'_a u'_b] at ho₂
          exact ⟨h1_ab ▸ ho₁, h2_ab ▸ ho₂⟩
        · change zhTetHasOrientedFace t'₁ u'_b w' u'_a = true at ho₁
          change zhTetHasOrientedFace t'₂ u'_b w' u'_a = true at ho₂
          rw [hCycOri t'₁ u'_a u'_b w', hCycOri t'₁ w' u'_a u'_b] at ho₁
          rw [hCycOri t'₂ u'_a u'_b w', hCycOri t'₂ w' u'_a u'_b] at ho₂
          exact ⟨h1_ab ▸ ho₁, h2_ab ▸ ho₂⟩
      · right
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hod
        rcases hod with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · change zhTetHasOrientedFace t'₁ w' u'_b u'_a = true at ho₁
          change zhTetHasOrientedFace t'₂ w' u'_b u'_a = true at ho₂
          exact ⟨h1_ba ▸ ho₁, h2_ba ▸ ho₂⟩
        · change zhTetHasOrientedFace t'₁ u'_b u'_a w' = true at ho₁
          change zhTetHasOrientedFace t'₂ u'_b u'_a w' = true at ho₂
          rw [hCycOri t'₁ w' u'_b u'_a] at ho₁
          rw [hCycOri t'₂ w' u'_b u'_a] at ho₂
          exact ⟨h1_ba ▸ ho₁, h2_ba ▸ ho₂⟩
        · change zhTetHasOrientedFace t'₁ u'_a w' u'_b = true at ho₁
          change zhTetHasOrientedFace t'₂ u'_a w' u'_b = true at ho₂
          rw [hCycOri t'₁ u'_b u'_a w', hCycOri t'₁ w' u'_b u'_a] at ho₁
          rw [hCycOri t'₂ u'_b u'_a w', hCycOri t'₂ w' u'_b u'_a] at ho₂
          exact ⟨h1_ba ▸ ho₁, h2_ba ▸ ho₂⟩
  
  have test_s4 :
      ∀ (N₁ : ℕ) (tris_ori : List (CombTri N₁)) (N₂ : ℕ) (tris₂ : List (CombTri N₂))
        (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ)),
        IsClosedOriSurf2 N₁ tris_ori →
        (tris_ori.map dTriFinset).Nodup →
        IsFC1TSurfRefinement tris_ori N₂ tris₂ ι_surf →
        IsFC1TSurfPatchSpec tris_ori N₂ tris₂ ι_surf →
        ∀ u₀ u₁ : Fin N₂, u₀ ≠ u₁ →
          ({u₀, u₁} : Finset (Fin N₂)) ∈ surf2Edges N₂ (tris₂.map dTriFinset) →
          (∃ σ ∈ tris_ori,
            (∀ σ' ∈ tris_ori,
              (∃ τ ∈ fc1tpPatchTris σ' tris₂ ι_surf, ({u₀, u₁} : Finset (Fin N₂)) ⊆ dTriFinset τ) →
              σ' = σ) ∧
            (∀ a b : Fin N₁, (a, b) ∈ combDirEdges tris_ori →
              let ch := fc1tpzChCan tris₂ ι_surf a b
              (List.finRange (ch.length - 1)).filter (fun k =>
                decide (({u₀, u₁} : Finset (Fin N₂)) =
                  {ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
                   ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)})) = []) ∧
            ((fc1tpPatchTris σ tris₂ ι_surf).filter
              (fun τ => decide (({u₀, u₁} : Finset (Fin N₂)) ⊆ dTriFinset τ))).length = 2 ∧
            (∀ τ₁ ∈ fc1tpPatchTris σ tris₂ ι_surf, ∀ τ₂ ∈ fc1tpPatchTris σ tris₂ ι_surf,
              τ₁ ≠ τ₂ →
              ({u₀, u₁} : Finset (Fin N₂)) ⊆ dTriFinset τ₁ →
              ({u₀, u₁} : Finset (Fin N₂)) ⊆ dTriFinset τ₂ →
              dTriFinset τ₁ ≠ dTriFinset τ₂ ∧
              (((u₀, u₁) ∈ [(τ₁.1, τ₁.2.1), (τ₁.2.1, τ₁.2.2), (τ₁.2.2, τ₁.1)] ∧
                (u₁, u₀) ∈ [(τ₂.1, τ₂.2.1), (τ₂.2.1, τ₂.2.2), (τ₂.2.2, τ₂.1)]) ∨
               ((u₁, u₀) ∈ [(τ₁.1, τ₁.2.1), (τ₁.2.1, τ₁.2.2), (τ₁.2.2, τ₁.1)] ∧
                (u₀, u₁) ∈ [(τ₂.1, τ₂.2.1), (τ₂.2.1, τ₂.2.2), (τ₂.2.2, τ₂.1)])))) ∨
          (∃ (a b : Fin N₁) (k₀ : Fin ((fc1tpzChCan tris₂ ι_surf a b).length - 1)),
            a < b ∧
            (a, b) ∈ combDirEdges tris_ori ∧
            let ch := fc1tpzChCan tris₂ ι_surf a b
            let u_a := ch[k₀.val]'(Nat.lt_of_lt_of_le k₀.isLt (Nat.sub_le _ _))
            let u_b := ch[k₀.val + 1]'(Nat.add_lt_of_lt_sub k₀.isLt)
            u_a ≠ u_b ∧
            ({u₀, u₁} : Finset (Fin N₂)) = {u_a, u_b} ∧
            (List.finRange (ch.length - 1)).filter (fun k =>
              decide (({u₀, u₁} : Finset (Fin N₂)) =
                {ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
                 ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)})) = [k₀] ∧
            (∀ a' b' : Fin N₁, a' < b' → (a', b') ∈ combDirEdges tris_ori → (a', b') ≠ (a, b) →
              let ch' := fc1tpzChCan tris₂ ι_surf a' b'
              (List.finRange (ch'.length - 1)).filter (fun k =>
                decide (({u₀, u₁} : Finset (Fin N₂)) =
                  {ch'[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
                   ch'[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)})) = []) ∧
            (∀ σ ∈ tris_ori,
              (¬ (({a, b} : Finset (Fin N₁)) ⊆ dTriFinset σ) →
                (fc1tpPatchTris σ tris₂ ι_surf).filter
                  (fun τ => decide (({u₀, u₁} : Finset (Fin N₂)) ⊆ dTriFinset τ)) = []) ∧
              (({a, b} : Finset (Fin N₁)) ⊆ dTriFinset σ →
                ∃ τ ∈ fc1tpPatchTris σ tris₂ ι_surf,
                  (fc1tpPatchTris σ tris₂ ι_surf).filter
                    (fun τ' => decide (({u₀, u₁} : Finset (Fin N₂)) ⊆ dTriFinset τ')) = [τ] ∧
                  (((a, b) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] ∧
                    (u_a, u_b) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]) ∨
                   ((b, a) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] ∧
                    (u_b, u_a) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]))))) := by
    intro N₁ tris_ori N₂ tris₂ ι_surf hOri1 hNodup1 hRef hPatch u₀ u₁ hu_ne he_mem
    have hSingleEq : ∀ {m : ℕ} [DecidableEq (Fin m)] (x : Fin m),
        @Pi.single (Fin m) (fun _ => ℝ) _ ‹_› x 1 =
          @Pi.single (Fin m) (fun _ => ℝ) _ (instDecidableEqFin m) x 1 := by
      intro m _ x; ext j; by_cases hj : j = x <;> simp [hj]
    have hInsEq : ∀ {m : ℕ} [DecidableEq (Fin m)] (x : Fin m) (s : Finset (Fin m)),
        @insert (Fin m) (Finset (Fin m)) (@Finset.instInsert (Fin m) ‹_›) x s =
          @insert (Fin m) (Finset (Fin m)) (@Finset.instInsert (Fin m) (instDecidableEqFin m)) x s := by
      intro m _ x s; ext z; simp
    have hFiltSing : ∀ {α : Type} (q : α → Bool) (L : List α) (x₀ : α),
        L.Nodup → x₀ ∈ L → (∀ x ∈ L, q x = true ↔ x = x₀) → L.filter q = [x₀] := by
      intro α q L x₀ hnd hx₀ hiff
      induction L with
      | nil => cases hx₀
      | cons hd tl ih =>
        obtain ⟨hhd_not, htl_nd⟩ := List.nodup_cons.mp hnd
        rcases List.mem_cons.mp hx₀ with heq | hx_tl
        · subst x₀
          have hq_hd : q hd = true := (hiff hd List.mem_cons_self).mpr rfl
          have htl_nil : tl.filter q = [] := by
            rw [List.filter_eq_nil_iff]
            intro y hy hqy
            have hy_eq : y = hd := (hiff y (List.mem_cons_of_mem hd hy)).mp hqy
            exact hhd_not (hy_eq ▸ hy)
          simp [hq_hd, htl_nil]
        · have hhd_ne : hd ≠ x₀ := fun h => hhd_not (h ▸ hx_tl)
          have hq_hd : ¬ (q hd = true) := fun h => hhd_ne ((hiff hd List.mem_cons_self).mp h)
          simp [hq_hd, ih htl_nd hx_tl (fun y hy => hiff y (List.mem_cons_of_mem hd hy))]
    rcases hRef with ⟨hOri2, hNodup2, _, _, hCorner2, hTriCoarse, hChEx⟩
    rcases hPatch with ⟨_, hPatchDisk, hPatchCh⟩
    let p : Fin N₂ → (Fin N₁ → ℝ) := fun u => ι_surf (Pi.single u 1)
    let S_of : Fin N₂ → Finset (Fin N₁) := fun u => Finset.univ.filter (fun i : Fin N₁ => 0 < p u i)
    have hPatchMemIff : ∀ (σ : CombTri N₁) (τ : CombTri N₂),
        τ ∈ fc1tpPatchTris σ tris₂ ι_surf ↔
          (τ ∈ tris₂ ∧ ∀ u ∈ dTriFinset τ, p u ∈ simplexCarrier N₁ (dTriFinset σ)) := by
      intro σ τ
      unfold fc1tpPatchTris
      rw [List.mem_filter]
      constructor
      · rintro ⟨hτ, hdec⟩
        have hprop := @of_decide_eq_true _ (Classical.propDecidable _) hdec
        refine ⟨hτ, fun u hu => ?_⟩
        simpa only [p, hSingleEq] using hprop u hu
      · rintro ⟨hτ, hprop⟩
        refine ⟨hτ, @decide_eq_true _ (Classical.propDecidable _) (fun u hu => ?_)⟩
        simpa only [hSingleEq, p] using hprop u hu
    have hChCanSpec : ∀ a b : Fin N₁, (a, b) ∈ combDirEdges tris_ori →
        let ch := fc1tpzChCan tris₂ ι_surf a b
        2 ≤ ch.length ∧
        ch.Nodup ∧
        (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
          p (ch[k]'(Nat.lt_of_succ_lt hk)) b < p (ch[k + 1]'hk) b ∧
          (ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk) ∈ combDirEdges tris₂) ∧
        (∀ u : Fin N₂, p u ∈ simplexCarrier N₁ {a, b} ↔ u ∈ ch) ∧
        (∀ e ∈ surf2Edges N₂ (tris₂.map dTriFinset),
          (∀ u ∈ e, p u ∈ simplexCarrier N₁ {a, b}) →
          ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
            e = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk}) := by
      intro a b hab
      dsimp only
      unfold fc1tpzChCan
      dsimp only
      have hex' : ∃ ch : List (Fin N₂),
          2 ≤ ch.length ∧
          ch.Nodup ∧
          (∀ h0 : 0 < ch.length,
            ι_surf (@Pi.single _ _ _ (fun x y => Classical.propDecidable (x = y)) (ch[0]'h0) 1) =
              @Pi.single _ _ _ (fun x y => Classical.propDecidable (x = y)) a 1) ∧
          (∀ hL : ch.length - 1 < ch.length,
            ι_surf (@Pi.single _ _ _ (fun x y => Classical.propDecidable (x = y))
              (ch[ch.length - 1]'hL) 1) =
              @Pi.single _ _ _ (fun x y => Classical.propDecidable (x = y)) b 1) ∧
          (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
            let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
            let u₁ := ch[k + 1]'hk
            ι_surf (@Pi.single _ _ _ (fun x y => Classical.propDecidable (x = y)) u₀ 1) b <
              ι_surf (@Pi.single _ _ _ (fun x y => Classical.propDecidable (x = y)) u₁ 1) b ∧
            (u₀, u₁) ∈ combDirEdges tris₂) ∧
          (∀ u : Fin N₂,
            ι_surf (@Pi.single _ _ _ (fun x y => Classical.propDecidable (x = y)) u 1) ∈
              simplexCarrier N₁
                (@insert _ _ (@Finset.instInsert _ (fun x y => Classical.propDecidable (x = y))) a {b}) ↔
              u ∈ ch) ∧
          (∀ e ∈ surf2Edges N₂ (tris₂.map dTriFinset),
            (∀ u ∈ e,
              ι_surf (@Pi.single _ _ _ (fun x y => Classical.propDecidable (x = y)) u 1) ∈
                simplexCarrier N₁
                  (@insert _ _ (@Finset.instInsert _ (fun x y => Classical.propDecidable (x = y))) a {b})) →
            ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
              e = @insert _ _ (@Finset.instInsert _ (fun x y => Classical.propDecidable (x = y)))
                (ch[k]'(Nat.lt_of_succ_lt hk)) {ch[k + 1]'hk}) := by
        simpa only [hSingleEq, hInsEq] using hChEx a b hab
      simp only [hex', ↓reduceDIte]
      obtain ⟨hlen, hnd, _, _, hstep, hmem, hedge⟩ := Classical.choose_spec hex'
      refine ⟨hlen, hnd, ?_, ?_, ?_⟩
      · intro k hk; simpa only [hSingleEq, p] using hstep k hk
      · intro u; simpa only [hSingleEq, hInsEq, p] using hmem u
      · intro e he hue
        obtain ⟨k, hk, he_eq⟩ := hedge e he (fun u hu => by simpa only [hSingleEq, hInsEq, p] using hue u hu)
        exact ⟨k, hk, by simpa only [hInsEq] using he_eq⟩
    
    have hex_τ0 : ∃ τ₀ ∈ tris₂, ({u₀, u₁} : Finset (Fin N₂)) ⊆ dTriFinset τ₀ := by
      rcases (Finset.mem_filter.mp he_mem).2.2 with ⟨f₂, hf₂_mem, hsub⟩
      rcases List.mem_map.mp hf₂_mem with ⟨τ₀, hτ₀, rfl⟩
      exact ⟨τ₀, hτ₀, hsub⟩
    obtain ⟨τ₀, hτ₀_mem, hu01_sub⟩ := hex_τ0
    obtain ⟨σ₀, hσ₀_mem, hτ₀_in_σ₀, _⟩ := hTriCoarse τ₀ hτ₀_mem
    have hτ₀_patch : τ₀ ∈ fc1tpPatchTris σ₀ tris₂ ι_surf :=
      (hPatchMemIff σ₀ τ₀).mpr ⟨hτ₀_mem, hτ₀_in_σ₀⟩
    have hpu0_σ0 : p u₀ ∈ simplexCarrier N₁ (dTriFinset σ₀) :=
      hτ₀_in_σ₀ u₀ (hu01_sub (by simp))
    have hpu1_σ0 : p u₁ ∈ simplexCarrier N₁ (dTriFinset σ₀) :=
      hτ₀_in_σ₀ u₁ (hu01_sub (by simp))
    have hSuppChar : ∀ u : Fin N₂, p u ∈ simplexCarrier N₁ (dTriFinset σ₀) →
        (S_of u).Nonempty ∧ ∀ A : Finset (Fin N₁), p u ∈ simplexCarrier N₁ A ↔ S_of u ⊆ A := by
      intro u hpu
      rcases hpu with ⟨hnn, hsum, _⟩
      have hiff : ∀ A : Finset (Fin N₁), p u ∈ simplexCarrier N₁ A ↔ S_of u ⊆ A := by
        intro A
        constructor
        · rintro ⟨_, _, hzero⟩ i hi
          have hpos : 0 < p u i := (Finset.mem_filter.mp hi).2
          by_contra hni
          have := hzero i hni
          linarith
        · intro hsub
          refine ⟨hnn, hsum, fun i hni => ?_⟩
          by_contra hne0
          have hpos : 0 < p u i := lt_of_le_of_ne (hnn i) (Ne.symm hne0)
          exact hni (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩))
      refine ⟨?_, hiff⟩
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsub_emp : S_of u ⊆ ∅ := by rw [hempty]
      have h0 : p u ∈ simplexCarrier N₁ ∅ := (hiff ∅).mpr hsub_emp
      have hall0 : ∀ i : Fin N₁, p u i = 0 := fun i => h0.2.2 i (by simp)
      have hsum0 : ∑ i : Fin N₁, p u i = 0 := Finset.sum_eq_zero (fun i _ => hall0 i)
      linarith [h0.2.1]
    obtain ⟨hSu0_ne, hSu0_iff⟩ := hSuppChar u₀ hpu0_σ0
    obtain ⟨_, hSu1_iff⟩ := hSuppChar u₁ hpu1_σ0
    let S : Finset (Fin N₁) := S_of u₀ ∪ S_of u₁
    have hS_iff : ∀ A : Finset (Fin N₁),
        (p u₀ ∈ simplexCarrier N₁ A ∧ p u₁ ∈ simplexCarrier N₁ A) ↔ S ⊆ A := by
      intro A
      rw [hSu0_iff A, hSu1_iff A, Finset.union_subset_iff]
    have hS_sub_σ0 : S ⊆ dTriFinset σ₀ := (hS_iff (dTriFinset σ₀)).mp ⟨hpu0_σ0, hpu1_σ0⟩
    have hCard_σ : ∀ σ ∈ tris_ori, (dTriFinset σ).card = 3 := by
      intro σ hσ
      obtain ⟨h12, h23, h31⟩ := hOri1.2.2.2.1 σ hσ
      unfold dTriFinset
      rw [Finset.card_insert_of_notMem (by simp [h12, h31.symm]),
          Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    have hS_le3 : S.card ≤ 3 :=
      hCard_σ σ₀ hσ₀_mem ▸ Finset.card_le_card hS_sub_σ0
    have hS_ge1 : 1 ≤ S.card :=
      le_trans hSu0_ne.card_pos (Finset.card_le_card Finset.subset_union_left)
    have hS_ne1 : S.card ≠ 1 := by
      intro hc1
      obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hc1
      obtain ⟨ha0, ha1⟩ := (hS_iff {a}).mpr (ha_eq ▸ Finset.Subset.rfl)
      have hEqSingle : ∀ u : Fin N₂, p u ∈ simplexCarrier N₁ {a} → p u = Pi.single a 1 := by
        intro u ⟨_, hsum, hzero⟩
        have hpa : p u a = 1 := by
          rw [← hsum]
          exact (Finset.sum_eq_single a (fun j _ hj => hzero j (by simp [hj]))
            (fun h_abs => False.elim (h_abs (Finset.mem_univ a)))).symm
        ext j
        by_cases hj : j = a
        · subst hj; simp [hpa]
        · simp [hj, hzero j (by simp [hj])]
      have hp0 := hEqSingle u₀ ha0
      have hp1 := hEqSingle u₁ ha1
      obtain ⟨u_c, _, hu_uniq⟩ := hCorner2 a
      have hu0_eq : u₀ = u_c := hu_uniq u₀ hp0
      have hu1_eq : u₁ = u_c := hu_uniq u₁ hp1
      exact hu_ne (hu0_eq.trans hu1_eq.symm)
    have hS_2or3 : S.card = 2 ∨ S.card = 3 := by omega
    rcases hS_2or3 with hS2 | hS3
    · 
      right
      obtain ⟨x, y, hxy_ne, hS_xy⟩ := Finset.card_eq_two.mp hS2
      have hex_ab : ∃ a b : Fin N₁, a < b ∧ S = {a, b} := by
        rcases lt_trichotomy x y with hlt | rfl | hgt
        · exact ⟨x, y, hlt, hS_xy⟩
        · exact False.elim (hxy_ne rfl)
        · exact ⟨y, x, hgt, hS_xy.trans (Finset.pair_comm x y)⟩
      obtain ⟨a, b, hab_lt, hS_eq⟩ := hex_ab
      have hab_ne : a ≠ b := ne_of_lt hab_lt
      have hPairInTri : ∀ {m : ℕ} (σ : CombTri m) (x y : Fin m),
          x ≠ y → ({x, y} : Finset (Fin m)) ⊆ dTriFinset σ →
          (x, y) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] ∨
          (y, x) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] := by
        intro m ⟨s0, s1, s2⟩ x y hne hsub
        have hx : x ∈ ({s0, s1, s2} : Finset (Fin m)) := hsub (by simp)
        have hy : y ∈ ({s0, s1, s2} : Finset (Fin m)) := hsub (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first | exact False.elim (hne rfl) | simp
      have hab_dir : (a, b) ∈ combDirEdges tris_ori := by
        have hab_σ0 : ({a, b} : Finset (Fin N₁)) ⊆ dTriFinset σ₀ := hS_eq ▸ hS_sub_σ0
        rcases hPairInTri σ₀ a b hab_ne hab_σ0 with h1 | h2
        · exact List.mem_flatMap.mpr ⟨σ₀, hσ₀_mem, h1⟩
        · exact hOri1.2.2.2.2.2.1 (b, a) (List.mem_flatMap.mpr ⟨σ₀, hσ₀_mem, h2⟩)
      obtain ⟨hch_len, hch_nd, hch_step, hch_mem, hch_edge⟩ := hChCanSpec a b hab_dir
      let ch := fc1tpzChCan tris₂ ι_surf a b
      have hpu_ab : p u₀ ∈ simplexCarrier N₁ {a, b} ∧ p u₁ ∈ simplexCarrier N₁ {a, b} :=
        (hS_iff {a, b}).mpr (hS_eq ▸ Finset.Subset.rfl)
      obtain ⟨k₀_nat, hk₀_lt, hk₀_pair⟩ := hch_edge {u₀, u₁} he_mem
        (fun u hu => by
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact hpu_ab.1
          · rw [Finset.mem_singleton.mp hu']; exact hpu_ab.2)
      let k₀ : Fin (ch.length - 1) := ⟨k₀_nat, Nat.lt_sub_of_add_lt hk₀_lt⟩
      let u_a := ch[k₀.val]'(Nat.lt_of_lt_of_le k₀.isLt (Nat.sub_le _ _))
      let u_b := ch[k₀.val + 1]'(Nat.add_lt_of_lt_sub k₀.isLt)
      have huab_ne : u_a ≠ u_b := by
        intro heq
        have hidx := (List.Nodup.getElem_inj_iff hch_nd).mp heq
        omega
      have hk₀_eq : ({u₀, u₁} : Finset (Fin N₂)) = {u_a, u_b} := hk₀_pair
      
      have hUniqStep : ∀ (y : Fin N₁) (L : List (Fin N₂)),
          L.Nodup →
          (∀ k : ℕ, ∀ hk : k + 1 < L.length,
            p (L[k]'(Nat.lt_of_succ_lt hk)) y < p (L[k + 1]'hk) y) →
          ∀ k₁ k₂ : ℕ, ∀ hk₁ : k₁ + 1 < L.length, ∀ hk₂ : k₂ + 1 < L.length,
            ({L[k₁]'(Nat.lt_of_succ_lt hk₁), L[k₁ + 1]'hk₁} : Finset (Fin N₂)) =
              {L[k₂]'(Nat.lt_of_succ_lt hk₂), L[k₂ + 1]'hk₂} →
            k₁ = k₂ := by
        intro y L hL_nd hL_mono k₁ k₂ hk₁ hk₂ hpair
        have hmem1 : L[k₁]'(Nat.lt_of_succ_lt hk₁) ∈
            ({L[k₂]'(Nat.lt_of_succ_lt hk₂), L[k₂ + 1]'hk₂} : Finset (Fin N₂)) := by
          rw [← hpair]; simp
        rcases Finset.mem_insert.mp hmem1 with heq0 | heq1
        · exact (List.Nodup.getElem_inj_iff hL_nd).mp heq0
        · exfalso
          have heq1' : L[k₁]'(Nat.lt_of_succ_lt hk₁) = L[k₂ + 1]'hk₂ :=
            Finset.mem_singleton.mp heq1
          have hmem2 : L[k₁ + 1]'hk₁ ∈
              ({L[k₂]'(Nat.lt_of_succ_lt hk₂), L[k₂ + 1]'hk₂} : Finset (Fin N₂)) := by
            rw [← hpair]; simp
          rcases Finset.mem_insert.mp hmem2 with heq2 | heq3
          · have hlt1 := hL_mono k₁ hk₁
            have hlt2 := hL_mono k₂ hk₂
            rw [heq1', heq2] at hlt1
            linarith
          · have heq3' : L[k₁ + 1]'hk₁ = L[k₂ + 1]'hk₂ := Finset.mem_singleton.mp heq3
            have hidx := (List.Nodup.getElem_inj_iff hL_nd).mp (heq1'.trans heq3'.symm)
            omega
      have hChFiltEq : (List.finRange (ch.length - 1)).filter (fun k =>
          decide (({u₀, u₁} : Finset (Fin N₂)) =
            {ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
             ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)})) = [k₀] := by
        refine hFiltSing _ (List.finRange (ch.length - 1)) k₀ (List.nodup_finRange _)
          (List.mem_finRange k₀) (fun k _ => ?_)
        rw [decide_eq_true_eq]
        constructor
        · intro hpair
          apply Fin.ext
          exact hUniqStep b ch hch_nd (fun m hm => (hch_step m hm).1) k.val k₀.val
            (Nat.add_lt_of_lt_sub k.isLt) hk₀_lt (hpair.symm.trans hk₀_eq)
        · rintro rfl; exact hk₀_eq
      have hChOther : ∀ a' b' : Fin N₁, a' < b' → (a', b') ∈ combDirEdges tris_ori →
          (a', b') ≠ (a, b) →
          let ch' := fc1tpzChCan tris₂ ι_surf a' b'
          (List.finRange (ch'.length - 1)).filter (fun k =>
            decide (({u₀, u₁} : Finset (Fin N₂)) =
              {ch'[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
               ch'[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)})) = [] := by
        intro a' b' ha'b' hdir' hne' ch'
        obtain ⟨_, _, _, hch'_mem, _⟩ := hChCanSpec a' b' hdir'
        rw [List.filter_eq_nil_iff]
        intro k _ hdec
        have hpair := of_decide_eq_true hdec
        have hu0_ch' : u₀ ∈ ch' := by
          have hm : u₀ ∈ ({ch'[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
              ch'[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)} : Finset (Fin N₂)) := by
            rw [← hpair]; simp
          rcases Finset.mem_insert.mp hm with rfl | hm'
          · exact List.getElem_mem _
          · rw [Finset.mem_singleton.mp hm']; exact List.getElem_mem _
        have hu1_ch' : u₁ ∈ ch' := by
          have hm : u₁ ∈ ({ch'[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
              ch'[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)} : Finset (Fin N₂)) := by
            rw [← hpair]; simp
          rcases Finset.mem_insert.mp hm with rfl | hm'
          · exact List.getElem_mem _
          · rw [Finset.mem_singleton.mp hm']; exact List.getElem_mem _
        have hsub : ({a, b} : Finset (Fin N₁)) ⊆ {a', b'} := by
          rw [← hS_eq, ← hS_iff]
          exact ⟨(hch'_mem u₀).mpr hu0_ch', (hch'_mem u₁).mpr hu1_ch'⟩
        have hcard_ab : ({a, b} : Finset (Fin N₁)).card = 2 := Finset.card_pair hab_ne
        have hcard_le : ({a', b'} : Finset (Fin N₁)).card ≤ 2 := by
          have := Finset.card_insert_le a' ({b'} : Finset (Fin N₁))
          have : ({b'} : Finset (Fin N₁)).card = 1 := Finset.card_singleton b'
          omega
        have heq_set : ({a, b} : Finset (Fin N₁)) = {a', b'} :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        have ha_in : a ∈ ({a', b'} : Finset (Fin N₁)) := heq_set ▸ by simp
        have hb_in : b ∈ ({a', b'} : Finset (Fin N₁)) := heq_set ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in
        rcases ha_in with rfl | rfl <;> rcases hb_in with rfl | rfl
        · exact hab_ne rfl
        · exact hne' rfl
        · exact lt_asymm hab_lt ha'b'
        · exact hab_ne rfl
      
      have hDirSubcase : ∀ (x y : Fin N₁) (hxy_dir : (x, y) ∈ combDirEdges tris_ori)
          (ch_xy : List (Fin N₂))
          (hlen_xy : 2 ≤ ch_xy.length)
          (hnd_xy : ch_xy.Nodup)
          (hstep_xy : ∀ k : ℕ, ∀ hk : k + 1 < ch_xy.length,
            p (ch_xy[k]'(Nat.lt_of_succ_lt hk)) y < p (ch_xy[k + 1]'hk) y ∧
            (ch_xy[k]'(Nat.lt_of_succ_lt hk), ch_xy[k + 1]'hk) ∈ combDirEdges tris₂)
          (hmem_xy : ∀ u : Fin N₂, p u ∈ simplexCarrier N₁ {x, y} ↔ u ∈ ch_xy)
          (idx : ℕ) (hidx : idx + 1 < ch_xy.length)
          (hpair_idx : ({u₀, u₁} : Finset (Fin N₂)) =
            {ch_xy[idx]'(Nat.lt_of_succ_lt hidx), ch_xy[idx + 1]'hidx})
          (hpu0_xy : p u₀ ∈ simplexCarrier N₁ {x, y})
          (hpu1_xy : p u₁ ∈ simplexCarrier N₁ {x, y})
          (σ : CombTri N₁) (hσ : σ ∈ tris_ori)
          (hσ_dir : (x, y) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)]),
          ∃ τ ∈ fc1tpPatchTris σ tris₂ ι_surf,
            (fc1tpPatchTris σ tris₂ ι_surf).filter
              (fun τ' => decide (({u₀, u₁} : Finset (Fin N₂)) ⊆ dTriFinset τ')) = [τ] ∧
            (ch_xy[idx]'(Nat.lt_of_succ_lt hidx), ch_xy[idx + 1]'hidx) ∈
              [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] := by
        intro x y hxy_dir ch_xy hlen_xy hnd_xy hstep_xy hmem_xy idx hidx hpair_idx
          hpu0_xy hpu1_xy σ hσ hσ_dir
        obtain ⟨_, hσ_spec⟩ := hPatchCh x y hxy_dir ch_xy hlen_xy hnd_xy hstep_xy hmem_xy
        obtain ⟨hExUniq, hConv⟩ := hσ_spec σ hσ hσ_dir
        obtain ⟨τ, ⟨hτ_mem, hτ_sub, hτ_dir⟩, hτ_uniq⟩ := hExUniq idx hidx
        have hP_nd : (fc1tpPatchTris σ tris₂ ι_surf).Nodup := by
          unfold fc1tpPatchTris
          exact List.Nodup.filter _ hOri2.2.2.1
        refine ⟨τ, hτ_mem, ?_, hτ_dir⟩
        refine hFiltSing _ (fc1tpPatchTris σ tris₂ ι_surf) τ hP_nd hτ_mem (fun τ' hτ' => ?_)
        rw [decide_eq_true_eq]
        constructor
        · intro hsub'
          obtain ⟨k', hk', hk'_pair, hk'_dir⟩ := hConv τ' hτ' u₀ (hsub' (by simp))
            u₁ (hsub' (by simp)) hu_ne hpu0_xy hpu1_xy
          have hk'_eq : k' = idx := hUniqStep y ch_xy hnd_xy (fun m hm => (hstep_xy m hm).1)
            k' idx hk' hidx (hk'_pair.symm.trans hpair_idx)
          subst hk'_eq
          exact hτ_uniq τ' ⟨hτ', hpair_idx ▸ hsub', hk'_dir⟩
        · rintro rfl
          rwa [hpair_idx]
      refine ⟨a, b, k₀, hab_lt, hab_dir, huab_ne, hk₀_eq, hChFiltEq, hChOther, ?_⟩
      intro σ hσ
      refine ⟨?_, ?_⟩
      · intro hnot_sub
        rw [List.filter_eq_nil_iff]
        intro τ hτ hdec
        have hsub_τ := of_decide_eq_true hdec
        have hτ_p := (hPatchMemIff σ τ).mp hτ
        have hS_σ : S ⊆ dTriFinset σ :=
          (hS_iff (dTriFinset σ)).mp ⟨hτ_p.2 u₀ (hsub_τ (by simp)), hτ_p.2 u₁ (hsub_τ (by simp))⟩
        exact hnot_sub (hS_eq ▸ hS_σ)
      · intro hab_sub
        rcases hPairInTri σ a b hab_ne hab_sub with hdir_ab | hdir_ba
        · obtain ⟨τ, hτ_mem, hfilt, hdir_τ⟩ := hDirSubcase a b hab_dir ch hch_len hch_nd
            hch_step hch_mem k₀.val hk₀_lt hk₀_eq hpu_ab.1 hpu_ab.2 σ hσ hdir_ab
          exact ⟨τ, hτ_mem, hfilt, Or.inl ⟨hdir_ab, hdir_τ⟩⟩
        · have hba_dir : (b, a) ∈ combDirEdges tris_ori :=
            List.mem_flatMap.mpr ⟨σ, hσ, hdir_ba⟩
          obtain ⟨hba_len, hba_nd, hba_step, hba_mem, _⟩ := hChCanSpec b a hba_dir
          let ch_ba := fc1tpzChCan tris₂ ι_surf b a
          have hRevEq : ch_ba = ch.reverse :=
            (hPatchCh a b hab_dir ch hch_len hch_nd hch_step hch_mem).1 ch_ba
              hba_len hba_nd (fun k hk => (hba_step k hk).1) hba_mem
          have hk'_lt : (ch.length - 2 - k₀.val) + 1 < ch_ba.length := by
            rw [hRevEq, List.length_reverse]; omega
          let k' : ℕ := ch.length - 2 - k₀.val
          have hba_0 : ch_ba[k']'(Nat.lt_of_succ_lt hk'_lt) = u_b := by
            have hrev0 : ch.reverse[k']'(by rw [List.length_reverse]; omega) =
                ch[ch.length - 1 - k']'(by omega) :=
              List.getElem_reverse (by rw [List.length_reverse]; omega)
            have hidx0 : ch.length - 1 - k' = k₀.val + 1 := by dsimp [k']; omega
            calc ch_ba[k']'(Nat.lt_of_succ_lt hk'_lt)
                = ch.reverse[k']'(by rw [List.length_reverse]; omega) := by simp [hRevEq]
              _ = ch[ch.length - 1 - k']'(by omega) := hrev0
              _ = u_b := by dsimp [u_b]; congr 1
          have hba_1 : ch_ba[k' + 1]'hk'_lt = u_a := by
            have hrev1 : ch.reverse[k' + 1]'(by rw [List.length_reverse]; omega) =
                ch[ch.length - 1 - (k' + 1)]'(by omega) :=
              List.getElem_reverse (by rw [List.length_reverse]; omega)
            have hidx1 : ch.length - 1 - (k' + 1) = k₀.val := by dsimp [k']; omega
            calc ch_ba[k' + 1]'hk'_lt
                = ch.reverse[k' + 1]'(by rw [List.length_reverse]; omega) := by simp [hRevEq]
              _ = ch[ch.length - 1 - (k' + 1)]'(by omega) := hrev1
              _ = u_a := by dsimp [u_a]; congr 1
          have hpair_ba : ({u₀, u₁} : Finset (Fin N₂)) =
              {ch_ba[k']'(Nat.lt_of_succ_lt hk'_lt), ch_ba[k' + 1]'hk'_lt} := by
            rw [hba_0, hba_1, Finset.pair_comm u_b u_a]
            exact hk₀_eq
          have hpu_ba : p u₀ ∈ simplexCarrier N₁ {b, a} ∧ p u₁ ∈ simplexCarrier N₁ {b, a} := by
            rwa [Finset.pair_comm b a]
          obtain ⟨τ, hτ_mem, hfilt, hdir_τ⟩ := hDirSubcase b a hba_dir ch_ba hba_len hba_nd
            hba_step hba_mem k' hk'_lt hpair_ba hpu_ba.1 hpu_ba.2 σ hσ hdir_ba
          rw [hba_0, hba_1] at hdir_τ
          exact ⟨τ, hτ_mem, hfilt, Or.inr ⟨hdir_ba, hdir_τ⟩⟩
    · 
      left
      have hS_eq_σ0 : dTriFinset σ₀ = S :=
        (Finset.eq_of_subset_of_card_le hS_sub_σ0 (by rw [hCard_σ σ₀ hσ₀_mem, hS3])).symm
      refine ⟨σ₀, hσ₀_mem, ?_, ?_, ?_, ?_⟩
      · intro σ' hσ' ⟨τ, hτ_patch, hsub_τ⟩
        have hτ_p := (hPatchMemIff σ' τ).mp hτ_patch
        have hS_σ' : S ⊆ dTriFinset σ' :=
          (hS_iff (dTriFinset σ')).mp ⟨hτ_p.2 u₀ (hsub_τ (by simp)), hτ_p.2 u₁ (hsub_τ (by simp))⟩
        have heq_σ' : dTriFinset σ' = dTriFinset σ₀ := by
          rw [hS_eq_σ0]
          exact (Finset.eq_of_subset_of_card_le hS_σ' (by rw [hCard_σ σ' hσ', hS3])).symm
        exact (List.nodup_map_iff_inj_on hOri1.2.2.1).mp hNodup1 σ' hσ' σ₀ hσ₀_mem heq_σ'
      · intro a b hab_dir ch
        obtain ⟨_, _, _, hch_mem, _⟩ := hChCanSpec a b hab_dir
        rw [List.filter_eq_nil_iff]
        intro k _ hdec
        have hpair := of_decide_eq_true hdec
        have hu0_ch : u₀ ∈ ch := by
          have hm : u₀ ∈ ({ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
              ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)} : Finset (Fin N₂)) := by
            rw [← hpair]; simp
          rcases Finset.mem_insert.mp hm with rfl | hm'
          · exact List.getElem_mem _
          · rw [Finset.mem_singleton.mp hm']; exact List.getElem_mem _
        have hu1_ch : u₁ ∈ ch := by
          have hm : u₁ ∈ ({ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
              ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)} : Finset (Fin N₂)) := by
            rw [← hpair]; simp
          rcases Finset.mem_insert.mp hm with rfl | hm'
          · exact List.getElem_mem _
          · rw [Finset.mem_singleton.mp hm']; exact List.getElem_mem _
        have hsub : S ⊆ {a, b} :=
          (hS_iff {a, b}).mp ⟨(hch_mem u₀).mpr hu0_ch, (hch_mem u₁).mpr hu1_ch⟩
        have hle2 : S.card ≤ 2 := by
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_insert_le a ({b} : Finset (Fin N₁))
          have h3 : ({b} : Finset (Fin N₁)).card = 1 := Finset.card_singleton b
          omega
        omega
      · let P := fc1tpPatchTris σ₀ tris₂ ι_surf
        let P_std := P.map dTriFinset
        let e : Finset (Fin N₂) := {u₀, u₁}
        obtain ⟨_, hDisk, _, hBdryIff⟩ := hPatchDisk σ₀ hσ₀_mem
        have he_P : e ∈ surf2Edges N₂ P_std := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, Finset.card_pair hu_ne, ?_⟩
          exact ⟨dTriFinset τ₀, List.mem_map_of_mem hτ₀_patch, hu01_sub⟩
        have he_not_bdry : e ∉ surf2BdryEdges N₂ P_std := by
          intro hbdry
          obtain ⟨_, a, _, b, _, _, hab_carr⟩ := (hBdryIff e).mp hbdry
          have hsub : S ⊆ {a, b} :=
            (hS_iff {a, b}).mp ⟨hab_carr u₀ (by simp [e]), hab_carr u₁ (by simp [e])⟩
          have hle2 : S.card ≤ 2 := by
            have h1 := Finset.card_le_card hsub
            have h2 := Finset.card_insert_le a ({b} : Finset (Fin N₁))
            have h3 : ({b} : Finset (Fin N₁)).card = 1 := Finset.card_singleton b
            omega
          omega
        have hlen_ne1 : (P_std.filter (fun f => decide (e ⊆ f))).length ≠ 1 := by
          intro hlen1
          exact he_not_bdry (Finset.mem_filter.mpr ⟨he_P, hlen1⟩)
        have hlen_std2 : (P_std.filter (fun f => decide (e ⊆ f))).length = 2 := by
          rcases hDisk.2.2.2.1 e he_P with h1 | h2
          · exact False.elim (hlen_ne1 h1)
          · exact h2
        have hfilt_eq : P_std.filter (fun f => decide (e ⊆ f)) =
            (P.filter (fun τ => decide (e ⊆ dTriFinset τ))).map dTriFinset := by
          dsimp [P_std]
          rw [List.filter_map]
          rfl
        rw [hfilt_eq, List.length_map] at hlen_std2
        exact hlen_std2
      · intro τ₁ hτ₁_P τ₂ hτ₂_P hτ_ne hsub₁ hsub₂
        have hτ₁_mem : τ₁ ∈ tris₂ := ((hPatchMemIff σ₀ τ₁).mp hτ₁_P).1
        have hτ₂_mem : τ₂ ∈ tris₂ := ((hPatchMemIff σ₀ τ₂).mp hτ₂_P).1
        have hd_ne : dTriFinset τ₁ ≠ dTriFinset τ₂ :=
          fun heq => hτ_ne ((List.nodup_map_iff_inj_on hOri2.2.2.1).mp hNodup2 τ₁ hτ₁_mem τ₂ hτ₂_mem heq)
        let dirOf : CombTri N₂ → List (Fin N₂ × Fin N₂) :=
          fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]
        have hInDir : ∀ τ : CombTri N₂, ({u₀, u₁} : Finset (Fin N₂)) ⊆ dTriFinset τ →
            (u₀, u₁) ∈ dirOf τ ∨ (u₁, u₀) ∈ dirOf τ := by
          rintro ⟨t0, t1, t2⟩ hsub
          have h0 : u₀ ∈ ({t0, t1, t2} : Finset (Fin N₂)) := hsub (by simp)
          have h1 : u₁ ∈ ({t0, t1, t2} : Finset (Fin N₂)) := hsub (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
          rcases h0 with rfl | rfl | rfl <;> rcases h1 with rfl | rfl | rfl <;>
            first | exact False.elim (hu_ne rfl) | simp [dirOf]
        have hDisjDir : ∀ (L : List (CombTri N₂)), (L.flatMap dirOf).Nodup →
            ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ∀ e_d, e_d ∈ dirOf a → e_d ∈ dirOf b → False := by
          intro L hnd_L
          induction L with
          | nil => intro a ha; cases ha
          | cons hd tl ih =>
            rw [List.flatMap_cons, List.nodup_append'] at hnd_L
            obtain ⟨_, hnd_tl, hdisj⟩ := hnd_L
            intro a ha b hb hab e_d hea heb
            rcases List.mem_cons.mp ha with rfl | ha_tl <;>
              rcases List.mem_cons.mp hb with rfl | hb_tl
            · exact hab rfl
            · exact hdisj hea (List.mem_flatMap.mpr ⟨b, hb_tl, heb⟩)
            · exact hdisj heb (List.mem_flatMap.mpr ⟨a, ha_tl, hea⟩)
            · exact ih hnd_tl a ha_tl b hb_tl hab e_d hea heb
        have hNoSame : ∀ e_d, e_d ∈ dirOf τ₁ → e_d ∈ dirOf τ₂ → False :=
          hDisjDir tris₂ hOri2.2.2.2.2.1 τ₁ hτ₁_mem τ₂ hτ₂_mem hτ_ne
        refine ⟨hd_ne, ?_⟩
        rcases hInDir τ₁ hsub₁ with h1 | h1 <;> rcases hInDir τ₂ hsub₂ with h2 | h2
        · exact False.elim (hNoSame (u₀, u₁) h1 h2)
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact False.elim (hNoSame (u₁, u₀) h1 h2)
  
  intro W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop C₁ tris_ori N₂ tris₂ ι_surf
    hState hSel hRef hPatch
  dsimp only [fc1tpzMan]
  intro f' hf'_card hf'_inter
  let C'₁ : Finset (Fin (fc1tpzNOut C₁ + N₂)) := Finset.univ.image (fc1tpzVMap C₁ N₂)
  change (f' ∩ C'₁).card = 2 at hf'_inter
  let emit := fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf
  
  rcases hState with ⟨hManK, _, _, _, _, _, _, _, _, _, _, hNotSubX0, _, hDisjBdry, _⟩
  rcases hManK with ⟨_, hK_nodup_map, hK_card4, _, hK_mult, hK_orient, _⟩
  rcases hSel with ⟨_, hC1_sub_X0, _, _, _, hOri1, hNodup1, hF1_iff, _, _, _, hEdgeC1, hFaceC1, _⟩
  have hOri2 : IsClosedOriSurf2 N₂ tris₂ := hRef.1
  obtain ⟨hs5_cone, hs5_c2, hs5_c3, hs5_perm⟩ := test_s5
  have hInsEq : ∀ {m : ℕ} [DecidableEq (Fin m)] (x : Fin m) (s : Finset (Fin m)),
      @insert (Fin m) (Finset (Fin m)) (@Finset.instInsert (Fin m) ‹_›) x s =
        @insert (Fin m) (Finset (Fin m)) (@Finset.instInsert (Fin m) (instDecidableEqFin m)) x s := by
    intro m _ x s; ext z; simp
  have hCardSdiffInter : ∀ {α : Type} [DecidableEq α] (s t : Finset α),
      (s \ t).card + (s ∩ t).card = s.card := by
    intro α _ s t
    have hdisj : Disjoint (s \ t) (s ∩ t) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
    rw [← Finset.card_union_of_disjoint hdisj, Finset.sdiff_union_inter]
  have hOriMem : ∀ {k : ℕ} (q : Fin k × Fin k × Fin k × Fin k) (x y z : Fin k),
      zhTetHasOrientedFace q x y z = true → ({x, y, z} : Finset (Fin k)) ⊆ zhTetFinset q := by
    intro k q x y z ho
    have ho' : zhEvenCycle3 q.2.1 q.2.2.1 q.2.2.2 x y z = true ∨
        zhEvenCycle3 q.1 q.2.2.2 q.2.2.1 x y z = true ∨
        zhEvenCycle3 q.1 q.2.1 q.2.2.2 x y z = true ∨
        zhEvenCycle3 q.1 q.2.2.1 q.2.1 x y z = true := by
      simpa only [zhTetHasOrientedFace, Bool.or_eq_true, or_assoc] using ho
    have hEvenSub : ∀ (u v w : Fin k),
        zhEvenCycle3 u v w x y z = true → ({x, y, z} : Finset (Fin k)) = {u, v, w} := by
      intro u v w hc
      unfold zhEvenCycle3 at hc
      rcases of_decide_eq_true hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rfl
      · ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rcases ho' with hc | hc | hc | hc <;>
      · rw [hEvenSub _ _ _ hc]
        intro p hp
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
        tauto
  
  suffices hMain : (∃ t' ∈ K.tets.flatMap emit, f' ⊆ zhTetFinset t') →
      ((K.tets.flatMap emit).filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2 ∧
      (∀ t'₁ ∈ K.tets.flatMap emit, ∀ t'₂ ∈ K.tets.flatMap emit, t'₁ ≠ t'₂ →
        ∀ a b c : Fin (fc1tpzNOut C₁ + N₂),
          ({a, b, c} : Finset (Fin (fc1tpzNOut C₁ + N₂))) = f' →
          ¬ (zhTetHasOrientedFace t'₁ a b c = true ∧ zhTetHasOrientedFace t'₂ a b c = true)) by
    refine ⟨fun hEx => (hMain hEx).1, fun t'₁ ht'₁ t'₂ ht'₂ hne a b c habc ⟨ho₁, ho₂⟩ => ?_⟩
    have hsub₁ : f' ⊆ zhTetFinset t'₁ := habc ▸ hOriMem t'₁ a b c ho₁
    exact (hMain ⟨t'₁, ht'₁, hsub₁⟩).2 t'₁ ht'₁ t'₂ ht'₂ hne a b c habc ⟨ho₁, ho₂⟩
  intro hEx
  
  let emb_out : {z : Fin K.n // z ∉ C₁} → Fin (fc1tpzNOut C₁ + N₂) := fc1tpzEmbOut C₁ N₂
  let vMap : Fin N₂ → Fin (fc1tpzNOut C₁ + N₂) := fc1tpzVMap C₁ N₂
  let vOf : Fin C₁.card → Fin K.n := fun i => (C₁.equivFin.symm i).1
  let F₁ : List (Finset (Fin K.n)) := (fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₁))
  have hvOf_mem : ∀ i : Fin C₁.card, vOf i ∈ C₁ := fun i => (C₁.equivFin.symm i).2
  have hvOf_inj : Function.Injective vOf := fun i j hij =>
    C₁.equivFin.symm.injective (Subtype.ext hij)
  have hvOf_eq : ∀ (v : Fin K.n) (hv : v ∈ C₁), vOf (C₁.equivFin ⟨v, hv⟩) = v := fun v hv =>
    congrArg Subtype.val (C₁.equivFin.symm_apply_apply ⟨v, hv⟩)
  have hvMap_inj : Function.Injective vMap := by
    intro u₁ u₂ h
    exact Fin.ext (by
      have hv : fc1tpzNOut C₁ + u₁.val = fc1tpzNOut C₁ + u₂.val := congrArg Fin.val h
      omega)
  have hemb_inj : Function.Injective emb_out := by
    intro x₁ x₂ h
    have hv : (emb_out x₁).val = (emb_out x₂).val := congrArg Fin.val h
    have heq : (fc1tpzOutFinset C₁).equivFin ⟨x₁.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x₁.2⟩⟩ =
        (fc1tpzOutFinset C₁).equivFin ⟨x₂.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x₂.2⟩⟩ :=
      Fin.ext hv
    have hsub := (fc1tpzOutFinset C₁).equivFin.injective heq
    exact Subtype.ext (Subtype.mk.inj hsub)
  have hemb_lt : ∀ x : {z : Fin K.n // z ∉ C₁}, (emb_out x).val < fc1tpzNOut C₁ := fun x =>
    ((fc1tpzOutFinset C₁).equivFin ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩).isLt
  have hvMap_ge : ∀ u : Fin N₂, fc1tpzNOut C₁ ≤ (vMap u).val := fun u => Nat.le_add_right _ _
  have hemb_ne_vMap : ∀ (x : {z : Fin K.n // z ∉ C₁}) (u : Fin N₂), emb_out x ≠ vMap u := by
    intro x u h
    have h1 := hemb_lt x
    have h2 := hvMap_ge u
    rw [h] at h1
    omega
  have hNotMemC'1_emb : ∀ q : Fin (fc1tpzNOut C₁ + N₂), q ∉ C'₁ →
      ∃ x : {z : Fin K.n // z ∉ C₁}, q = emb_out x := by
    intro q hnq
    have hlt : q.val < fc1tpzNOut C₁ := by
      by_contra hge
      have hge' : fc1tpzNOut C₁ ≤ q.val := by omega
      have hq_lt : q.val - fc1tpzNOut C₁ < N₂ := by
        have : q.val < fc1tpzNOut C₁ + N₂ := q.isLt
        omega
      refine hnq (Finset.mem_image.mpr ⟨⟨q.val - fc1tpzNOut C₁, hq_lt⟩, Finset.mem_univ _, ?_⟩)
      apply Fin.ext
      change fc1tpzNOut C₁ + (q.val - fc1tpzNOut C₁) = q.val
      omega
    let z := (fc1tpzOutFinset C₁).equivFin.symm ⟨q.val, hlt⟩
    have hz_not : z.1 ∉ C₁ := (Finset.mem_sdiff.mp z.2).2
    refine ⟨⟨z.1, hz_not⟩, ?_⟩
    apply Fin.ext
    have hsub_eq : (⟨z.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z.1, hz_not⟩⟩ :
        {v : Fin K.n // v ∈ fc1tpzOutFinset C₁}) = z := Subtype.ext rfl
    change q.val = ((fc1tpzOutFinset C₁).equivFin ⟨z.1, _⟩).val
    rw [hsub_eq, Equiv.apply_symm_apply]
  have hMapVOpt_C'1 : ∀ (v : Fin K.n) (q : Fin (fc1tpzNOut C₁ + N₂)),
      fc1tpzMapVOpt C₁ N₂ ι_surf v = some q → (q ∈ C'₁ ↔ v ∈ C₁) := by
    intro v q hopt
    unfold fc1tpzMapVOpt at hopt
    by_cases hv : v ∈ C₁
    · simp only [hv, ↓reduceDIte, Option.map_eq_some_iff] at hopt
      obtain ⟨u, _, rfl⟩ := hopt
      exact ⟨fun _ => hv, fun _ => Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩⟩
    · simp only [hv, ↓reduceDIte, Option.some.injEq] at hopt
      subst hopt
      refine ⟨fun hmem => False.elim ?_, fun hvc => False.elim (hv hvc)⟩
      rcases Finset.mem_image.mp hmem with ⟨u, _, hu_eq⟩
      exact hemb_ne_vMap ⟨v, hv⟩ u hu_eq.symm
  
  have hsdiff_card : (f' \ C'₁).card = 1 := by
    have := hCardSdiffInter f' C'₁
    omega
  obtain ⟨q_w, hfw_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have hqw_not : q_w ∉ C'₁ :=
    (Finset.mem_sdiff.mp (by rw [hfw_eq]; simp)).2
  obtain ⟨w, rfl⟩ := hNotMemC'1_emb q_w hqw_not
  obtain ⟨q₀, q₁, hq01_ne, hf_inter_eq⟩ := Finset.card_eq_two.mp hf'_inter
  have hq0_C'1 : q₀ ∈ C'₁ :=
    (Finset.mem_inter.mp (by rw [hf_inter_eq]; simp)).2
  have hq1_C'1 : q₁ ∈ C'₁ :=
    (Finset.mem_inter.mp (by rw [hf_inter_eq]; simp)).2
  obtain ⟨u₀, _, rfl⟩ := Finset.mem_image.mp hq0_C'1
  obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hq1_C'1
  have hu_ne : u₀ ≠ u₁ := fun h => hq01_ne (congrArg vMap h)
  have hf'_eq : f' = {emb_out w, vMap u₀, vMap u₁} := by
    rw [← Finset.sdiff_union_inter f' C'₁, hfw_eq, hf_inter_eq]
    ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    dsimp only [vMap]; tauto
  
  have hFiltFlatMap : ∀ {α β : Type} (p : β → Bool) (g : α → List β) (L : List α),
      (L.flatMap g).filter p = L.flatMap (fun a => (g a).filter p) := by
    intro α β p g L
    induction L with
    | nil => rfl
    | cons hd tl ih => simp [List.flatMap_cons, List.filter_append, ih]
  have hFlatMapSing : ∀ {α β : Type} (g : α → List β) (L : List α) (x₀ : α),
      L.Nodup → x₀ ∈ L → (∀ x ∈ L, x ≠ x₀ → g x = []) → L.flatMap g = g x₀ := by
    intro α β g L x₀ hnd hx₀ hzero
    induction L with
    | nil => cases hx₀
    | cons hd tl ih =>
      obtain ⟨hhd_not, htl_nd⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hx₀ with heq | hx_tl
      · subst x₀
        have htl_nil : tl.flatMap g = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro y hy
          exact hzero y (List.mem_cons_of_mem hd hy) (fun h => hhd_not (h ▸ hy))
        simp [List.flatMap_cons, htl_nil]
      · have hhd_ne : hd ≠ x₀ := fun h => hhd_not (h ▸ hx_tl)
        rw [List.flatMap_cons, hzero hd List.mem_cons_self hhd_ne, List.nil_append]
        exact ih htl_nd hx_tl (fun y hy => hzero y (List.mem_cons_of_mem hd hy))
  have hFindSpec : ∀ {α : Type} (p : α → Bool) (L : List α),
      (∃ x ∈ L, p x = true) → ∃ y, L.find? p = some y ∧ y ∈ L ∧ p y = true := by
    intro α p L ⟨x, hx, hpx⟩
    induction L with
    | nil => cases hx
    | cons hd tl ih =>
      by_cases hphd : p hd = true
      · exact ⟨hd, by simp [List.find?, hphd], List.mem_cons_self, hphd⟩
      · rcases List.mem_cons.mp hx with heq | hxtl
        · subst x; exact absurd hpx hphd
        · obtain ⟨y, hf, hym, hpy⟩ := ih hxtl
          exact ⟨y, by simp [List.find?, hphd, hf], List.mem_cons_of_mem hd hym, hpy⟩
  have hPairInTri : ∀ {m : ℕ} (σ : CombTri m) (x y : Fin m),
      x ≠ y → ({x, y} : Finset (Fin m)) ⊆ dTriFinset σ →
      (x, y) ∈ ([(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] : List _) ∨
      (y, x) ∈ ([(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] : List _) := by
    rintro m ⟨s0, s1, s2⟩ x y hxy hsub
    have hx : x ∈ ({s0, s1, s2} : Finset (Fin m)) := hsub (by simp)
    have hy : y ∈ ({s0, s1, s2} : Finset (Fin m)) := hsub (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact False.elim (hxy rfl) | simp
  
  let emFilt (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) :=
    (emit t).filter (fun t' => decide (f' ⊆ zhTetFinset t'))
  have hK'FiltEq : (K.tets.flatMap emit).filter (fun t' => decide (f' ⊆ zhTetFinset t')) =
      K.tets.flatMap emFilt :=
    hFiltFlatMap (fun t' => decide (f' ⊆ zhTetFinset t')) emit K.tets
  let inC_of (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) : List (Fin C₁.card) :=
    (List.finRange C₁.card).filter (fun i => decide (vOf i ∈ zhTetFinset t))
  let outC_of (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) : List {z : Fin K.n // z ∉ C₁} :=
    (List.finRange K.n).filterMap (fun z =>
      if hz : z ∈ zhTetFinset t ∧ z ∉ C₁ then some ⟨z, hz.2⟩ else none)
  have hTetCases : ∀ t ∈ K.tets,
      let c_t := (zhTetFinset t ∩ C₁).card
      (c_t ≤ 1 ∧ emFilt t = []) ∨
      (c_t = 2 ∧
        ∃ (a b : Fin C₁.card) (x_a x_b : {z : Fin K.n // z ∉ C₁}),
          a < b ∧ x_a ≠ x_b ∧
          (a, b) ∈ combDirEdges tris_ori ∧
          zhTetFinset t ∩ C₁ = {vOf a, vOf b} ∧
          zhTetFinset t \ C₁ = {x_a.1, x_b.1} ∧
          zhTetFinset t = {x_a.1, x_b.1, vOf a, vOf b} ∧
          (w.1 ∉ zhTetFinset t → emFilt t = []) ∧
          (w.1 ∈ zhTetFinset t →
            (w = x_a ∨ w = x_b) ∧
            let va := vOf a
            let vb := vOf b
            let w₀ := if zhTetHasOrientedFace t x_b.1 va vb then x_a else x_b
            let w₁ := if zhTetHasOrientedFace t x_b.1 va vb then x_b else x_a
            let ch := fc1tpzChCan tris₂ ι_surf a b
            emFilt t = ((List.finRange (ch.length - 1)).filter (fun k =>
              decide (({u₀, u₁} : Finset (Fin N₂)) =
                {ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
                 ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)}))).map (fun k =>
              (emb_out w₀, emb_out w₁,
               vMap (ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
               vMap (ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)))))) ∨
      (c_t = 3 ∧
        ∃ (σ : CombTri C₁.card) (w_t : {z : Fin K.n // z ∉ C₁}),
          σ ∈ tris_ori ∧
          zhTetFinset t ∩ C₁ = {vOf σ.1, vOf σ.2.1, vOf σ.2.2} ∧
          zhTetFinset t \ C₁ = {w_t.1} ∧
          zhTetFinset t = {w_t.1, vOf σ.1, vOf σ.2.1, vOf σ.2.2} ∧
          (w.1 ∉ zhTetFinset t → emFilt t = []) ∧
          (w.1 ∈ zhTetFinset t →
            w = w_t ∧
            let posOri := zhTetHasOrientedFace t (vOf σ.1) (vOf σ.2.1) (vOf σ.2.2)
            emFilt t = ((fc1tpPatchTris σ tris₂ ι_surf).filter (fun τ =>
              decide (({u₀, u₁} : Finset (Fin N₂)) ⊆ dTriFinset τ))).map (fun τ =>
              if posOri then
                (emb_out w_t, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
              else
                (emb_out w_t, vMap τ.1, vMap τ.2.2, vMap τ.2.1)))) := by
    intro t ht
    dsimp only
    let c_t := (zhTetFinset t ∩ C₁).card
    have hcard_t : (zhTetFinset t).card = 4 := hK_card4 t ht
    have hsum_card : (zhTetFinset t \ C₁).card + c_t = 4 := by
      dsimp only [c_t]
      rw [hCardSdiffInter (zhTetFinset t) C₁, hcard_t]
    have hct_le3 : c_t ≤ 3 := by
      by_contra hgt
      have hs0 : (zhTetFinset t \ C₁).card = 0 := by omega
      have hsub_C1 : zhTetFinset t ⊆ C₁ :=
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hs0)
      exact hNotSubX0 t ht (Finset.Subset.trans hsub_C1 hC1_sub_X0)
    
    have hinC_pw : (inC_of t).Pairwise (· < ·) :=
      List.Pairwise.filter _ (List.pairwise_lt_finRange C₁.card)
    have hinC_nd : (inC_of t).Nodup := hinC_pw.imp ne_of_lt
    have hinC_mem : ∀ i : Fin C₁.card, i ∈ inC_of t ↔ vOf i ∈ zhTetFinset t := by
      intro i; simp [inC_of, List.mem_finRange]
    have hinC_toFinset : ((inC_of t).map vOf).toFinset = zhTetFinset t ∩ C₁ := by
      ext v
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_inter]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨(hinC_mem i).mp hi, hvOf_mem i⟩
      · rintro ⟨hvt, hvc⟩
        refine ⟨C₁.equivFin ⟨v, hvc⟩, ?_, hvOf_eq v hvc⟩
        rw [hinC_mem, hvOf_eq v hvc]
        exact hvt
    have hinC_len : (inC_of t).length = c_t := by
      have hnd_map : ((inC_of t).map vOf).Nodup := hinC_nd.map hvOf_inj
      have hc := List.toFinset_card_of_nodup hnd_map
      rw [hinC_toFinset, List.length_map] at hc
      exact hc.symm
    
    have houtC_val_eq : (outC_of t).map Subtype.val =
        (List.finRange K.n).filter (fun z => decide (z ∈ zhTetFinset t ∧ z ∉ C₁)) := by
      have haux : ∀ L : List (Fin K.n),
          (L.filterMap (fun z =>
            if hz : z ∈ zhTetFinset t ∧ z ∉ C₁ then some (⟨z, hz.2⟩ : {z : Fin K.n // z ∉ C₁})
            else none)).map Subtype.val =
          L.filter (fun z => decide (z ∈ zhTetFinset t ∧ z ∉ C₁)) := by
        intro L
        induction L with
        | nil => rfl
        | cons hd tl ih =>
          by_cases hz : hd ∈ zhTetFinset t ∧ hd ∉ C₁ <;> simp [hz, ih]
      exact haux (List.finRange K.n)
    have houtC_val_nd : ((outC_of t).map Subtype.val).Nodup := by
      rw [houtC_val_eq]
      exact (List.nodup_finRange K.n).filter _
    have houtC_nd : (outC_of t).Nodup := List.Nodup.of_map Subtype.val houtC_val_nd
    have houtC_toFinset : ((outC_of t).map Subtype.val).toFinset = zhTetFinset t \ C₁ := by
      rw [houtC_val_eq]
      ext z
      simp [Finset.mem_sdiff]
    have houtC_len : (outC_of t).length = 4 - c_t := by
      have hc := List.toFinset_card_of_nodup houtC_val_nd
      rw [houtC_toFinset, List.length_map] at hc
      omega
    
    have hinC_raw : (List.finRange C₁.card).filter (fun i =>
        @decide ((C₁.equivFin.symm i).1 ∈ zhTetFinset t) (Classical.propDecidable _)) = inC_of t := by
      congr 1; funext i; exact decide_eq_decide.mpr Iff.rfl
    have houtC_raw : (List.finRange K.n).filterMap (fun z =>
        @dite _ (z ∈ zhTetFinset t ∧ z ∉ C₁) (Classical.propDecidable _)
          (fun hz => some ⟨z, hz.2⟩) (fun _ => none)) = outC_of t := by
      congr 1; funext z; by_cases hz : z ∈ zhTetFinset t ∧ z ∉ C₁ <;> simp [hz]
    
    have hMapVSingleNil : c_t ≤ 1 → ∀ q₀ q₁ q₂ q₃ : Fin (fc1tpzNOut C₁ + N₂),
        fc1tpzMapVOpt C₁ N₂ ι_surf t.1 = some q₀ →
        fc1tpzMapVOpt C₁ N₂ ι_surf t.2.1 = some q₁ →
        fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.1 = some q₂ →
        fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.2 = some q₃ →
        ([(q₀, q₁, q₂, q₃)] : List _).filter (fun t' => decide (f' ⊆ zhTetFinset t')) = [] := by
      intro hle1 q₀ q₁ q₂ q₃ hm0 hm1 hm2 hm3
      rw [List.filter_eq_nil_iff]
      intro t' ht' hdec
      rcases List.mem_singleton.mp ht' with rfl
      have hsub := of_decide_eq_true hdec
      rw [hf'_eq] at hsub
      let t_vec : Fin 4 → Fin K.n := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
      let q_vec : Fin 4 → Fin (fc1tpzNOut C₁ + N₂) := ![q₀, q₁, q₂, q₃]
      have hopt_j : ∀ j : Fin 4,
          fc1tpzMapVOpt C₁ N₂ ι_surf (t_vec j) = some (q_vec j) ∧
          t_vec j ∈ zhTetFinset t := by
        intro j
        fin_cases j
        · exact ⟨hm0, by simp [t_vec, zhTetFinset]⟩
        · exact ⟨hm1, by simp [t_vec, zhTetFinset]⟩
        · exact ⟨hm2, by simp [t_vec, zhTetFinset]⟩
        · exact ⟨hm3, by simp [t_vec, zhTetFinset]⟩
      have hlift : ∀ q : Fin (fc1tpzNOut C₁ + N₂), q ∈ zhTetFinset (q₀, q₁, q₂, q₃) →
          ∃ j : Fin 4, q_vec j = q := by
        intro q hq
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      obtain ⟨j₀, hj₀⟩ := hlift (vMap u₀) (hsub (by simp))
      obtain ⟨j₁, hj₁⟩ := hlift (vMap u₁) (hsub (by simp))
      have htv_ne : t_vec j₀ ≠ t_vec j₁ := by
        intro heq
        have hsome : some (q_vec j₀) = some (q_vec j₁) := by
          rw [← (hopt_j j₀).1, heq, (hopt_j j₁).1]
        have hq_eq : vMap u₀ = vMap u₁ := by
          rw [← hj₀, ← hj₁]
          exact Option.some.inj hsome
        exact hu_ne (hvMap_inj hq_eq)
      have hj₀_C1 : t_vec j₀ ∈ zhTetFinset t ∩ C₁ := by
        refine Finset.mem_inter.mpr ⟨(hopt_j j₀).2, ?_⟩
        exact (hMapVOpt_C'1 (t_vec j₀) (q_vec j₀) (hopt_j j₀).1).mp
          (hj₀ ▸ Finset.mem_image.mpr ⟨u₀, Finset.mem_univ u₀, rfl⟩)
      have hj₁_C1 : t_vec j₁ ∈ zhTetFinset t ∩ C₁ := by
        refine Finset.mem_inter.mpr ⟨(hopt_j j₁).2, ?_⟩
        exact (hMapVOpt_C'1 (t_vec j₁) (q_vec j₁) (hopt_j j₁).1).mp
          (hj₁ ▸ Finset.mem_image.mpr ⟨u₁, Finset.mem_univ u₁, rfl⟩)
      have hpair_sub : ({t_vec j₀, t_vec j₁} : Finset (Fin K.n)) ⊆ zhTetFinset t ∩ C₁ := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hge2 : 2 ≤ c_t := by
        have hc2 : ({t_vec j₀, t_vec j₁} : Finset (Fin K.n)).card = 2 :=
          Finset.card_pair htv_ne
        rw [← hc2]
        exact Finset.card_le_card hpair_sub
      omega
    have hct_cases : c_t = 0 ∨ c_t = 1 ∨ c_t = 2 ∨ c_t = 3 := by omega
    rcases hct_cases with hc0 | hc1 | hc2 | hc3
    · 
      left
      refine ⟨by omega, ?_⟩
      have hin0 : inC_of t = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hout4_len : (outC_of t).length = 4 := by omega
      rcases hx_out : outC_of t with _ | ⟨o₀, _ | ⟨o₁, _ | ⟨o₂, _ | ⟨o₃, _ | _⟩⟩⟩⟩ <;>
        rw [hx_out] at hout4_len <;> try (simp at hout4_len)
      change (fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t).filter
        (fun t' => decide (f' ⊆ zhTetFinset t')) = []
      unfold fc1tpzEmitTet
      dsimp only
      rw [hinC_raw, houtC_raw, hin0, hx_out]
      dsimp only
      cases hm0 : fc1tpzMapVOpt C₁ N₂ ι_surf t.1 with
      | none => rfl
      | some q₀ =>
        cases hm1 : fc1tpzMapVOpt C₁ N₂ ι_surf t.2.1 with
        | none => rfl
        | some q₁ =>
          cases hm2 : fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.1 with
          | none => rfl
          | some q₂ =>
            cases hm3 : fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.2 with
            | none => rfl
            | some q₃ => exact hMapVSingleNil (by omega) q₀ q₁ q₂ q₃ hm0 hm1 hm2 hm3
    · 
      left
      refine ⟨by omega, ?_⟩
      obtain ⟨i₀, hin1⟩ := List.length_eq_one_iff.mp (hinC_len.trans hc1)
      obtain ⟨o₀, o₁, o₂, hout3⟩ := List.length_eq_three.mp (by omega : (outC_of t).length = 3)
      change (fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t).filter
        (fun t' => decide (f' ⊆ zhTetFinset t')) = []
      unfold fc1tpzEmitTet
      dsimp only
      rw [hinC_raw, houtC_raw, hin1, hout3]
      dsimp only
      cases hm0 : fc1tpzMapVOpt C₁ N₂ ι_surf t.1 with
      | none => rfl
      | some q₀ =>
        cases hm1 : fc1tpzMapVOpt C₁ N₂ ι_surf t.2.1 with
        | none => rfl
        | some q₁ =>
          cases hm2 : fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.1 with
          | none => rfl
          | some q₂ =>
            cases hm3 : fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.2 with
            | none => rfl
            | some q₃ => exact hMapVSingleNil (by omega) q₀ q₁ q₂ q₃ hm0 hm1 hm2 hm3
    · 
      right; left
      obtain ⟨a, b, hin2⟩ := List.length_eq_two.mp (hinC_len.trans hc2)
      obtain ⟨x_a, x_b, hout2⟩ := List.length_eq_two.mp (by omega : (outC_of t).length = 2)
      rw [hin2] at hinC_pw hinC_toFinset
      rw [hout2] at houtC_nd houtC_toFinset
      have hab_lt : a < b := (List.pairwise_cons.mp hinC_pw).1 b (by simp)
      have hab_ne : a ≠ b := ne_of_lt hab_lt
      have hxab_ne : x_a ≠ x_b := (List.nodup_cons.mp houtC_nd).1 ∘ List.mem_singleton.mpr
      have hinter_eq : zhTetFinset t ∩ C₁ = {vOf a, vOf b} := by
        rw [← hinC_toFinset]; ext z; simp
      have hsdiff_eq : zhTetFinset t \ C₁ = {x_a.1, x_b.1} := by
        rw [← houtC_toFinset]; ext z; simp
      have ht_fin_eq : zhTetFinset t = {x_a.1, x_b.1, vOf a, vOf b} := by
        rw [← Finset.sdiff_union_inter (zhTetFinset t) C₁, hsdiff_eq, hinter_eq]
        ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      have hab_dir : (a, b) ∈ combDirEdges tris_ori := by
        have he_card : ({vOf a, vOf b} : Finset (Fin K.n)).card = 2 :=
          Finset.card_pair (fun h => hab_ne (hvOf_inj h))
        have he_sub_C1 : ({vOf a, vOf b} : Finset (Fin K.n)) ⊆ C₁ := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact hvOf_mem _
        have he_sub_t : ({vOf a, vOf b} : Finset (Fin K.n)) ⊆ zhTetFinset t :=
          hinter_eq ▸ Finset.inter_subset_left
        have he_F1 : ({vOf a, vOf b} : Finset (Fin K.n)) ∈ surf2Edges K.n F₁ :=
          hEdgeC1 {vOf a, vOf b} he_card he_sub_C1 ⟨t, ht, he_sub_t⟩
        rcases (Finset.mem_filter.mp he_F1).2.2 with ⟨f₁, hf₁_mem, hsub_f1⟩
        obtain ⟨σ, hσ_mem, rfl⟩ := (hF1_iff f₁).mp hf₁_mem
        have hab_sub_σ : ({a, b} : Finset (Fin C₁.card)) ⊆ dTriFinset σ := by
          intro j hj
          have hvj : vOf j ∈ ({vOf σ.1, vOf σ.2.1, vOf σ.2.2} : Finset (Fin K.n)) := by
            apply hsub_f1
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢
            rcases hj with rfl | rfl <;> simp
          simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton, hvOf_inj.eq_iff] at hvj ⊢
          exact hvj
        rcases hPairInTri σ a b hab_ne hab_sub_σ with hd | hd
        · exact List.mem_flatMap.mpr ⟨σ, hσ_mem, hd⟩
        · exact hOri1.2.2.2.2.2.1 (b, a) (List.mem_flatMap.mpr ⟨σ, hσ_mem, hd⟩)
      let va := vOf a
      let vb := vOf b
      let w₀ := if zhTetHasOrientedFace t x_b.1 va vb then x_a else x_b
      let w₁ := if zhTetHasOrientedFace t x_b.1 va vb then x_b else x_a
      let ch := fc1tpzChCan tris₂ ι_surf a b
      have hem_eq : emit t =
          (List.finRange (ch.length - 1)).map (fun k =>
            (emb_out w₀, emb_out w₁,
             vMap (ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
             vMap (ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)))) := by
        change fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t = _
        unfold fc1tpzEmitTet
        dsimp only
        rw [hinC_raw, houtC_raw, hin2, hout2]
        dsimp only [w₀, w₁, va, vb, vOf, emb_out, vMap, ch]
        by_cases ho : zhTetHasOrientedFace t x_b.1 (C₁.equivFin.symm a).1 (C₁.equivFin.symm b).1 = true <;>
          simp [ho]
      have hw01_set : ({w₀, w₁} : Finset {z : Fin K.n // z ∉ C₁}) = {x_a, x_b} := by
        dsimp only [w₀, w₁]
        cases zhTetHasOrientedFace t x_b.1 va vb <;>
          (ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      have hSubStep : ∀ k : Fin (ch.length - 1),
          let c₀ := ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
          let c₁ := ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
          f' ⊆ zhTetFinset (emb_out w₀, emb_out w₁, vMap c₀, vMap c₁) ↔
            ((w = x_a ∨ w = x_b) ∧ ({u₀, u₁} : Finset (Fin N₂)) = {c₀, c₁}) := by
        intro k c₀ c₁
        rw [hf'_eq]
        constructor
        · intro hsub
          have hw_mem := hsub (by simp : emb_out w ∈ ({emb_out w, vMap u₀, vMap u₁} : Finset _))
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton,
            hemb_inj.eq_iff, hemb_ne_vMap, or_false] at hw_mem
          have hw_ab : w = x_a ∨ w = x_b := by
            have : w ∈ ({w₀, w₁} : Finset _) := by simpa using hw_mem
            rw [hw01_set] at this
            simpa using this
          have hu_sub : ({u₀, u₁} : Finset (Fin N₂)) ⊆ {c₀, c₁} := by
            intro u hu
            have hvu : vMap u ∈ zhTetFinset (emb_out w₀, emb_out w₁, vMap c₀, vMap c₁) := by
              apply hsub
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
              rcases hu with rfl | rfl <;> simp
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton,
              Ne.symm (hemb_ne_vMap _ _), hvMap_inj.eq_iff, false_or] at hvu ⊢
            exact hvu
          have hu_eq : ({u₀, u₁} : Finset (Fin N₂)) = {c₀, c₁} := by
            refine Finset.eq_of_subset_of_card_le hu_sub ?_
            rw [Finset.card_pair hu_ne]
            have h1 := Finset.card_insert_le c₀ ({c₁} : Finset (Fin N₂))
            have h2 : ({c₁} : Finset (Fin N₂)).card = 1 := Finset.card_singleton c₁
            omega
          exact ⟨hw_ab, hu_eq⟩
        · rintro ⟨hw_ab, hu_eq⟩ q hq
          have hw_01 : w = w₀ ∨ w = w₁ := by
            have : w ∈ ({x_a, x_b} : Finset _) := by simpa using hw_ab
            rw [← hw01_set] at this
            simpa using this
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl
          · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, hemb_inj.eq_iff]
            tauto
          · have hu0_c : u₀ ∈ ({c₀, c₁} : Finset (Fin N₂)) := by rw [← hu_eq]; simp
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, hvMap_inj.eq_iff] at hu0_c ⊢
            tauto
          · have hu1_c : u₁ ∈ ({c₀, c₁} : Finset (Fin N₂)) := by rw [← hu_eq]; simp
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, hvMap_inj.eq_iff] at hu1_c ⊢
            tauto
      refine ⟨hc2, a, b, x_a, x_b, hab_lt, hxab_ne, hab_dir, hinter_eq, hsdiff_eq, ht_fin_eq, ?_, ?_⟩
      · intro hwnot
        dsimp only [emFilt]
        rw [hem_eq, List.filter_map, List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro k _ hdec
        have ⟨hw_ab, _⟩ := (hSubStep k).mp (of_decide_eq_true hdec)
        rcases hw_ab with rfl | rfl
        · exact hwnot (by rw [ht_fin_eq]; simp)
        · exact hwnot (by rw [ht_fin_eq]; simp)
      · intro hwin
        have hw_sdiff : w.1 ∈ zhTetFinset t \ C₁ := Finset.mem_sdiff.mpr ⟨hwin, w.2⟩
        rw [hsdiff_eq] at hw_sdiff
        have hw_ab : w = x_a ∨ w = x_b := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw_sdiff
          rcases hw_sdiff with h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
        refine ⟨hw_ab, ?_⟩
        dsimp only [emFilt]
        rw [hem_eq, List.filter_map]
        congr 1
        congr 1
        funext k
        exact decide_eq_decide.mpr ⟨fun h => ((hSubStep k).mp h).2, fun h => (hSubStep k).mpr ⟨hw_ab, h⟩⟩
    · 
      right; right
      obtain ⟨i₀, i₁, i₂, hin3⟩ := List.length_eq_three.mp (hinC_len.trans hc3)
      obtain ⟨w_t, hout1⟩ := List.length_eq_one_iff.mp (by omega : (outC_of t).length = 1)
      rw [hin3] at hinC_nd hinC_toFinset
      rw [hout1] at houtC_toFinset
      have hinter_i : zhTetFinset t ∩ C₁ = {vOf i₀, vOf i₁, vOf i₂} := by
        rw [← hinC_toFinset]; ext z; simp
      have hsdiff_eq : zhTetFinset t \ C₁ = {w_t.1} := by
        rw [← houtC_toFinset]; ext z; simp
      have hex_σ0 : ∃ σ₀ ∈ tris_ori, dTriFinset σ₀ = ({i₀, i₁, i₂} : Finset (Fin C₁.card)) := by
        have hf_card3 : ({vOf i₀, vOf i₁, vOf i₂} : Finset (Fin K.n)).card = 3 := by
          rw [← hinter_i]; exact hc3
        have hf_sub_C1 : ({vOf i₀, vOf i₁, vOf i₂} : Finset (Fin K.n)) ⊆ C₁ := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> exact hvOf_mem _
        have hf_sub_t : ({vOf i₀, vOf i₁, vOf i₂} : Finset (Fin K.n)) ⊆ zhTetFinset t :=
          hinter_i ▸ Finset.inter_subset_left
        have hf_F1 : ({vOf i₀, vOf i₁, vOf i₂} : Finset (Fin K.n)) ∈ F₁ :=
          hFaceC1 {vOf i₀, vOf i₁, vOf i₂} hf_card3 hf_sub_C1 ⟨t, ht, hf_sub_t⟩
        obtain ⟨σ₀, hσ₀_mem, hσ₀_eq⟩ := (hF1_iff _).mp hf_F1
        refine ⟨σ₀, hσ₀_mem, ?_⟩
        ext j
        have hvj : vOf j ∈ ({vOf σ₀.1, vOf σ₀.2.1, vOf σ₀.2.2} : Finset (Fin K.n)) ↔
            vOf j ∈ ({vOf i₀, vOf i₁, vOf i₂} : Finset (Fin K.n)) := by
          rw [hσ₀_eq]
        simpa only [dTriFinset, Finset.mem_insert, Finset.mem_singleton, hvOf_inj.eq_iff] using hvj
      let p_find : CombTri C₁.card → Bool :=
        fun σ => decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C₁.card)))
      obtain ⟨σ₀, hσ₀_mem, hσ₀_dtri⟩ := hex_σ0
      obtain ⟨σ, hfind_eq, hσ_mem, hp_σ⟩ :=
        hFindSpec p_find tris_ori ⟨σ₀, hσ₀_mem, decide_eq_true hσ₀_dtri⟩
      have hd_σ : dTriFinset σ = {i₀, i₁, i₂} := of_decide_eq_true hp_σ
      have hinter_eq : zhTetFinset t ∩ C₁ = {vOf σ.1, vOf σ.2.1, vOf σ.2.2} := by
        rw [hinter_i]
        ext z
        constructor
        · intro hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl | rfl
          · have hmem : i₀ ∈ dTriFinset σ := by rw [hd_σ]; simp
            simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl <;> simp
          · have hmem : i₁ ∈ dTriFinset σ := by rw [hd_σ]; simp
            simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl <;> simp
          · have hmem : i₂ ∈ dTriFinset σ := by rw [hd_σ]; simp
            simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl <;> simp
        · intro hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl | rfl
          · have hmem : σ.1 ∈ ({i₀, i₁, i₂} : Finset (Fin C₁.card)) := by rw [← hd_σ]; simp [dTriFinset]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl <;> simp
          · have hmem : σ.2.1 ∈ ({i₀, i₁, i₂} : Finset (Fin C₁.card)) := by rw [← hd_σ]; simp [dTriFinset]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl <;> simp
          · have hmem : σ.2.2 ∈ ({i₀, i₁, i₂} : Finset (Fin C₁.card)) := by rw [← hd_σ]; simp [dTriFinset]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl <;> simp
      have ht_fin_eq : zhTetFinset t = {w_t.1, vOf σ.1, vOf σ.2.1, vOf σ.2.2} := by
        rw [← Finset.sdiff_union_inter (zhTetFinset t) C₁, hsdiff_eq, hinter_eq]
        ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      have hfind_raw : (fun s : CombTri C₁.card =>
          @decide (dTriFinset s = @insert _ _ (@Finset.instInsert _ (fun x y => Classical.propDecidable (x = y)))
            i₀ (@insert _ _ (@Finset.instInsert _ (fun x y => Classical.propDecidable (x = y))) i₁ {i₂}))
            (Classical.propDecidable _)) = p_find := by
        funext s; exact decide_eq_decide.mpr (by simp only [hInsEq])
      let posOri := zhTetHasOrientedFace t (vOf σ.1) (vOf σ.2.1) (vOf σ.2.2)
      have hem_eq : emit t =
          (fc1tpPatchTris σ tris₂ ι_surf).map (fun τ =>
            if posOri then
              (emb_out w_t, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
            else
              (emb_out w_t, vMap τ.1, vMap τ.2.2, vMap τ.2.1)) := by
        change fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t = _
        unfold fc1tpzEmitTet
        dsimp only
        rw [hinC_raw, houtC_raw, hin3, hout1]
        dsimp only
        rw [hfind_raw, hfind_eq]
        dsimp only [posOri, vOf, emb_out, vMap]
        by_cases ho : zhTetHasOrientedFace t (C₁.equivFin.symm σ.1).1
            (C₁.equivFin.symm σ.2.1).1 (C₁.equivFin.symm σ.2.2).1 = true <;>
          simp [ho]
      have hSubCone : ∀ τ : CombTri N₂,
          let t'_τ := if posOri then (emb_out w_t, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
                      else (emb_out w_t, vMap τ.1, vMap τ.2.2, vMap τ.2.1)
          f' ⊆ zhTetFinset t'_τ ↔ (w = w_t ∧ ({u₀, u₁} : Finset (Fin N₂)) ⊆ dTriFinset τ) := by
        intro τ t'_τ
        have ht'_fin : zhTetFinset t'_τ = {emb_out w_t, vMap τ.1, vMap τ.2.1, vMap τ.2.2} := by
          dsimp only [t'_τ]
          cases posOri
          · ext q; simp only [zhTetFinset, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]; tauto
          · rfl
        rw [hf'_eq, ht'_fin]
        constructor
        · intro hsub
          have hw_mem := hsub (by simp : emb_out w ∈ ({emb_out w, vMap u₀, vMap u₁} : Finset _))
          simp only [Finset.mem_insert, Finset.mem_singleton,
            hemb_inj.eq_iff, hemb_ne_vMap, or_false] at hw_mem
          refine ⟨hw_mem, fun u hu => ?_⟩
          have hvu : vMap u ∈ ({emb_out w_t, vMap τ.1, vMap τ.2.1, vMap τ.2.2} :
              Finset (Fin (fc1tpzNOut C₁ + N₂))) := by
            apply hsub
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
            rcases hu with rfl | rfl <;> simp
          simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton,
            Ne.symm (hemb_ne_vMap _ _), hvMap_inj.eq_iff, false_or] at hvu ⊢
          exact hvu
        · rintro ⟨rfl, hu_sub⟩ q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl
          · simp
          · have h0 := hu_sub (by simp : u₀ ∈ ({u₀, u₁} : Finset (Fin N₂)))
            simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at h0
            rcases h0 with rfl | rfl | rfl <;> simp
          · have h1 := hu_sub (by simp : u₁ ∈ ({u₀, u₁} : Finset (Fin N₂)))
            simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at h1
            rcases h1 with rfl | rfl | rfl <;> simp
      refine ⟨hc3, σ, w_t, hσ_mem, hinter_eq, hsdiff_eq, ht_fin_eq, ?_, ?_⟩
      · intro hwnot
        dsimp only [emFilt]
        rw [hem_eq, List.filter_map, List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro τ _ hdec
        obtain ⟨rfl, _⟩ := (hSubCone τ).mp (of_decide_eq_true hdec)
        exact hwnot (by rw [ht_fin_eq]; simp)
      · intro hwin
        have hw_sdiff : w.1 ∈ zhTetFinset t \ C₁ := Finset.mem_sdiff.mpr ⟨hwin, w.2⟩
        rw [hsdiff_eq, Finset.mem_singleton] at hw_sdiff
        have hw_eq : w = w_t := Subtype.ext hw_sdiff
        refine ⟨hw_eq, ?_⟩
        dsimp only [emFilt]
        rw [hem_eq, List.filter_map]
        congr 1
        congr 1
        funext τ
        exact decide_eq_decide.mpr ⟨fun h => ((hSubCone τ).mp h).2, fun h => (hSubCone τ).mpr ⟨hw_eq, h⟩⟩
  
  obtain ⟨t'₀_ex, ht'₀_mem, ht'₀_sub⟩ := hEx
  have ht'₀_filt : t'₀_ex ∈ K.tets.flatMap emFilt := by
    rw [← hK'FiltEq]
    exact List.mem_filter.mpr ⟨ht'₀_mem, decide_eq_true ht'₀_sub⟩
  obtain ⟨t₀_act, ht₀_act_mem, ht'₀_in_em⟩ := List.mem_flatMap.mp ht'₀_filt
  have hem0_ne : emFilt t₀_act ≠ [] := List.ne_nil_of_mem ht'₀_in_em
  have he_mem : ({u₀, u₁} : Finset (Fin N₂)) ∈ surf2Edges N₂ (tris₂.map dTriFinset) := by
    have hex_τ : ∃ τ ∈ tris₂, ({u₀, u₁} : Finset (Fin N₂)) ⊆ dTriFinset τ := by
      rcases hTetCases t₀_act ht₀_act_mem with ⟨_, hnil⟩ | ⟨_, a, b, x_a, x_b, _, _, hab_dir, _, _, _, hwnot, hwin⟩ | ⟨_, σ, w_t, _, _, _, _, hwnot, hwin⟩
      · exact False.elim (hem0_ne hnil)
      · by_cases hw : w.1 ∈ zhTetFinset t₀_act
        · obtain ⟨_, hem_map⟩ := hwin hw
          rw [hem_map] at ht'₀_in_em
          obtain ⟨k, hk_filt, _⟩ := List.mem_map.mp ht'₀_in_em
          have hpair_eq := of_decide_eq_true (List.mem_filter.mp hk_filt).2
          
          have hSingleEq : ∀ {m : ℕ} [DecidableEq (Fin m)] (x : Fin m),
              @Pi.single (Fin m) (fun _ => ℝ) _ ‹_› x 1 =
                @Pi.single (Fin m) (fun _ => ℝ) _ (instDecidableEqFin m) x 1 := by
            intro m _ x; ext j; by_cases hj : j = x <;> simp [hj]
          have hch_dir : (let ch := fc1tpzChCan tris₂ ι_surf a b
              (ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
               ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)) ∈ combDirEdges tris₂) := by
            dsimp only
            unfold fc1tpzChCan
            dsimp only
            have hex' : ∃ ch : List (Fin N₂),
                2 ≤ ch.length ∧
                ch.Nodup ∧
                (∀ h0 : 0 < ch.length,
                  ι_surf (@Pi.single _ _ _ (fun x y => Classical.propDecidable (x = y)) (ch[0]'h0) 1) =
                    @Pi.single _ _ _ (fun x y => Classical.propDecidable (x = y)) a 1) ∧
                (∀ hL : ch.length - 1 < ch.length,
                  ι_surf (@Pi.single _ _ _ (fun x y => Classical.propDecidable (x = y))
                    (ch[ch.length - 1]'hL) 1) =
                    @Pi.single _ _ _ (fun x y => Classical.propDecidable (x = y)) b 1) ∧
                (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
                  let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
                  let u₁ := ch[k + 1]'hk
                  ι_surf (@Pi.single _ _ _ (fun x y => Classical.propDecidable (x = y)) u₀ 1) b <
                    ι_surf (@Pi.single _ _ _ (fun x y => Classical.propDecidable (x = y)) u₁ 1) b ∧
                  (u₀, u₁) ∈ combDirEdges tris₂) ∧
                (∀ u : Fin N₂,
                  ι_surf (@Pi.single _ _ _ (fun x y => Classical.propDecidable (x = y)) u 1) ∈
                    simplexCarrier C₁.card
                      (@insert _ _ (@Finset.instInsert _ (fun x y => Classical.propDecidable (x = y))) a {b}) ↔
                    u ∈ ch) ∧
                (∀ e ∈ surf2Edges N₂ (tris₂.map dTriFinset),
                  (∀ u ∈ e,
                    ι_surf (@Pi.single _ _ _ (fun x y => Classical.propDecidable (x = y)) u 1) ∈
                      simplexCarrier C₁.card
                        (@insert _ _ (@Finset.instInsert _ (fun x y => Classical.propDecidable (x = y))) a {b})) →
                  ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
                    e = @insert _ _ (@Finset.instInsert _ (fun x y => Classical.propDecidable (x = y)))
                      (ch[k]'(Nat.lt_of_succ_lt hk)) {ch[k + 1]'hk}) := by
              simpa only [hSingleEq, hInsEq] using hRef.2.2.2.2.2.2 a b hab_dir
            have hk_lt : k.val + 1 < (Classical.choose hex').length := by
              have hkis : k.val < (fc1tpzChCan tris₂ ι_surf a b).length - 1 := k.isLt
              unfold fc1tpzChCan at hkis
              dsimp only at hkis
              simp only [hex', ↓reduceDIte] at hkis
              omega
            simp only [hex', ↓reduceDIte]
            exact ((Classical.choose_spec hex').2.2.2.2.1 k.val hk_lt).2
          obtain ⟨τ, hτ_mem, hτ_dir⟩ := List.mem_flatMap.mp hch_dir
          refine ⟨τ, hτ_mem, ?_⟩
          rw [hpair_eq]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_dir
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hτ_dir with h | h | h <;> obtain ⟨h1, h2⟩ := Prod.mk.inj h <;>
            rcases hz with rfl | rfl <;> simp [dTriFinset, h1, h2]
        · exact False.elim (hem0_ne (hwnot hw))
      · by_cases hw : w.1 ∈ zhTetFinset t₀_act
        · obtain ⟨_, hem_map⟩ := hwin hw
          rw [hem_map] at ht'₀_in_em
          obtain ⟨τ, hτ_filt, _⟩ := List.mem_map.mp ht'₀_in_em
          obtain ⟨hτ_patch, hτ_dec⟩ := List.mem_filter.mp hτ_filt
          have hτ_tris2 : τ ∈ tris₂ := by
            unfold fc1tpPatchTris at hτ_patch
            exact (List.mem_filter.mp hτ_patch).1
          exact ⟨τ, hτ_tris2, of_decide_eq_true hτ_dec⟩
        · exact False.elim (hem0_ne (hwnot hw))
    obtain ⟨τ, hτ_mem, hsub_τ⟩ := hex_τ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hu_ne,
      dTriFinset τ, List.mem_map_of_mem hτ_mem, hsub_τ⟩
  
  have hK_nd : K.tets.Nodup := List.Nodup.of_map zhTetFinset hK_nodup_map
  rcases test_s4 C₁.card tris_ori N₂ tris₂ ι_surf hOri1 hNodup1 hRef hPatch u₀ u₁ hu_ne he_mem with
    ⟨σ_star, hσ_star_mem, hUniq_σ, hNoCh, hLenP2, hOppDir⟩ |
    ⟨a, b, k₀, hab_lt, hab_dir, huab_ne, huab_eq, hChHit, hOtherCh, hPatchHit⟩
  · 
    have hActiveCone : ∀ t ∈ K.tets, emFilt t ≠ [] →
        zhTetFinset t = {w.1, vOf σ_star.1, vOf σ_star.2.1, vOf σ_star.2.2} ∧
        let posOri := zhTetHasOrientedFace t (vOf σ_star.1) (vOf σ_star.2.1) (vOf σ_star.2.2)
        emFilt t = ((fc1tpPatchTris σ_star tris₂ ι_surf).filter (fun τ =>
          decide (({u₀, u₁} : Finset (Fin N₂)) ⊆ dTriFinset τ))).map (fun τ =>
          if posOri then
            (emb_out w, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
          else
            (emb_out w, vMap τ.1, vMap τ.2.2, vMap τ.2.1)) := by
      intro t ht hne
      rcases hTetCases t ht with ⟨_, hnil⟩ | ⟨_, a', b', _, _, _, _, hab'_dir, _, _, _, hwnot, hwin⟩ |
        ⟨_, σ, w_t, hσ_mem, _, _, ht_fin, hwnot, hwin⟩
      · exact False.elim (hne hnil)
      · by_cases hw : w.1 ∈ zhTetFinset t
        · obtain ⟨_, hem_map⟩ := hwin hw
          rw [hem_map, hNoCh a' b' hab'_dir, List.map_nil] at hne
          exact False.elim (hne rfl)
        · exact False.elim (hne (hwnot hw))
      · by_cases hw : w.1 ∈ zhTetFinset t
        · obtain ⟨hw_eq, hem_map⟩ := hwin hw
          subst hw_eq
          have hne_filt : (fc1tpPatchTris σ tris₂ ι_surf).filter
              (fun τ => decide (({u₀, u₁} : Finset (Fin N₂)) ⊆ dTriFinset τ)) ≠ [] := by
            intro hnil
            rw [hem_map, hnil, List.map_nil] at hne
            exact hne rfl
          obtain ⟨τ_hit, hτ_hit⟩ := List.exists_mem_of_ne_nil _ hne_filt
          obtain ⟨hτ_patch, hτ_dec⟩ := List.mem_filter.mp hτ_hit
          have hσ_eq : σ = σ_star :=
            hUniq_σ σ hσ_mem ⟨τ_hit, hτ_patch, of_decide_eq_true hτ_dec⟩
          subst hσ_eq
          exact ⟨ht_fin, hem_map⟩
        · exact False.elim (hne (hwnot hw))
    obtain ⟨ht0_fin, hem0_eq⟩ := hActiveCone t₀_act ht₀_act_mem hem0_ne
    have hZeroOther : ∀ t ∈ K.tets, t ≠ t₀_act → emFilt t = [] := by
      intro t ht ht_ne
      by_contra hne
      obtain ⟨ht_fin, _⟩ := hActiveCone t ht hne
      have heq_t : t = t₀_act :=
        (List.nodup_map_iff_inj_on hK_nd).mp hK_nodup_map t ht t₀_act ht₀_act_mem (ht_fin.trans ht0_fin.symm)
      exact ht_ne heq_t
    have hFlatEq : K.tets.flatMap emFilt = emFilt t₀_act :=
      hFlatMapSing emFilt K.tets t₀_act hK_nd ht₀_act_mem hZeroOther
    refine ⟨?_, ?_⟩
    · rw [hK'FiltEq, hFlatEq, hem0_eq, List.length_map]
      exact hLenP2
    · intro t'₁ ht'₁ t'₂ ht'₂ ht'_ne a' b' c' habc ⟨ho₁, ho₂⟩
      have ht'₁_em : t'₁ ∈ emFilt t₀_act := by
        rw [← hFlatEq, ← hK'FiltEq]
        exact List.mem_filter.mpr ⟨ht'₁, decide_eq_true (habc ▸ hOriMem t'₁ a' b' c' ho₁)⟩
      have ht'₂_em : t'₂ ∈ emFilt t₀_act := by
        rw [← hFlatEq, ← hK'FiltEq]
        exact List.mem_filter.mpr ⟨ht'₂, decide_eq_true (habc ▸ hOriMem t'₂ a' b' c' ho₂)⟩
      rw [hem0_eq] at ht'₁_em ht'₂_em
      obtain ⟨τ₁, hτ₁_filt, rfl⟩ := List.mem_map.mp ht'₁_em
      obtain ⟨τ₂, hτ₂_filt, rfl⟩ := List.mem_map.mp ht'₂_em
      have hτ_ne : τ₁ ≠ τ₂ := by rintro rfl; exact ht'_ne rfl
      obtain ⟨hτ₁_patch, hτ₁_dec⟩ := List.mem_filter.mp hτ₁_filt
      obtain ⟨hτ₂_patch, hτ₂_dec⟩ := List.mem_filter.mp hτ₂_filt
      have hτ₁_tris2 : τ₁ ∈ tris₂ := by
        unfold fc1tpPatchTris at hτ₁_patch; exact (List.mem_filter.mp hτ₁_patch).1
      have hτ₂_tris2 : τ₂ ∈ tris₂ := by
        unfold fc1tpPatchTris at hτ₂_patch; exact (List.mem_filter.mp hτ₂_patch).1
      have hτ₁_dist := hOri2.2.2.2.1 τ₁ hτ₁_tris2
      have hτ₂_dist := hOri2.2.2.2.1 τ₂ hτ₂_tris2
      obtain ⟨hd_ne, hdirs⟩ := hOppDir τ₁ hτ₁_patch τ₂ hτ₂_patch hτ_ne
        (of_decide_eq_true hτ₁_dec) (of_decide_eq_true hτ₂_dec)
      let posOri := zhTetHasOrientedFace t₀_act (vOf σ_star.1) (vOf σ_star.2.1) (vOf σ_star.2.2)
      rcases hdirs with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
      · exact hs5_cone (fc1tpzNOut C₁ + N₂) N₂ vMap (emb_out w) posOri u₀ u₁ τ₁ τ₂ hvMap_inj
          (fun u => (hemb_ne_vMap w u).symm) hu_ne hτ₁_dist hτ₂_dist hd_ne hd1 hd2 a' b' c' ⟨ho₁, ho₂⟩
      · exact hs5_cone (fc1tpzNOut C₁ + N₂) N₂ vMap (emb_out w) posOri u₁ u₀ τ₁ τ₂ hvMap_inj
          (fun u => (hemb_ne_vMap w u).symm) hu_ne.symm hτ₁_dist hτ₂_dist hd_ne hd1 hd2 a' b' c' ⟨ho₁, ho₂⟩
  · 
    let ch := fc1tpzChCan tris₂ ι_surf a b
    let u_a := ch[k₀.val]'(Nat.lt_of_lt_of_le k₀.isLt (Nat.sub_le _ _))
    let u_b := ch[k₀.val + 1]'(Nat.add_lt_of_lt_sub k₀.isLt)
    have huab_ne' : u_a ≠ u_b := huab_ne
    let va := vOf a
    let vb := vOf b
    let F : Finset (Fin K.n) := {w.1, va, vb}
    have hab_ne : a ≠ b := ne_of_lt hab_lt
    have hvab_ne : va ≠ vb := fun h => hab_ne (hvOf_inj h)
    have hF_card3 : F.card = 3 := by
      dsimp only [F]
      rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => w.2 (h ▸ hvOf_mem a), fun h => w.2 (h ▸ hvOf_mem b)⟩),
          Finset.card_insert_of_notMem (by simp [hvab_ne]),
          Finset.card_singleton]
    have hf'_uab : f' = {emb_out w, vMap u_a, vMap u_b} := by
      rw [hf'_eq]
      have hv_pair : ({vMap u₀, vMap u₁} : Finset (Fin (fc1tpzNOut C₁ + N₂))) = {vMap u_a, vMap u_b} := by
        have h1 : (({u₀, u₁} : Finset (Fin N₂)).image vMap) = ({u_a, u_b} : Finset (Fin N₂)).image vMap :=
          congrArg (Finset.image vMap) huab_eq
        simpa using h1
      change insert (emb_out w) ({vMap u₀, vMap u₁} : Finset (Fin (fc1tpzNOut C₁ + N₂))) =
        insert (emb_out w) ({vMap u_a, vMap u_b} : Finset (Fin (fc1tpzNOut C₁ + N₂)))
      rw [hv_pair]
    
    have hStepTet : ∀ t ∈ K.tets,
        (¬ (F ⊆ zhTetFinset t) → emFilt t = []) ∧
        (F ⊆ zhTetFinset t →
          ∃ t', emFilt t = [t'] ∧
            zhTetHasOrientedFace t' (emb_out w) (vMap u_a) (vMap u_b) =
              zhTetHasOrientedFace t w.1 va vb ∧
            zhTetHasOrientedFace t' (emb_out w) (vMap u_b) (vMap u_a) =
              zhTetHasOrientedFace t w.1 vb va) := by
      intro t ht
      rcases hTetCases t ht with ⟨hle1, hnil⟩ |
        ⟨_, a', b', x_a, x_b, hab'_lt, hxab_ne, hab'_dir, hinter_eq, _, ht_fin, hwnot, hwin⟩ |
        ⟨_, σ, w_t, hσ_mem, hinter_eq, _, ht_fin, hwnot, hwin⟩
      · refine ⟨fun _ => hnil, fun hF_sub => False.elim ?_⟩
        have hvab_sub : ({va, vb} : Finset (Fin K.n)) ⊆ zhTetFinset t ∩ C₁ := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hF_sub (by simp [F]), hvOf_mem a⟩
          · exact Finset.mem_inter.mpr ⟨hF_sub (by simp [F]), hvOf_mem b⟩
        have hge2 : 2 ≤ (zhTetFinset t ∩ C₁).card := by
          rw [← Finset.card_pair hvab_ne]
          exact Finset.card_le_card hvab_sub
        omega
      · constructor
        · intro hnF
          by_cases hw : w.1 ∈ zhTetFinset t
          · by_cases heq_ab : (a', b') = (a, b)
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq_ab
              refine False.elim (hnF ?_)
              intro z hz
              simp only [F, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact hw
              · exact (Finset.mem_inter.mp (by rw [hinter_eq]; simp [va])).1
              · exact (Finset.mem_inter.mp (by rw [hinter_eq]; simp [vb])).1
            · obtain ⟨_, hem_map⟩ := hwin hw
              rw [hem_map, hOtherCh a' b' hab'_lt hab'_dir heq_ab, List.map_nil]
          · exact hwnot hw
        · intro hF_sub
          have hw : w.1 ∈ zhTetFinset t := hF_sub (by simp [F])
          have hvab_sub : ({va, vb} : Finset (Fin K.n)) ⊆ {vOf a', vOf b'} := by
            rw [← hinter_eq]
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hF_sub (by simp [F]), hvOf_mem a⟩
            · exact Finset.mem_inter.mpr ⟨hF_sub (by simp [F]), hvOf_mem b⟩
          have hab_sub' : ({a, b} : Finset (Fin C₁.card)) ⊆ {a', b'} := by
            intro j hj
            have hvj : vOf j ∈ ({vOf a', vOf b'} : Finset (Fin K.n)) := by
              apply hvab_sub
              simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢
              rcases hj with rfl | rfl <;> simp [va, vb]
            simpa only [Finset.mem_insert, Finset.mem_singleton, hvOf_inj.eq_iff] using hvj
          have hab_eq' : ({a, b} : Finset (Fin C₁.card)) = {a', b'} := by
            refine Finset.eq_of_subset_of_card_le hab_sub' ?_
            rw [Finset.card_pair hab_ne, Finset.card_pair (ne_of_lt hab'_lt)]
          have ha_in : a ∈ ({a', b'} : Finset (Fin C₁.card)) := by rw [← hab_eq']; simp
          have hb_in : b ∈ ({a', b'} : Finset (Fin C₁.card)) := by rw [← hab_eq']; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in
          have ha'_eq : a' = a ∧ b' = b := by
            rcases ha_in with rfl | rfl <;> rcases hb_in with rfl | rfl
            · exact False.elim (hab_ne rfl)
            · exact ⟨rfl, rfl⟩
            · exact False.elim (lt_asymm hab_lt hab'_lt)
            · exact False.elim (hab_ne rfl)
          rcases ha'_eq with ⟨rfl, rfl⟩
          obtain ⟨hw_ab, hem_map⟩ := hwin hw
          rw [hem_map, hChHit, List.map_singleton]
          let w₀ := if zhTetHasOrientedFace t x_b.1 va vb then x_a else x_b
          let w₁ := if zhTetHasOrientedFace t x_b.1 va vb then x_b else x_a
          have hcard4_m : ({emb_out x_a, emb_out x_b, vMap u_a, vMap u_b} :
              Finset (Fin (fc1tpzNOut C₁ + N₂))).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hemb_inj.eq_iff, hxab_ne, hemb_ne_vMap]),
                Finset.card_insert_of_notMem (by simp [hemb_ne_vMap]),
                Finset.card_insert_of_notMem (by simp [hvMap_inj.eq_iff, huab_ne']),
                Finset.card_singleton]
          have hs5_eqs := hs5_c2 K.n (fc1tpzNOut C₁ + N₂) t x_a.1 x_b.1 va vb
            (emb_out x_a) (emb_out x_b) (vMap u_a) (vMap u_b) (hK_card4 t ht) ht_fin hcard4_m
          have hw0_emb : emb_out w₀ =
              (if zhTetHasOrientedFace t x_b.1 va vb then emb_out x_a else emb_out x_b) := by
            dsimp only [w₀]; cases zhTetHasOrientedFace t x_b.1 va vb <;> rfl
          have hw1_emb : emb_out w₁ =
              (if zhTetHasOrientedFace t x_b.1 va vb then emb_out x_b else emb_out x_a) := by
            dsimp only [w₁]; cases zhTetHasOrientedFace t x_b.1 va vb <;> rfl
          refine ⟨(emb_out w₀, emb_out w₁, vMap u_a, vMap u_b), rfl, ?_⟩
          rw [hw0_emb, hw1_emb]
          rcases hw_ab with rfl | rfl
          · exact hs5_eqs.1
          · exact hs5_eqs.2
      · have hF_iff_σ : F ⊆ zhTetFinset t ↔
            (w.1 ∈ zhTetFinset t ∧ ({a, b} : Finset (Fin C₁.card)) ⊆ dTriFinset σ) := by
          constructor
          · intro hF_sub
            refine ⟨hF_sub (by simp [F]), fun j hj => ?_⟩
            have hvj : vOf j ∈ zhTetFinset t ∩ C₁ := by
              refine Finset.mem_inter.mpr ⟨?_, hvOf_mem j⟩
              apply hF_sub
              simp only [Finset.mem_insert, Finset.mem_singleton] at hj
              rcases hj with rfl | rfl <;> simp [F, va, vb]
            rw [hinter_eq] at hvj
            simpa only [dTriFinset, Finset.mem_insert, Finset.mem_singleton, hvOf_inj.eq_iff] using hvj
          · rintro ⟨hw, hab_σ⟩ z hz
            simp only [F, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact hw
            · have ha_σ : a ∈ dTriFinset σ := hab_σ (by simp)
              have hva_in : va ∈ ({vOf σ.1, vOf σ.2.1, vOf σ.2.2} : Finset (Fin K.n)) := by
                simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at ha_σ
                rcases ha_σ with rfl | rfl | rfl <;> simp [va]
              exact (Finset.mem_inter.mp (hinter_eq ▸ hva_in)).1
            · have hb_σ : b ∈ dTriFinset σ := hab_σ (by simp)
              have hvb_in : vb ∈ ({vOf σ.1, vOf σ.2.1, vOf σ.2.2} : Finset (Fin K.n)) := by
                simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hb_σ
                rcases hb_σ with rfl | rfl | rfl <;> simp [vb]
              exact (Finset.mem_inter.mp (hinter_eq ▸ hvb_in)).1
        constructor
        · intro hnF
          by_cases hw : w.1 ∈ zhTetFinset t
          · have hnab : ¬ (({a, b} : Finset (Fin C₁.card)) ⊆ dTriFinset σ) :=
              fun hab_σ => hnF (hF_iff_σ.mpr ⟨hw, hab_σ⟩)
            obtain ⟨_, hem_map⟩ := hwin hw
            rw [hem_map, (hPatchHit σ hσ_mem).1 hnab, List.map_nil]
          · exact hwnot hw
        · intro hF_sub
          obtain ⟨hw, hab_σ⟩ := hF_iff_σ.mp hF_sub
          obtain ⟨hw_eq, hem_map⟩ := hwin hw
          subst hw_eq
          obtain ⟨τ, hτ_patch, hfilt_τ, hdir_cases⟩ := (hPatchHit σ hσ_mem).2 hab_σ
          rw [hem_map, hfilt_τ, List.map_singleton]
          have hτ_tris2 : τ ∈ tris₂ := by
            unfold fc1tpPatchTris at hτ_patch; exact (List.mem_filter.mp hτ_patch).1
          obtain ⟨hτ12, hτ23, hτ31⟩ := hOri2.2.2.2.1 τ hτ_tris2
          have hcard4_m : ({emb_out w, vMap τ.1, vMap τ.2.1, vMap τ.2.2} :
              Finset (Fin (fc1tpzNOut C₁ + N₂))).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hemb_ne_vMap]),
                Finset.card_insert_of_notMem (by simp [hvMap_inj.eq_iff, hτ12, hτ31.symm]),
                Finset.card_insert_of_notMem (by simp [hvMap_inj.eq_iff, hτ23]),
                Finset.card_singleton]
          let posOri := zhTetHasOrientedFace t (vOf σ.1) (vOf σ.2.1) (vOf σ.2.2)
          let t' := if posOri then (emb_out w, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
                    else (emb_out w, vMap τ.1, vMap τ.2.2, vMap τ.2.1)
          refine ⟨t', rfl, ?_⟩
          rcases hdir_cases with ⟨hd_σ, hd_τ⟩ | ⟨hd_σ, hd_τ⟩
          · have hv_dir : (va, vb) ∈ ([(vOf σ.1, vOf σ.2.1), (vOf σ.2.1, vOf σ.2.2), (vOf σ.2.2, vOf σ.1)] : List _) := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_σ
              dsimp only [va, vb]
              rcases hd_σ with h | h | h <;> obtain ⟨h1, h2⟩ := Prod.mk.inj h <;> (rw [h1, h2]; simp)
            have hd_τ' : (u_a, u_b) ∈ ([(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] : List _) := hd_τ
            have hu_dir : (vMap u_a, vMap u_b) ∈
                ([(vMap τ.1, vMap τ.2.1), (vMap τ.2.1, vMap τ.2.2), (vMap τ.2.2, vMap τ.1)] : List _) := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_τ'
              rcases hd_τ' with h | h | h <;> obtain ⟨h1, h2⟩ := Prod.mk.inj h <;> (rw [h1, h2]; simp)
            exact hs5_c3 K.n (fc1tpzNOut C₁ + N₂) t w.1 (vOf σ.1) (vOf σ.2.1) (vOf σ.2.2)
              (emb_out w) (vMap τ.1) (vMap τ.2.1) (vMap τ.2.2)
              (hK_card4 t ht) ht_fin hcard4_m va vb hv_dir (vMap u_a) (vMap u_b) hu_dir
          · have hv_dir : (vb, va) ∈ ([(vOf σ.1, vOf σ.2.1), (vOf σ.2.1, vOf σ.2.2), (vOf σ.2.2, vOf σ.1)] : List _) := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_σ
              dsimp only [va, vb]
              rcases hd_σ with h | h | h <;> obtain ⟨h1, h2⟩ := Prod.mk.inj h <;> (rw [h1, h2]; simp)
            have hd_τ' : (u_b, u_a) ∈ ([(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] : List _) := hd_τ
            have hu_dir : (vMap u_b, vMap u_a) ∈
                ([(vMap τ.1, vMap τ.2.1), (vMap τ.2.1, vMap τ.2.2), (vMap τ.2.2, vMap τ.1)] : List _) := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_τ'
              rcases hd_τ' with h | h | h <;> obtain ⟨h1, h2⟩ := Prod.mk.inj h <;> (rw [h1, h2]; simp)
            have heqs := hs5_c3 K.n (fc1tpzNOut C₁ + N₂) t w.1 (vOf σ.1) (vOf σ.2.1) (vOf σ.2.2)
              (emb_out w) (vMap τ.1) (vMap τ.2.1) (vMap τ.2.2)
              (hK_card4 t ht) ht_fin hcard4_m vb va hv_dir (vMap u_b) (vMap u_a) hu_dir
            exact ⟨heqs.2, heqs.1⟩
    
    have hLenEq : ∀ L : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        (∀ t ∈ L, t ∈ K.tets) →
        (L.flatMap emFilt).length = (L.filter (fun t => decide (F ⊆ zhTetFinset t))).length := by
      intro L hL
      induction L with
      | nil => rfl
      | cons hd tl ih =>
        have hhd : hd ∈ K.tets := hL hd List.mem_cons_self
        have htl : ∀ t ∈ tl, t ∈ K.tets := fun t ht => hL t (List.mem_cons_of_mem hd ht)
        by_cases hsub : F ⊆ zhTetFinset hd
        · obtain ⟨t'_hd, hhd_eq, _⟩ := (hStepTet hd hhd).2 hsub
          simp [List.flatMap_cons, hhd_eq, hsub, ih htl]
        · have hhd_eq := (hStepTet hd hhd).1 hsub
          simp [List.flatMap_cons, hhd_eq, hsub, ih htl]
    refine ⟨?_, ?_⟩
    · 
      rw [hK'FiltEq, hLenEq K.tets (fun t ht => ht)]
      have hF_t0 : F ⊆ zhTetFinset t₀_act := by
        by_contra hnF
        exact hem0_ne ((hStepTet t₀_act ht₀_act_mem).1 hnF)
      have hva_X0 : va ∈ zhTetFinset t₀_act ∩ X₀ :=
        Finset.mem_inter.mpr ⟨hF_t0 (by simp [F]), hC1_sub_X0 (hvOf_mem a)⟩
      have hnot_bdry : ¬ K.isBdryFace F := by
        intro hbd
        exact (hDisjBdry t₀_act ht₀_act_mem ⟨va, hva_X0⟩).2 va (hF_t0 (by simp [F])) F hbd
          (by simp [F])
      have hlen_ne1 : (K.tets.filter (fun t => decide (F ⊆ zhTetFinset t))).length ≠ 1 := by
        intro hlen1
        exact hnot_bdry ⟨hF_card3, hlen1⟩
      rcases hK_mult F hF_card3 ⟨t₀_act, ht₀_act_mem, hF_t0⟩ with h1 | h2
      · exact False.elim (hlen_ne1 h1)
      · exact h2
    · 
      intro t'₁ ht'₁ t'₂ ht'₂ ht'_ne a' b' c' habc ⟨ho₁, ho₂⟩
      have ht'₁_flat : t'₁ ∈ K.tets.flatMap emFilt := by
        rw [← hK'FiltEq]
        exact List.mem_filter.mpr ⟨ht'₁, decide_eq_true (habc ▸ hOriMem t'₁ a' b' c' ho₁)⟩
      have ht'₂_flat : t'₂ ∈ K.tets.flatMap emFilt := by
        rw [← hK'FiltEq]
        exact List.mem_filter.mpr ⟨ht'₂, decide_eq_true (habc ▸ hOriMem t'₂ a' b' c' ho₂)⟩
      obtain ⟨t₁, ht₁_mem, ht'₁_em⟩ := List.mem_flatMap.mp ht'₁_flat
      obtain ⟨t₂, ht₂_mem, ht'₂_em⟩ := List.mem_flatMap.mp ht'₂_flat
      have hF_t1 : F ⊆ zhTetFinset t₁ := by
        by_contra hnF
        rw [(hStepTet t₁ ht₁_mem).1 hnF] at ht'₁_em
        cases ht'₁_em
      have hF_t2 : F ⊆ zhTetFinset t₂ := by
        by_contra hnF
        rw [(hStepTet t₂ ht₂_mem).1 hnF] at ht'₂_em
        cases ht'₂_em
      obtain ⟨q'₁, hq'₁_eq, h1_ab, h1_ba⟩ := (hStepTet t₁ ht₁_mem).2 hF_t1
      obtain ⟨q'₂, hq'₂_eq, h2_ab, h2_ba⟩ := (hStepTet t₂ ht₂_mem).2 hF_t2
      have ht'1_q : t'₁ = q'₁ := List.mem_singleton.mp (hq'₁_eq ▸ ht'₁_em)
      have ht'2_q : t'₂ = q'₂ := List.mem_singleton.mp (hq'₂_eq ▸ ht'₂_em)
      subst ht'1_q ht'2_q
      have ht12_ne : t₁ ≠ t₂ := by
        rintro rfl
        have hsing_eq : ([t'₁] : List _) = [t'₂] := hq'₁_eq.symm.trans hq'₂_eq
        exact ht'_ne (List.singleton_inj.mp hsing_eq)
      have habc_uab : ({a', b', c'} : Finset (Fin (fc1tpzNOut C₁ + N₂))) =
          {emb_out w, vMap u_a, vMap u_b} :=
        habc.trans hf'_uab
      rcases hs5_perm K.n (fc1tpzNOut C₁ + N₂) t₁ t₂ t'₁ t'₂ w.1 va vb
        (emb_out w) (vMap u_a) (vMap u_b) a' b' c'
        (hemb_ne_vMap w u_a) (hemb_ne_vMap w u_b) (fun h => huab_ne (hvMap_inj h))
        habc_uab h1_ab h1_ba h2_ab h2_ba ho₁ ho₂ with hcol_ab | hcol_ba
      · exact hK_orient t₁ ht₁_mem t₂ ht₂_mem ht12_ne w.1 va vb hcol_ab
      · exact hK_orient t₁ ht₁_mem t₂ ht₂_mem ht12_ne w.1 vb va hcol_ba


theorem fc1tpz_tet_nodup_and_oriented_faces : ∀ (W₁₁ : ZHCombMan3)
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
      IsFC1TPZBaseComplexSpec K C₁ tris_ori N₂ tris₂ ι_surf :=
by
  intro W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop C₁ tris_ori N₂ tris₂ ι_surf
    hState hSel hRef hPatch
  let K' := fc1tpzMan K C₁ tris_ori N₂ tris₂ ι_surf
  let C'₁ : Finset (Fin K'.n) := Finset.univ.image (fc1tpzVMap C₁ N₂)
  obtain ⟨hC1, hC2, hC3, hC4⟩ :=
    fc1tpzb_tets_nodup_card_and_cover W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop
      C₁ tris_ori N₂ tris₂ ι_surf hState hSel hRef hPatch
  obtain ⟨h03, h30, hBdry0⟩ :=
    fc1tpzb_type03_type30_and_bdry W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop
      C₁ tris_ori N₂ tris₂ ι_surf hState hSel hRef hPatch
  have h12 :=
    fc1tpzb_type12_faces_mult_and_orient W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop
      C₁ tris_ori N₂ tris₂ ι_surf hState hSel hRef hPatch
  have h21 :=
    fc1tpzb_type21_faces_mult_and_orient W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop
      C₁ tris_ori N₂ tris₂ ι_surf hState hSel hRef hPatch
  refine ⟨hC1, hC2, hC3, hC4, ?_, ?_, ?_⟩
  · intro f' hf'3 hEx
    have hle : (f' ∩ C'₁).card ≤ 3 :=
      hf'3 ▸ Finset.card_le_card Finset.inter_subset_left
    rcases (by omega : (f' ∩ C'₁).card = 0 ∨ (f' ∩ C'₁).card = 1 ∨
        (f' ∩ C'₁).card = 2 ∨ (f' ∩ C'₁).card = 3) with h0 | h1 | h2 | h3
    · exact (h03 f' hf'3 h0).1 hEx
    · exact Or.inr ((h12 f' hf'3 h1).1 hEx)
    · exact Or.inr ((h21 f' hf'3 h2).1 hEx)
    · exact Or.inr ((h30 f' hf'3 h3).1 hEx)
  · intro t'₁ ht'₁ t'₂ ht'₂ hne a b c ⟨ho₁, ho₂⟩
    let f' : Finset (Fin K'.n) := {a, b, c}
    have hEvenSet : ∀ (x y z : Fin K'.n),
        zhEvenCycle3 x y z a b c = true →
        f' = {x, y, z} := by
      intro x y z hcy
      unfold zhEvenCycle3 at hcy
      rcases of_decide_eq_true hcy with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rfl
      · ext u; simp only [f', Finset.mem_insert, Finset.mem_singleton]; tauto
      · ext u; simp only [f', Finset.mem_insert, Finset.mem_singleton]; tauto
    have hex_d : ∃ d : Fin K'.n, insert d f' = zhTetFinset t'₁ := by
      have ho₁' : zhEvenCycle3 t'₁.2.1 t'₁.2.2.1 t'₁.2.2.2 a b c = true ∨
          zhEvenCycle3 t'₁.1 t'₁.2.2.2 t'₁.2.2.1 a b c = true ∨
          zhEvenCycle3 t'₁.1 t'₁.2.1 t'₁.2.2.2 a b c = true ∨
          zhEvenCycle3 t'₁.1 t'₁.2.2.1 t'₁.2.1 a b c = true := by
        simpa only [zhTetHasOrientedFace, Bool.or_eq_true, or_assoc] using ho₁
      rcases ho₁' with hc0 | hc1 | hc2 | hc3
      · refine ⟨t'₁.1, ?_⟩
        rw [hEvenSet _ _ _ hc0]
        rfl
      · refine ⟨t'₁.2.1, ?_⟩
        rw [hEvenSet _ _ _ hc1]
        ext u; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨t'₁.2.2.1, ?_⟩
        rw [hEvenSet _ _ _ hc2]
        ext u; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨t'₁.2.2.2, ?_⟩
        rw [hEvenSet _ _ _ hc3]
        ext u; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
    obtain ⟨d, hd⟩ := hex_d
    have hcard4 : (zhTetFinset t'₁).card = 4 := hC3 t'₁ ht'₁
    have hcard_ge : 4 ≤ f'.card + 1 := by
      rw [← hcard4, ← hd]
      exact Finset.card_insert_le d f'
    have hcard_le : f'.card ≤ 3 := by
      have h1 : ({a, b, c} : Finset (Fin K'.n)).card ≤ ({b, c} : Finset (Fin K'.n)).card + 1 :=
        Finset.card_insert_le a {b, c}
      have h2 : ({b, c} : Finset (Fin K'.n)).card ≤ ({c} : Finset (Fin K'.n)).card + 1 :=
        Finset.card_insert_le b {c}
      have h3 : ({c} : Finset (Fin K'.n)).card = 1 := Finset.card_singleton c
      dsimp only [f']
      omega
    have hf'3 : f'.card = 3 := by omega
    have hle : (f' ∩ C'₁).card ≤ 3 :=
      hf'3 ▸ Finset.card_le_card Finset.inter_subset_left
    rcases (by omega : (f' ∩ C'₁).card = 0 ∨ (f' ∩ C'₁).card = 1 ∨
        (f' ∩ C'₁).card = 2 ∨ (f' ∩ C'₁).card = 3) with h0 | h1 | h2 | h3
    · exact (h03 f' hf'3 h0).2 t'₁ ht'₁ t'₂ ht'₂ hne a b c rfl ⟨ho₁, ho₂⟩
    · exact (h12 f' hf'3 h1).2 t'₁ ht'₁ t'₂ ht'₂ hne a b c rfl ⟨ho₁, ho₂⟩
    · exact (h21 f' hf'3 h2).2 t'₁ ht'₁ t'₂ ht'₂ hne a b c rfl ⟨ho₁, ho₂⟩
    · exact (h30 f' hf'3 h3).2 t'₁ ht'₁ t'₂ ht'₂ hne a b c rfl ⟨ho₁, ho₂⟩
  · intro f'
    constructor
    · intro hB
      rcases hB with ⟨hf'3, hlen1⟩
      have hlen1' : (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 := hlen1
      have hEx : ∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t' := by
        cases hL : K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t')) with
        | nil => rw [hL] at hlen1'; cases hlen1'
        | cons t' tl =>
          have hmem : t' ∈ K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t')) := by
            rw [hL]; simp only [List.mem_cons, true_or]
          rcases List.mem_filter.mp hmem with ⟨ht', hsub⟩
          exact ⟨t', ht', of_decide_eq_true hsub⟩
      have hle : (f' ∩ C'₁).card ≤ 3 :=
        hf'3 ▸ Finset.card_le_card Finset.inter_subset_left
      have h0 : (f' ∩ C'₁).card = 0 := by
        rcases (by omega : (f' ∩ C'₁).card = 0 ∨ (f' ∩ C'₁).card = 1 ∨
            (f' ∩ C'₁).card = 2 ∨ (f' ∩ C'₁).card = 3) with h0 | h1 | h2 | h3
        · exact h0
        · have h2len := (h12 f' hf'3 h1).1 hEx; omega
        · have h2len := (h21 f' hf'3 h2).1 hEx; omega
        · have h2len := (h30 f' hf'3 h3).1 hEx; omega
      exact (hBdry0 f' h0).mp ⟨hf'3, hlen1⟩
    · intro hR
      have h0 : (f' ∩ C'₁).card = 0 := by
        rcases hR with ⟨f, hf_disj, _, hf'_eq⟩
        apply Finset.card_eq_zero.mpr
        apply Finset.Subset.antisymm _ (Finset.empty_subset _)
        intro q hq
        exfalso
        rcases Finset.mem_inter.mp hq with ⟨hq_f', hq_C'1⟩
        rw [hf'_eq] at hq_f'
        rcases Finset.mem_image.mp hq_f' with ⟨v, _, hv_eq⟩
        rcases Finset.mem_image.mp hq_C'1 with ⟨u, _, hu_eq⟩
        have hlt : q.val < fc1tpzNOut C₁ := by
          rw [← hv_eq]
          exact Fin.castAdd_lt N₂ _
        have hge : fc1tpzNOut C₁ ≤ q.val := by
          rw [← hu_eq]
          change fc1tpzNOut C₁ ≤ (Fin.natAdd (fc1tpzNOut C₁) u).val
          rw [Fin.val_natAdd]
          omega
        omega
      exact (hBdry0 f' h0).mpr hR


theorem fc1tpzv_bdry_vert_links_and_star : ∀ (W₁₁ : ZHCombMan3)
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
       ∀ v : Fin K'.n,
         (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ v ∈ f') →
         (let lkTris := (K'.tets.filter (fun t' => decide (v ∈ zhTetFinset t'))).map
            (fun t' => zhTetFinset t' \ {v})
          IsCombDisk2 K'.n lkTris ∧
          (∀ e : Finset (Fin K'.n),
            e ∈ surf2BdryEdges K'.n lkTris ↔ (e.card = 2 ∧ v ∉ e ∧ K'.isBdryFace (insert v e))) ∧
          K'.closedStar v ∩ K'.bdryCarrier =
            {w' : Fin K'.n → ℝ | ∃ f' : Finset (Fin K'.n),
              K'.isBdryFace f' ∧ v ∈ f' ∧ w' ∈ zhSimplexCarrier K'.n f'})) :=
by
  intro W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop C₁ tris_ori N₂ tris₂ ι_surf
    hState hSel hRef _hCarr hBase
  intro K' v hBdry_v lkTris
  let emb_out : {z : Fin K.n // z ∉ C₁} → Fin (fc1tpzNOut C₁ + N₂) := fc1tpzEmbOut C₁ N₂
  let vMap : Fin N₂ → Fin (fc1tpzNOut C₁ + N₂) := fc1tpzVMap C₁ N₂
  have hInj_emb : Function.Injective emb_out := by
    intro x₁ x₂ hEq
    have h1 : (fc1tpzOutFinset C₁).equivFin
        ⟨x₁.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x₁.1, x₁.2⟩⟩ =
        (fc1tpzOutFinset C₁).equivFin
        ⟨x₂.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x₂.1, x₂.2⟩⟩ :=
      Fin.castAdd_injective (fc1tpzNOut C₁) N₂ hEq
    have h2 := (fc1tpzOutFinset C₁).equivFin.injective h1
    have hval : x₁.1 = x₂.1 :=
      congrArg (Subtype.val : ↥(fc1tpzOutFinset C₁) → Fin K.n) h2
    exact Subtype.ext hval
  have hInj_vMap : Function.Injective vMap :=
    Fin.natAdd_injective N₂ (fc1tpzNOut C₁)
  have hNe_emb_vMap : ∀ (x : {z : Fin K.n // z ∉ C₁}) (u : Fin N₂), emb_out x ≠ vMap u := by
    intro x u hEq
    have hlt : (emb_out x).val < fc1tpzNOut C₁ :=
      Fin.castAdd_lt N₂ ((fc1tpzOutFinset C₁).equivFin
        ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩)
    have hval : (vMap u).val = fc1tpzNOut C₁ + u.val := Fin.val_natAdd (fc1tpzNOut C₁) u
    have hEqVal : (emb_out x).val = (vMap u).val := congrArg Fin.val hEq
    omega
  have hCornerEx : ∀ i : Fin C₁.card, ∃! u : Fin N₂, ι_surf (Pi.single u 1) = Pi.single i 1 :=
    hRef.2.2.2.2.1
  let cornerOf : Fin C₁.card → Fin N₂ := fun i => Classical.choose (hCornerEx i).exists
  have hCorner_spec : ∀ i : Fin C₁.card, ι_surf (Pi.single (cornerOf i) 1) = Pi.single i 1 :=
    fun i => Classical.choose_spec (hCornerEx i).exists
  have hInj_corner : Function.Injective cornerOf := by
    intro i j hEq
    have hFn : (Pi.single i (1 : ℝ) : Fin C₁.card → ℝ) = Pi.single j (1 : ℝ) := by
      calc (Pi.single i (1 : ℝ) : Fin C₁.card → ℝ)
          = ι_surf (Pi.single (cornerOf i) 1) := (hCorner_spec i).symm
        _ = ι_surf (Pi.single (cornerOf j) 1) := by rw [hEq]
        _ = Pi.single j (1 : ℝ) := hCorner_spec j
    by_contra hij
    have hEval := congrFun hFn i
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hij] at hEval
    norm_num at hEval
  let mapV : Fin K.n → Fin (fc1tpzNOut C₁ + N₂) := fun z =>
    if hz : z ∈ C₁ then vMap (cornerOf (C₁.equivFin ⟨z, hz⟩)) else emb_out ⟨z, hz⟩
  have hInj_mapV : Function.Injective mapV := by
    intro z₁ z₂ hEq
    dsimp only [mapV] at hEq
    by_cases hz₁ : z₁ ∈ C₁ <;> by_cases hz₂ : z₂ ∈ C₁
    · rw [dif_pos hz₁, dif_pos hz₂] at hEq
      have hc := hInj_corner (hInj_vMap hEq)
      exact congrArg Subtype.val (C₁.equivFin.injective hc)
    · rw [dif_pos hz₁, dif_neg hz₂] at hEq
      exact False.elim (hNe_emb_vMap ⟨z₂, hz₂⟩ _ hEq.symm)
    · rw [dif_neg hz₁, dif_pos hz₂] at hEq
      exact False.elim (hNe_emb_vMap ⟨z₁, hz₁⟩ _ hEq)
    · rw [dif_neg hz₁, dif_neg hz₂] at hEq
      exact congrArg Subtype.val (hInj_emb hEq)
  have hMapV_out : ∀ (z : Fin K.n) (hz : z ∉ C₁), mapV z = emb_out ⟨z, hz⟩ := by
    intro z hz
    dsimp only [mapV]
    exact dif_neg hz
  have hMapVOpt_out : ∀ (z : Fin K.n), z ∉ C₁ →
      fc1tpzMapVOpt C₁ N₂ ι_surf z = some (mapV z) := by
    intro z hz
    rw [hMapV_out z hz]
    unfold fc1tpzMapVOpt
    split_ifs
    rfl
  obtain ⟨hFC1_K, _, _, _, _, _, _, _, _, _, _, _, _, hStarK, _⟩ := id hState
  have hCard4_K : ∀ t ∈ K.tets, (zhTetFinset t).card = 4 := hFC1_K.2.2.1
  have hC1_sub_X0 : C₁ ⊆ X₀ := hSel.2.1
  have hBdryIff : ∀ f' : Finset (Fin K'.n),
      K'.isBdryFace f' ↔
        ∃ (f : Finset (Fin K.n)) (hf_disj : ∀ z ∈ f, z ∉ C₁),
          K.isBdryFace f ∧
          f' = f.attach.image (fun z => emb_out ⟨z.1, hf_disj z.1 z.2⟩) :=
    hBase.2.2.2.2.2.2
  have hBdryTetDisj : ∀ t ∈ K.tets,
      (∃ y ∈ zhTetFinset t, ∃ g : Finset (Fin K.n), K.isBdryFace g ∧ y ∈ g) →
      ∀ z ∈ zhTetFinset t, z ∉ C₁ := by
    rintro t ht ⟨y, hy_t, g, hg, hy_g⟩ z hz_t hz_C1
    have hne : (zhTetFinset t ∩ X₀).Nonempty :=
      ⟨z, Finset.mem_inter.mpr ⟨hz_t, hC1_sub_X0 hz_C1⟩⟩
    exact (hStarK t ht hne).2 y hy_t g hg hy_g
  have hBdryFaceDisj : ∀ g : Finset (Fin K.n), K.isBdryFace g → ∀ z ∈ g, z ∉ C₁ := by
    intro g hg z hz_g
    have hlen : (K.tets.filter (fun t => decide (g ⊆ zhTetFinset t))).length = 1 := hg.2
    cases hfl : K.tets.filter (fun t => decide (g ⊆ zhTetFinset t)) with
    | nil =>
      rw [hfl] at hlen
      contradiction
    | cons t_g rest =>
      have ht_mem : t_g ∈ K.tets.filter (fun t => decide (g ⊆ zhTetFinset t)) := by
        rw [hfl]
        exact List.mem_cons_self
      obtain ⟨ht_g, hg_sub_dec⟩ := List.mem_filter.mp ht_mem
      have hg_sub : g ⊆ zhTetFinset t_g := of_decide_eq_true hg_sub_dec
      exact hBdryTetDisj t_g ht_g ⟨z, hg_sub hz_g, g, hg, hz_g⟩ z (hg_sub hz_g)
  obtain ⟨f'₀, hf'₀, hv_f'₀⟩ := hBdry_v
  obtain ⟨f₀, hf₀_disj, hf₀, hf'₀_eq⟩ := (hBdryIff f'₀).mp hf'₀
  rw [hf'₀_eq] at hv_f'₀
  rcases Finset.mem_image.mp hv_f'₀ with ⟨⟨w, hw_f0⟩, _, hv_eq_symm⟩
  have hw_not : w ∉ C₁ := hf₀_disj w hw_f0
  have hv_eq : v = emb_out ⟨w, hw_not⟩ := hv_eq_symm.symm
  let v₀ : Fin (fc1tpzNOut C₁ + N₂) := v
  let lkTris₀ : List (Finset (Fin (fc1tpzNOut C₁ + N₂))) :=
    ((K.tets.flatMap (fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf)).filter
      (fun t' => decide (v₀ ∈ zhTetFinset t'))).map
      (fun t' => zhTetFinset t' \ {v₀})
  have hv_eq' : v₀ = emb_out ⟨w, hw_not⟩ := hv_eq
  have hMapV_w : mapV w = v₀ := (hMapV_out w hw_not).trans hv_eq'.symm
  have hStarW_disj : ∀ t ∈ K.tets, w ∈ zhTetFinset t → ∀ z ∈ zhTetFinset t, z ∉ C₁ :=
    fun t ht hw_t => hBdryTetDisj t ht ⟨w, hw_t, f₀, hf₀, hw_f0⟩
  have hOptBack : ∀ (z : Fin K.n) (q : Fin (fc1tpzNOut C₁ + N₂)) (y : {z : Fin K.n // z ∉ C₁}),
      fc1tpzMapVOpt C₁ N₂ ι_surf z = some q → emb_out y = q → y.1 = z := by
    intro z q y hOpt hEq
    unfold fc1tpzMapVOpt at hOpt
    split_ifs at hOpt with hz
    · generalize (List.finRange N₂).find? _ = opt at hOpt
      cases opt with
      | none => simp at hOpt
      | some u =>
        simp only [Option.map_some, Option.some.injEq] at hOpt
        exact False.elim (hNe_emb_vMap y u (hEq.trans hOpt.symm))
    · simp only [Option.some.injEq] at hOpt
      exact congrArg Subtype.val (hInj_emb (hEq.trans hOpt.symm))
  have hOutSupp : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
      (t' : Fin (fc1tpzNOut C₁ + N₂) × Fin (fc1tpzNOut C₁ + N₂) ×
            Fin (fc1tpzNOut C₁ + N₂) × Fin (fc1tpzNOut C₁ + N₂)),
      t' ∈ fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t →
      ∀ y : {z : Fin K.n // z ∉ C₁}, emb_out y ∈ zhTetFinset t' → y.1 ∈ zhTetFinset t := by
    intro t t' ht' y hy_mem
    letI := Classical.propDecidable
    let inC : List (Fin C₁.card) :=
      (List.finRange C₁.card).filter (fun i =>
        decide ((C₁.equivFin.symm i).1 ∈ zhTetFinset t))
    let outC : List {z : Fin K.n // z ∉ C₁} :=
      (List.finRange K.n).filterMap (fun z =>
        if hz : z ∈ zhTetFinset t ∧ z ∉ C₁ then some ⟨z, hz.2⟩ else none)
    have hOutSub : ∀ x ∈ outC, x.1 ∈ zhTetFinset t := by
      intro x hx
      rcases List.mem_filterMap.mp hx with ⟨z, _, hz_eq⟩
      split_ifs at hz_eq with hz
      simp only [Option.some.injEq] at hz_eq
      exact hz_eq ▸ hz.1
    have hinC_def : (List.finRange C₁.card).filter (fun i =>
        decide ((C₁.equivFin.symm i).1 ∈ zhTetFinset t)) = inC := rfl
    have houtC_def : (List.finRange K.n).filterMap (fun z =>
        if hz : z ∈ zhTetFinset t ∧ z ∉ C₁ then some ⟨z, hz.2⟩ else none) = outC := rfl
    unfold fc1tpzEmitTet at ht'
    dsimp only at ht'
    rw [hinC_def, houtC_def] at ht'
    clear hinC_def houtC_def
    generalize inC = inL at ht'
    generalize outC = outL at ht' hOutSub
    rcases inL with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | ⟨i₃, _⟩⟩⟩⟩
    · rcases outL with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | _⟩⟩⟩⟩
      · nomatch ht'
      · nomatch ht'
      · nomatch ht'
      · nomatch ht'
      · dsimp only at ht'
        cases h0 : fc1tpzMapVOpt C₁ N₂ ι_surf t.1 with
        | none => rw [h0] at ht'; nomatch ht'
        | some q₀ =>
        cases h1 : fc1tpzMapVOpt C₁ N₂ ι_surf t.2.1 with
        | none => rw [h0, h1] at ht'; nomatch ht'
        | some q₁ =>
        cases h2 : fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.1 with
        | none => rw [h0, h1, h2] at ht'; nomatch ht'
        | some q₂ =>
        cases h3 : fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.2 with
        | none => rw [h0, h1, h2, h3] at ht'; nomatch ht'
        | some q₃ =>
          rw [h0, h1, h2, h3] at ht'
          dsimp only at ht'
          rcases List.mem_singleton.mp ht' with rfl
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy_mem ⊢
          rcases hy_mem with hEq | hEq | hEq | hEq
          · exact Or.inl (hOptBack t.1 q₀ y h0 hEq)
          · exact Or.inr (Or.inl (hOptBack t.2.1 q₁ y h1 hEq))
          · exact Or.inr (Or.inr (Or.inl (hOptBack t.2.2.1 q₂ y h2 hEq)))
          · exact Or.inr (Or.inr (Or.inr (hOptBack t.2.2.2 q₃ y h3 hEq)))
      · nomatch ht'
    · rcases outL with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩⟩
      · nomatch ht'
      · nomatch ht'
      · nomatch ht'
      · dsimp only at ht'
        cases h0 : fc1tpzMapVOpt C₁ N₂ ι_surf t.1 with
        | none => rw [h0] at ht'; nomatch ht'
        | some q₀ =>
        cases h1 : fc1tpzMapVOpt C₁ N₂ ι_surf t.2.1 with
        | none => rw [h0, h1] at ht'; nomatch ht'
        | some q₁ =>
        cases h2 : fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.1 with
        | none => rw [h0, h1, h2] at ht'; nomatch ht'
        | some q₂ =>
        cases h3 : fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.2 with
        | none => rw [h0, h1, h2, h3] at ht'; nomatch ht'
        | some q₃ =>
          rw [h0, h1, h2, h3] at ht'
          dsimp only at ht'
          rcases List.mem_singleton.mp ht' with rfl
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy_mem ⊢
          rcases hy_mem with hEq | hEq | hEq | hEq
          · exact Or.inl (hOptBack t.1 q₀ y h0 hEq)
          · exact Or.inr (Or.inl (hOptBack t.2.1 q₁ y h1 hEq))
          · exact Or.inr (Or.inr (Or.inl (hOptBack t.2.2.1 q₂ y h2 hEq)))
          · exact Or.inr (Or.inr (Or.inr (hOptBack t.2.2.2 q₃ y h3 hEq)))
      · nomatch ht'
    · rcases outL with _ | ⟨x_a, _ | ⟨x_b, _ | _⟩⟩
      · nomatch ht'
      · nomatch ht'
      · dsimp only at ht'
        rcases List.mem_map.mp ht' with ⟨k, _, rfl⟩
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy_mem
        rcases hy_mem with hEq | hEq | hEq | hEq
        · have hyw := hInj_emb hEq
          split_ifs at hyw
          · exact hyw ▸ hOutSub x_a List.mem_cons_self
          · exact hyw ▸ hOutSub x_b (List.mem_cons_of_mem _ List.mem_cons_self)
        · have hyw := hInj_emb hEq
          split_ifs at hyw
          · exact hyw ▸ hOutSub x_b (List.mem_cons_of_mem _ List.mem_cons_self)
          · exact hyw ▸ hOutSub x_a List.mem_cons_self
        · exact False.elim (hNe_emb_vMap y _ hEq)
        · exact False.elim (hNe_emb_vMap y _ hEq)
      · nomatch ht'
    · rcases outL with _ | ⟨x_w, _ | _⟩
      · nomatch ht'
      · dsimp only at ht'
        generalize tris_ori.find? _ = opt_sig at ht'
        cases opt_sig with
        | none => nomatch ht'
        | some σ =>
          dsimp only at ht'
          rcases List.mem_map.mp ht' with ⟨τ, _, hτ_eq⟩
          split_ifs at hτ_eq
          · subst hτ_eq
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy_mem
            rcases hy_mem with hEq | hEq | hEq | hEq
            · exact hInj_emb hEq ▸ hOutSub x_w List.mem_cons_self
            · exact False.elim (hNe_emb_vMap y _ hEq)
            · exact False.elim (hNe_emb_vMap y _ hEq)
            · exact False.elim (hNe_emb_vMap y _ hEq)
          · subst hτ_eq
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy_mem
            rcases hy_mem with hEq | hEq | hEq | hEq
            · exact hInj_emb hEq ▸ hOutSub x_w List.mem_cons_self
            · exact False.elim (hNe_emb_vMap y _ hEq)
            · exact False.elim (hNe_emb_vMap y _ hEq)
            · exact False.elim (hNe_emb_vMap y _ hEq)
      · nomatch ht'
    · nomatch ht'
  have hEmitW : ∀ t ∈ K.tets, w ∈ zhTetFinset t →
      ((fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t).filter
        (fun t' => decide (v₀ ∈ zhTetFinset t'))).map
        (fun t' => zhTetFinset t' \ {v₀}) =
      [(zhTetFinset t \ {w}).image mapV] := by
    intro t ht hw_t
    have hz_disj : ∀ z ∈ zhTetFinset t, z ∉ C₁ := hStarW_disj t ht hw_t
    let t'_t : Fin (fc1tpzNOut C₁ + N₂) × Fin (fc1tpzNOut C₁ + N₂) ×
        Fin (fc1tpzNOut C₁ + N₂) × Fin (fc1tpzNOut C₁ + N₂) :=
      (mapV t.1, mapV t.2.1, mapV t.2.2.1, mapV t.2.2.2)
    have hEmitEq : fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t = [t'_t] := by
      letI := Classical.propDecidable
      have hinC_nil : (List.finRange C₁.card).filter (fun i =>
          decide ((C₁.equivFin.symm i).1 ∈ zhTetFinset t)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro i _
        simp only [decide_eq_true_eq]
        intro hi_t
        exact hz_disj (C₁.equivFin.symm i).1 hi_t (C₁.equivFin.symm i).2
      let outC : List {z : Fin K.n // z ∉ C₁} :=
        (List.finRange K.n).filterMap (fun z =>
          if hz : z ∈ zhTetFinset t ∧ z ∉ C₁ then some ⟨z, hz.2⟩ else none)
      have hout_nodup : outC.Nodup := by
        refine List.Nodup.filterMap ?_ (List.nodup_finRange K.n)
        intro z₁ z₂ b hb₁ hb₂
        simp only [Option.mem_def] at hb₁ hb₂
        split_ifs at hb₁ with hz₁
        split_ifs at hb₂ with hz₂
        simp only [Option.some.injEq] at hb₁ hb₂
        have hval1 : z₁ = b.1 := congrArg Subtype.val hb₁
        have hval2 : z₂ = b.1 := congrArg Subtype.val hb₂
        exact hval1.trans hval2.symm
      have hout_map_nodup : (outC.map Subtype.val).Nodup :=
        hout_nodup.map Subtype.val_injective
      have hout_finset : (outC.map Subtype.val).toFinset = zhTetFinset t := by
        ext z
        simp only [List.mem_toFinset, List.mem_map, Subtype.exists]
        constructor
        · rintro ⟨z', hz'_not, hz_out, rfl⟩
          rcases List.mem_filterMap.mp hz_out with ⟨z'', _, hz_eq⟩
          split_ifs at hz_eq with hz''
          simp only [Option.some.injEq, Subtype.mk.injEq] at hz_eq
          exact hz_eq ▸ hz''.1
        · intro hz_t
          have hz_not : z ∉ C₁ := hz_disj z hz_t
          refine ⟨z, hz_not, List.mem_filterMap.mpr ⟨z, List.mem_finRange z, ?_⟩, rfl⟩
          exact dif_pos ⟨hz_t, hz_not⟩
      have hout_len : outC.length = 4 := by
        calc outC.length
            = (outC.map Subtype.val).length := (List.length_map _).symm
          _ = (outC.map Subtype.val).toFinset.card :=
              (List.toFinset_card_of_nodup hout_map_nodup).symm
          _ = (zhTetFinset t).card := congrArg Finset.card hout_finset
          _ = 4 := hCard4_K t ht
      have houtC_def : (List.finRange K.n).filterMap (fun z =>
          if hz : z ∈ zhTetFinset t ∧ z ∉ C₁ then some ⟨z, hz.2⟩ else none) = outC := rfl
      unfold fc1tpzEmitTet
      dsimp only
      rw [hinC_nil, houtC_def]
      clear hinC_nil hout_nodup hout_map_nodup hout_finset houtC_def
      generalize outC = outL at hout_len ⊢
      rcases outL with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | _⟩⟩⟩⟩
      · cases hout_len
      · cases hout_len
      · cases hout_len
      · cases hout_len
      · have h0 : fc1tpzMapVOpt C₁ N₂ ι_surf t.1 = some (mapV t.1) :=
          hMapVOpt_out t.1 (hz_disj t.1 (by
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
        have h1 : fc1tpzMapVOpt C₁ N₂ ι_surf t.2.1 = some (mapV t.2.1) :=
          hMapVOpt_out t.2.1 (hz_disj t.2.1 (by
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
        have h2 : fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.1 = some (mapV t.2.2.1) :=
          hMapVOpt_out t.2.2.1 (hz_disj t.2.2.1 (by
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
        have h3 : fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.2 = some (mapV t.2.2.2) :=
          hMapVOpt_out t.2.2.2 (hz_disj t.2.2.2 (by
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
        dsimp only
        rw [h0, h1, h2, h3]
      · dsimp only [List.length] at hout_len
        cases Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hout_len)))
    have hTetImg : zhTetFinset t'_t = (zhTetFinset t).image mapV := by
      simp [t'_t, zhTetFinset, Finset.image_insert, Finset.image_singleton]
    have hv_in : v₀ ∈ zhTetFinset t'_t := by
      rw [hTetImg, ← hMapV_w]
      exact Finset.mem_image_of_mem mapV hw_t
    have hSdiff : zhTetFinset t'_t \ {v₀} = (zhTetFinset t \ {w}).image mapV := by
      rw [hTetImg, ← hMapV_w, ← Finset.image_singleton mapV w,
        ← Finset.image_sdiff _ _ hInj_mapV]
    rw [hEmitEq]
    simp [hv_in, hSdiff]
  have hEmitNotW : ∀ t : Fin K.n × Fin K.n × Fin K.n × Fin K.n, w ∉ zhTetFinset t →
      ((fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t).filter
        (fun t' => decide (v₀ ∈ zhTetFinset t'))).map
        (fun t' => zhTetFinset t' \ {v₀}) = [] := by
    intro t hnw
    suffices hNil : (fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t).filter
        (fun t' => decide (v₀ ∈ zhTetFinset t')) = [] by
      simp [hNil]
    rw [List.filter_eq_nil_iff]
    intro t' ht'
    simp only [decide_eq_true_eq]
    intro hv_in
    rw [hv_eq'] at hv_in
    exact hnw (hOutSupp t t' ht' ⟨w, hw_not⟩ hv_in)
  have hFlatMapIte : ∀ {α β : Type} (L : List α) (p : α → Bool) (h : α → β),
      L.flatMap (fun a => if p a then [h a] else []) = (L.filter p).map h := by
    intro α β L p h
    induction L with
    | nil => rfl
    | cons hd tl ih =>
      cases hphd : p hd <;> simp [List.flatMap_cons, List.filter_cons, hphd, ih]
  let lkK_w : List (Finset (Fin K.n)) :=
    (K.tets.filter (fun t => decide (w ∈ zhTetFinset t))).map (fun t => zhTetFinset t \ {w})
  have hLkEq : lkTris₀ = lkK_w.map (fun g => g.image mapV) := by
    dsimp only [lkTris₀]
    rw [List.filter_flatMap, List.map_flatMap]
    have hCongr : K.tets.flatMap (fun t =>
        ((fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t).filter
          (fun t' => decide (v₀ ∈ zhTetFinset t'))).map (fun t' => zhTetFinset t' \ {v₀})) =
      K.tets.flatMap (fun t =>
        if decide (w ∈ zhTetFinset t) then [(zhTetFinset t \ {w}).image mapV] else []) := by
      refine List.flatMap_congr fun t ht => ?_
      by_cases hw_t : w ∈ zhTetFinset t
      · simp only [decide_eq_true hw_t, ↓reduceIte]
        exact hEmitW t ht hw_t
      · simp only [decide_eq_false hw_t, Bool.false_eq_true, ↓reduceIte]
        exact hEmitNotW t hw_t
    rw [hCongr, hFlatMapIte]
    dsimp only [lkK_w]
    rw [List.map_map]
    rfl
  obtain ⟨hDisk_w, _, hStar_w⟩ := (hFC1_K.2.2.2.2.2.2 w).2 ⟨f₀, hf₀, hw_f0⟩
  have hDiskRelabel : ∀ {n m : ℕ} (tris : List (Finset (Fin n))) (g : Fin n → Fin m),
      Function.Injective g → IsCombDisk2 n tris →
      IsCombDisk2 m (tris.map (fun f => f.image g)) := by
    intro n m tris g hg hDisk
    obtain ⟨hNe, hNodup, hCard3, hEdgeMult, hVertLinks, hConn, hBdryNe, hBdryConn, hEuler⟩ := hDisk
    let tris' := tris.map (fun f => f.image g)
    have hMemImg : ∀ (c : Finset (Fin n)) (x : Fin n), g x ∈ c.image g ↔ x ∈ c := by
      intro c x
      constructor
      · intro hgx
        rcases Finset.mem_image.mp hgx with ⟨y, hy, hyx⟩
        exact hg hyx ▸ hy
      · exact Finset.mem_image_of_mem g
    have hInj_imgE : Function.Injective (fun e : Finset (Fin n) => e.image g) := by
      intro e₁ e₂ hEq
      dsimp only at hEq
      ext x
      rw [← hMemImg e₁ x, hEq, hMemImg e₂ x]
    have hGraphConn : ∀ (V : Finset (Fin n)) (cells : List (Finset (Fin n))),
        IsSimpleGraphConn V cells →
        IsSimpleGraphConn (V.image g) (cells.map (fun c => c.image g)) := by
      intro V cells ⟨hV_ne, hV_conn⟩
      have hPush : ∀ {u v : Fin n},
          Relation.ReflTransGen (fun a b => ∃ c ∈ cells, a ∈ c ∧ b ∈ c) u v →
          Relation.ReflTransGen
            (fun a b => ∃ c ∈ cells.map (fun c => c.image g), a ∈ c ∧ b ∈ c)
            (g u) (g v) := by
        intro u v hwalk
        induction hwalk using Relation.ReflTransGen.head_induction_on with
        | refl => exact Relation.ReflTransGen.refl
        | head hstep _ ih =>
          rcases hstep with ⟨c, hc, hac, hbc⟩
          exact Relation.ReflTransGen.head
            ⟨c.image g, List.mem_map.mpr ⟨c, hc, rfl⟩,
             Finset.mem_image_of_mem g hac, Finset.mem_image_of_mem g hbc⟩ ih
      refine ⟨hV_ne.image g, fun u' hu' v' hv' => ?_⟩
      rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
      exact hPush (hV_conn u hu v hv)
    have hFilterSubLen : ∀ (L : List (Finset (Fin n))) (e : Finset (Fin n)),
        ((L.map (fun c => c.image g)).filter (fun c' => decide (e.image g ⊆ c'))).length =
          (L.filter (fun c => decide (e ⊆ c))).length := by
      intro L e
      rw [List.filter_map, List.length_map]
      refine congrArg List.length (List.filter_congr fun c _ => ?_)
      dsimp only [Function.comp_apply]
      by_cases hsub : e ⊆ c
      · have hsub' : e.image g ⊆ c.image g := Finset.image_subset_image hsub
        simp [hsub, hsub']
      · have hsub' : ¬ (e.image g ⊆ c.image g) := by
          intro h'
          exact hsub (fun x hx => (hMemImg c x).mp (h' (Finset.mem_image_of_mem g hx)))
        simp [hsub, hsub']
    have hFilterMemLen : ∀ (L : List (Finset (Fin n))) (x : Fin n),
        ((L.map (fun c => c.image g)).filter (fun c' => decide (g x ∈ c'))).length =
          (L.filter (fun c => decide (x ∈ c))).length := by
      intro L x
      rw [List.filter_map, List.length_map]
      refine congrArg List.length (List.filter_congr fun c _ => ?_)
      dsimp only [Function.comp_apply]
      by_cases hx : x ∈ c
      · simp [hx, (hMemImg c x).mpr hx]
      · have hnx : g x ∉ c.image g := fun h => hx ((hMemImg c x).mp h)
        simp [hx, hnx]
    have hVertsEq : surf2Verts m tris' = (surf2Verts n tris).image g := by
      ext u'
      simp only [surf2Verts, tris', Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, List.mem_map]
      constructor
      · rintro ⟨f', ⟨f, hf, rfl⟩, hu'⟩
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        exact ⟨u, ⟨f, hf, hu⟩, rfl⟩
      · rintro ⟨u, ⟨f, hf, hu⟩, rfl⟩
        exact ⟨f.image g, ⟨f, hf, rfl⟩, Finset.mem_image_of_mem g hu⟩
    have hEdgesEq : surf2Edges m tris' = (surf2Edges n tris).image (fun e => e.image g) := by
      ext e'
      simp only [surf2Edges, tris', Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, List.mem_map]
      constructor
      · rintro ⟨he'_card, f', ⟨f, hf, rfl⟩, he'_sub⟩
        let e : Finset (Fin n) := f.filter (fun x => g x ∈ e')
        have he_sub : e ⊆ f := Finset.filter_subset _ f
        have he_img : e.image g = e' := by
          ext y
          simp only [e, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨x, ⟨_, hgx⟩, rfl⟩
            exact hgx
          · intro hy
            rcases Finset.mem_image.mp (he'_sub hy) with ⟨x, hx, rfl⟩
            exact ⟨x, ⟨hx, hy⟩, rfl⟩
        have he_card : e.card = 2 := by
          calc e.card
              = (e.image g).card := (Finset.card_image_of_injective e hg).symm
            _ = e'.card := congrArg Finset.card he_img
            _ = 2 := he'_card
        exact ⟨e, ⟨he_card, f, hf, he_sub⟩, he_img⟩
      · rintro ⟨e, ⟨he_card, f, hf, he_sub⟩, rfl⟩
        exact ⟨(Finset.card_image_of_injective e hg).trans he_card,
          f.image g, ⟨f, hf, rfl⟩, Finset.image_subset_image he_sub⟩
    have hBdryEdgesEq :
        surf2BdryEdges m tris' = (surf2BdryEdges n tris).image (fun e => e.image g) := by
      ext e'
      simp only [surf2BdryEdges, Finset.mem_filter, hEdgesEq, Finset.mem_image]
      constructor
      · rintro ⟨⟨e, he, rfl⟩, hlen⟩
        rw [hFilterSubLen tris e] at hlen
        exact ⟨e, ⟨he, hlen⟩, rfl⟩
      · rintro ⟨e, ⟨he, hlen⟩, rfl⟩
        rw [hFilterSubLen tris e]
        exact ⟨⟨e, he, rfl⟩, hlen⟩
    refine ⟨?_, hNodup.map hInj_imgE, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hNil
      exact hNe (List.map_eq_nil_iff.mp hNil)
    · intro f' hf'
      rcases List.mem_map.mp hf' with ⟨f, hf, rfl⟩
      exact (Finset.card_image_of_injective f hg).trans (hCard3 f hf)
    · intro e' he'
      rw [hEdgesEq] at he'
      rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
      rw [hFilterSubLen tris e]
      exact hEdgeMult e he
    · intro v' hv'
      rw [hVertsEq] at hv'
      rcases Finset.mem_image.mp hv' with ⟨z, hz, rfl⟩
      dsimp only
      let lkE := (tris.filter (fun f => decide (z ∈ f))).map (fun f => f \ {z})
      let lkV := Finset.univ.filter (fun u => ∃ s ∈ lkE, u ∈ s)
      let lkE' := (tris'.filter (fun f' => decide (g z ∈ f'))).map (fun f' => f' \ {g z})
      let lkV' := Finset.univ.filter (fun u' => ∃ s' ∈ lkE', u' ∈ s')
      have hLkE_eq : lkE' = lkE.map (fun s => s.image g) := by
        dsimp only [lkE', lkE, tris']
        rw [List.filter_map, List.map_map, List.map_map]
        have hFlt : tris.filter ((fun f' => decide (g z ∈ f')) ∘ (fun f => f.image g)) =
            tris.filter (fun f => decide (z ∈ f)) := by
          refine List.filter_congr fun f _ => ?_
          dsimp only [Function.comp_apply]
          by_cases hz_f : z ∈ f
          · simp [hz_f, (hMemImg f z).mpr hz_f]
          · have hnz : g z ∉ f.image g := fun h => hz_f ((hMemImg f z).mp h)
            simp [hz_f, hnz]
        rw [hFlt]
        refine List.map_congr_left fun f _ => ?_
        dsimp only [Function.comp_apply]
        rw [← Finset.image_singleton g z, ← Finset.image_sdiff _ _ hg]
      have hLkV_eq : lkV' = lkV.image g := by
        ext u'
        simp only [lkV', lkV, hLkE_eq, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, List.mem_map]
        constructor
        · rintro ⟨s', ⟨s, hs, rfl⟩, hu'⟩
          rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
          exact ⟨u, ⟨s, hs, hu⟩, rfl⟩
        · rintro ⟨u, ⟨s, hs, hu⟩, rfl⟩
          exact ⟨s.image g, ⟨s, hs, rfl⟩, Finset.mem_image_of_mem g hu⟩
      have hBdryZ_iff :
          (∃ e' ∈ surf2BdryEdges m tris', g z ∈ e') ↔
            (∃ e ∈ surf2BdryEdges n tris, z ∈ e) := by
        simp only [hBdryEdgesEq, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨e, he, rfl⟩, hmem⟩
          exact ⟨e, he, (hMemImg e z).mp hmem⟩
        · rintro ⟨e, he, hz_e⟩
          exact ⟨e.image g, ⟨e, he, rfl⟩, (hMemImg e z).mpr hz_e⟩
      obtain ⟨hLkConn, hLkBdry, hLkInt⟩ := hVertLinks z hz
      refine ⟨?_, ?_, ?_⟩
      · change IsSimpleGraphConn lkV' lkE'
        rw [hLkV_eq, hLkE_eq]
        exact hGraphConn lkV lkE hLkConn
      · intro hB'
        obtain ⟨hCardDeg1, hDeg12⟩ := hLkBdry (hBdryZ_iff.mp hB')
        refine ⟨?_, ?_⟩
        · change (lkV'.filter (fun u' => (lkE'.filter (fun s' => decide (u' ∈ s'))).length = 1)).card = 2
          have hDeg1Set :
              lkV'.filter (fun u' => (lkE'.filter (fun s' => decide (u' ∈ s'))).length = 1) =
                (lkV.filter (fun u => (lkE.filter (fun s => decide (u ∈ s))).length = 1)).image g := by
            ext u'
            simp only [hLkV_eq, hLkE_eq, Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨u, hu, rfl⟩, hlen⟩
              rw [hFilterMemLen lkE u] at hlen
              exact ⟨u, ⟨hu, hlen⟩, rfl⟩
            · rintro ⟨u, ⟨hu, hlen⟩, rfl⟩
              rw [hFilterMemLen lkE u]
              exact ⟨⟨u, hu, rfl⟩, hlen⟩
          rw [hDeg1Set, Finset.card_image_of_injective _ hg]
          exact hCardDeg1
        · intro u' hu'
          change (lkE'.filter (fun s' => decide (u' ∈ s'))).length = 1 ∨
            (lkE'.filter (fun s' => decide (u' ∈ s'))).length = 2
          change u' ∈ lkV' at hu'
          rw [hLkV_eq] at hu'
          rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
          rw [hLkE_eq, hFilterMemLen lkE u]
          exact hDeg12 u hu
      · intro hnB' u' hu'
        have hDeg2 := hLkInt (fun hB => hnB' (hBdryZ_iff.mpr hB))
        change (lkE'.filter (fun s' => decide (u' ∈ s'))).length = 2
        change u' ∈ lkV' at hu'
        rw [hLkV_eq] at hu'
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        rw [hLkE_eq, hFilterMemLen lkE u]
        exact hDeg2 u hu
    · rw [hVertsEq]
      exact hGraphConn (surf2Verts n tris) tris hConn
    · rw [hBdryEdgesEq]
      exact hBdryNe.image _
    · have hPushBdry : ∀ {u v : Fin n},
          Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges n tris, a ∈ e ∧ b ∈ e) u v →
          Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges m tris', a ∈ e ∧ b ∈ e)
            (g u) (g v) := by
        intro u v hwalk
        induction hwalk using Relation.ReflTransGen.head_induction_on with
        | refl => exact Relation.ReflTransGen.refl
        | head hstep _ ih =>
          rcases hstep with ⟨e, he, ha, hb⟩
          refine Relation.ReflTransGen.head ⟨e.image g, ?_,
            Finset.mem_image_of_mem g ha, Finset.mem_image_of_mem g hb⟩ ih
          rw [hBdryEdgesEq]
          exact Finset.mem_image.mpr ⟨e, he, rfl⟩
      intro u' ⟨e'₁, he'₁, hu'_e1⟩ v' ⟨e'₂, he'₂, hv'_e2⟩
      rw [hBdryEdgesEq] at he'₁ he'₂
      rcases Finset.mem_image.mp he'₁ with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_image.mp he'₂ with ⟨e₂, he₂, rfl⟩
      rcases Finset.mem_image.mp hu'_e1 with ⟨u, hu_e1, rfl⟩
      rcases Finset.mem_image.mp hv'_e2 with ⟨v, hv_e2, rfl⟩
      exact hPushBdry (hBdryConn u ⟨e₁, he₁, hu_e1⟩ v ⟨e₂, he₂, hv_e2⟩)
    · have hVCard : (surf2Verts m tris').card = (surf2Verts n tris).card := by
        rw [hVertsEq]
        exact Finset.card_image_of_injective _ hg
      have hECard : (surf2Edges m tris').card = (surf2Edges n tris).card := by
        rw [hEdgesEq]
        exact Finset.card_image_of_injective _ hInj_imgE
      have hFLen : tris'.length = tris.length := List.length_map _
      rw [hVCard, hECard, hFLen]
      exact hEuler
  have hDisk₀ : IsCombDisk2 (fc1tpzNOut C₁ + N₂) lkTris₀ := by
    rw [hLkEq]
    exact hDiskRelabel lkK_w mapV hInj_mapV hDisk_w
  have hConj1 : IsCombDisk2 K'.n lkTris := hDisk₀
  have hLenEq : ∀ e : Finset (Fin K'.n), v ∉ e →
      (lkTris.filter (fun g => decide (e ⊆ g))).length =
        (K'.tets.filter (fun t' => decide (insert v e ⊆ zhTetFinset t'))).length := by
    intro e hv_not_e
    dsimp only [lkTris]
    rw [List.filter_map, List.length_map, List.filter_filter]
    refine congrArg List.length (List.filter_congr fun t' _ => ?_)
    dsimp only [Function.comp_apply]
    by_cases hSub : insert v e ⊆ zhTetFinset t'
    · have hv_t : v ∈ zhTetFinset t' := hSub (Finset.mem_insert_self v e)
      have he_t : e ⊆ zhTetFinset t' \ {v} := by
        intro q hq
        exact Finset.mem_sdiff.mpr
          ⟨hSub (Finset.mem_insert_of_mem hq),
           fun hqv => hv_not_e (Finset.mem_singleton.mp hqv ▸ hq)⟩
      simp [hSub, hv_t, he_t]
    · by_cases he_t : e ⊆ zhTetFinset t' \ {v}
      · have hv_nt : v ∉ zhTetFinset t' := fun hv_t =>
          hSub (Finset.insert_subset_iff.mpr ⟨hv_t, he_t.trans Finset.sdiff_subset⟩)
        simp [hSub, he_t, hv_nt]
      · simp [hSub, he_t]
  have hConj2 : ∀ e : Finset (Fin K'.n),
      e ∈ surf2BdryEdges K'.n lkTris ↔ (e.card = 2 ∧ v ∉ e ∧ K'.isBdryFace (insert v e)) := by
    intro e
    constructor
    · intro he
      obtain ⟨he_edge, hLen1⟩ := Finset.mem_filter.mp he
      obtain ⟨he_card, g₀, hg₀, he_sub_g₀⟩ := (Finset.mem_filter.mp he_edge).2
      rcases List.mem_map.mp hg₀ with ⟨t'₀, _, rfl⟩
      have hv_not_e : v ∉ e := fun hve =>
        (Finset.mem_sdiff.mp (he_sub_g₀ hve)).2 (Finset.mem_singleton_self v)
      have hf_card : (insert v e).card = 3 := by
        rw [Finset.card_insert_of_notMem hv_not_e, he_card]
      exact ⟨he_card, hv_not_e, hf_card, (hLenEq e hv_not_e).symm.trans hLen1⟩
    · rintro ⟨he_card, hv_not_e, _, hTetLen1⟩
      have hLkLen1 : (lkTris.filter (fun g => decide (e ⊆ g))).length = 1 :=
        (hLenEq e hv_not_e).trans hTetLen1
      cases hfl : lkTris.filter (fun g => decide (e ⊆ g)) with
      | nil =>
        rw [hfl] at hLkLen1
        contradiction
      | cons g₀ rest =>
        have hg₀_flt : g₀ ∈ lkTris.filter (fun g => decide (e ⊆ g)) := by
          rw [hfl]
          exact List.mem_cons_self
        obtain ⟨hg₀, he_sub_dec⟩ := List.mem_filter.mp hg₀_flt
        have he_sub : e ⊆ g₀ := of_decide_eq_true he_sub_dec
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_card, g₀, hg₀, he_sub⟩, hLkLen1⟩
  have hConj3 : K'.closedStar v ∩ K'.bdryCarrier =
      {w' : Fin K'.n → ℝ | ∃ f' : Finset (Fin K'.n),
        K'.isBdryFace f' ∧ v ∈ f' ∧ w' ∈ zhSimplexCarrier K'.n f'} := by
    apply Set.Subset.antisymm
    · rintro w' ⟨⟨t', ht'_mem, hv_t', hw'_t'⟩, ⟨f'₁, hf'₁, hw'_f1⟩⟩
      obtain ⟨f₁, hf₁_disj, hf₁, hf'₁_eq⟩ := (hBdryIff f'₁).mp hf'₁
      have hw'_vMap : ∀ u : Fin N₂, w' (vMap u) = 0 := by
        intro u
        refine hw'_f1.2.2 (vMap u) ?_
        rw [hf'₁_eq]
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨z, _, hz_eq⟩
        exact hNe_emb_vMap ⟨z.1, hf₁_disj z.1 z.2⟩ u hz_eq
      let w₀ : Fin K.n → ℝ := fun z => if hz : z ∈ C₁ then 0 else w' (emb_out ⟨z, hz⟩)
      have hw₀_nn : ∀ z : Fin K.n, 0 ≤ w₀ z := by
        intro z
        dsimp only [w₀]
        split_ifs with hz
        · exact le_rfl
        · exact hw'_f1.1 (emb_out ⟨z, hz⟩)
      have hw₀_sum : ∑ z : Fin K.n, w₀ z = 1 := by
        let w'_add : Fin (fc1tpzNOut C₁ + N₂) → ℝ := w'
        have h1 : ∑ q : Fin (fc1tpzNOut C₁ + N₂), w'_add q = 1 := hw'_f1.2.1
        have h2 : ∑ u : Fin N₂, w'_add (Fin.natAdd (fc1tpzNOut C₁) u) = 0 :=
          Finset.sum_eq_zero (fun u _ => hw'_vMap u)
        have h3 : ∑ j : Fin (fc1tpzOutFinset C₁).card, w'_add (Fin.castAdd N₂ j) =
            ∑ y : ↥(fc1tpzOutFinset C₁), w₀ y.1 := by
          rw [← Equiv.sum_comp (fc1tpzOutFinset C₁).equivFin
            (fun j => w'_add (Fin.castAdd N₂ j))]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hy_not : y.1 ∉ C₁ := (Finset.mem_sdiff.mp y.2).2
          have hy_sub : (⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y.1, hy_not⟩⟩ :
              ↥(fc1tpzOutFinset C₁)) = y := Subtype.ext rfl
          dsimp only [w₀, w'_add]
          rw [dif_neg hy_not]
          change w' (Fin.castAdd N₂ ((fc1tpzOutFinset C₁).equivFin y)) =
            w' (Fin.castAdd N₂ ((fc1tpzOutFinset C₁).equivFin
              ⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y.1, hy_not⟩⟩))
          rw [hy_sub]
        have h4 : ∑ z ∈ fc1tpzOutFinset C₁, w₀ z = ∑ z : Fin K.n, w₀ z := by
          refine Finset.sum_subset (Finset.subset_univ (fc1tpzOutFinset C₁)) (fun z _ hz_not => ?_)
          have hz_C1 : z ∈ C₁ := by
            by_contra hz_nc
            exact hz_not (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz_nc⟩)
          dsimp only [w₀]
          exact dif_pos hz_C1
        calc ∑ z : Fin K.n, w₀ z
            = ∑ z ∈ fc1tpzOutFinset C₁, w₀ z := h4.symm
          _ = ∑ y : ↥(fc1tpzOutFinset C₁), w₀ y.1 :=
              (Finset.sum_coe_sort (fc1tpzOutFinset C₁) w₀).symm
          _ = ∑ j : Fin (fc1tpzNOut C₁), w'_add (Fin.castAdd N₂ j) := h3.symm
          _ = (∑ j : Fin (fc1tpzNOut C₁), w'_add (Fin.castAdd N₂ j)) +
              (∑ u : Fin N₂, w'_add (Fin.natAdd (fc1tpzNOut C₁) u)) := by rw [h2, add_zero]
          _ = ∑ q : Fin (fc1tpzNOut C₁ + N₂), w'_add q := (Fin.sum_univ_add w'_add).symm
          _ = 1 := h1
      have hw₀_bdry : w₀ ∈ K.bdryCarrier := by
        refine ⟨f₁, hf₁, hw₀_nn, hw₀_sum, fun z hz_nf1 => ?_⟩
        dsimp only [w₀]
        split_ifs with hz
        · rfl
        · refine hw'_f1.2.2 (emb_out ⟨z, hz⟩) ?_
          rw [hf'₁_eq]
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨y, _, hy_eq⟩
          have hyz : y.1 = z := congrArg Subtype.val (hInj_emb hy_eq)
          exact hz_nf1 (hyz ▸ y.2)
      rcases List.mem_flatMap.mp ht'_mem with ⟨t, ht, ht'_emit⟩
      have hv_t'_cast : emb_out ⟨w, hw_not⟩ ∈ zhTetFinset t' := hv_eq' ▸ hv_t'
      have hw_t : w ∈ zhTetFinset t :=
        hOutSupp t t' ht'_emit ⟨w, hw_not⟩ hv_t'_cast
      have hw₀_star : w₀ ∈ K.closedStar w := by
        refine ⟨t, ht, hw_t, hw₀_nn, hw₀_sum, fun z hz_nt => ?_⟩
        dsimp only [w₀]
        split_ifs with hz
        · rfl
        · refine hw'_t'.2.2 (emb_out ⟨z, hz⟩) ?_
          intro hmem
          exact hz_nt (hOutSupp t t' ht'_emit ⟨z, hz⟩ hmem)
      have hw₀_inter : w₀ ∈ K.closedStar w ∩ K.bdryCarrier := ⟨hw₀_star, hw₀_bdry⟩
      rw [hStar_w] at hw₀_inter
      obtain ⟨f₂, hf₂, hw_f2, hw₀_f2⟩ := hw₀_inter
      have hf₂_disj : ∀ z ∈ f₂, z ∉ C₁ := hBdryFaceDisj f₂ hf₂
      let f'₂ : Finset (Fin K'.n) :=
        f₂.attach.image (fun z => emb_out ⟨z.1, hf₂_disj z.1 z.2⟩)
      have hf'₂_bdry : K'.isBdryFace f'₂ :=
        (hBdryIff f'₂).mpr ⟨f₂, hf₂_disj, hf₂, rfl⟩
      have hv_f'₂ : v ∈ f'₂ :=
        Finset.mem_image.mpr ⟨⟨w, hw_f2⟩, Finset.mem_attach f₂ ⟨w, hw_f2⟩, hv_eq.symm⟩
      refine ⟨f'₂, hf'₂_bdry, hv_f'₂, hw'_f1.1, hw'_f1.2.1, fun q hq_not => ?_⟩
      by_cases hq_lt : q.val < fc1tpzNOut C₁
      · let j : Fin (fc1tpzOutFinset C₁).card := ⟨q.val, hq_lt⟩
        let y := (fc1tpzOutFinset C₁).equivFin.symm j
        have hy_not : y.1 ∉ C₁ := (Finset.mem_sdiff.mp y.2).2
        have hq_eq : q = emb_out ⟨y.1, hy_not⟩ := by
          apply Fin.ext
          have hx_eq :
              (⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y.1, hy_not⟩⟩ :
                ↥(fc1tpzOutFinset C₁)) = y := Subtype.ext rfl
          have hj_eq : (fc1tpzOutFinset C₁).equivFin y = j :=
            (fc1tpzOutFinset C₁).equivFin.apply_symm_apply j
          change q.val = (Fin.castAdd N₂ ((fc1tpzOutFinset C₁).equivFin
            ⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y.1, hy_not⟩⟩)).val
          rw [hx_eq, hj_eq, Fin.val_castAdd]
        have hy_nf2 : y.1 ∉ f₂ := fun hy_f2 =>
          hq_not (Finset.mem_image.mpr ⟨⟨y.1, hy_f2⟩, Finset.mem_attach f₂ ⟨y.1, hy_f2⟩, hq_eq.symm⟩)
        have hw₀_y : w₀ y.1 = 0 := hw₀_f2.2.2 y.1 hy_nf2
        dsimp only [w₀] at hw₀_y
        rw [dif_neg hy_not] at hw₀_y
        rwa [hq_eq]
      · have hq_bound : q.val < fc1tpzNOut C₁ + N₂ := q.isLt
        let u : Fin N₂ := ⟨q.val - fc1tpzNOut C₁, by omega⟩
        have hq_eq : q = vMap u := by
          apply Fin.ext
          change q.val = (Fin.natAdd (fc1tpzNOut C₁) u).val
          rw [Fin.val_natAdd]
          dsimp only [u]
          omega
        rw [hq_eq]
        exact hw'_vMap u
    · rintro w' ⟨f', hf', hv_f', hw'_f'⟩
      refine ⟨?_, ⟨f', hf', hw'_f'⟩⟩
      have hlen : (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 := hf'.2
      cases hfl : K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t')) with
      | nil =>
        rw [hfl] at hlen
        contradiction
      | cons t' rest =>
        have ht'_flt : t' ∈ K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t')) := by
          rw [hfl]
          exact List.mem_cons_self
        obtain ⟨ht', hf'_sub_dec⟩ := List.mem_filter.mp ht'_flt
        have hf'_sub : f' ⊆ zhTetFinset t' := of_decide_eq_true hf'_sub_dec
        exact ⟨t', ht', hf'_sub hv_f', hw'_f'.1, hw'_f'.2.1,
          fun q hq_nt => hw'_f'.2.2 q (fun hq_f => hq_nt (hf'_sub hq_f))⟩
  exact ⟨hConj1, hConj2, hConj3⟩

