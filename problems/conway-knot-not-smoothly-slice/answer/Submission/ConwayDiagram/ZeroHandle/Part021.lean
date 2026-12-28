import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part27
import Submission.ConwayDiagram.ZeroHandle.Part020

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem zh_vertex_link_cube_slice_and_bdry_cycle : ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ)) (K₁ : ZHLoopMan3 N_base),
      IsValidZHLoopMan3 M_carr M_bdry K₁ →
      ∀ (u : Fin K₁.n),
        let lkTris := (K₁.tets.filter (fun t => decide (u ∈ tetFinset t))).map
          (fun t => tetFinset t \ {u})
        let lkVerts := Finset.univ.filter (fun w => ∃ f ∈ lkTris, w ∈ f)
        IsSimpleGraphConn lkVerts lkTris ∧
        ∃ ρ : ℝ, 0 < ρ ∧
          (∀ t₁ ∈ K₁.tets, u ∈ tetFinset t₁ →
            Disjoint {y : R3 | y - K₁.starPos u u ∈ closedCube3 ρ}
              (K₁.starGeom u '' simplexCarrier K₁.n (tetFinset t₁ \ {u}))) ∧
          ((¬ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ u ∈ f) →
            {y : R3 | y - K₁.starPos u u ∈ closedCube3 ρ} ⊆
              K₁.starGeom u '' (K₁.closedStar u)) ∧
          ((∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ u ∈ f) →
            let bdryLkEdgesSet := (Finset.univ : Finset (Finset (Fin K₁.n))).filter
              (fun e' => e'.card = 2 ∧ u ∉ e' ∧
                ((e' ∪ {u}).card = 3 ∧
                  (K₁.tets.filter (fun t => decide (e' ∪ {u} ⊆ tetFinset t))).length = 1))
            let bdryLkVerts := Finset.univ.filter (fun w => ∃ e' ∈ bdryLkEdgesSet, w ∈ e')
            bdryLkVerts.Nonempty ∧
            (∀ w₁ ∈ bdryLkVerts, ∀ w₂ ∈ bdryLkVerts,
              Relation.ReflTransGen
                (fun a b => ∃ e' ∈ bdryLkEdgesSet, a ∈ e' ∧ b ∈ e') w₁ w₂) ∧
            (∀ w ∈ bdryLkVerts, (bdryLkEdgesSet.filter (fun e' => w ∈ e')).card = 2) ∧
            ∃ (q_out : R3) (i₀ : Fin 3),
              q_out - K₁.starPos u u ∈ plCubeBdry ρ ∧
              |q_out i₀ - K₁.starPos u u i₀| = ρ ∧
              (∀ j : Fin 3, j ≠ i₀ → |q_out j - K₁.starPos u u j| < ρ) ∧
              q_out ∉ K₁.starGeom u '' (K₁.closedStar u)) :=
by
  intro N_base M_carr M_bdry K₁ hValid u lkTris lkVerts
  rcases hValid with ⟨_, hTetsNodup, hCard4, hVertInTet, _, hStarPos,
    hFaceDeg, hEdgeLk, hVertLk, _, _, _⟩
  refine ⟨(hVertLk u).1, ?_⟩

  
  let T_u : List (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) :=
    K₁.tets.filter (fun t => decide (u ∈ tetFinset t))
  let V_u : Finset (Fin K₁.n) :=
    insert u (Finset.univ.filter (fun w => ∃ t ∈ T_u, w ∈ tetFinset t))
  let eV : ↥V_u ≃ Fin V_u.card := V_u.equivFin
  let u' : Fin V_u.card := eV ⟨u, Finset.mem_insert_self u _⟩
  let ι_V : Fin V_u.card → Fin K₁.n := fun v' => (eV.symm v').1

  have hTetVertMem : ∀ {t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n},
      t ∈ T_u → ∀ {w : Fin K₁.n}, w ∈ tetFinset t → w ∈ V_u := by
    intro t ht w hw
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ w, t, ht, hw⟩)

  let mkTet : {t // t ∈ T_u} →
      Fin V_u.card × Fin V_u.card × Fin V_u.card × Fin V_u.card :=
    fun x =>
      (eV ⟨x.1.1, hTetVertMem x.2 (by simp [tetFinset])⟩,
       eV ⟨x.1.2.1, hTetVertMem x.2 (by simp [tetFinset])⟩,
       eV ⟨x.1.2.2.1, hTetVertMem x.2 (by simp [tetFinset])⟩,
       eV ⟨x.1.2.2.2, hTetVertMem x.2 (by simp [tetFinset])⟩)

  let S_u : CombMan3 :=
    { n := V_u.card
      pos := fun v' => K₁.starPos u (ι_V v')
      tets := T_u.attach.map mkTet
      oldBdry := [] }

  have hInj_ι : Function.Injective ι_V :=
    Subtype.val_injective.comp eV.symm.injective
  have hι_eV : ∀ (w : Fin K₁.n) (hw : w ∈ V_u), ι_V (eV ⟨w, hw⟩) = w := by
    intro w hw
    dsimp [ι_V]
    rw [Equiv.symm_apply_apply]
  have heV_ι : ∀ (v' : Fin S_u.n), eV ⟨ι_V v', (eV.symm v').2⟩ = v' := by
    intro v'
    dsimp [ι_V]
    exact Equiv.apply_symm_apply eV v'
  have hι_u' : ι_V u' = u := hι_eV u (Finset.mem_insert_self u _)
  have hPos_u' : S_u.pos u' = K₁.starPos u u := by
    change K₁.starPos u (ι_V u') = K₁.starPos u u
    rw [hι_u']

  have hMem_img_ι : ∀ (s' : Finset (Fin S_u.n)) (v' : Fin S_u.n),
      ι_V v' ∈ s'.image ι_V ↔ v' ∈ s' := by
    intro s' v'
    simp only [Finset.mem_image, hInj_ι.eq_iff, exists_eq_right]
  have hImg_inj : Function.Injective (fun s' : Finset (Fin S_u.n) => s'.image ι_V) := by
    intro s₁' s₂' hEq
    change s₁'.image ι_V = s₂'.image ι_V at hEq
    ext v'
    rw [← hMem_img_ι s₁', hEq, hMem_img_ι s₂']
  have hSub_img_ι : ∀ (s₁' s₂' : Finset (Fin S_u.n)),
      s₁'.image ι_V ⊆ s₂'.image ι_V ↔ s₁' ⊆ s₂' := by
    intro s₁' s₂'
    constructor
    · intro h v' hv'
      exact (hMem_img_ι s₂' v').mp (h (Finset.mem_image_of_mem ι_V hv'))
    · exact Finset.image_subset_image

  let pullSet : Finset (Fin K₁.n) → Finset (Fin S_u.n) :=
    fun s => Finset.univ.filter (fun v' => ι_V v' ∈ s)
  have hPull_image : ∀ {s : Finset (Fin K₁.n)}, s ⊆ V_u → (pullSet s).image ι_V = s := by
    intro s hs
    ext w
    simp only [pullSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v', hv', rfl⟩
      exact hv'
    · intro hw
      exact ⟨eV ⟨w, hs hw⟩, by rwa [hι_eV w (hs hw)], hι_eV w (hs hw)⟩
  have hPull_of_image : ∀ (s' : Finset (Fin S_u.n)), pullSet (s'.image ι_V) = s' := by
    intro s'
    ext v'
    simp only [pullSet, Finset.mem_filter, Finset.mem_univ, true_and, hMem_img_ι]

  have hMkTet_image : ∀ x : {t // t ∈ T_u},
      (tetFinset (mkTet x)).image ι_V = tetFinset x.1 := by
    intro x
    simp only [tetFinset, mkTet, Finset.image_insert, Finset.image_singleton, hι_eV]

  have hSu_tet_card_and_apex : ∀ t' ∈ S_u.tets,
      (tetFinset t').card = 4 ∧ u' ∈ tetFinset t' := by
    intro t' ht'
    rcases List.mem_map.mp ht' with ⟨x, _, rfl⟩
    have hx_filter := List.mem_filter.mp x.2
    have hx_mem : x.1 ∈ K₁.tets := hx_filter.1
    have hu_x : u ∈ tetFinset x.1 := by simpa only [decide_eq_true_eq] using hx_filter.2
    refine ⟨?_, ?_⟩
    · calc (tetFinset (mkTet x)).card
          = ((tetFinset (mkTet x)).image ι_V).card :=
            (Finset.card_image_of_injective _ hInj_ι).symm
        _ = (tetFinset x.1).card := by rw [hMkTet_image]
        _ = 4 := hCard4 x.1 hx_mem
    · refine (hMem_img_ι (tetFinset (mkTet x)) u').mp ?_
      rw [hMkTet_image, hι_u']
      exact hu_x

  have hAttachVal : ∀ {α : Type} (L : List α), L.attach.map Subtype.val = L :=
    fun L => by simp

  
  have hTu_filter_eq_of_u_mem : ∀ (s : Finset (Fin K₁.n)), u ∈ s →
      T_u.filter (fun t => decide (s ⊆ tetFinset t)) =
      K₁.tets.filter (fun t => decide (s ⊆ tetFinset t)) := by
    intro s hu_s
    have hAux : ∀ L : List (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
        (L.filter (fun t => decide (u ∈ tetFinset t))).filter
          (fun t => decide (s ⊆ tetFinset t)) =
        L.filter (fun t => decide (s ⊆ tetFinset t)) := by
      intro L
      induction L with
      | nil => rfl
      | cons a as ih =>
        by_cases hs : s ⊆ tetFinset a
        · have hu_a : u ∈ tetFinset a := hs hu_s
          simp [hs, hu_a, ih]
        · by_cases hu_a : u ∈ tetFinset a <;> simp [hs, hu_a, ih]
    exact hAux K₁.tets

  have hSu_filter_sdiff_map : ∀ (s' : Finset (Fin S_u.n)),
      ((S_u.tets.filter (fun t' => decide (s' ⊆ tetFinset t'))).map
        (fun t' => tetFinset t' \ s')).map (fun a' => a'.image ι_V) =
      (T_u.filter (fun t => decide (s'.image ι_V ⊆ tetFinset t))).map
        (fun t => tetFinset t \ s'.image ι_V) := by
    intro s'
    let s := s'.image ι_V
    have hCongr : T_u.attach.filter (fun x => decide (s' ⊆ tetFinset (mkTet x))) =
        T_u.attach.filter (fun x => decide (s ⊆ tetFinset x.1)) := by
      refine List.filter_congr fun x _ => ?_
      have hiff : (s' ⊆ tetFinset (mkTet x)) ↔ (s ⊆ tetFinset x.1) := by
        rw [← hSub_img_ι, hMkTet_image]
      simp [hiff]
    have hStep1 : S_u.tets.filter (fun t' => decide (s' ⊆ tetFinset t')) =
        (T_u.attach.filter (fun x => decide (s ⊆ tetFinset x.1))).map mkTet := by
      change (T_u.attach.map mkTet).filter (fun t' => decide (s' ⊆ tetFinset t')) = _
      rw [List.filter_map]
      exact congrArg (List.map mkTet) hCongr
    rw [hStep1, List.map_map, List.map_map]
    simp only [Function.comp_def]
    have hPointwise : ∀ x ∈ T_u.attach.filter (fun x => decide (s ⊆ tetFinset x.1)),
        (tetFinset (mkTet x) \ s').image ι_V = tetFinset x.1 \ s := by
      intro x _
      rw [Finset.image_sdiff _ _ hInj_ι, hMkTet_image]
    rw [List.map_congr_left hPointwise]
    have hAttachFilter :
        (T_u.attach.filter (fun x => decide (s ⊆ tetFinset x.1))).map Subtype.val =
        T_u.filter (fun t => decide (s ⊆ tetFinset t)) := by
      have h1 : (T_u.attach.map Subtype.val).filter (fun t => decide (s ⊆ tetFinset t)) =
          (T_u.attach.filter (fun x => decide (s ⊆ tetFinset x.1))).map Subtype.val :=
        List.filter_map
      rw [hAttachVal T_u] at h1
      exact h1.symm
    rw [← hAttachFilter, List.map_map]
    rfl

  have hApexFilterLen : ∀ (s' : Finset (Fin S_u.n)), u' ∈ s' →
      (S_u.tets.filter (fun t' => decide (s' ⊆ tetFinset t'))).length =
      (K₁.tets.filter (fun t => decide (s'.image ι_V ⊆ tetFinset t))).length := by
    intro s' hu'
    have hu_s : u ∈ s'.image ι_V := by
      rw [← hι_u']
      exact Finset.mem_image_of_mem ι_V hu'
    have hEqList := hSu_filter_sdiff_map s'
    have hLen := congrArg List.length hEqList
    simp only [List.length_map] at hLen
    rw [hLen, hTu_filter_eq_of_u_mem (s'.image ι_V) hu_s]

  have hApexFilterSdiff : ∀ (s' : Finset (Fin S_u.n)), u' ∈ s' →
      ((S_u.tets.filter (fun t' => decide (s' ⊆ tetFinset t'))).map
        (fun t' => tetFinset t' \ s')).map (fun a' => a'.image ι_V) =
      (K₁.tets.filter (fun t => decide (s'.image ι_V ⊆ tetFinset t))).map
        (fun t => tetFinset t \ s'.image ι_V) := by
    intro s' hu'
    have hu_s : u ∈ s'.image ι_V := by
      rw [← hι_u']
      exact Finset.mem_image_of_mem ι_V hu'
    rw [hSu_filter_sdiff_map s', hTu_filter_eq_of_u_mem (s'.image ι_V) hu_s]

  
  obtain ⟨t_u0, ht_u0_mem, hu_tu0⟩ := hVertInTet u
  have ht_u0_Tu : t_u0 ∈ T_u :=
    List.mem_filter.mpr ⟨ht_u0_mem, decide_eq_true hu_tu0⟩

  have hSu_tets_ne : S_u.tets ≠ [] := by
    intro hNil
    have hMem : mkTet ⟨t_u0, ht_u0_Tu⟩ ∈ S_u.tets :=
      List.mem_map.mpr ⟨⟨t_u0, ht_u0_Tu⟩, List.mem_attach _ _, rfl⟩
    rw [hNil] at hMem
    exact List.not_mem_nil hMem

  have hSu_nodup : (S_u.tets.map tetFinset).Nodup := by
    have hMapEq : (S_u.tets.map tetFinset).map (fun s' => s'.image ι_V) =
        T_u.map tetFinset := by
      calc (S_u.tets.map tetFinset).map (fun s' => s'.image ι_V)
          = T_u.attach.map (fun x => (tetFinset (mkTet x)).image ι_V) := by
              change ((T_u.attach.map mkTet).map tetFinset).map (fun s' => s'.image ι_V) = _
              rw [List.map_map, List.map_map]
              rfl
        _ = T_u.attach.map (fun x => tetFinset x.1) := by
              refine List.map_congr_left fun x _ => hMkTet_image x
        _ = (T_u.attach.map Subtype.val).map tetFinset := by
              rw [List.map_map]
              rfl
        _ = T_u.map tetFinset := by
              rw [hAttachVal T_u]
    have hSub : List.Sublist (T_u.map tetFinset) (K₁.tets.map tetFinset) :=
      (List.filter_sublist).map tetFinset
    have hTu_nodup : (T_u.map tetFinset).Nodup := hTetsNodup.sublist hSub
    rw [← hMapEq] at hTu_nodup
    exact List.Nodup.of_map _ hTu_nodup

  have hSu_tets_nodup : S_u.tets.Nodup :=
    List.Nodup.of_map tetFinset hSu_nodup
  have hSu_tet_eq_of_finset : ∀ t₁' ∈ S_u.tets, ∀ t₂' ∈ S_u.tets,
      tetFinset t₁' = tetFinset t₂' → t₁' = t₂' :=
    fun t₁' ht₁' t₂' ht₂' hEq => List.inj_on_of_nodup_map hSu_nodup ht₁' ht₂' hEq

  have hSu_vert_cov : ∀ v' : Fin S_u.n, ∃ t' ∈ S_u.tets, v' ∈ tetFinset t' := by
    intro v'
    have hv'_mem : ι_V v' ∈ V_u := (eV.symm v').2
    rcases Finset.mem_insert.mp hv'_mem with hEqU | hInFilt
    · refine ⟨mkTet ⟨t_u0, ht_u0_Tu⟩,
        List.mem_map.mpr ⟨⟨t_u0, ht_u0_Tu⟩, List.mem_attach _ _, rfl⟩, ?_⟩
      refine (hMem_img_ι _ v').mp ?_
      rw [hMkTet_image, hEqU]
      exact hu_tu0
    · obtain ⟨_, t, ht_Tu, hv_t⟩ := Finset.mem_filter.mp hInFilt
      refine ⟨mkTet ⟨t, ht_Tu⟩,
        List.mem_map.mpr ⟨⟨t, ht_Tu⟩, List.mem_attach _ _, rfl⟩, ?_⟩
      refine (hMem_img_ι _ v').mp ?_
      rw [hMkTet_image]
      exact hv_t

  have hSu_det : ∀ t' ∈ S_u.tets,
      0 < det3Vec (S_u.pos t'.2.1 - S_u.pos t'.1)
        (S_u.pos t'.2.2.1 - S_u.pos t'.1) (S_u.pos t'.2.2.2 - S_u.pos t'.1) := by
    intro t' ht'
    rcases List.mem_map.mp ht' with ⟨x, _, rfl⟩
    have hx_filter := List.mem_filter.mp x.2
    have hx_mem : x.1 ∈ K₁.tets := hx_filter.1
    have hu_x : u ∈ tetFinset x.1 := by simpa only [decide_eq_true_eq] using hx_filter.2
    have h0 : S_u.pos (mkTet x).1 = K₁.starPos u x.1.1 := by
      change K₁.starPos u (ι_V (mkTet x).1) = _; simp [mkTet, hι_eV]
    have h1 : S_u.pos (mkTet x).2.1 = K₁.starPos u x.1.2.1 := by
      change K₁.starPos u (ι_V (mkTet x).2.1) = _; simp [mkTet, hι_eV]
    have h2 : S_u.pos (mkTet x).2.2.1 = K₁.starPos u x.1.2.2.1 := by
      change K₁.starPos u (ι_V (mkTet x).2.2.1) = _; simp [mkTet, hι_eV]
    have h3 : S_u.pos (mkTet x).2.2.2 = K₁.starPos u x.1.2.2.2 := by
      change K₁.starPos u (ι_V (mkTet x).2.2.2) = _; simp [mkTet, hι_eV]
    rw [h0, h1, h2, h3]
    exact (hStarPos u).1 x.1 hx_mem hu_x

  
  let push_u : (Fin S_u.n → ℝ) → (Fin K₁.n → ℝ) :=
    fun w' i => if hi : i ∈ V_u then w' (eV ⟨i, hi⟩) else 0
  let pull_u : (Fin K₁.n → ℝ) → (Fin S_u.n → ℝ) :=
    fun w v' => w (ι_V v')

  have hPush_ι : ∀ (w' : Fin S_u.n → ℝ) (v' : Fin S_u.n), push_u w' (ι_V v') = w' v' := by
    intro w' v'
    have hi : ι_V v' ∈ V_u := (eV.symm v').2
    dsimp [push_u]
    simp only [hi, ↓reduceDIte, heV_ι v']
  have hPull_push : ∀ w' : Fin S_u.n → ℝ, pull_u (push_u w') = w' := by
    intro w'
    funext v'
    exact hPush_ι w' v'
  have hPush_pull : ∀ w : Fin K₁.n → ℝ, (∀ i : Fin K₁.n, i ∉ V_u → w i = 0) →
      push_u (pull_u w) = w := by
    intro w hSupp
    funext i
    by_cases hi : i ∈ V_u
    · dsimp [push_u, pull_u]
      simp only [hi, ↓reduceDIte, hι_eV i hi]
    · dsimp [push_u]
      simp only [hi, ↓reduceDIte, hSupp i hi]

  have hSum_push : ∀ w' : Fin S_u.n → ℝ,
      (∑ i : Fin K₁.n, push_u w' i) = ∑ v' : Fin S_u.n, w' v' := by
    intro w'
    have hSubSum : (∑ i ∈ V_u, push_u w' i) = ∑ i : Fin K₁.n, push_u w' i := by
      refine Finset.sum_subset (Finset.subset_univ V_u) ?_
      intro i _ hi
      dsimp [push_u]
      simp only [hi, ↓reduceDIte]
    rw [← hSubSum, ← Finset.sum_coe_sort V_u (fun i => push_u w' i)]
    rw [← Equiv.sum_comp eV.symm (fun x : ↥V_u => push_u w' x.1)]
    refine Finset.sum_congr rfl fun v' _ => ?_
    exact hPush_ι w' v'

  have hGeom_push : ∀ w' : Fin S_u.n → ℝ,
      K₁.starGeom u (push_u w') = S_u.geomMap w' := by
    intro w'
    unfold ZHLoopMan3.starGeom CombMan3.geomMap
    have hSubSum : (∑ i ∈ V_u, (push_u w' i) • K₁.starPos u i) =
        ∑ i : Fin K₁.n, (push_u w' i) • K₁.starPos u i := by
      refine Finset.sum_subset (Finset.subset_univ V_u) ?_
      intro i _ hi
      dsimp [push_u]
      simp only [hi, ↓reduceDIte, zero_smul]
    rw [← hSubSum, ← Finset.sum_coe_sort V_u (fun i => (push_u w' i) • K₁.starPos u i)]
    rw [← Equiv.sum_comp eV.symm (fun x : ↥V_u => (push_u w' x.1) • K₁.starPos u x.1)]
    refine Finset.sum_congr rfl fun v' _ => ?_
    change (push_u w' (ι_V v')) • K₁.starPos u (ι_V v') = (w' v') • S_u.pos v'
    rw [hPush_ι w' v']

  have hPush_simplex : ∀ (s' : Finset (Fin S_u.n)) {w' : Fin S_u.n → ℝ},
      w' ∈ simplexCarrier S_u.n s' → push_u w' ∈ simplexCarrier K₁.n (s'.image ι_V) := by
    intro s' w' ⟨hNonneg, hSum1, hZero⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      dsimp [push_u]
      split_ifs with hi
      · exact hNonneg _
      · exact le_rfl
    · rw [hSum_push w']
      exact hSum1
    · intro i hi_not
      dsimp [push_u]
      split_ifs with hi
      · refine hZero (eV ⟨i, hi⟩) ?_
        intro hMem
        apply hi_not
        have := Finset.mem_image_of_mem ι_V hMem
        rwa [hι_eV i hi] at this
      · rfl

  have hPull_simplex : ∀ (s' : Finset (Fin S_u.n)) {w : Fin K₁.n → ℝ},
      w ∈ simplexCarrier K₁.n (s'.image ι_V) →
      pull_u w ∈ simplexCarrier S_u.n s' ∧ push_u (pull_u w) = w := by
    intro s' w ⟨hNonneg, hSum1, hZero⟩
    have hOutVu : ∀ i : Fin K₁.n, i ∉ V_u → w i = 0 := by
      intro i hi_not
      refine hZero i ?_
      intro hMem
      rcases Finset.mem_image.mp hMem with ⟨v', _, rfl⟩
      exact hi_not (eV.symm v').2
    have hPP : push_u (pull_u w) = w := hPush_pull w hOutVu
    refine ⟨⟨fun v' => hNonneg (ι_V v'), ?_, ?_⟩, hPP⟩
    · rw [← hSum_push (pull_u w), hPP]
      exact hSum1
    · intro v' hv'_not
      refine hZero (ι_V v') ?_
      rwa [hMem_img_ι]

  have hSimpImg : ∀ (s' : Finset (Fin S_u.n)),
      S_u.geomMap '' simplexCarrier S_u.n s' =
      K₁.starGeom u '' simplexCarrier K₁.n (s'.image ι_V) := by
    intro s'
    ext y
    constructor
    · rintro ⟨w', hw', rfl⟩
      exact ⟨push_u w', hPush_simplex s' hw', hGeom_push w'⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨hw', hPP⟩ := hPull_simplex s' hw
      refine ⟨pull_u w, hw', ?_⟩
      rw [← hGeom_push (pull_u w), hPP]

  have hPush_in_star : ∀ {w' : Fin S_u.n → ℝ},
      w' ∈ S_u.carrier → push_u w' ∈ K₁.closedStar u := by
    rintro w' ⟨t', ht', hw'⟩
    rcases List.mem_map.mp ht' with ⟨x, _, rfl⟩
    have hx_filter := List.mem_filter.mp x.2
    have hx_mem : x.1 ∈ K₁.tets := hx_filter.1
    have hu_x : u ∈ tetFinset x.1 := by simpa only [decide_eq_true_eq] using hx_filter.2
    have hw_push := hPush_simplex (tetFinset (mkTet x)) hw'
    rw [hMkTet_image] at hw_push
    exact ⟨x.1, hx_mem, hu_x, hw_push⟩

  have hSu_inj : ∀ v' : Fin S_u.n, Set.InjOn S_u.geomMap (S_u.closedStar v') := by
    intro v' w₁' ⟨t₁', ht₁', _, hw₁'⟩ w₂' ⟨t₂', ht₂', _, hw₂'⟩ hEq
    have h1 : push_u w₁' ∈ K₁.closedStar u := hPush_in_star ⟨t₁', ht₁', hw₁'⟩
    have h2 : push_u w₂' ∈ K₁.closedStar u := hPush_in_star ⟨t₂', ht₂', hw₂'⟩
    have hEqGeom : K₁.starGeom u (push_u w₁') = K₁.starGeom u (push_u w₂') := by
      rw [hGeom_push w₁', hGeom_push w₂', hEq]
    have hEqPush : push_u w₁' = push_u w₂' := (hStarPos u).2 h1 h2 hEqGeom
    calc w₁' = pull_u (push_u w₁') := (hPull_push w₁').symm
      _ = pull_u (push_u w₂') := congrArg pull_u hEqPush
      _ = w₂' := hPull_push w₂'

  have hStarImg : S_u.geomMap '' (S_u.closedStar u') =
      K₁.starGeom u '' (K₁.closedStar u) := by
    ext y
    constructor
    · rintro ⟨w', ⟨t', ht', _, hw'⟩, rfl⟩
      exact ⟨push_u w', hPush_in_star ⟨t', ht', hw'⟩, hGeom_push w'⟩
    · rintro ⟨w, ⟨t, ht_mem, hu_t, hw⟩, rfl⟩
      have ht_Tu : t ∈ T_u := List.mem_filter.mpr ⟨ht_mem, decide_eq_true hu_t⟩
      let t' := mkTet ⟨t, ht_Tu⟩
      have ht'_mem : t' ∈ S_u.tets :=
        List.mem_map.mpr ⟨⟨t, ht_Tu⟩, List.mem_attach _ _, rfl⟩
      have hu'_t' : u' ∈ tetFinset t' := (hSu_tet_card_and_apex t' ht'_mem).2
      rw [← hMkTet_image ⟨t, ht_Tu⟩] at hw
      obtain ⟨hw', hPP⟩ := hPull_simplex (tetFinset t') hw
      refine ⟨pull_u w, ⟨t', ht'_mem, hu'_t', hw'⟩, ?_⟩
      rw [← hGeom_push (pull_u w), hPP]

  have hOppImg : ∀ t₁ ∈ K₁.tets, u ∈ tetFinset t₁ →
      ∃ t₁' ∈ S_u.tets, u' ∈ tetFinset t₁' ∧
        S_u.geomMap '' simplexCarrier S_u.n (tetFinset t₁' \ {u'}) =
        K₁.starGeom u '' simplexCarrier K₁.n (tetFinset t₁ \ {u}) := by
    intro t₁ ht₁ hu₁
    have ht₁_Tu : t₁ ∈ T_u := List.mem_filter.mpr ⟨ht₁, decide_eq_true hu₁⟩
    let t₁' := mkTet ⟨t₁, ht₁_Tu⟩
    have ht₁'_mem : t₁' ∈ S_u.tets :=
      List.mem_map.mpr ⟨⟨t₁, ht₁_Tu⟩, List.mem_attach _ _, rfl⟩
    refine ⟨t₁', ht₁'_mem, (hSu_tet_card_and_apex t₁' ht₁'_mem).2, ?_⟩
    rw [hSimpImg (tetFinset t₁' \ {u'}), Finset.image_sdiff _ _ hInj_ι,
      hMkTet_image ⟨t₁, ht₁_Tu⟩, Finset.image_singleton, hι_u']

  have hSimpConv : ∀ s' : Finset (Fin S_u.n), Convex ℝ (simplexCarrier S_u.n s') := by
    intro s' w₁ ⟨hn₁, hs₁, hz₁⟩ w₂ ⟨hn₂, hs₂, hz₂⟩ a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hn₁ i)) (mul_nonneg hb (hn₂ i)), ?_, ?_⟩
    · calc ∑ i : Fin S_u.n, (a • w₁ + b • w₂) i
          = a * (∑ i : Fin S_u.n, w₁ i) + b * (∑ i : Fin S_u.n, w₂ i) := by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = a * 1 + b * 1 := by rw [hs₁, hs₂]
        _ = 1 := by linarith
    · intro i hi
      simp [hz₁ i hi, hz₂ i hi]

  have hSu_preconn : IsPreconnected S_u.carrier := by
    let c₀ : Fin S_u.n → ℝ := Pi.single u' (1 : ℝ)
    refine isPreconnected_of_forall c₀ ?_
    rintro y ⟨t', ht', hy⟩
    have hu'_t' : u' ∈ tetFinset t' := (hSu_tet_card_and_apex t' ht').2
    have hc₀ : c₀ ∈ simplexCarrier S_u.n (tetFinset t') := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        dsimp [c₀]
        by_cases h : i = u' <;> simp [h]
      · dsimp [c₀]
        simp
      · intro i hi
        have hne : i ≠ u' := fun hEq => hi (hEq ▸ hu'_t')
        dsimp [c₀]
        exact Pi.single_eq_of_ne hne 1
    exact ⟨simplexCarrier S_u.n (tetFinset t'),
      fun z hz => ⟨t', ht', hz⟩, hc₀, hy, (hSimpConv (tetFinset t')).isPreconnected⟩

  
  have hOppBdry : ∀ (f' : Finset (Fin S_u.n)), f'.card = 3 → u' ∉ f' →
      (∃ t₀' ∈ S_u.tets, f' ⊆ tetFinset t₀') → S_u.isBdryFace f' := by
    rintro f' hf'_card hu'_not ⟨t₀', ht₀'_mem, hf'_sub₀⟩
    refine ⟨hf'_card, ?_⟩
    let L := S_u.tets.filter (fun t' => decide (f' ⊆ tetFinset t'))
    have ht₀'_L : t₀' ∈ L := List.mem_filter.mpr ⟨ht₀'_mem, decide_eq_true hf'_sub₀⟩
    have hL_nodup : L.Nodup := hSu_tets_nodup.filter _
    have hCard_ins : (insert u' f').card = 4 := by
      rw [Finset.card_insert_of_notMem hu'_not, hf'_card]
    have hEq_t₀' : insert u' f' = tetFinset t₀' := by
      have hSub : insert u' f' ⊆ tetFinset t₀' :=
        Finset.insert_subset (hSu_tet_card_and_apex t₀' ht₀'_mem).2 hf'_sub₀
      exact Finset.eq_of_subset_of_card_le hSub
        (by rw [(hSu_tet_card_and_apex t₀' ht₀'_mem).1, hCard_ins])
    have hAllEq : ∀ t' ∈ L, t' = t₀' := by
      intro t' ht'_L
      have ht'_filter := List.mem_filter.mp ht'_L
      have ht'_mem : t' ∈ S_u.tets := ht'_filter.1
      have hf'_sub : f' ⊆ tetFinset t' := by simpa only [decide_eq_true_eq] using ht'_filter.2
      have hSub : insert u' f' ⊆ tetFinset t' :=
        Finset.insert_subset (hSu_tet_card_and_apex t' ht'_mem).2 hf'_sub
      have hEq_t' : insert u' f' = tetFinset t' :=
        Finset.eq_of_subset_of_card_le hSub
          (by rw [(hSu_tet_card_and_apex t' ht'_mem).1, hCard_ins])
      exact hSu_tet_eq_of_finset t' ht'_mem t₀' ht₀'_mem (hEq_t'.symm.trans hEq_t₀')
    change L.length = 1
    cases hL : L with
    | nil =>
      rw [hL] at ht₀'_L
      exact False.elim (List.not_mem_nil ht₀'_L)
    | cons a as =>
      rw [hL] at hL_nodup
      obtain ⟨ha_not_as, _⟩ := List.nodup_cons.mp hL_nodup
      have ha_eq : a = t₀' := hAllEq a (by rw [hL]; exact List.mem_cons_self)
      cases hAs : as with
      | nil => rfl
      | cons b bs =>
        have hb_eq : b = t₀' := hAllEq b (by rw [hL, hAs]; simp)
        exfalso
        exact ha_not_as (by rw [hAs, ha_eq, ← hb_eq]; exact List.mem_cons_self)

  have hSu_face_deg : ∀ f' : Finset (Fin S_u.n), f'.card = 3 → S_u.isSimplexOf f' →
      (S_u.tets.filter (fun t' => decide (f' ⊆ tetFinset t'))).length = 1 ∨
      (S_u.tets.filter (fun t' => decide (f' ⊆ tetFinset t'))).length = 2 := by
    rintro f' hf'_card ⟨hf'_ne, t₀', ht₀'_mem, hf'_sub⟩
    by_cases hu' : u' ∈ f'
    · rw [hApexFilterLen f' hu']
      rcases List.mem_map.mp ht₀'_mem with ⟨x, _, rfl⟩
      have hx_mem : x.1 ∈ K₁.tets := (List.mem_filter.mp x.2).1
      have hf_card : (f'.image ι_V).card = 3 := by
        rw [Finset.card_image_of_injective _ hInj_ι, hf'_card]
      have hf_simp : K₁.isSimplexOf (f'.image ι_V) :=
        ⟨hf'_ne.image ι_V, x.1, hx_mem,
          by rw [← hMkTet_image x]; exact Finset.image_subset_image hf'_sub⟩
      exact hFaceDeg (f'.image ι_V) hf_card hf_simp
    · exact Or.inl (hOppBdry f' hf'_card hu' ⟨t₀', ht₀'_mem, hf'_sub⟩).2

  have hBdryFace_sub_Vu : ∀ {f : Finset (Fin K₁.n)},
      (K₁.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 →
      u ∈ f → f ⊆ V_u := by
    intro f hLen1 hu_f
    have hPos : 0 < (K₁.tets.filter (fun t => decide (f ⊆ tetFinset t))).length := by omega
    obtain ⟨t, ht_filt⟩ := List.exists_mem_of_length_pos hPos
    have ht_pair := List.mem_filter.mp ht_filt
    have hf_sub : f ⊆ tetFinset t := by simpa only [decide_eq_true_eq] using ht_pair.2
    have ht_Tu : t ∈ T_u := List.mem_filter.mpr ⟨ht_pair.1, decide_eq_true (hf_sub hu_f)⟩
    intro w hw
    exact hTetVertMem ht_Tu (hf_sub hw)

  have hApexBdryFace_iff : ∀ (f' : Finset (Fin S_u.n)), u' ∈ f' →
      (S_u.isBdryFace f' ↔ K₁.isBdryFace (f'.image ι_V)) := by
    intro f' hu'
    unfold CombMan3.isBdryFace ZHLoopMan3.isBdryFace
    rw [Finset.card_image_of_injective _ hInj_ι, hApexFilterLen f' hu']

  have hApexVertBdry_iff :
      (∃ f' : Finset (Fin S_u.n), S_u.isBdryFace f' ∧ u' ∈ f') ↔
      (∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ u ∈ f) := by
    constructor
    · rintro ⟨f', hf'_bdry, hu'⟩
      refine ⟨f'.image ι_V, (hApexBdryFace_iff f' hu').mp hf'_bdry, ?_⟩
      rw [← hι_u']
      exact Finset.mem_image_of_mem ι_V hu'
    · rintro ⟨f, hf_bdry, hu_f⟩
      have hf_Vu : f ⊆ V_u := hBdryFace_sub_Vu hf_bdry.2 hu_f
      have hu'_pull : u' ∈ pullSet f := by
        simp [pullSet, hι_u', hu_f]
      refine ⟨pullSet f, ?_, hu'_pull⟩
      rw [hApexBdryFace_iff (pullSet f) hu'_pull, hPull_image hf_Vu]
      exact hf_bdry

  
  have hLiftGraphConn : ∀ (verts' : Finset (Fin S_u.n))
      (cells' : List (Finset (Fin S_u.n))),
      verts' = Finset.univ.filter (fun v' => ∃ c' ∈ cells', v' ∈ c') →
      let cells := cells'.map (fun c' => c'.image ι_V)
      let verts := Finset.univ.filter (fun w => ∃ c ∈ cells, w ∈ c)
      IsSimpleGraphConn verts cells →
      IsSimpleGraphConn verts' cells' := by
    intro verts' cells' hVerts' cells verts ⟨hNe, hConn⟩
    have hVerts_eq : verts = verts'.image ι_V := by
      ext w
      simp only [verts, cells, hVerts', Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_image, List.mem_map]
      constructor
      · rintro ⟨_, ⟨c', hc', rfl⟩, hw_c⟩
        rcases Finset.mem_image.mp hw_c with ⟨v', hv', rfl⟩
        exact ⟨v', ⟨c', hc', hv'⟩, rfl⟩
      · rintro ⟨v', ⟨c', hc', hv'⟩, rfl⟩
        exact ⟨c'.image ι_V, ⟨c', hc', rfl⟩, Finset.mem_image_of_mem ι_V hv'⟩
    refine ⟨?_, ?_⟩
    · rcases hNe with ⟨w, hw⟩
      rw [hVerts_eq] at hw
      rcases Finset.mem_image.mp hw with ⟨v', hv', _⟩
      exact ⟨v', hv'⟩
    · intro a' ha' b' hb'
      have ha : ι_V a' ∈ verts := by rw [hVerts_eq]; exact Finset.mem_image_of_mem ι_V ha'
      have hb : ι_V b' ∈ verts := by rw [hVerts_eq]; exact Finset.mem_image_of_mem ι_V hb'
      have hPath := hConn (ι_V a') ha (ι_V b') hb
      have hLiftAux : ∀ {x y : Fin K₁.n},
          Relation.ReflTransGen (fun p q => ∃ c ∈ cells, p ∈ c ∧ q ∈ c) x y →
          ∀ x' : Fin S_u.n, ι_V x' = x →
          ∃ y' : Fin S_u.n, ι_V y' = y ∧
            Relation.ReflTransGen (fun p' q' => ∃ c' ∈ cells', p' ∈ c' ∧ q' ∈ c') x' y' := by
        intro x y hRTG
        induction hRTG using Relation.ReflTransGen.head_induction_on with
        | refl =>
          intro x' hx'
          exact ⟨x', hx', Relation.ReflTransGen.refl⟩
        | head hStep _ ih =>
          intro x' hx'
          rcases hStep with ⟨c, hc_mem, hx_c, hz_c⟩
          rcases List.mem_map.mp hc_mem with ⟨c', hc'_mem, rfl⟩
          rw [← hx'] at hx_c
          have hx'_c' : x' ∈ c' := (hMem_img_ι c' x').mp hx_c
          rcases Finset.mem_image.mp hz_c with ⟨z', hz'_c', rfl⟩
          obtain ⟨y', hy'_eq, hRest⟩ := ih z' rfl
          exact ⟨y', hy'_eq, Relation.ReflTransGen.head ⟨c', hc'_mem, hx'_c', hz'_c'⟩ hRest⟩
      obtain ⟨b'', hb''_eq, hRTG'⟩ := hLiftAux hPath a' rfl
      have hb_eq : b'' = b' := hInj_ι hb''_eq
      rwa [hb_eq] at hRTG'

  
  have hSu_edge_lk : ∀ e' : Finset (Fin S_u.n), e'.card = 2 → S_u.isSimplexOf e' →
      let lkEdges' := (S_u.tets.filter (fun t' => decide (e' ⊆ tetFinset t'))).map
        (fun t' => tetFinset t' \ e')
      let lkVerts' := Finset.univ.filter (fun v' => ∃ s' ∈ lkEdges', v' ∈ s')
      IsSimpleGraphConn lkVerts' lkEdges' ∧
      ((∃ f' : Finset (Fin S_u.n), S_u.isBdryFace f' ∧ e' ⊆ f') →
        (lkVerts'.filter (fun v' => (lkEdges'.filter (fun s' => decide (v' ∈ s'))).length = 1)).card = 2 ∧
        ∀ v' ∈ lkVerts', (lkEdges'.filter (fun s' => decide (v' ∈ s'))).length = 1 ∨
          (lkEdges'.filter (fun s' => decide (v' ∈ s'))).length = 2) ∧
      ((¬ ∃ f' : Finset (Fin S_u.n), S_u.isBdryFace f' ∧ e' ⊆ f') →
        ∀ v' ∈ lkVerts', (lkEdges'.filter (fun s' => decide (v' ∈ s'))).length = 2) := by
    intro e' he'_card ⟨he'_ne, t₀', ht₀'_mem, he'_sub⟩ lkEdges' lkVerts'
    by_cases hu'_e : u' ∈ e'
    · 
      let e := e'.image ι_V
      have he_card : e.card = 2 := by
        rw [Finset.card_image_of_injective _ hInj_ι, he'_card]
      rcases List.mem_map.mp ht₀'_mem with ⟨x₀, _, h_t₀'_eq⟩
      have hx₀_mem : x₀.1 ∈ K₁.tets := (List.mem_filter.mp x₀.2).1
      have he_simp : K₁.isSimplexOf e := by
        refine ⟨he'_ne.image ι_V, x₀.1, hx₀_mem, ?_⟩
        rw [← hMkTet_image x₀, h_t₀'_eq]
        exact Finset.image_subset_image he'_sub
      let lkEdges := (K₁.tets.filter (fun t => decide (e ⊆ tetFinset t))).map
        (fun t => tetFinset t \ e)
      let lkVerts := Finset.univ.filter (fun w => ∃ s ∈ lkEdges, w ∈ s)
      have hEdgesMap : lkEdges'.map (fun s' => s'.image ι_V) = lkEdges :=
        hApexFilterSdiff e' hu'_e
      have hVertsEq : lkVerts = lkVerts'.image ι_V := by
        ext w
        simp only [lkVerts, lkVerts', ← hEdgesMap, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_image, List.mem_map]
        constructor
        · rintro ⟨_, ⟨s', hs', rfl⟩, hw_s⟩
          rcases Finset.mem_image.mp hw_s with ⟨v', hv', rfl⟩
          exact ⟨v', ⟨s', hs', hv'⟩, rfl⟩
        · rintro ⟨v', ⟨s', hs', hv'⟩, rfl⟩
          exact ⟨s'.image ι_V, ⟨s', hs', rfl⟩, Finset.mem_image_of_mem ι_V hv'⟩
      have hDegEq : ∀ v' : Fin S_u.n,
          (lkEdges'.filter (fun s' => decide (v' ∈ s'))).length =
          (lkEdges.filter (fun s => decide (ι_V v' ∈ s))).length := by
        intro v'
        calc (lkEdges'.filter (fun s' => decide (v' ∈ s'))).length
            = (lkEdges'.filter (fun s' => decide (ι_V v' ∈ s'.image ι_V))).length :=
                congrArg List.length (List.filter_congr fun s' _ => by simp [hMem_img_ι])
          _ = ((lkEdges'.map (fun s' => s'.image ι_V)).filter
                (fun s => decide (ι_V v' ∈ s))).length := by
                symm
                rw [List.filter_map, List.length_map]
                rfl
          _ = (lkEdges.filter (fun s => decide (ι_V v' ∈ s))).length := by
                rw [hEdgesMap]
      have hEdgeBdry_iff :
          (∃ f' : Finset (Fin S_u.n), S_u.isBdryFace f' ∧ e' ⊆ f') ↔
          (∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ e ⊆ f) := by
        constructor
        · rintro ⟨f', hf'_bdry, he'_f'⟩
          exact ⟨f'.image ι_V,
            (hApexBdryFace_iff f' (he'_f' hu'_e)).mp hf'_bdry,
            Finset.image_subset_image he'_f'⟩
        · rintro ⟨f, hf_bdry, he_f⟩
          have hu_e : u ∈ e := by rw [← hι_u']; exact Finset.mem_image_of_mem ι_V hu'_e
          have hf_Vu : f ⊆ V_u := hBdryFace_sub_Vu hf_bdry.2 (he_f hu_e)
          have hu'_pull : u' ∈ pullSet f := by simp [pullSet, hι_u', he_f hu_e]
          refine ⟨pullSet f, ?_, ?_⟩
          · rw [hApexBdryFace_iff (pullSet f) hu'_pull, hPull_image hf_Vu]
            exact hf_bdry
          · rw [← hSub_img_ι, hPull_image hf_Vu]
            exact he_f
      obtain ⟨hConnK, hBdryK, hIntK⟩ := hEdgeLk e he_card he_simp
      refine ⟨?_, ?_, ?_⟩
      · refine hLiftGraphConn lkVerts' lkEdges' rfl ?_
        simpa only [hEdgesMap] using hConnK
      · intro hHasBdry'
        obtain ⟨hCard2K, hDeg12K⟩ := hBdryK (hEdgeBdry_iff.mp hHasBdry')
        refine ⟨?_, ?_⟩
        · have hFiltImg :
              (lkVerts'.filter (fun v' =>
                (lkEdges'.filter (fun s' => decide (v' ∈ s'))).length = 1)).image ι_V =
              lkVerts.filter (fun w =>
                (lkEdges.filter (fun s => decide (w ∈ s))).length = 1) := by
            ext w
            rw [hVertsEq]
            simp only [Finset.mem_image, Finset.mem_filter]
            constructor
            · rintro ⟨v', ⟨hv', hlen⟩, rfl⟩
              exact ⟨⟨v', hv', rfl⟩, by rwa [← hDegEq v']⟩
            · rintro ⟨⟨v', hv', rfl⟩, hlen⟩
              exact ⟨v', ⟨hv', by rwa [hDegEq v']⟩, rfl⟩
          rw [← Finset.card_image_of_injective _ hInj_ι, hFiltImg]
          exact hCard2K
        · intro v' hv'
          rw [hDegEq v']
          refine hDeg12K (ι_V v') ?_
          change ι_V v' ∈ lkVerts
          rw [hVertsEq]
          exact Finset.mem_image_of_mem ι_V hv'
      · intro hNoBdry' v' hv'
        have hNoBdry : ¬ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ e ⊆ f :=
          fun h => hNoBdry' (hEdgeBdry_iff.mpr h)
        rw [hDegEq v']
        refine hIntK hNoBdry (ι_V v') ?_
        change ι_V v' ∈ lkVerts
        rw [hVertsEq]
        exact Finset.mem_image_of_mem ι_V hv'
    · 
      have ht₀'_props := hSu_tet_card_and_apex t₀' ht₀'_mem
      let f_opp' := tetFinset t₀' \ {u'}
      have hf_opp_card : f_opp'.card = 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr ht₀'_props.2),
          ht₀'_props.1, Finset.card_singleton]
      have hu'_not_opp : u' ∉ f_opp' := by simp [f_opp']
      have he'_sub_opp : e' ⊆ f_opp' := by
        intro z' hz'
        exact Finset.mem_sdiff.mpr ⟨he'_sub hz',
          Finset.notMem_singleton.mpr (fun hEq => hu'_e (hEq ▸ hz'))⟩
      have hf_opp_bdry : S_u.isBdryFace f_opp' :=
        hOppBdry f_opp' hf_opp_card hu'_not_opp ⟨t₀', ht₀'_mem, Finset.sdiff_subset⟩
      have hHasBdry' : ∃ f' : Finset (Fin S_u.n), S_u.isBdryFace f' ∧ e' ⊆ f' :=
        ⟨f_opp', hf_opp_bdry, he'_sub_opp⟩

      let L := S_u.tets.filter (fun t' => decide (e' ⊆ tetFinset t'))
      have hL_nodup : L.Nodup := hSu_tets_nodup.filter _
      have hL_eq_ins : L = S_u.tets.filter (fun t' => decide (insert u' e' ⊆ tetFinset t')) := by
        refine List.filter_congr fun t' ht' => ?_
        have hu'_t' := (hSu_tet_card_and_apex t' ht').2
        have hiff : (e' ⊆ tetFinset t') ↔ (insert u' e' ⊆ tetFinset t') :=
          ⟨Finset.insert_subset hu'_t', fun h => Finset.Subset.trans (Finset.subset_insert _ _) h⟩
        simp [hiff]
      have hIns_card : (insert u' e').card = 3 := by
        rw [Finset.card_insert_of_notMem hu'_e, he'_card]
      have hIns_simp : S_u.isSimplexOf (insert u' e') :=
        ⟨Finset.insert_nonempty u' e', t₀', ht₀'_mem,
          Finset.insert_subset ht₀'_props.2 he'_sub⟩
      have hL_len12 : L.length = 1 ∨ L.length = 2 := by
        rw [hL_eq_ins]
        exact hSu_face_deg (insert u' e') hIns_card hIns_simp

      have hPairOfMem : ∀ t' ∈ L, ∃ w' : Fin S_u.n,
          w' ≠ u' ∧ tetFinset t' \ e' = {u', w'} ∧ tetFinset t' = {u', w'} ∪ e' := by
        intro t' ht'_L
        have ht'_pair := List.mem_filter.mp ht'_L
        have ht'_mem : t' ∈ S_u.tets := ht'_pair.1
        have he'_t' : e' ⊆ tetFinset t' := by simpa only [decide_eq_true_eq] using ht'_pair.2
        have ht'_p := hSu_tet_card_and_apex t' ht'_mem
        let s' := tetFinset t' \ e'
        have hs'_card : s'.card = 2 := by
          rw [Finset.card_sdiff_of_subset he'_t', ht'_p.1, he'_card]
        have hu'_s' : u' ∈ s' :=
          Finset.mem_sdiff.mpr ⟨ht'_p.2, hu'_e⟩
        have hErase1 : (s'.erase u').card = 1 := by
          rw [Finset.card_erase_of_mem hu'_s', hs'_card]
        obtain ⟨w', hw'_eq⟩ := Finset.card_eq_one.mp hErase1
        have hw'_mem_erase : w' ∈ s'.erase u' := by rw [hw'_eq]; exact Finset.mem_singleton_self w'
        have hw'_ne : w' ≠ u' := Finset.ne_of_mem_erase hw'_mem_erase
        have hs'_eq : s' = {u', w'} := by
          calc s' = insert u' (s'.erase u') := (Finset.insert_erase hu'_s').symm
            _ = {u', w'} := by rw [hw'_eq]
        refine ⟨w', hw'_ne, hs'_eq, ?_⟩
        rw [← hs'_eq]
        exact (Finset.sdiff_union_of_subset he'_t').symm

      rcases hL_len12 with hLen1 | hLen2
      · obtain ⟨t₁', ht₁'_eq⟩ := List.length_eq_one_iff.mp hLen1
        have ht₁'_L : t₁' ∈ L := by rw [ht₁'_eq]; exact List.mem_singleton_self t₁'
        obtain ⟨w₁', hw₁'_ne, hs₁'_eq, _⟩ := hPairOfMem t₁' ht₁'_L
        have hLkEdges_eq : lkEdges' = [{u', w₁'}] := by
          change L.map (fun t' => tetFinset t' \ e') = _
          rw [ht₁'_eq, List.map_singleton, hs₁'_eq]
        have hLkVerts_eq : lkVerts' = {u', w₁'} := by
          ext z'
          simp [lkVerts', hLkEdges_eq]
        have hDeg_all : ∀ z' ∈ lkVerts',
            (lkEdges'.filter (fun s' => decide (z' ∈ s'))).length = 1 := by
          intro z' hz'
          rw [hLkVerts_eq] at hz'
          rw [hLkEdges_eq]
          simp [hz']
        refine ⟨?_, ?_, fun hNo => False.elim (hNo hHasBdry')⟩
        · refine ⟨⟨u', by rw [hLkVerts_eq]; simp⟩, ?_⟩
          intro a ha b hb
          rw [hLkVerts_eq] at ha hb
          exact Relation.ReflTransGen.single
            ⟨{u', w₁'}, by rw [hLkEdges_eq]; simp, ha, hb⟩
        · intro _
          refine ⟨?_, fun v' hv' => Or.inl (hDeg_all v' hv')⟩
          have hFiltEq : lkVerts'.filter
              (fun v' => (lkEdges'.filter (fun s' => decide (v' ∈ s'))).length = 1) =
              {u', w₁'} := by
            ext z'
            simp only [Finset.mem_filter]
            constructor
            · intro hz; rw [← hLkVerts_eq]; exact hz.1
            · intro hz
              have hz' : z' ∈ lkVerts' := by rwa [hLkVerts_eq]
              exact ⟨hz', hDeg_all z' hz'⟩
          rw [hFiltEq]
          exact Finset.card_pair hw₁'_ne.symm
      · rcases hL_shape : L with _ | ⟨t₁', _ | ⟨t₂', _ | ⟨t₃', _⟩⟩⟩
        · rw [hL_shape] at hLen2; simp at hLen2
        · rw [hL_shape] at hLen2; simp at hLen2
        · rw [hL_shape] at hL_nodup
          have ht₁₂_ne : t₁' ≠ t₂' := by
            intro hEq
            have := (List.nodup_cons.mp hL_nodup).1
            exact this (by simp [hEq])
          obtain ⟨w₁', hw₁'_ne, hs₁'_eq, htet₁_eq⟩ :=
            hPairOfMem t₁' (by rw [hL_shape]; simp)
          obtain ⟨w₂', hw₂'_ne, hs₂'_eq, htet₂_eq⟩ :=
            hPairOfMem t₂' (by rw [hL_shape]; simp)
          have hw₁₂_ne : w₁' ≠ w₂' := by
            intro hEqW
            apply ht₁₂_ne
            have ht₁_in_L : t₁' ∈ L := by rw [hL_shape]; simp
            have ht₂_in_L : t₂' ∈ L := by rw [hL_shape]; simp
            have ht₁_mem : t₁' ∈ S_u.tets := (List.mem_filter.mp ht₁_in_L).1
            have ht₂_mem : t₂' ∈ S_u.tets := (List.mem_filter.mp ht₂_in_L).1
            exact hSu_tet_eq_of_finset t₁' ht₁_mem t₂' ht₂_mem
              (by rw [htet₁_eq, htet₂_eq, hEqW])
          have hLkEdges_eq : lkEdges' = [{u', w₁'}, {u', w₂'}] := by
            change L.map (fun t' => tetFinset t' \ e') = _
            rw [hL_shape, List.map_cons, List.map_singleton, hs₁'_eq, hs₂'_eq]
          have hLkVerts_mem : ∀ z' : Fin S_u.n,
              z' ∈ lkVerts' ↔ (z' = u' ∨ z' = w₁' ∨ z' = w₂') := by
            intro z'
            constructor
            · intro hz'
              simp only [lkVerts', Finset.mem_filter, Finset.mem_univ, true_and] at hz'
              rw [hLkEdges_eq] at hz'
              rcases hz' with ⟨s', hs', hz_s'⟩
              rcases List.mem_cons.mp hs' with rfl | hs'
              · rcases Finset.mem_insert.mp hz_s' with rfl | hz_s'
                · exact Or.inl rfl
                · exact Or.inr (Or.inl (Finset.mem_singleton.mp hz_s'))
              · rw [List.mem_singleton.mp hs'] at hz_s'
                rcases Finset.mem_insert.mp hz_s' with rfl | hz_s'
                · exact Or.inl rfl
                · exact Or.inr (Or.inr (Finset.mem_singleton.mp hz_s'))
            · intro hz'
              simp only [lkVerts', Finset.mem_filter, Finset.mem_univ, true_and]
              rw [hLkEdges_eq]
              rcases hz' with hzu | hzw₁ | hzw₂
              · rw [hzu]; exact ⟨{u', w₁'}, by simp, by simp⟩
              · rw [hzw₁]; exact ⟨{u', w₁'}, by simp, by simp⟩
              · rw [hzw₂]; exact ⟨{u', w₂'}, by simp, by simp⟩
          have hDeg_u' : (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 2 := by
            rw [hLkEdges_eq]; simp
          have hDeg_w₁' : (lkEdges'.filter (fun s' => decide (w₁' ∈ s'))).length = 1 := by
            rw [hLkEdges_eq]
            have h1 : w₁' ∈ ({u', w₁'} : Finset (Fin S_u.n)) := by simp
            have h2 : w₁' ∉ ({u', w₂'} : Finset (Fin S_u.n)) := by
              simp [hw₁'_ne, hw₁₂_ne]
            simp [h1, h2]
          have hDeg_w₂' : (lkEdges'.filter (fun s' => decide (w₂' ∈ s'))).length = 1 := by
            rw [hLkEdges_eq]
            have h1 : w₂' ∉ ({u', w₁'} : Finset (Fin S_u.n)) := by
              simp [hw₂'_ne, hw₁₂_ne.symm]
            have h2 : w₂' ∈ ({u', w₂'} : Finset (Fin S_u.n)) := by simp
            simp [h1, h2]
          refine ⟨?_, ?_, fun hNo => False.elim (hNo hHasBdry')⟩
          · refine ⟨⟨u', (hLkVerts_mem u').mpr (Or.inl rfl)⟩, ?_⟩
            have hToU : ∀ z' ∈ lkVerts',
                Relation.ReflTransGen (fun a b => ∃ c ∈ lkEdges', a ∈ c ∧ b ∈ c) z' u' ∧
                Relation.ReflTransGen (fun a b => ∃ c ∈ lkEdges', a ∈ c ∧ b ∈ c) u' z' := by
              intro z' hz'
              have he₁_mem : ({u', w₁'} : Finset (Fin S_u.n)) ∈ lkEdges' := by
                rw [hLkEdges_eq]; simp
              have he₂_mem : ({u', w₂'} : Finset (Fin S_u.n)) ∈ lkEdges' := by
                rw [hLkEdges_eq]; simp
              rcases (hLkVerts_mem z').mp hz' with hzu | hzw₁ | hzw₂
              · rw [hzu]
                exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
              · rw [hzw₁]
                exact ⟨Relation.ReflTransGen.single ⟨{u', w₁'}, he₁_mem, by simp, by simp⟩,
                  Relation.ReflTransGen.single ⟨{u', w₁'}, he₁_mem, by simp, by simp⟩⟩
              · rw [hzw₂]
                exact ⟨Relation.ReflTransGen.single ⟨{u', w₂'}, he₂_mem, by simp, by simp⟩,
                  Relation.ReflTransGen.single ⟨{u', w₂'}, he₂_mem, by simp, by simp⟩⟩
            intro a ha b hb
            exact Relation.ReflTransGen.trans (hToU a ha).1 (hToU b hb).2
          · intro _
            refine ⟨?_, ?_⟩
            · have hFiltEq : lkVerts'.filter
                  (fun v' => (lkEdges'.filter (fun s' => decide (v' ∈ s'))).length = 1) =
                  {w₁', w₂'} := by
                ext z'
                simp only [Finset.mem_filter, hLkVerts_mem, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨ rfl | rfl | rfl, hlen⟩
                  · rw [hDeg_u'] at hlen; omega
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                · rintro (rfl | rfl)
                  · exact ⟨Or.inr (Or.inl rfl), hDeg_w₁'⟩
                  · exact ⟨Or.inr (Or.inr rfl), hDeg_w₂'⟩
              rw [hFiltEq]
              exact Finset.card_pair hw₁₂_ne
            · intro v' hv'
              rcases (hLkVerts_mem v').mp hv' with rfl | rfl | rfl
              · rw [hDeg_u']; exact Or.inr rfl
              · rw [hDeg_w₁']; exact Or.inl rfl
              · rw [hDeg_w₂']; exact Or.inl rfl
        · rw [hL_shape] at hLen2; simp at hLen2

  
  have hSu_vert_lk : ∀ v' : Fin S_u.n,
      let lkTris' := (S_u.tets.filter (fun t' => decide (v' ∈ tetFinset t'))).map
        (fun t' => tetFinset t' \ {v'})
      let lkEdgesSet' := (Finset.univ : Finset (Finset (Fin S_u.n))).filter
        (fun s' => s'.card = 2 ∧ ∃ f' ∈ lkTris', s' ⊆ f')
      let lkVerts' := Finset.univ.filter (fun z' => ∃ f' ∈ lkTris', z' ∈ f')
      IsSimpleGraphConn lkVerts' lkTris' ∧
      ((∃ f' : Finset (Fin S_u.n), S_u.isBdryFace f' ∧ v' ∈ f') →
        (lkVerts'.card : ℤ) - (lkEdgesSet'.card : ℤ) + (lkTris'.length : ℤ) = 1) ∧
      ((¬ ∃ f' : Finset (Fin S_u.n), S_u.isBdryFace f' ∧ v' ∈ f') →
        (lkVerts'.card : ℤ) - (lkEdgesSet'.card : ℤ) + (lkTris'.length : ℤ) = 2) := by
    intro v' lkTris' lkEdgesSet' lkVerts'
    by_cases hv'_eq : v' = u'
    · 
      subst hv'_eq
      have hTrisMap : lkTris'.map (fun f' => f'.image ι_V) = lkTris := by
        have hFiltEq : S_u.tets.filter (fun t' => decide (u' ∈ tetFinset t')) =
            S_u.tets.filter (fun t' => decide (({u'} : Finset (Fin S_u.n)) ⊆ tetFinset t')) := by
          refine List.filter_congr fun t' _ => ?_
          simp
        have hFiltK : K₁.tets.filter (fun t => decide (u ∈ tetFinset t)) =
            K₁.tets.filter (fun t => decide (({u'} : Finset (Fin S_u.n)).image ι_V ⊆ tetFinset t)) := by
          refine List.filter_congr fun t _ => ?_
          simp [hι_u']
        dsimp only [lkTris', lkTris]
        rw [hFiltEq, hApexFilterSdiff {u'} (Finset.mem_singleton_self u'), ← hFiltK]
        simp only [Finset.image_singleton, hι_u']
      have hTrisLen : lkTris'.length = lkTris.length := by
        have h1 := congrArg List.length hTrisMap
        rwa [List.length_map] at h1
      have hVertsImg : lkVerts'.image ι_V = lkVerts := by
        ext w
        simp only [lkVerts, lkVerts', ← hTrisMap, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_image, List.mem_map]
        constructor
        · rintro ⟨v'', ⟨f', hf', hv''⟩, rfl⟩
          exact ⟨f'.image ι_V, ⟨f', hf', rfl⟩, Finset.mem_image_of_mem ι_V hv''⟩
        · rintro ⟨_, ⟨f', hf', rfl⟩, hw_f⟩
          rcases Finset.mem_image.mp hw_f with ⟨v'', hv'', rfl⟩
          exact ⟨v'', ⟨f', hf', hv''⟩, rfl⟩
      have hVertsCard : lkVerts'.card = lkVerts.card := by
        rw [← hVertsImg, Finset.card_image_of_injective _ hInj_ι]
      let lkEdgesSet := (Finset.univ : Finset (Finset (Fin K₁.n))).filter
        (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
      have hEdgesImg : lkEdgesSet'.image (fun s' => s'.image ι_V) = lkEdgesSet := by
        ext s
        simp only [lkEdgesSet', lkEdgesSet, ← hTrisMap, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, List.mem_map]
        constructor
        · rintro ⟨s', ⟨hs'_card, f', hf', hs'_f'⟩, rfl⟩
          exact ⟨by rw [Finset.card_image_of_injective _ hInj_ι, hs'_card],
            f'.image ι_V, ⟨f', hf', rfl⟩, Finset.image_subset_image hs'_f'⟩
        · rintro ⟨hs_card, _, ⟨f', hf', rfl⟩, hs_f⟩
          have hs_Vu : s ⊆ V_u := by
            intro w hw
            rcases Finset.mem_image.mp (hs_f hw) with ⟨z', _, rfl⟩
            exact (eV.symm z').2
          refine ⟨pullSet s, ⟨?_, f', hf', ?_⟩, hPull_image hs_Vu⟩
          · rw [← Finset.card_image_of_injective _ hInj_ι, hPull_image hs_Vu, hs_card]
          · rw [← hSub_img_ι, hPull_image hs_Vu]
            exact hs_f
      have hEdgesCard : lkEdgesSet'.card = lkEdgesSet.card := by
        rw [← hEdgesImg, Finset.card_image_of_injective _ hImg_inj]
      obtain ⟨hConnK, hBdryChiK, hIntChiK⟩ := hVertLk u
      refine ⟨?_, ?_, ?_⟩
      · refine hLiftGraphConn lkVerts' lkTris' rfl ?_
        simpa only [hTrisMap] using hConnK
      · intro hHasBdry'
        rw [hVertsCard, hEdgesCard, hTrisLen]
        exact hBdryChiK (hApexVertBdry_iff.mp hHasBdry')
      · intro hNoBdry'
        rw [hVertsCard, hEdgesCard, hTrisLen]
        exact hIntChiK (fun h => hNoBdry' (hApexVertBdry_iff.mpr h))
    · 
      obtain ⟨t₀', ht₀'_mem, hv'_t₀'⟩ := hSu_vert_cov v'
      have ht₀'_p := hSu_tet_card_and_apex t₀' ht₀'_mem
      let f_opp' := tetFinset t₀' \ {u'}
      have hf_opp_card : f_opp'.card = 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr ht₀'_p.2),
          ht₀'_p.1, Finset.card_singleton]
      have hv'_opp : v' ∈ f_opp' :=
        Finset.mem_sdiff.mpr ⟨hv'_t₀', Finset.notMem_singleton.mpr hv'_eq⟩
      have hf_opp_bdry : S_u.isBdryFace f_opp' :=
        hOppBdry f_opp' hf_opp_card (by simp [f_opp']) ⟨t₀', ht₀'_mem, Finset.sdiff_subset⟩
      have hHasBdry' : ∃ f' : Finset (Fin S_u.n), S_u.isBdryFace f' ∧ v' ∈ f' :=
        ⟨f_opp', hf_opp_bdry, hv'_opp⟩

      let T_v := S_u.tets.filter (fun t' => decide (v' ∈ tetFinset t'))
      have ht₀'_Tv : t₀' ∈ T_v := List.mem_filter.mpr ⟨ht₀'_mem, decide_eq_true hv'_t₀'⟩
      have hTv_nodup : T_v.Nodup := hSu_tets_nodup.filter _
      let s_of : (Fin S_u.n × Fin S_u.n × Fin S_u.n × Fin S_u.n) → Finset (Fin S_u.n) :=
        fun t' => tetFinset t' \ {u', v'}
      have hSof_props : ∀ t' ∈ T_v,
          (s_of t').card = 2 ∧ u' ∉ s_of t' ∧ v' ∉ s_of t' ∧
          tetFinset t' \ {v'} = insert u' (s_of t') ∧
          tetFinset t' = s_of t' ∪ {u', v'} := by
        intro t' ht'_Tv
        have ht'_pair := List.mem_filter.mp ht'_Tv
        have ht'_mem : t' ∈ S_u.tets := ht'_pair.1
        have hv'_t' : v' ∈ tetFinset t' := by simpa only [decide_eq_true_eq] using ht'_pair.2
        have ht'_p := hSu_tet_card_and_apex t' ht'_mem
        have hSub_uv : ({u', v'} : Finset (Fin S_u.n)) ⊆ tetFinset t' := by
          intro z' hz'
          rcases Finset.mem_insert.mp hz' with rfl | hz'
          · exact ht'_p.2
          · rw [Finset.mem_singleton.mp hz']; exact hv'_t'
        have hCard_uv : ({u', v'} : Finset (Fin S_u.n)).card = 2 :=
          Finset.card_pair (Ne.symm hv'_eq)
        refine ⟨?_, by simp [s_of], by simp [s_of], ?_, ?_⟩
        · dsimp [s_of]
          rw [Finset.card_sdiff_of_subset hSub_uv, ht'_p.1, hCard_uv]
        · ext z'
          simp only [s_of, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]
          constructor
          · rintro ⟨hz'_tet, hz'_ne_v⟩
            by_cases hz'_u : z' = u'
            · exact Or.inl hz'_u
            · exact Or.inr ⟨hz'_tet, not_or.mpr ⟨hz'_u, hz'_ne_v⟩⟩
          · rintro (rfl | ⟨hz'_tet, hz'_not⟩)
            · exact ⟨ht'_p.2, Ne.symm hv'_eq⟩
            · exact ⟨hz'_tet, (not_or.mp hz'_not).2⟩
        · dsimp [s_of]
          exact (Finset.sdiff_union_of_subset hSub_uv).symm

      let L_list : List (Finset (Fin S_u.n)) := T_v.map s_of
      let L_E : Finset (Finset (Fin S_u.n)) := L_list.toFinset
      have hL_list_nodup : L_list.Nodup := by
        refine (List.nodup_map_iff_inj_on hTv_nodup).mpr ?_
        intro t₁' ht₁' t₂' ht₂' hEqS
        have ht₁_mem : t₁' ∈ S_u.tets := (List.mem_filter.mp ht₁').1
        have ht₂_mem : t₂' ∈ S_u.tets := (List.mem_filter.mp ht₂').1
        have hEqTet : tetFinset t₁' = tetFinset t₂' := by
          rw [(hSof_props t₁' ht₁').2.2.2.2, (hSof_props t₂' ht₂').2.2.2.2, hEqS]
        exact hSu_tet_eq_of_finset t₁' ht₁_mem t₂' ht₂_mem hEqTet
      have hLE_card : L_E.card = lkTris'.length := by
        dsimp [L_E, L_list, lkTris', T_v]
        rw [List.toFinset_card_of_nodup hL_list_nodup, List.length_map, List.length_map]

      have hLE_props : ∀ s' ∈ L_E, s'.card = 2 ∧ u' ∉ s' ∧ insert u' s' ∈ lkTris' := by
        intro s' hs'
        rcases List.mem_map.mp (List.mem_toFinset.mp hs') with ⟨t', ht'_Tv, rfl⟩
        obtain ⟨hc2, hu_n, _, hIns, _⟩ := hSof_props t' ht'_Tv
        refine ⟨hc2, hu_n, ?_⟩
        dsimp [lkTris', T_v]
        exact List.mem_map.mpr ⟨t', ht'_Tv, hIns⟩

      have hLkTris_iff : ∀ f' : Finset (Fin S_u.n),
          f' ∈ lkTris' ↔ ∃ s' ∈ L_E, f' = insert u' s' := by
        intro f'
        constructor
        · intro hf'
          dsimp [lkTris', T_v] at hf'
          rcases List.mem_map.mp hf' with ⟨t', ht'_Tv, rfl⟩
          refine ⟨s_of t', ?_, (hSof_props t' ht'_Tv).2.2.2.1⟩
          exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨t', ht'_Tv, rfl⟩)
        · rintro ⟨s', hs', rfl⟩
          exact (hLE_props s' hs').2.2

      have hs₀_LE : s_of t₀' ∈ L_E :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨t₀', ht₀'_Tv, rfl⟩)
      let L_V : Finset (Fin S_u.n) :=
        Finset.univ.filter (fun z' => ∃ s' ∈ L_E, z' ∈ s')
      have hu'_not_LV : u' ∉ L_V := by
        simp only [L_V, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
        intro s' hs'
        exact (hLE_props s' hs').2.1
      have hLkVerts_eq : lkVerts' = insert u' L_V := by
        ext z'
        simp only [lkVerts', L_V, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨f', hf', hz'⟩
          obtain ⟨s', hs', rfl⟩ := (hLkTris_iff f').mp hf'
          rcases Finset.mem_insert.mp hz' with rfl | hz'_s
          · exact Or.inl rfl
          · exact Or.inr ⟨s', hs', hz'_s⟩
        · rintro (rfl | ⟨s', hs', hz'_s⟩)
          · exact ⟨insert u' (s_of t₀'), (hLE_props _ hs₀_LE).2.2, Finset.mem_insert_self _ _⟩
          · exact ⟨insert u' s', (hLE_props s' hs').2.2, Finset.mem_insert_of_mem hz'_s⟩
      have hLkVerts_card : lkVerts'.card = L_V.card + 1 := by
        rw [hLkVerts_eq, Finset.card_insert_of_notMem hu'_not_LV]

      have hEdges_with_u : lkEdgesSet'.filter (fun e'' => u' ∈ e'') =
          L_V.image (fun z' => ({u', z'} : Finset (Fin S_u.n))) := by
        ext e''
        simp only [lkEdgesSet', L_V, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨⟨he_card, f', hf', he_sub⟩, hu_e⟩
          obtain ⟨s', hs', rfl⟩ := (hLkTris_iff f').mp hf'
          have hErase1 : (e''.erase u').card = 1 := by
            rw [Finset.card_erase_of_mem hu_e, he_card]
          obtain ⟨z', hz'_eq⟩ := Finset.card_eq_one.mp hErase1
          have hz'_mem_erase : z' ∈ e''.erase u' := by
            rw [hz'_eq]; exact Finset.mem_singleton_self z'
          have hz'_ne : z' ≠ u' := Finset.ne_of_mem_erase hz'_mem_erase
          have hz'_in_ins : z' ∈ insert u' s' := he_sub (Finset.mem_of_mem_erase hz'_mem_erase)
          have hz'_in_s : z' ∈ s' := by
            rcases Finset.mem_insert.mp hz'_in_ins with rfl | hz'_s
            · exact False.elim (hz'_ne rfl)
            · exact hz'_s
          refine ⟨z', ⟨s', hs', hz'_in_s⟩, ?_⟩
          calc ({u', z'} : Finset (Fin S_u.n))
              = insert u' (e''.erase u') := by rw [hz'_eq]
            _ = e'' := Finset.insert_erase hu_e
        · rintro ⟨z', ⟨s', hs', hz'_s⟩, rfl⟩
          have hz'_ne : z' ≠ u' := fun hEq => (hLE_props s' hs').2.1 (hEq ▸ hz'_s)
          refine ⟨⟨Finset.card_pair hz'_ne.symm, insert u' s', (hLE_props s' hs').2.2, ?_⟩,
            Finset.mem_insert_self _ _⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx_s
          · exact Finset.mem_insert_self _ _
          · rw [Finset.mem_singleton.mp hx_s]; exact Finset.mem_insert_of_mem hz'_s

      have hPairInj : Function.Injective (fun z' : Fin S_u.n => ({u', z'} : Finset (Fin S_u.n))) := by
        intro z₁ z₂ hEq
        change ({u', z₁} : Finset (Fin S_u.n)) = {u', z₂} at hEq
        by_cases h1 : z₁ = u'
        · rw [h1] at hEq ⊢
          have hz₂ : z₂ ∈ ({u', u'} : Finset (Fin S_u.n)) := by rw [hEq]; simp
          have hz₂_eq : z₂ = u' := by simpa using hz₂
          exact hz₂_eq.symm
        · have hz₁ : z₁ ∈ ({u', z₂} : Finset (Fin S_u.n)) := by rw [← hEq]; simp
          rcases Finset.mem_insert.mp hz₁ with rfl | hz₁_eq
          · exact False.elim (h1 rfl)
          · exact Finset.mem_singleton.mp hz₁_eq

      have hEdges_without_u : lkEdgesSet'.filter (fun e'' => u' ∉ e'') = L_E := by
        ext e''
        simp only [lkEdgesSet', Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨he_card, f', hf', he_sub⟩, hu_not_e⟩
          obtain ⟨s', hs', rfl⟩ := (hLkTris_iff f').mp hf'
          have he_sub_s : e'' ⊆ s' := by
            intro z' hz'
            rcases Finset.mem_insert.mp (he_sub hz') with rfl | hz'_s
            · exact False.elim (hu_not_e hz')
            · exact hz'_s
          have he_eq_s : e'' = s' :=
            Finset.eq_of_subset_of_card_le he_sub_s
              (by rw [(hLE_props s' hs').1, he_card])
          rwa [he_eq_s]
        · intro hs'
          obtain ⟨hc2, hu_n, hIns⟩ := hLE_props e'' hs'
          exact ⟨⟨hc2, insert u' e'', hIns, Finset.subset_insert _ _⟩, hu_n⟩

      have hLkEdges_card : lkEdgesSet'.card = L_V.card + lkTris'.length := by
        have hSplit := Finset.card_filter_add_card_filter_not
          (s := lkEdgesSet') (fun e'' : Finset (Fin S_u.n) => u' ∈ e'')
        rw [← hSplit, hEdges_with_u, Finset.card_image_of_injective _ hPairInj,
          hEdges_without_u, hLE_card]

      refine ⟨?_, ?_, fun hNo => False.elim (hNo hHasBdry')⟩
      · refine ⟨⟨u', by rw [hLkVerts_eq]; exact Finset.mem_insert_self _ _⟩, ?_⟩
        have hToU : ∀ z' ∈ lkVerts',
            Relation.ReflTransGen (fun a b => ∃ f' ∈ lkTris', a ∈ f' ∧ b ∈ f') z' u' ∧
            Relation.ReflTransGen (fun a b => ∃ f' ∈ lkTris', a ∈ f' ∧ b ∈ f') u' z' := by
          intro z' hz'
          rw [hLkVerts_eq] at hz'
          rcases Finset.mem_insert.mp hz' with rfl | hz'_LV
          · exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
          · simp only [L_V, Finset.mem_filter, Finset.mem_univ, true_and] at hz'_LV
            obtain ⟨s', hs', hz'_s⟩ := hz'_LV
            exact ⟨Relation.ReflTransGen.single ⟨insert u' s', (hLE_props s' hs').2.2,
                Finset.mem_insert_of_mem hz'_s, Finset.mem_insert_self _ _⟩,
              Relation.ReflTransGen.single ⟨insert u' s', (hLE_props s' hs').2.2,
                Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hz'_s⟩⟩
        intro a ha b hb
        exact Relation.ReflTransGen.trans (hToU a ha).1 (hToU b hb).2
      · intro _
        rw [hLkVerts_card, hLkEdges_card]
        omega

  
  have hValid_Su : IsValidCombMan3 Set.univ S_u :=
    ⟨hSu_tets_ne, hSu_nodup, hSu_vert_cov, hSu_det, hSu_inj,
     hSu_face_deg, hSu_edge_lk, hSu_vert_lk, hSu_preconn,
     Set.mapsTo_univ _ _, by rintro f ⟨⟩⟩

  obtain ⟨_, ρ, hρ_pos, hDisj_Su, hInt_Su, hBdry_Su⟩ :=
    comb_man3_vertex_link_cube_slice_and_bdry_cycle Set.univ S_u hValid_Su u'

  refine ⟨ρ, hρ_pos, ?_, ?_, ?_⟩
  · 
    intro t₁ ht₁ hu₁
    obtain ⟨t₁', ht₁'_mem, hu'_t₁', hImgEq⟩ := hOppImg t₁ ht₁ hu₁
    have hD := hDisj_Su t₁' ht₁'_mem hu'_t₁'
    rwa [hPos_u', hImgEq] at hD
  · 
    intro hNotBdry
    have hNotBdry' : ¬ ∃ f' : Finset (Fin S_u.n), S_u.isBdryFace f' ∧ u' ∈ f' :=
      fun h => hNotBdry (hApexVertBdry_iff.mp h)
    have hSub := hInt_Su hNotBdry'
    rwa [hPos_u', hStarImg] at hSub
  · 
    intro hHasBdry bdryLkEdgesSet bdryLkVerts
    let bdryLkEdgesSet' := (Finset.univ : Finset (Finset (Fin S_u.n))).filter
      (fun e'' => e''.card = 2 ∧ u' ∉ e'' ∧
        ((e'' ∪ {u'}).card = 3 ∧
          (S_u.tets.filter (fun t' => decide (e'' ∪ {u'} ⊆ tetFinset t'))).length = 1))
    let bdryLkVerts' := Finset.univ.filter (fun w' => ∃ e'' ∈ bdryLkEdgesSet', w' ∈ e'')
    obtain ⟨hNe', hConn', hDeg2', q_out, i₀, hCube, hMax, hStrict, hOut⟩ :=
      hBdry_Su (hApexVertBdry_iff.mpr hHasBdry)

    have hBdryEdgesImg : bdryLkEdgesSet = bdryLkEdgesSet'.image (fun e'' => e''.image ι_V) := by
      ext e'
      simp only [bdryLkEdgesSet, bdryLkEdgesSet', Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_image]
      constructor
      · rintro ⟨he'_card, hu_not_e', heu_card, hLen1⟩
        have heu_Vu : e' ∪ {u} ⊆ V_u :=
          hBdryFace_sub_Vu hLen1 (Finset.mem_union_right _ (Finset.mem_singleton_self u))
        have he'_Vu : e' ⊆ V_u :=
          Finset.Subset.trans Finset.subset_union_left heu_Vu
        have hImgPull : (pullSet e').image ι_V = e' := hPull_image he'_Vu
        have hUnionImg : (pullSet e' ∪ {u'}).image ι_V = e' ∪ {u} := by
          rw [Finset.image_union, hImgPull, Finset.image_singleton, hι_u']
        refine ⟨pullSet e', ⟨?_, ?_, ?_, ?_⟩, hImgPull⟩
        · rw [← Finset.card_image_of_injective _ hInj_ι, hImgPull, he'_card]
        · intro hu'_in
          have := Finset.mem_image_of_mem ι_V hu'_in
          rw [hImgPull, hι_u'] at this
          exact hu_not_e' this
        · rw [← Finset.card_image_of_injective _ hInj_ι, hUnionImg, heu_card]
        · rw [hApexFilterLen (pullSet e' ∪ {u'})
              (Finset.mem_union_right _ (Finset.mem_singleton_self u')),
            hUnionImg]
          exact hLen1
      · rintro ⟨e'', ⟨he''_card, hu'_not, heu_card', hLen1'⟩, rfl⟩
        have hUnionImg : (e'' ∪ {u'}).image ι_V = e''.image ι_V ∪ {u} := by
          rw [Finset.image_union, Finset.image_singleton, hι_u']
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [Finset.card_image_of_injective _ hInj_ι, he''_card]
        · rw [← hι_u', hMem_img_ι]
          exact hu'_not
        · rw [← hUnionImg, Finset.card_image_of_injective _ hInj_ι, heu_card']
        · rw [← hUnionImg, ← hApexFilterLen (e'' ∪ {u'})
              (Finset.mem_union_right _ (Finset.mem_singleton_self u'))]
          exact hLen1'

    have hBdryVertsImg : bdryLkVerts = bdryLkVerts'.image ι_V := by
      ext w
      simp only [bdryLkVerts, bdryLkVerts', hBdryEdgesImg, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨e'', he'', rfl⟩, hw_e⟩
        rcases Finset.mem_image.mp hw_e with ⟨w', hw', rfl⟩
        exact ⟨w', ⟨e'', he'', hw'⟩, rfl⟩
      · rintro ⟨w', ⟨e'', he'', hw'⟩, rfl⟩
        exact ⟨e''.image ι_V, ⟨e'', he'', rfl⟩, Finset.mem_image_of_mem ι_V hw'⟩

    refine ⟨?_, ?_, ?_, q_out, i₀, ?_, ?_, ?_, ?_⟩
    · rw [hBdryVertsImg]
      exact hNe'.image ι_V
    · intro w₁ hw₁ w₂ hw₂
      rw [hBdryVertsImg] at hw₁ hw₂
      rcases Finset.mem_image.mp hw₁ with ⟨w₁', hw₁', rfl⟩
      rcases Finset.mem_image.mp hw₂ with ⟨w₂', hw₂', rfl⟩
      refine @Relation.ReflTransGen.lift _ _ _ _ ι_V ?_ w₁' w₂' (hConn' w₁' hw₁' w₂' hw₂')
      rintro a' b' ⟨e'', he'', ha', hb'⟩
      refine ⟨e''.image ι_V, ?_, Finset.mem_image_of_mem ι_V ha', Finset.mem_image_of_mem ι_V hb'⟩
      rw [hBdryEdgesImg]
      exact Finset.mem_image_of_mem _ he''
    · intro w hw
      rw [hBdryVertsImg] at hw
      rcases Finset.mem_image.mp hw with ⟨w', hw', rfl⟩
      have hFiltImg : bdryLkEdgesSet.filter (fun e' => ι_V w' ∈ e') =
          (bdryLkEdgesSet'.filter (fun e'' => w' ∈ e'')).image (fun e'' => e''.image ι_V) := by
        ext e'
        rw [hBdryEdgesImg]
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨e'', he'', rfl⟩, hw_in⟩
          exact ⟨e'', ⟨he'', (hMem_img_ι e'' w').mp hw_in⟩, rfl⟩
        · rintro ⟨e'', ⟨he'', hw'_in⟩, rfl⟩
          exact ⟨⟨e'', he'', rfl⟩, (hMem_img_ι e'' w').mpr hw'_in⟩
      rw [hFiltImg, Finset.card_image_of_injective _ hImg_inj]
      exact hDeg2' w' hw'
    · rwa [hPos_u'] at hCube
    · rwa [hPos_u'] at hMax
    · intro j hj
      have := hStrict j hj
      rwa [hPos_u'] at this
    · rwa [hStarImg] at hOut


theorem zh_conforming_full_disk_subdivision : ∀ (N_base : ℕ) (M_carr M_bdry O_B : Set (Fin N_base → ℝ)) (K : ZHLoopMan3 N_base),
      IsValidZHLoopMan3 M_carr M_bdry K →
      IsOpen O_B →
      ∀ (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (g : ℝ × ℝ → (Fin K.n → ℝ)),
        IsSquareTri2 tris →
        ContinuousOn g (closedSquare2 1) →
        Set.InjOn g (closedSquare2 1) →
        Set.MapsTo g (closedSquare2 1) K.carrier →
        (∀ T ∈ tris,
          (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin K.n → ℝ), Set.EqOn g A (triHull2D T)) ∧
          (∃ t ∈ K.tets, g '' (triHull2D T) ⊆ simplexCarrier K.n (tetFinset t))) →
        (∀ p ∈ closedSquare2 1, g p ∈ K.bdryCarrier ↔ max (|p.1|) (|p.2|) = 1) →
        (∀ p ∈ closedSquare2 1, max (|p.1|) (|p.2|) = 1 →
          g p ∉ K.newBdryCarrier ∧ K.baseMap (g p) ∈ O_B) →
        ∃ (K₁ : ZHLoopMan3 N_base) (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
          (DVerts : Finset (Fin K₁.n)) (qPos : Fin K₁.n → ℝ × ℝ)
          (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
          (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ)),
          IsZHConformedFullDisk O_B K K₁ ι₁ g DVerts qPos dTris g₁ :=
by
  intro N_base M_carr M_bdry O_B K hValid hOpen tris g hTri hCont_g hInj_g hMaps_g
    hAff_g hProp_g hRim_g
  have hClosed_simp : ∀ f : Finset (Fin K.n), IsClosed (simplexCarrier K.n f) := by
    intro f
    have hEq : simplexCarrier K.n f =
        ((⋂ i : Fin K.n, {w : Fin K.n → ℝ | 0 ≤ w i}) ∩
          {w : Fin K.n → ℝ | ∑ i : Fin K.n, w i = 1}) ∩
        (⋂ i : Fin K.n, ⋂ (_ : i ∉ f), {w : Fin K.n → ℝ | w i = 0}) := by
      ext w
      simp [simplexCarrier, and_assoc]
    rw [hEq]
    exact ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
        continuous_const)).inter
      (isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const)
  let S_new : Set (Finset (Fin K.n)) := {f | K.isBdryFace f ∧ f ∉ K.oldBdry}
  have hClosed_newBdry : IsClosed K.newBdryCarrier := by
    have hEq : K.newBdryCarrier = ⋃ f ∈ S_new, simplexCarrier K.n f := by
      ext w
      simp [ZHLoopMan3.newBdryCarrier, S_new, and_assoc]
    rw [hEq]
    exact Set.Finite.isClosed_biUnion S_new.toFinite (fun f _ => hClosed_simp f)
  have hCont_base : Continuous K.baseMap := by
    unfold ZHLoopMan3.baseMap
    exact continuous_finsetSum Finset.univ (fun i _ => (continuous_apply i).smul continuous_const)
  let U_safe : Set (Fin K.n → ℝ) := (K.newBdryCarrier)ᶜ ∩ K.baseMap ⁻¹' O_B
  have hOpen_Usafe : IsOpen U_safe :=
    hClosed_newBdry.isOpen_compl.inter (hOpen.preimage hCont_base)
  have hCompact_sq : IsCompact (closedSquare2 1) := by
    have hEq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
      ext p
      simp only [closedSquare2, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, abs_le]
    rw [hEq]
    exact isCompact_Icc.prod isCompact_Icc
  let R₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ max (|p.1|) (|p.2|) = 1}
  have hCompact_R₂ : IsCompact R₂ := by
    refine IsCompact.of_isClosed_subset hCompact_sq
      (hCompact_sq.isClosed.inter
        (isClosed_eq ((continuous_fst.abs).max (continuous_snd.abs)) continuous_const)) ?_
    intro p hp
    exact hp.1
  have hCompact_imgR₂ : IsCompact (g '' R₂) :=
    hCompact_R₂.image_of_continuousOn (hCont_g.mono (fun _ hp => hp.1))
  have hSub_Usafe : g '' R₂ ⊆ ⋃ (_ : Unit), U_safe := by
    rw [Set.iUnion_const]
    rintro z ⟨p, ⟨hp_sq, hp_max⟩, rfl⟩
    exact hRim_g p hp_sq hp_max
  obtain ⟨ε_rim, hε_rim, hLeb⟩ :=
    lebesgue_number_lemma_of_metric hCompact_imgR₂ (fun _ : Unit => hOpen_Usafe) hSub_Usafe
  obtain ⟨M_raw, hM_raw⟩ := exists_nat_gt (1 / ε_rim)
  let M_grid : ℕ := max 1 M_raw
  have hM_ge1 : 1 ≤ M_grid := le_max_left 1 M_raw
  have hM_pos : (0 : ℝ) < (M_grid : ℝ) := by
    have h1 : (1 : ℝ) ≤ (M_grid : ℝ) := by exact_mod_cast hM_ge1
    linarith
  have hM_inv_lt : 1 / (M_grid : ℝ) < ε_rim := by
    have hraw_le : (M_raw : ℝ) ≤ (M_grid : ℝ) := by exact_mod_cast le_max_right 1 M_raw
    have hlt_M : 1 / ε_rim < (M_grid : ℝ) := lt_of_lt_of_le hM_raw hraw_le
    have hmul : 1 < (M_grid : ℝ) * ε_rim := (div_lt_iff₀ hε_rim).mp hlt_M
    exact (div_lt_iff₀ hM_pos).mpr (by linarith)
  have hSafe_of_mesh : ∀ p ∈ R₂, ∀ z : Fin K.n → ℝ,
      (∀ i : Fin K.n, |z i - g p i| ≤ 1 / (M_grid : ℝ)) →
      z ∉ K.newBdryCarrier ∧ K.baseMap z ∈ O_B := by
    intro p hp z hz
    obtain ⟨_, hBall⟩ := hLeb (g p) (Set.mem_image_of_mem g hp)
    have hdist : dist z (g p) < ε_rim := by
      rw [dist_pi_lt_iff hε_rim]
      intro i
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (hz i) hM_inv_lt
    exact hBall hdist
  obtain ⟨diskPlanes, hLiftDisk⟩ :=
    zh_full_simplicial_disk_lift_from_sign_definite N_base M_carr M_bdry K hValid
      tris g hTri hCont_g hInj_g hMaps_g hAff_g hProp_g
  obtain ⟨K_cut, ι_cut, Ψ_cut, hRef_cut, hSign_cut⟩ :=
    zh_hyperplane_staircase_refinement N_base M_carr M_bdry K hValid
      (diskPlanes ++ gridPlanes K.n M_grid)
  obtain ⟨K₁, sdSimplex, ι_sd, Ψ_sd, hRef_sd, hFlag_sd⟩ :=
    zh_barycentric_subdivision_refinement N_base M_carr M_bdry K_cut hRef_cut.1
  let ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) := ι_cut.comp ι_sd
  obtain ⟨DVerts, qPos, dTris, g₁, hSqTri₁, hInj_qPos, hDVerts_iff, hTris_props,
      hLift_g, hFull1D, hFull2D, hFull3D, hBdryVert_iff, hBdryEdge_iff, hMesh⟩ :=
    hLiftDisk M_grid hM_ge1 K_cut ι_cut Ψ_cut hRef_cut hSign_cut
      K₁ sdSimplex ι_sd Ψ_sd hRef_sd hFlag_sd
  have hValid₁_save : IsValidZHLoopMan3 M_carr M_bdry K₁ := hRef_sd.1
  rcases hRef_cut with
    ⟨_, hMaps_cut, _, hLeft_cut, _, hBase_cut, hSimp_cut, hBdry_cut⟩
  rcases hRef_sd with
    ⟨hValid₁, hMaps_sd, _, hLeft_sd, _, hBase_sd, hSimp_sd, hBdry_sd⟩
  rcases hValid₁ with
    ⟨hTets_ne₁, hTets_nodup₁, hCard4_₁, _, hOriCancel₁, hStarPos₁, hFaceDeg₁,
      hEdgeLk₁, _, _, _, _⟩
  refine ⟨K₁, ι₁, DVerts, qPos, dTris, g₁,
    ?_, ?_, ?_, ?_, ?_,
    hTets_ne₁, hTets_nodup₁, hCard4_₁, hOriCancel₁, hStarPos₁, hFaceDeg₁, hEdgeLk₁,
    hSqTri₁, hInj_qPos, hDVerts_iff, hTris_props, hLift_g, hFull1D, hFull2D, hFull3D,
    hBdryVert_iff, hBdryEdge_iff, ?_, ?_⟩
  · exact fun w hw => hMaps_cut (hMaps_sd hw)
  · intro w₁ hw₁ w₂ hw₂ hEq
    have hEq_sd : ι_sd w₁ = ι_sd w₂ := by
      calc ι_sd w₁ = Ψ_cut (ι_cut (ι_sd w₁)) := (hLeft_cut _ (hMaps_sd hw₁)).symm
        _ = Ψ_cut (ι_cut (ι_sd w₂)) := congrArg Ψ_cut hEq
        _ = ι_sd w₂ := hLeft_cut _ (hMaps_sd hw₂)
    calc w₁ = Ψ_sd (ι_sd w₁) := (hLeft_sd _ hw₁).symm
      _ = Ψ_sd (ι_sd w₂) := congrArg Ψ_sd hEq_sd
      _ = w₂ := hLeft_sd _ hw₂
  · exact fun w => (hBase_cut (ι_sd w)).trans (hBase_sd w)
  · intro t₁ ht₁
    obtain ⟨t_cut, ht_cut, hSub_sd⟩ := hSimp_sd t₁ ht₁
    obtain ⟨t, ht, hSub_cut⟩ := hSimp_cut t_cut ht_cut
    refine ⟨t, ht, ?_⟩
    rintro z ⟨w, hw, rfl⟩
    exact hSub_cut (Set.mem_image_of_mem ι_cut (hSub_sd (Set.mem_image_of_mem ι_sd hw)))
  · exact fun w hw => (hBdry_cut (ι_sd w) (hMaps_sd hw)).trans (hBdry_sd w hw)
  · intro u hu hmax w hw
    have hq_sq : qPos u ∈ closedSquare2 1 :=
      ⟨le_trans (le_max_left _ _) (le_of_eq hmax),
       le_trans (le_max_right _ _) (le_of_eq hmax)⟩
    exact hSafe_of_mesh (qPos u) ⟨hq_sq, hmax⟩ (ι₁ w) (hMesh u hu w hw)
  · intro u hu
    obtain ⟨hConn_lk, ρ, hρ_pos, hDisj_opp, hInt_cov, hBdry_cyc⟩ :=
      zh_vertex_link_cube_slice_and_bdry_cycle N_base M_carr M_bdry K₁ hValid₁_save u
    refine ⟨hConn_lk, ρ, hρ_pos, hDisj_opp, ?_, ?_⟩
    · intro hlt
      refine hInt_cov ?_
      intro hBdry
      have heq : max (|(qPos u).1|) (|(qPos u).2|) = 1 := (hBdryVert_iff u hu).mp hBdry
      linarith
    · intro heq
      exact hBdry_cyc ((hBdryVert_iff u hu).mpr heq)


theorem zh_unordered_disk_edge_barycentric_half_chains : ∀ (N_base : ℕ) (O_B : Set (Fin N_base → ℝ)) (K K₁ : ZHLoopMan3 N_base)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (g : ℝ × ℝ → (Fin K.n → ℝ))
      (DVerts : Finset (Fin K₁.n))
      (qPos : Fin K₁.n → ℝ × ℝ)
      (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ))
      (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
      (dStarVerts : Fin K₁.n → List (Fin K₁.n))
      (puncData : Fin K₁.n → Bool → R3 × Fin 3 × ℝ × ℝ × ℝ),
      IsZHConformedFullDisk O_B K K₁ ι₁ g DVerts qPos dTris g₁ →
      ZHCoherentTwoSidedLinkData K₁ DVerts qPos dTris sideOfTet dStarVerts puncData →
      ZHValidEdgeHalfChainSpec K₁ DVerts dTris sideOfTet :=
by
  have hHalfSplit : ∀ (n : ℕ) (DVerts : Finset (Fin n)) (u v : Fin n) (raw : List (Finset (Fin n))),
      u ∈ DVerts → v ∈ DVerts → u ≠ v →
      2 ≤ raw.length → raw.Nodup →
      (∀ m : Fin raw.length, m.val % 2 = 0 →
        (raw[m.val]'m.isLt).card = 4 ∧
        ({u, v} : Finset (Fin n)) ⊆ raw[m.val]'m.isLt ∧
        (0 < m.val → m.val + 1 < raw.length → raw[m.val]'m.isLt ∩ DVerts = {u, v})) →
      (∀ m : Fin raw.length, m.val % 2 = 1 →
        (raw[m.val]'m.isLt).card = 3 ∧ ∃ w ∉ DVerts, raw[m.val]'m.isLt = {u, v, w}) →
      (∀ m : ℕ, ∀ hm : m + 1 < raw.length,
        m % 2 = 0 → raw[m + 1]'hm ⊂ raw[m]'(Nat.lt_of_succ_lt hm)) →
      (∀ m : ℕ, ∀ hm : m + 1 < raw.length,
        m % 2 = 1 → raw[m]'(Nat.lt_of_succ_lt hm) ⊂ raw[m + 1]'hm) →
      let W := if raw.length % 2 = 1 then (raw.take ((raw.length + 1) / 2)).reverse else raw.reverse
      2 ≤ W.length ∧
      W.Nodup ∧
      (∀ hlast : W.length - 1 < W.length, ∀ h0 : 0 < raw.length, W[W.length - 1]'hlast = raw[0]'h0) ∧
      (∀ s ∈ W, s ∈ raw) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < W.length,
        let s_a := W[k]'(Nat.lt_of_succ_lt hk)
        let s_b := W[k + 1]'hk
        ((s_a.card = 3 ∧ s_b.card = 4 ∧ s_a ⊂ s_b) ∨
         (s_a.card = 4 ∧ s_b.card = 3 ∧ s_b ⊂ s_a)) ∧
        (∃ m : Fin raw.length, m.val % 2 = 0 ∧ (s_a = raw[m.val]'m.isLt ∨ s_b = raw[m.val]'m.isLt)) ∧
        (∃ w ∈ s_a ∩ s_b, w ∉ DVerts ∧ (s_a ∩ s_b : Finset (Fin n)) = {u, v, w})) ∧
      (∀ j : Fin W.length,
        ((W[j.val]'j.isLt).card = 3 → ∃ w ∉ DVerts, W[j.val]'j.isLt = {u, v, w}) ∧
        ((W[j.val]'j.isLt).card = 4 →
          (∃ m : Fin raw.length, m.val % 2 = 0 ∧ W[j.val]'j.isLt = raw[m.val]'m.isLt) ∧
          (j.val + 1 < W.length → W[j.val]'j.isLt ∩ DVerts = {u, v}))) ∧
      (raw.length % 2 = 1 →
        let W' := (raw.reverse.take ((raw.length + 1) / 2)).reverse
        2 ≤ W'.length ∧
        (∀ h0 : 0 < W.length, ∀ h0' : 0 < W'.length, W[0]'h0 = W'[0]'h0') ∧
        (∀ s ∈ W.drop 1, s ∉ W'.drop 1) ∧
        (∀ (s₃ s₄ : Finset (Fin n)), s₃.card = 3 → s₄.card = 4 →
          (∃ m : ℕ, ∃ hm : m + 1 < raw.length,
            ({raw[m]'(Nat.lt_of_succ_lt hm), raw[m + 1]'hm} : Set (Finset (Fin n))) =
              ({s₃, s₄} : Set (Finset (Fin n)))) →
          (∃! k : Fin (W.length - 1),
            let s_a := W[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
            let s_b := W[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
            ({s_a, s_b} : Set (Finset (Fin n))) = ({s₃, s₄} : Set (Finset (Fin n))) ∧
            ∀ k' : Fin (W'.length - 1),
              let s'_a := W'[k'.val]'(Nat.lt_of_lt_of_le k'.isLt (Nat.sub_le _ _))
              let s'_b := W'[k'.val + 1]'(Nat.add_lt_of_lt_sub k'.isLt)
              ({s'_a, s'_b} : Set (Finset (Fin n))) ≠ ({s₃, s₄} : Set (Finset (Fin n)))) ∨
          (∃! k' : Fin (W'.length - 1),
            let s'_a := W'[k'.val]'(Nat.lt_of_lt_of_le k'.isLt (Nat.sub_le _ _))
            let s'_b := W'[k'.val + 1]'(Nat.add_lt_of_lt_sub k'.isLt)
            ({s'_a, s'_b} : Set (Finset (Fin n))) = ({s₃, s₄} : Set (Finset (Fin n))) ∧
            ∀ k : Fin (W.length - 1),
              let s_a := W[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
              let s_b := W[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
              ({s_a, s_b} : Set (Finset (Fin n))) ≠ ({s₃, s₄} : Set (Finset (Fin n)))))) ∧
      (raw.length % 2 = 0 →
        (∀ h0 : 0 < W.length, ∀ hlast : raw.length - 1 < raw.length,
          W[0]'h0 = raw[raw.length - 1]'hlast) ∧
        (∀ j : Fin W.length, 0 < j.val →
          ∃ m : ℕ, ∃ hm : m + 1 < raw.length, W[j.val]'j.isLt = raw[m]'(Nat.lt_of_succ_lt hm)) ∧
        (∀ (s₃ s₄ : Finset (Fin n)), s₃.card = 3 → s₄.card = 4 →
          (∃ m : ℕ, ∃ hm : m + 1 < raw.length,
            ({raw[m]'(Nat.lt_of_succ_lt hm), raw[m + 1]'hm} : Set (Finset (Fin n))) =
              ({s₃, s₄} : Set (Finset (Fin n)))) →
          ∃! k : Fin (W.length - 1),
            let s_a := W[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
            let s_b := W[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
            ({s_a, s_b} : Set (Finset (Fin n))) = ({s₃, s₄} : Set (Finset (Fin n))))) := by
    intro n DVerts u v raw _hu _hv _huv hlen2 hNodup hEven hOdd hSubEven hSubOdd
    dsimp only
    set W := if raw.length % 2 = 1 then (raw.take ((raw.length + 1) / 2)).reverse else raw.reverse
    set M := if raw.length % 2 = 1 then (raw.length + 1) / 2 else raw.length
    have hM_ge2 : 2 ≤ M := by dsimp [M]; split_ifs <;> omega
    have hM_le : M ≤ raw.length := by dsimp [M]; split_ifs <;> omega
    have hW_eq : W = (raw.take M).reverse := by
      dsimp [W, M]
      split_ifs with hp
      · rfl
      · rw [(List.take_eq_self_iff raw).mpr le_rfl]
    have hW_len : W.length = M := by
      rw [hW_eq, List.length_reverse, List.length_take, Nat.min_eq_left hM_le]
    have hW_get : ∀ (j : ℕ) (hj : j < W.length),
        W[j]'hj = raw[M - 1 - j]'(by omega) := by
      intro j hj
      have hjM : j < M := by rwa [hW_len] at hj
      have htake_len : (raw.take M).length = M := by rw [List.length_take, Nat.min_eq_left hM_le]
      have hj_take : j < (raw.take M).length := by rwa [htake_len]
      have hW_j : W[j]'hj = ((raw.take M).reverse)[j]'(by rwa [List.length_reverse]) := by
        simp only [hW_eq]
      rw [hW_j, List.getElem_reverse, List.getElem_take]
      congr 1; omega
    have hW_nodup : W.Nodup := by
      rw [hW_eq, List.nodup_reverse]
      exact (List.take_sublist M raw).nodup hNodup
    have hW_mem : ∀ s ∈ W, s ∈ raw := by
      intro s hs
      rw [hW_eq, List.mem_reverse] at hs
      exact (List.take_sublist M raw).subset hs
    have hAdjUniq : ∀ (s₃ s₄ : Finset (Fin n)), s₃.card = 3 → s₄.card = 4 →
        ∀ (m₁ m₂ : ℕ) (hm₁ : m₁ + 1 < raw.length) (hm₂ : m₂ + 1 < raw.length),
          ({raw[m₁]'(Nat.lt_of_succ_lt hm₁), raw[m₁ + 1]'hm₁} : Set (Finset (Fin n))) = {s₃, s₄} →
          ({raw[m₂]'(Nat.lt_of_succ_lt hm₂), raw[m₂ + 1]'hm₂} : Set (Finset (Fin n))) = {s₃, s₄} →
          m₁ = m₂ := by
      intro s₃ s₄ hc₃ _hc₄ m₁ m₂ hm₁ hm₂ hEq₁ hEq₂
      have hPin4 : ∀ (m : ℕ) (hm : m + 1 < raw.length),
          ({raw[m]'(Nat.lt_of_succ_lt hm), raw[m + 1]'hm} : Set (Finset (Fin n))) = {s₃, s₄} →
          ∃ idx : Fin raw.length, (idx.val = m ∨ idx.val = m + 1) ∧ raw[idx.val]'idx.isLt = s₄ ∧
            ∃ idx' : Fin raw.length, (idx'.val = m ∨ idx'.val = m + 1) ∧ raw[idx'.val]'idx'.isLt = s₃ := by
        intro m hm hEq
        have hs₄_mem : s₄ ∈ ({raw[m]'(Nat.lt_of_succ_lt hm), raw[m + 1]'hm} : Set _) := by
          rw [hEq]; simp
        have hs₃_mem : s₃ ∈ ({raw[m]'(Nat.lt_of_succ_lt hm), raw[m + 1]'hm} : Set _) := by
          rw [hEq]; simp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs₄_mem hs₃_mem
        rcases hs₄_mem with h1 | h2 <;> rcases hs₃_mem with g1 | g2
        · exact ⟨⟨m, Nat.lt_of_succ_lt hm⟩, Or.inl rfl, h1.symm, ⟨m, Nat.lt_of_succ_lt hm⟩, Or.inl rfl, g1.symm⟩
        · exact ⟨⟨m, Nat.lt_of_succ_lt hm⟩, Or.inl rfl, h1.symm, ⟨m + 1, hm⟩, Or.inr rfl, g2.symm⟩
        · exact ⟨⟨m + 1, hm⟩, Or.inr rfl, h2.symm, ⟨m, Nat.lt_of_succ_lt hm⟩, Or.inl rfl, g1.symm⟩
        · exact ⟨⟨m + 1, hm⟩, Or.inr rfl, h2.symm, ⟨m + 1, hm⟩, Or.inr rfl, g2.symm⟩
      obtain ⟨i₄, hi₄, hi₄_eq, i₃, hi₃, hi₃_eq⟩ := hPin4 m₁ hm₁ hEq₁
      obtain ⟨j₄, hj₄, hj₄_eq, j₃, hj₃, hj₃_eq⟩ := hPin4 m₂ hm₂ hEq₂
      have heq4 : i₄.val = j₄.val := (hNodup.getElem_inj_iff).mp (hi₄_eq.trans hj₄_eq.symm)
      have heq3 : i₃.val = j₃.val := (hNodup.getElem_inj_iff).mp (hi₃_eq.trans hj₃_eq.symm)
      have hne_i : i₃.val ≠ i₄.val := by
        intro hsame
        have : s₃ = s₄ := by rw [← hi₃_eq, ← hi₄_eq]; simp [hsame]
        rw [this] at hc₃; omega
      omega
    refine ⟨by omega, hW_nodup, ?_, hW_mem, ?_, ?_, ?_, ?_⟩
    · intro hlast _h0
      rw [hW_get (W.length - 1) hlast]
      congr 1; omega
    · intro k hk
      rw [hW_get k (Nat.lt_of_succ_lt hk), hW_get (k + 1) hk]
      have hkM : k + 1 < M := by rwa [hW_len] at hk
      set m := M - 2 - k
      have hm1 : m + 1 = M - 1 - k := by dsimp [m]; omega
      have hm0 : m = M - 1 - (k + 1) := by dsimp [m]; omega
      have hm_lt : m + 1 < raw.length := by omega
      have h_sa : raw[M - 1 - k]'(by omega) = raw[m + 1]'hm_lt := by congr 1; exact hm1.symm
      have h_sb : raw[M - 1 - (k + 1)]'(by omega) = raw[m]'(Nat.lt_of_succ_lt hm_lt) := by
        congr 1; exact hm0.symm
      rw [h_sa, h_sb]
      by_cases hp : m % 2 = 0
      · have hp1 : (m + 1) % 2 = 1 := by omega
        obtain ⟨hc4, _, _⟩ := hEven ⟨m, Nat.lt_of_succ_lt hm_lt⟩ hp
        obtain ⟨hc3, w, hw_notD, hw_eq⟩ := hOdd ⟨m + 1, hm_lt⟩ hp1
        have hss := hSubEven m hm_lt hp
        have hint : raw[m + 1]'hm_lt ∩ raw[m]'(Nat.lt_of_succ_lt hm_lt) = {u, v, w} := by
          rw [Finset.inter_eq_left.mpr hss.subset, hw_eq]
        refine ⟨Or.inl ⟨hc3, hc4, hss⟩, ⟨⟨m, Nat.lt_of_succ_lt hm_lt⟩, hp, Or.inr rfl⟩,
          ⟨w, by rw [hint]; simp, hw_notD, hint⟩⟩
      · have hp_odd : m % 2 = 1 := by omega
        have hp1 : (m + 1) % 2 = 0 := by omega
        obtain ⟨hc3, w, hw_notD, hw_eq⟩ := hOdd ⟨m, Nat.lt_of_succ_lt hm_lt⟩ hp_odd
        obtain ⟨hc4, _, _⟩ := hEven ⟨m + 1, hm_lt⟩ hp1
        have hss := hSubOdd m hm_lt hp_odd
        have hint : raw[m + 1]'hm_lt ∩ raw[m]'(Nat.lt_of_succ_lt hm_lt) = {u, v, w} := by
          rw [Finset.inter_eq_right.mpr hss.subset, hw_eq]
        refine ⟨Or.inr ⟨hc4, hc3, hss⟩, ⟨⟨m + 1, hm_lt⟩, hp1, Or.inl rfl⟩,
          ⟨w, by rw [hint]; simp, hw_notD, hint⟩⟩
    · intro j
      rw [hW_get j.val j.isLt]
      have hjM : j.val < M := by rw [← hW_len]; exact j.isLt
      set m := M - 1 - j.val
      have hm_lt : m < raw.length := by omega
      by_cases hp : m % 2 = 0
      · obtain ⟨hc4, _, hInt⟩ := hEven ⟨m, hm_lt⟩ hp
        dsimp at hc4 hInt
        refine ⟨fun hc3 => by rw [hc4] at hc3; omega, fun _ => ⟨⟨⟨m, hm_lt⟩, hp, rfl⟩, ?_⟩⟩
        intro hj1
        have hj1M : j.val + 1 < M := by omega
        have hm_pos : 0 < m := by dsimp [m]; omega
        have hm1_lt : m + 1 < raw.length := by
          have hm_eq : m = M - 1 - j.val := rfl
          dsimp [M] at hm_eq hj1M
          split_ifs at hm_eq hj1M <;> omega
        exact hInt hm_pos hm1_lt
      · have hp1 : m % 2 = 1 := by omega
        obtain ⟨hc3, w, hw_notD, hw_eq⟩ := hOdd ⟨m, hm_lt⟩ hp1
        dsimp at hc3 hw_eq
        exact ⟨fun _ => ⟨w, hw_notD, hw_eq⟩, fun hc4 => by rw [hc3] at hc4; omega⟩
    · intro hOddLen
      set L := (raw.length + 1) / 2
      have hML : M = L := by dsimp [M, L]; simp [hOddLen]
      have hraw_len : raw.length = 2 * L - 1 := by omega
      have hL_ge2 : 2 ≤ L := by omega
      set W' := (raw.reverse.take L).reverse
      have hW'_len : W'.length = L := by
        dsimp [W']
        rw [List.length_reverse, List.length_take, List.length_reverse]
        omega
      have hW'_get : ∀ (j : ℕ) (hj : j < W'.length),
          W'[j]'hj = raw[L - 1 + j]'(by omega) := by
        intro j hj
        have hjL : j < L := by rwa [hW'_len] at hj
        dsimp [W']
        rw [List.getElem_reverse, List.getElem_take, List.getElem_reverse]
        have hlen_take : (raw.reverse.take L).length = L := by
          rw [List.length_take, List.length_reverse]; omega
        congr 1; omega
      have hPairW : ∀ k : Fin (W.length - 1),
          ({W[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
            W[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)} : Set (Finset (Fin n))) =
          {raw[L - 2 - k.val]'(by omega), raw[L - 2 - k.val + 1]'(by omega)} := by
        intro k
        have hkL : k.val < L - 1 := by rw [← hML, ← hW_len]; exact k.isLt
        rw [hW_get k.val _, hW_get (k.val + 1) _, Set.pair_comm]
        have h1 : M - 1 - (k.val + 1) = L - 2 - k.val := by omega
        have h2 : M - 1 - k.val = L - 2 - k.val + 1 := by omega
        simp only [h1, h2]
      have hPairW' : ∀ k' : Fin (W'.length - 1),
          ({W'[k'.val]'(Nat.lt_of_lt_of_le k'.isLt (Nat.sub_le _ _)),
            W'[k'.val + 1]'(Nat.add_lt_of_lt_sub k'.isLt)} : Set (Finset (Fin n))) =
          {raw[L - 1 + k'.val]'(by omega), raw[L - 1 + k'.val + 1]'(by omega)} := by
        intro k'
        have hk'L : k'.val < L - 1 := by rw [← hW'_len]; exact k'.isLt
        rw [hW'_get k'.val _, hW'_get (k'.val + 1) _]
        have h2 : L - 1 + (k'.val + 1) = L - 1 + k'.val + 1 := by omega
        simp only [h2]
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro h0 h0'
        rw [hW_get 0 h0, hW'_get 0 h0']
        congr 1; omega
      · intro s hsW hsW'
        rw [List.mem_drop_iff_getElem] at hsW hsW'
        obtain ⟨i, hi, rfl⟩ := hsW
        obtain ⟨j, hj, hEq⟩ := hsW'
        have hiW : 1 + i < W.length := by omega
        have hjW' : 1 + j < W'.length := by omega
        rw [hW_get (1 + i) hiW, hW'_get (1 + j) hjW'] at hEq
        have hIdx := (hNodup.getElem_inj_iff).mp hEq.symm
        omega
      · rintro s₃ s₄ hc₃ hc₄ ⟨m₀, hm₀, hm₀_eq⟩
        by_cases hLeft : m₀ < L - 1
        · left
          let k₀ : Fin (W.length - 1) := ⟨L - 2 - m₀, by omega⟩
          refine ⟨k₀, ⟨?_, ?_⟩, ?_⟩
          · rw [hPairW k₀]
            have hk_m : L - 2 - k₀.val = m₀ := by dsimp [k₀]; omega
            simpa only [hk_m] using hm₀_eq
          · intro k' hk'_eq
            rw [hPairW' k'] at hk'_eq
            have hk'L : k'.val < L - 1 := by rw [← hW'_len]; exact k'.isLt
            have hSame := hAdjUniq s₃ s₄ hc₃ hc₄ (L - 1 + k'.val) m₀ (by omega) hm₀ hk'_eq hm₀_eq
            omega
          · intro k ⟨hk_eq, _⟩
            rw [hPairW k] at hk_eq
            have hkL : k.val < L - 1 := by rw [← hML, ← hW_len]; exact k.isLt
            have hSame := hAdjUniq s₃ s₄ hc₃ hc₄ (L - 2 - k.val) m₀ (by omega) hm₀ hk_eq hm₀_eq
            exact Fin.ext (by dsimp [k₀]; omega)
        · right
          let k'₀ : Fin (W'.length - 1) := ⟨m₀ - (L - 1), by omega⟩
          refine ⟨k'₀, ⟨?_, ?_⟩, ?_⟩
          · rw [hPairW' k'₀]
            have hk'_m : L - 1 + k'₀.val = m₀ := by dsimp [k'₀]; omega
            simpa only [hk'_m] using hm₀_eq
          · intro k hk_eq
            rw [hPairW k] at hk_eq
            have hkL : k.val < L - 1 := by rw [← hML, ← hW_len]; exact k.isLt
            have hSame := hAdjUniq s₃ s₄ hc₃ hc₄ (L - 2 - k.val) m₀ (by omega) hm₀ hk_eq hm₀_eq
            omega
          · intro k' ⟨hk'_eq, _⟩
            rw [hPairW' k'] at hk'_eq
            have hk'L : k'.val < L - 1 := by rw [← hW'_len]; exact k'.isLt
            have hSame := hAdjUniq s₃ s₄ hc₃ hc₄ (L - 1 + k'.val) m₀ (by omega) hm₀ hk'_eq hm₀_eq
            exact Fin.ext (by dsimp [k'₀]; omega)
    · intro hEvenLen
      have hM_raw : M = raw.length := by dsimp [M]; simp [hEvenLen]
      have hPairW : ∀ k : Fin (W.length - 1),
          ({W[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
            W[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)} : Set (Finset (Fin n))) =
          {raw[raw.length - 2 - k.val]'(by omega), raw[raw.length - 2 - k.val + 1]'(by omega)} := by
        intro k
        have hk_raw : k.val < raw.length - 1 := by rw [← hM_raw, ← hW_len]; exact k.isLt
        rw [hW_get k.val _, hW_get (k.val + 1) _, Set.pair_comm]
        have h1 : M - 1 - (k.val + 1) = raw.length - 2 - k.val := by omega
        have h2 : M - 1 - k.val = raw.length - 2 - k.val + 1 := by omega
        simp only [h1, h2]
      refine ⟨?_, ?_, ?_⟩
      · intro h0 _hlast
        rw [hW_get 0 h0]
        congr 1; omega
      · intro j hj_pos
        have hj_raw : j.val < raw.length := by rw [← hM_raw, ← hW_len]; exact j.isLt
        refine ⟨raw.length - 1 - j.val, by omega, ?_⟩
        rw [hW_get j.val j.isLt]
        congr 1; omega
      · rintro s₃ s₄ hc₃ hc₄ ⟨m₀, hm₀, hm₀_eq⟩
        let k₀ : Fin (W.length - 1) := ⟨raw.length - 2 - m₀, by omega⟩
        refine ⟨k₀, ?_, ?_⟩
        · dsimp only
          rw [hPairW k₀]
          have hk_m : raw.length - 2 - k₀.val = m₀ := by dsimp [k₀]; omega
          simpa only [hk_m] using hm₀_eq
        · intro k hk_eq
          rw [hPairW k] at hk_eq
          have hk_raw : k.val < raw.length - 1 := by rw [← hM_raw, ← hW_len]; exact k.isLt
          have hSame := hAdjUniq s₃ s₄ hc₃ hc₄ (raw.length - 2 - k.val) m₀ (by omega) hm₀ hk_eq hm₀_eq
          exact Fin.ext (by dsimp [k₀]; omega)
  have hS3Prim : ∀ {N_base : ℕ} (K₁ : ZHLoopMan3 N_base) (e : Finset (Fin K₁.n)),
      (K₁.tets.map tetFinset).Nodup →
      (∀ t ∈ K₁.tets, (tetFinset t).card = 4) →
      (∀ f : Finset (Fin K₁.n), f.card = 3 → K₁.isSimplexOf f →
        (K₁.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 ∨
        (K₁.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 2) →
      K₁.tets.Nodup ∧
      (∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets, tetFinset t₁ = tetFinset t₂ → t₁ = t₂) ∧
      (∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (f : Finset (Fin K₁.n)),
        t ∈ K₁.tets → e ⊆ f → f ⊆ tetFinset t → f.card = 3 →
        ∃ y : Fin K₁.n, tetFinset t \ f = {y} ∧ y ∈ tetFinset t ∧ y ∉ f ∧ y ∉ e ∧
          tetFinset t = f ∪ {y} ∧ e ∪ (tetFinset t \ f) = e ∪ {y}) ∧
      (∀ (f : Finset (Fin K₁.n)) (t₁ t₂ t₃ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
        f.card = 3 → t₁ ∈ K₁.tets → t₂ ∈ K₁.tets → t₃ ∈ K₁.tets →
        f ⊆ tetFinset t₁ → f ⊆ tetFinset t₂ → f ⊆ tetFinset t₃ →
        t₁ ≠ t₂ → t₁ ≠ t₃ → t₂ ≠ t₃ → False) ∧
      (∀ (t_cur : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (f : Finset (Fin K₁.n)),
        t_cur ∈ K₁.tets → f.card = 3 → f ⊆ tetFinset t_cur →
        (K₁.isBdryFace f →
          K₁.tets.filter (fun t => decide (f ⊆ tetFinset t ∧ tetFinset t ≠ tetFinset t_cur)) = [] ∧
          ∀ t ∈ K₁.tets, f ⊆ tetFinset t → t = t_cur) ∧
        (¬ K₁.isBdryFace f →
          ∃ t_next ∈ K₁.tets,
            K₁.tets.filter (fun t => decide (f ⊆ tetFinset t ∧ tetFinset t ≠ tetFinset t_cur)) = [t_next] ∧
            f ⊆ tetFinset t_next ∧
            t_next ≠ t_cur ∧
            tetFinset t_next ≠ tetFinset t_cur ∧
            ∀ t ∈ K₁.tets, f ⊆ tetFinset t → t = t_cur ∨ t = t_next)) := by
    intro N_base K₁ e hNodupMap hCard4 hFaceDeg
    have hTetsNodup : K₁.tets.Nodup := List.Nodup.of_map tetFinset hNodupMap
    have hTetInj : ∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets, tetFinset t₁ = tetFinset t₂ → t₁ = t₂ := by
      intro t₁ ht₁ t₂ ht₂ hEq
      obtain ⟨i₁, hi₁, h1⟩ := List.mem_iff_getElem.mp ht₁
      obtain ⟨i₂, hi₂, h2⟩ := List.mem_iff_getElem.mp ht₂
      have hMapEq : (K₁.tets.map tetFinset)[i₁]'(by simp [hi₁]) =
          (K₁.tets.map tetFinset)[i₂]'(by simp [hi₂]) := by
        simp [h1, h2, hEq]
      have hIdx := (hNodupMap.getElem_inj_iff).mp hMapEq
      rw [← h1, ← h2]
      simp [hIdx]
    have hStepCompl : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (f : Finset (Fin K₁.n)),
        t ∈ K₁.tets → e ⊆ f → f ⊆ tetFinset t → f.card = 3 →
        ∃ y : Fin K₁.n, tetFinset t \ f = {y} ∧ y ∈ tetFinset t ∧ y ∉ f ∧ y ∉ e ∧
          tetFinset t = f ∪ {y} ∧ e ∪ (tetFinset t \ f) = e ∪ {y} := by
      intro t f ht hef hft hfc
      have hcard_sdiff : (tetFinset t \ f).card = 1 := by
        have hadd := Finset.card_sdiff_add_card_eq_card hft
        have hc4 := hCard4 t ht
        omega
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard_sdiff
      have hy_mem : y ∈ tetFinset t \ f := by rw [hy]; simp
      rw [Finset.mem_sdiff] at hy_mem
      refine ⟨y, hy, hy_mem.1, hy_mem.2, fun hye => hy_mem.2 (hef hye), ?_, by rw [hy]⟩
      have hun := Finset.union_sdiff_of_subset hft
      rw [hy] at hun
      exact hun.symm
    have hFaceAtMost2 : ∀ (f : Finset (Fin K₁.n))
        (t₁ t₂ t₃ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
        f.card = 3 → t₁ ∈ K₁.tets → t₂ ∈ K₁.tets → t₃ ∈ K₁.tets →
        f ⊆ tetFinset t₁ → f ⊆ tetFinset t₂ → f ⊆ tetFinset t₃ →
        t₁ ≠ t₂ → t₁ ≠ t₃ → t₂ ≠ t₃ → False := by
      intro f t₁ t₂ t₃ hfc ht₁ ht₂ ht₃ hf₁ hf₂ hf₃ h12 h13 h23
      have hSimp : K₁.isSimplexOf f := ⟨Finset.card_pos.mp (by omega), t₁, ht₁, hf₁⟩
      have hL_nodup : (K₁.tets.filter (fun t => decide (f ⊆ tetFinset t))).Nodup := hTetsNodup.filter _
      have hL_len : (K₁.tets.filter (fun t => decide (f ⊆ tetFinset t))).length ≤ 2 := by
        rcases hFaceDeg f hfc hSimp with h1 | h2 <;> omega
      have hsub3 : ({t₁, t₂, t₃} : Finset _) ⊆
          (K₁.tets.filter (fun t => decide (f ⊆ tetFinset t))).toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [List.mem_toFinset, List.mem_filter]
        rcases hx with rfl | rfl | rfl
        · exact ⟨ht₁, decide_eq_true hf₁⟩
        · exact ⟨ht₂, decide_eq_true hf₂⟩
        · exact ⟨ht₃, decide_eq_true hf₃⟩
      have hc3 : ({t₁, t₂, t₃} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
      have hle := Finset.card_le_card hsub3
      rw [hc3, List.toFinset_card_of_nodup hL_nodup] at hle
      omega
    refine ⟨hTetsNodup, hTetInj, hStepCompl, hFaceAtMost2, ?_⟩
    intro t_cur f ht_cur hfc hf_sub
    have hL_nodup : (K₁.tets.filter (fun t => decide (f ⊆ tetFinset t))).Nodup := hTetsNodup.filter _
    have ht_in_L : t_cur ∈ K₁.tets.filter (fun t => decide (f ⊆ tetFinset t)) :=
      List.mem_filter.mpr ⟨ht_cur, decide_eq_true hf_sub⟩
    have hSimp : K₁.isSimplexOf f := ⟨Finset.card_pos.mp (by omega), t_cur, ht_cur, hf_sub⟩
    refine ⟨?_, ?_⟩
    · intro hBdry
      obtain ⟨t₀, hL_eq⟩ := List.length_eq_one_iff.mp hBdry.2
      have ht₀_eq : t₀ = t_cur := (by simpa [hL_eq] using ht_in_L : t_cur = t₀).symm
      have hL_cur : K₁.tets.filter (fun t => decide (f ⊆ tetFinset t)) = [t_cur] := ht₀_eq ▸ hL_eq
      have hOnly : ∀ t ∈ K₁.tets, f ⊆ tetFinset t → t = t_cur := by
        intro t ht hsub
        have hm : t ∈ K₁.tets.filter (fun t => decide (f ⊆ tetFinset t)) :=
          List.mem_filter.mpr ⟨ht, decide_eq_true hsub⟩
        simpa [hL_cur] using hm
      refine ⟨List.filter_eq_nil_iff.mpr ?_, hOnly⟩
      intro t ht hdec
      simp only [decide_eq_true_eq] at hdec
      exact hdec.2 (congrArg tetFinset (hOnly t ht hdec.1))
    · intro hNotBdry
      have hLen2 : (K₁.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 2 := by
        rcases hFaceDeg f hfc hSimp with h1 | h2
        · exact absurd ⟨hfc, h1⟩ hNotBdry
        · exact h2
      obtain ⟨a, c, hL_eq⟩ := List.length_eq_two.mp hLen2
      have hac_ne : a ≠ c := by
        rw [hL_eq] at hL_nodup
        exact (List.nodup_cons.mp hL_nodup).1 ∘ List.mem_singleton.mpr
      have ha_mem : a ∈ K₁.tets ∧ f ⊆ tetFinset a := by
        have hm : a ∈ K₁.tets.filter (fun t => decide (f ⊆ tetFinset t)) := by simp [hL_eq]
        simpa using List.mem_filter.mp hm
      have hc_mem : c ∈ K₁.tets ∧ f ⊆ tetFinset c := by
        have hm : c ∈ K₁.tets.filter (fun t => decide (f ⊆ tetFinset t)) := by simp [hL_eq]
        simpa using List.mem_filter.mp hm
      have hrem_eq : K₁.tets.filter (fun t => decide (f ⊆ tetFinset t ∧ tetFinset t ≠ tetFinset t_cur)) =
          (K₁.tets.filter (fun t => decide (f ⊆ tetFinset t))).filter
            (fun t => decide (tetFinset t ≠ tetFinset t_cur)) := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro t _
        by_cases h1 : f ⊆ tetFinset t <;> by_cases h2 : tetFinset t ≠ tetFinset t_cur <;> simp [h1, h2]
      have hcur_ac : t_cur = a ∨ t_cur = c := by simpa [hL_eq] using ht_in_L
      rcases hcur_ac with hca | hcc
      · have htet_ne : tetFinset c ≠ tetFinset t_cur :=
          fun hEq => hac_ne (hca ▸ hTetInj t_cur ht_cur c hc_mem.1 hEq.symm)
        refine ⟨c, hc_mem.1, ?_, hc_mem.2, fun hEq => hac_ne (hca.symm.trans hEq.symm), htet_ne, ?_⟩
        · rw [hrem_eq, hL_eq, ← hca]
          simp [htet_ne]
        · intro t ht hsub
          have hm : t ∈ K₁.tets.filter (fun t => decide (f ⊆ tetFinset t)) :=
            List.mem_filter.mpr ⟨ht, decide_eq_true hsub⟩
          rw [hca]; simpa [hL_eq] using hm
      · have htet_ne : tetFinset a ≠ tetFinset t_cur :=
          fun hEq => hac_ne (hcc ▸ hTetInj a ha_mem.1 t_cur ht_cur hEq)
        refine ⟨a, ha_mem.1, ?_, ha_mem.2, fun hEq => hac_ne (hEq.trans hcc), htet_ne, ?_⟩
        · rw [hrem_eq, hL_eq, ← hcc]
          simp [htet_ne]
        · intro t ht hsub
          have hm : t ∈ K₁.tets.filter (fun t => decide (f ⊆ tetFinset t)) :=
            List.mem_filter.mpr ⟨ht, decide_eq_true hsub⟩
          rw [hL_eq] at hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rw [hcc]; exact hm.symm
  have hS3Build : ∀ {N_base : ℕ} (K₁ : ZHLoopMan3 N_base) (DVerts : Finset (Fin K₁.n))
      (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
      (u v : Fin K₁.n) (b : Bool),
      u ≠ v →
      (K₁.tets.map tetFinset).Nodup →
      (∀ t ∈ K₁.tets, (tetFinset t).card = 4) →
      (∀ t ∈ K₁.tets, ¬ (tetFinset t ⊆ DVerts)) →
      (∀ f : Finset (Fin K₁.n), f.card = 3 → K₁.isSimplexOf f →
        (K₁.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 ∨
        (K₁.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 2) →
      (∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets,
        u ∈ tetFinset t₁ → u ∈ tetFinset t₂ →
        ∀ w : Fin K₁.n, w ∉ DVerts → w ∈ tetFinset t₁ → w ∈ tetFinset t₂ →
          sideOfTet t₁ = sideOfTet t₂) →
      (∃ t_opp ∈ K₁.tets, sideOfTet t_opp = !b) →
      (∀ ts vs, zhUdebhcIsEdgeWalk K₁ DVerts sideOfTet {u, v} b ts vs →
        ts.length + 1 ≤ K₁.tets.length) ∧
      (∀ (dTriSet : Finset (Fin K₁.n)) (t_seed : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
        dTriSet.card = 3 → ({u, v} : Finset (Fin K₁.n)) ⊆ dTriSet → dTriSet ⊆ DVerts →
        t_seed ∈ K₁.tets → dTriSet ⊆ tetFinset t_seed → sideOfTet t_seed = b →
        (∀ t ∈ K₁.tets, dTriSet ⊆ tetFinset t → sideOfTet t = b → t = t_seed) →
        ∃ c₀ ts vs,
          dTriSet = ({u, v} : Finset (Fin K₁.n)) ∪ {c₀} ∧
          zhUdebhcIsEdgeWalk K₁ DVerts sideOfTet {u, v} b ts vs ∧
          (∀ h0 : 0 < ts.length, ts[0]'h0 = t_seed) ∧
          (∀ h0 : 0 < vs.length, vs[0]'h0 = c₀) ∧
          (∀ hL : ts.length < vs.length,
            vs[ts.length]'hL ∈ DVerts ∨
              K₁.isBdryFace (({u, v} : Finset (Fin K₁.n)) ∪ {vs[ts.length]'hL}))) := by
    intro N_base K₁ DVerts sideOfTet u v b huv hNodupMap hCard4 hNotSubD hFaceDeg hSideStep hOpp
    obtain ⟨hTetsNodup, _, hStepCompl, hFaceAtMost2, hFilterStep⟩ :=
      hS3Prim K₁ {u, v} hNodupMap hCard4 hFaceDeg
    obtain ⟨t_opp, ht_opp_mem, ht_opp_side⟩ := hOpp
    have he_card : ({u, v} : Finset (Fin K₁.n)).card = 2 := Finset.card_pair huv
    have he_union_card : ∀ w : Fin K₁.n, w ∉ ({u, v} : Finset (Fin K₁.n)) →
        (({u, v} : Finset (Fin K₁.n)) ∪ {w}).card = 3 := by
      intro w hw
      have heq : ({u, v} : Finset (Fin K₁.n)) ∪ {w} = insert w {u, v} := by ext x; simp; tauto
      rw [heq, Finset.card_insert_of_notMem hw, he_card]
    have hWalkFuelBound : ∀ ts vs, zhUdebhcIsEdgeWalk K₁ DVerts sideOfTet {u, v} b ts vs →
        ts.length + 1 ≤ K₁.tets.length := by
      intro ts vs hW
      obtain ⟨_, _, hts_nodup, _, _, _, hStep, _⟩ := hW
      have hopp_not_ts : t_opp ∉ ts := by
        intro hmem
        obtain ⟨r, hr, htr⟩ := List.mem_iff_getElem.mp hmem
        have hsb := (hStep r hr (by omega) (by omega)).2.1
        rw [htr, ht_opp_side] at hsb
        cases b <;> simp at hsb
      have hConsNodup : (t_opp :: ts).Nodup := List.nodup_cons.mpr ⟨hopp_not_ts, hts_nodup⟩
      have hSub : (t_opp :: ts).toFinset ⊆ K₁.tets.toFinset := by
        intro t ht
        rw [List.mem_toFinset, List.mem_cons] at ht
        rw [List.mem_toFinset]
        rcases ht with rfl | hmem
        · exact ht_opp_mem
        · obtain ⟨r, hr, htr⟩ := List.mem_iff_getElem.mp hmem
          exact htr ▸ (hStep r hr (by omega) (by omega)).1
      have hle := Finset.card_le_card hSub
      rw [List.toFinset_card_of_nodup hConsNodup, List.toFinset_card_of_nodup hTetsNodup] at hle
      simpa using hle
    have hWalkExtend : ∀ ts vs, zhUdebhcIsEdgeWalk K₁ DVerts sideOfTet {u, v} b ts vs →
        ∀ hL : ts.length < vs.length,
          vs[ts.length]'hL ∉ DVerts →
          ¬ K₁.isBdryFace (({u, v} : Finset (Fin K₁.n)) ∪ {vs[ts.length]'hL}) →
          ∃ t_new v_new, zhUdebhcIsEdgeWalk K₁ DVerts sideOfTet {u, v} b (ts ++ [t_new]) (vs ++ [v_new]) := by
      intro ts vs hW hL hvL_notD hNotBdryL
      obtain ⟨hk_ge1, hvs_len, hts_nodup, hvs_nodup, hv0_D, hSeedU, hStep, hInt⟩ := hW
      have hk_prev : ts.length - 1 < ts.length := by omega
      obtain ⟨ht_last, hside_last, _, hvk_e, hvk_ne, htet_last⟩ :=
        hStep (ts.length - 1) hk_prev (by omega) (by omega)
      have hk_eq : ts.length - 1 + 1 = ts.length := by omega
      have hvk_sub : ({u, v} : Finset (Fin K₁.n)) ∪ {vs[ts.length]'hL} ⊆
          tetFinset (ts[ts.length - 1]'hk_prev) := by
        rw [htet_last]
        intro x hx
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
        rcases hx with hx_e | rfl
        · exact Or.inl hx_e
        · right; right; simp [hk_eq]
      have hvk_card : (({u, v} : Finset (Fin K₁.n)) ∪ {vs[ts.length]'hL}).card = 3 :=
        he_union_card _ (by simpa [hk_eq] using hvk_e)
      obtain ⟨t_new, ht_new_mem, _, ht_new_sub, ht_new_ne, _, hPairOnly⟩ :=
        (hFilterStep (ts[ts.length - 1]'hk_prev) ({u, v} ∪ {vs[ts.length]'hL})
          ht_last hvk_card hvk_sub).2 hNotBdryL
      have hu_last : u ∈ tetFinset (ts[ts.length - 1]'hk_prev) := hvk_sub (by simp)
      have hu_new : u ∈ tetFinset t_new := ht_new_sub (by simp)
      have hvk_in_last : vs[ts.length]'hL ∈ tetFinset (ts[ts.length - 1]'hk_prev) := hvk_sub (by simp)
      have hvk_in_new : vs[ts.length]'hL ∈ tetFinset t_new := ht_new_sub (by simp)
      have hside_new : sideOfTet t_new = b := by
        rw [← hside_last]
        exact hSideStep t_new ht_new_mem _ ht_last hu_new hu_last _ hvL_notD hvk_in_new hvk_in_last
      obtain ⟨v_new, _, _, hv_new_notf, hv_new_e, htet_new_f, _⟩ :=
        hStepCompl t_new ({u, v} ∪ {vs[ts.length]'hL}) ht_new_mem
          Finset.subset_union_left ht_new_sub hvk_card
      have hv_new_ne : vs[ts.length]'hL ≠ v_new := fun h => hv_new_notf (by simp [h])
      have htet_new : tetFinset t_new = {u, v} ∪ {vs[ts.length]'hL, v_new} := by
        rw [htet_new_f]
        ext x; simp; tauto
      have ht_new_not_ts : t_new ∉ ts := by
        intro hmem
        obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hmem
        have hi_lt : i < ts.length - 1 := by
          by_contra hge
          have hi_last : i = ts.length - 1 := by omega
          have hts_eq : ts[i]'hi = ts[ts.length - 1]'hk_prev := by simp [hi_last]
          exact ht_new_ne (hi_eq.symm.trans hts_eq)
        have hvk_in_i : vs[ts.length]'hL ∈ tetFinset (ts[i]'hi) := by rwa [hi_eq]
        rw [(hStep i hi (by omega) (by omega)).2.2.2.2.2] at hvk_in_i
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hvk_in_i
        rcases hvk_in_i with h_in_e | h_eq_vi | h_eq_vi1
        · exact hv_new_notf (absurd h_in_e (by simpa [hk_eq] using hvk_e))
        · have hi_pos : 0 < i := by
            rcases Nat.eq_zero_or_pos i with rfl | hp
            · exfalso; exact hvL_notD (h_eq_vi ▸ hv0_D (by omega))
            · exact hp
          have hsub_im1 : ({u, v} : Finset (Fin K₁.n)) ∪ {vs[ts.length]'hL} ⊆
              tetFinset (ts[i - 1]'(by omega)) := by
            rw [h_eq_vi, (hStep (i - 1) (by omega) (by omega) (by omega)).2.2.2.2.2]
            have him1 : i - 1 + 1 = i := by omega
            intro x hx
            simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
            rcases hx with hx_e | rfl
            · exact Or.inl hx_e
            · right; right; simp [him1]
          rcases hPairOnly _ (hStep (i - 1) (by omega) (by omega) (by omega)).1 hsub_im1 with h1 | h2
          · have hidx := (hts_nodup.getElem_inj_iff).mp h1; omega
          · have hidx := (hts_nodup.getElem_inj_iff).mp (h2.trans hi_eq.symm); omega
        · have hi1_lt : i + 1 < ts.length := by omega
          have hsub_ip1 : ({u, v} : Finset (Fin K₁.n)) ∪ {vs[ts.length]'hL} ⊆
              tetFinset (ts[i + 1]'hi1_lt) := by
            rw [h_eq_vi1, (hStep (i + 1) hi1_lt (by omega) (by omega)).2.2.2.2.2]
            intro x hx
            simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
            rcases hx with hx_e | rfl
            · exact Or.inl hx_e
            · exact Or.inr (Or.inl rfl)
          rcases hPairOnly _ (hStep (i + 1) hi1_lt (by omega) (by omega)).1 hsub_ip1 with h1 | h2
          · have hidx : i + 1 = ts.length - 1 := (hts_nodup.getElem_inj_iff).mp h1
            have hv_same : vs[ts.length - 1]'(by omega) = vs[ts.length]'hL := by
              simpa [hidx] using h_eq_vi1.symm
            exact hvk_ne (by simpa [hk_eq] using hv_same)
          · have hidx := (hts_nodup.getElem_inj_iff).mp (h2.trans hi_eq.symm); omega
      have hts_new_nodup : (ts ++ [t_new]).Nodup :=
        hts_nodup.append (List.nodup_singleton _)
          (fun x hx hx_s => ht_new_not_ts ((List.mem_singleton.mp hx_s) ▸ hx))
      have hv_new_not_vs : v_new ∉ vs := by
        intro hmem
        obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem
        rcases Nat.eq_zero_or_pos j with rfl | hj_pos
        · have hsub0 : ({u, v} : Finset (Fin K₁.n)) ∪ {vs[0]'hj} ⊆ tetFinset t_new := by
            rw [hj_eq, htet_new]
            intro x hx
            simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
            rcases hx with hx_e | rfl
            · exact Or.inl hx_e
            · exact Or.inr (Or.inr rfl)
          have heq0 := hSeedU hj (by omega) t_new ht_new_mem hsub0 hside_new
          exact ht_new_not_ts (heq0 ▸ List.getElem_mem _)
        · by_cases hjk : j = ts.length
          · exact hv_new_ne (by simpa [hjk] using hj_eq)
          · have hj_lt_k : j < ts.length := by omega
            have hsub_jm1 : ({u, v} : Finset (Fin K₁.n)) ∪ {v_new} ⊆
                tetFinset (ts[j - 1]'(by omega)) := by
              rw [← hj_eq, (hStep (j - 1) (by omega) (by omega) (by omega)).2.2.2.2.2]
              have hjm1 : j - 1 + 1 = j := by omega
              intro x hx
              simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
              rcases hx with hx_e | rfl
              · exact Or.inl hx_e
              · right; right; simp [hjm1]
            have hsub_j : ({u, v} : Finset (Fin K₁.n)) ∪ {v_new} ⊆ tetFinset (ts[j]'hj_lt_k) := by
              rw [← hj_eq, (hStep j hj_lt_k (by omega) (by omega)).2.2.2.2.2]
              intro x hx
              simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
              rcases hx with hx_e | rfl
              · exact Or.inl hx_e
              · exact Or.inr (Or.inl rfl)
            have hsub_new : ({u, v} : Finset (Fin K₁.n)) ∪ {v_new} ⊆ tetFinset t_new := by
              rw [htet_new]
              intro x hx
              simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
              rcases hx with hx_e | rfl
              · exact Or.inl hx_e
              · exact Or.inr (Or.inr rfl)
            have hne_12 : ts[j - 1]'(by omega) ≠ ts[j]'hj_lt_k :=
              fun h => by have := (hts_nodup.getElem_inj_iff).mp h; omega
            have hne_13 : ts[j - 1]'(by omega) ≠ t_new :=
              fun h => ht_new_not_ts (h ▸ List.getElem_mem _)
            have hne_23 : ts[j]'hj_lt_k ≠ t_new :=
              fun h => ht_new_not_ts (h ▸ List.getElem_mem _)
            exact hFaceAtMost2 ({u, v} ∪ {v_new}) _ _ _
              (he_union_card v_new hv_new_e)
              (hStep (j - 1) (by omega) (by omega) (by omega)).1
              (hStep j hj_lt_k (by omega) (by omega)).1 ht_new_mem
              hsub_jm1 hsub_j hsub_new hne_12 hne_13 hne_23
      have hvs_new_nodup : (vs ++ [v_new]).Nodup :=
        hvs_nodup.append (List.nodup_singleton _)
          (fun x hx hx_s => hv_new_not_vs ((List.mem_singleton.mp hx_s) ▸ hx))
      refine ⟨t_new, v_new, by simp, by simp [hvs_len], hts_new_nodup, hvs_new_nodup,
        ?_, ?_, ?_, ?_⟩
      · intro _h0
        rw [List.getElem_append_left (by omega : 0 < vs.length)]
        exact hv0_D (by omega)
      · intro _h0v _h0t t ht hsub hsb
        rw [List.getElem_append_left (by omega : 0 < vs.length)] at hsub
        rw [List.getElem_append_left (by omega : 0 < ts.length)]
        exact hSeedU (by omega) (by omega) t ht hsub hsb
      · intro r hr hv0 hv1
        have hr_bound : r < ts.length + 1 := by simpa using hr
        by_cases hrk : r < ts.length
        · rw [List.getElem_append_left hrk,
              List.getElem_append_left (by omega : r < vs.length),
              List.getElem_append_left (by omega : r + 1 < vs.length)]
          exact hStep r hrk (by omega) (by omega)
        · have hr_eq : r = ts.length := by omega
          have hts_k : (ts ++ [t_new])[r]'hr = t_new := by
            rw [List.getElem_append_right (by omega : ts.length ≤ r)]
            simp [hr_eq]
          have hvs_k : (vs ++ [v_new])[r]'hv0 = vs[ts.length]'hL := by
            rw [List.getElem_append_left (by omega : r < vs.length)]
            simp [hr_eq]
          have hvs_k1 : (vs ++ [v_new])[r + 1]'hv1 = v_new := by
            rw [List.getElem_append_right (by omega : vs.length ≤ r + 1)]
            simp [hr_eq, hvs_len]
          rw [hts_k, hvs_k, hvs_k1]
          exact ⟨ht_new_mem, hside_new, by simpa [hk_eq] using hvk_e, hv_new_e, hv_new_ne, htet_new⟩
      · intro r hr hv1
        have hr_bound : r + 1 < ts.length + 1 := by simpa using hr
        by_cases hrk : r + 1 < ts.length
        · rw [List.getElem_append_left (by omega : r + 1 < vs.length),
              List.getElem_append_left hrk,
              List.getElem_append_left (Nat.lt_of_succ_lt hrk)]
          exact hInt r hrk (by omega)
        · have hr_eq : r + 1 = ts.length := by omega
          have hvs_r1 : (vs ++ [v_new])[r + 1]'hv1 = vs[ts.length]'hL := by
            rw [List.getElem_append_left (by omega : r + 1 < vs.length)]
            congr 1
          have hts_r1 : (ts ++ [t_new])[r + 1]'hr = t_new := by
            rw [List.getElem_append_right (by omega : ts.length ≤ r + 1)]
            simp [hr_eq]
          have hts_r : (ts ++ [t_new])[r]'(Nat.lt_of_succ_lt hr) = ts[ts.length - 1]'hk_prev := by
            rw [List.getElem_append_left (by omega : r < ts.length)]
            congr 1; omega
          rw [hvs_r1, hts_r1, hts_r]
          exact ⟨hvL_notD, hNotBdryL, ht_new_ne⟩
    have hBuildMaxWalk : ∀ rem : ℕ, ∀ ts vs, zhUdebhcIsEdgeWalk K₁ DVerts sideOfTet {u, v} b ts vs →
        K₁.tets.length - ts.length ≤ rem →
        ∃ ts' vs', zhUdebhcIsEdgeWalk K₁ DVerts sideOfTet {u, v} b ts' vs' ∧
          (∀ h0 : 0 < ts.length, ∀ h0' : 0 < ts'.length, ts'[0]'h0' = ts[0]'h0) ∧
          (∀ h0 : 0 < vs.length, ∀ h0' : 0 < vs'.length, vs'[0]'h0' = vs[0]'h0) ∧
          (∀ hL : ts'.length < vs'.length,
            vs'[ts'.length]'hL ∈ DVerts ∨
              K₁.isBdryFace (({u, v} : Finset (Fin K₁.n)) ∪ {vs'[ts'.length]'hL})) := by
      intro rem
      induction rem with
      | zero =>
        intro ts vs hW hRem
        have hFuel := hWalkFuelBound ts vs hW
        omega
      | succ rem ih =>
        intro ts vs hW _hRem
        have hL : ts.length < vs.length := by have := hW.2.1; omega
        by_cases hStop : vs[ts.length]'hL ∈ DVerts ∨
            K₁.isBdryFace (({u, v} : Finset (Fin K₁.n)) ∪ {vs[ts.length]'hL})
        · exact ⟨ts, vs, hW, fun _ _ => rfl, fun _ _ => rfl, fun _ => hStop⟩
        · rw [not_or] at hStop
          obtain ⟨t_new, v_new, hW'⟩ := hWalkExtend ts vs hW hL hStop.1 hStop.2
          have hRem' : K₁.tets.length - (ts ++ [t_new]).length ≤ rem := by
            have hFuel' := hWalkFuelBound (ts ++ [t_new]) (vs ++ [v_new]) hW'
            simp only [List.length_append, List.length_singleton] at hFuel' ⊢
            omega
          obtain ⟨ts', vs', hW_fin, ht0, hv0, hMax⟩ := ih (ts ++ [t_new]) (vs ++ [v_new]) hW' hRem'
          refine ⟨ts', vs', hW_fin, ?_, ?_, hMax⟩
          · intro h0 h0'
            rw [ht0 (by simp) h0', List.getElem_append_left h0]
          · intro h0 h0'
            rw [hv0 (by simp) h0', List.getElem_append_left h0]
    refine ⟨hWalkFuelBound, ?_⟩
    intro dTriSet t_seed hdc3 he_d hd_D ht_seed hd_tseed hsb_seed hSeedU
    have hc_sdiff : (dTriSet \ {u, v}).card = 1 := by
      have hadd := Finset.card_sdiff_add_card_eq_card he_d
      omega
    obtain ⟨c₀, hc₀_eq⟩ := Finset.card_eq_one.mp hc_sdiff
    have hc₀_mem : c₀ ∈ dTriSet \ {u, v} := by rw [hc₀_eq]; simp
    rw [Finset.mem_sdiff] at hc₀_mem
    have hd_eq : dTriSet = {u, v} ∪ {c₀} := by
      have hun := Finset.union_sdiff_of_subset he_d
      rw [hc₀_eq] at hun
      exact hun.symm
    obtain ⟨w₀, _, _, _, hw₀_e, htet_seed_d, _⟩ :=
      hStepCompl t_seed dTriSet ht_seed he_d hd_tseed hdc3
    have hw₀_notD : w₀ ∉ DVerts := by
      intro hw₀D
      apply hNotSubD t_seed ht_seed
      rw [htet_seed_d]
      intro x hx
      simp only [Finset.mem_union, Finset.mem_singleton] at hx
      rcases hx with hxd | rfl
      · exact hd_D hxd
      · exact hw₀D
    have hc₀_D : c₀ ∈ DVerts := hd_D hc₀_mem.1
    have hc₀_ne_w₀ : c₀ ≠ w₀ := fun h => hw₀_notD (h ▸ hc₀_D)
    have htet_seed : tetFinset t_seed = {u, v} ∪ {c₀, w₀} := by
      rw [htet_seed_d, hd_eq]
      ext x; simp; tauto
    have hW0 : zhUdebhcIsEdgeWalk K₁ DVerts sideOfTet {u, v} b [t_seed] [c₀, w₀] := by
      refine ⟨by simp, by simp, List.nodup_singleton _, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hc₀_ne_w₀]
      · intro _; simpa using hc₀_D
      · intro _ _ t ht hsub hsb
        simp only [List.getElem_cons_zero] at hsub ⊢
        exact hSeedU t ht (hd_eq ▸ hsub) hsb
      · intro r hr _hv0 _hv1
        have hr0 : r = 0 := by simp at hr; omega
        simp only [hr0, List.getElem_cons_zero, List.getElem_cons_succ]
        exact ⟨ht_seed, hsb_seed, hc₀_mem.2, hw₀_e, hc₀_ne_w₀, htet_seed⟩
      · intro r hr; simp at hr
    obtain ⟨ts, vs, hW, ht0_eq, hv0_eq, hMax⟩ :=
      hBuildMaxWalk K₁.tets.length [t_seed] [c₀, w₀] hW0 (by simp)
    exact ⟨c₀, ts, vs, hd_eq, hW,
      fun h0 => ht0_eq (by simp) h0,
      fun h0 => hv0_eq (by simp) h0,
      hMax⟩
  have hS3Eval : ∀ {N_base : ℕ} (K₁ : ZHLoopMan3 N_base) (DVerts : Finset (Fin K₁.n))
      (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
      (u v : Fin K₁.n) (b : Bool),
      u ∈ DVerts → v ∈ DVerts → u ≠ v →
      (K₁.tets.map tetFinset).Nodup →
      (∀ t ∈ K₁.tets, (tetFinset t).card = 4) →
      (∀ t ∈ K₁.tets, ¬ (tetFinset t ⊆ DVerts)) →
      (∀ f : Finset (Fin K₁.n), f.card = 3 → K₁.isSimplexOf f →
        (K₁.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 ∨
        (K₁.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 2) →
      (let e : Finset (Fin K₁.n) := {u, v}
       let lkEdges := (K₁.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
       let lkVerts := Finset.univ.filter (fun x => ∃ s ∈ lkEdges, x ∈ s)
       IsSimpleGraphConn lkVerts lkEdges) →
      (∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets,
        u ∈ tetFinset t₁ → u ∈ tetFinset t₂ →
        ∀ w : Fin K₁.n, w ∉ DVerts → w ∈ tetFinset t₁ → w ∈ tetFinset t₂ →
          sideOfTet t₁ = sideOfTet t₂) →
      (∃ t_opp ∈ K₁.tets, sideOfTet t_opp = !b) →
      ∀ (ts : List (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)) (vs : List (Fin K₁.n)),
        zhUdebhcIsEdgeWalk K₁ DVerts sideOfTet {u, v} b ts vs →
        (∀ hL : ts.length < vs.length,
          vs[ts.length]'hL ∈ DVerts ∨
            K₁.isBdryFace (({u, v} : Finset (Fin K₁.n)) ∪ {vs[ts.length]'hL})) →
        (∀ (h0v : 0 < vs.length) (h0t : 0 < ts.length),
          zhWalkEdgeLink K₁ DVerts {u, v} K₁.tets.length ({u, v} ∪ {vs[0]'h0v}) (ts[0]'h0t) =
            zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs) ∧
        (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs).Nodup ∧
        (∀ h0 : 0 < (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs).length, ∀ ht0 : 0 < ts.length,
          (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs)[0]'h0 = tetFinset (ts[0]'ht0)) ∧
        (∀ m : Fin (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs).length,
          (m.val % 2 = 0 →
            ((zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs)[m.val]'m.isLt).card = 4 ∧
            (∃ t₁ ∈ K₁.tets, sideOfTet t₁ = b ∧ ({u, v} : Finset (Fin K₁.n)) ⊆ tetFinset t₁ ∧
              (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs)[m.val]'m.isLt = tetFinset t₁ ∧
              ∃ w ∈ tetFinset t₁, w ∉ DVerts) ∧
            (0 < m.val → m.val + 1 < (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs).length →
              ((zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs)[m.val]'m.isLt) ∩ DVerts = {u, v})) ∧
          (m.val % 2 = 1 →
            ((zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs)[m.val]'m.isLt).card = 3 ∧
            ∃ w ∉ DVerts, (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs)[m.val]'m.isLt = {u, v, w})) ∧
        (∀ m : ℕ, ∀ hm : m + 1 < (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs).length,
          (m % 2 = 0 →
            (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs)[m + 1]'hm ⊂
              (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs)[m]'(Nat.lt_of_succ_lt hm)) ∧
          (m % 2 = 1 →
            (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs)[m]'(Nat.lt_of_succ_lt hm) ⊂
              (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs)[m + 1]'hm)) ∧
        (∀ m : ℕ, ∀ hm : m + 1 < (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs).length,
          ¬ K₁.isBdryFace ((zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs)[m]'(Nat.lt_of_succ_lt hm))) ∧
        ((∀ z ∈ DVerts, ∀ t ∈ K₁.tets, ({u, v} : Finset (Fin K₁.n)) ⊆ tetFinset t → sideOfTet t = b →
            z ∈ tetFinset t \ {u, v} → t ∈ ts) →
          ∀ t₁ ∈ K₁.tets, sideOfTet t₁ = b → ({u, v} : Finset (Fin K₁.n)) ⊆ tetFinset t₁ →
            ∀ w ∈ tetFinset t₁, w ∉ DVerts →
              ∃ m : ℕ, ∃ hm : m + 1 < (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs).length,
                ({(zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs)[m]'(Nat.lt_of_succ_lt hm),
                  (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs)[m + 1]'hm} : Set (Finset (Fin K₁.n))) =
                  ({({u, v, w} : Finset (Fin K₁.n)), tetFinset t₁} : Set (Finset (Fin K₁.n)))) := by
    intro N_base K₁ DVerts sideOfTet u v b hu hv huv hNodupMap hCard4 hNotSubD hFaceDeg
      hEdgeConn hSideStep hOpp ts vs hW hMax
    obtain ⟨_, hTetInj, hStepCompl, hFaceAtMost2, hFilterStep⟩ :=
      hS3Prim K₁ {u, v} hNodupMap hCard4 hFaceDeg
    have hWalkFuelBound := (hS3Build K₁ DVerts sideOfTet u v b huv
      hNodupMap hCard4 hNotSubD hFaceDeg hSideStep hOpp).1
    have he_card : ({u, v} : Finset (Fin K₁.n)).card = 2 := Finset.card_pair huv
    have he_subD : ({u, v} : Finset (Fin K₁.n)) ⊆ DVerts := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have he_union : ∀ w : Fin K₁.n, ({u, v} : Finset (Fin K₁.n)) ∪ {w} = {u, v, w} := by
      intro w; ext x; simp
    have he_union_card : ∀ w : Fin K₁.n, w ∉ ({u, v} : Finset (Fin K₁.n)) →
        (({u, v} : Finset (Fin K₁.n)) ∪ {w}).card = 3 := by
      intro w hw
      have heq : ({u, v} : Finset (Fin K₁.n)) ∪ {w} = insert w {u, v} := by ext x; simp; tauto
      rw [heq, Finset.card_insert_of_notMem hw, he_card]
    have he_union_inj : ∀ a c : Fin K₁.n,
        a ∉ ({u, v} : Finset (Fin K₁.n)) → c ∉ ({u, v} : Finset (Fin K₁.n)) →
        ({u, v} : Finset (Fin K₁.n)) ∪ {a} = {u, v} ∪ {c} → a = c := by
      intro a c ha _hc hEq
      have hmem : a ∈ ({u, v} : Finset (Fin K₁.n)) ∪ {c} := by rw [← hEq]; simp
      simp only [Finset.mem_union, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact absurd h1 ha
      · exact h2
    have he_union_subD : ∀ w : Fin K₁.n,
        ({u, v} : Finset (Fin K₁.n)) ∪ {w} ⊆ DVerts ↔ w ∈ DVerts := by
      intro w
      constructor
      · intro h; exact h (by simp)
      · intro hw x hx
        simp only [Finset.mem_union, Finset.mem_singleton] at hx
        rcases hx with hx_e | rfl
        · exact he_subD hx_e
        · exact hw
    obtain ⟨hL_ge1, hvs_len, hts_nodup, hvs_nodup, hv0_D, _hSeedU, hStep, hInt⟩ := hW
    have hL_vs : ts.length < vs.length := by omega
    have hch_def : zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs =
        (List.range (if vs[ts.length]'hL_vs ∈ DVerts then 2 * ts.length - 1 else 2 * ts.length)).map
          (fun m =>
            if m % 2 = 0 then
              if hm : m / 2 < ts.length then tetFinset (ts[m / 2]'hm) else ∅
            else
              if hm : m / 2 + 1 < vs.length then {u, v} ∪ {vs[m / 2 + 1]'hm} else ∅) := by
      simp only [zhUdebhcMkAltChain, hL_vs, ↓reduceDIte]
    have hch_len : (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs).length =
        (if vs[ts.length]'hL_vs ∈ DVerts then 2 * ts.length - 1 else 2 * ts.length) := by
      rw [hch_def, List.length_map, List.length_range]
    have hch_bounds : 2 * ts.length - 1 ≤ (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs).length ∧
        (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs).length ≤ 2 * ts.length := by
      rw [hch_len]; split_ifs <;> omega
    have hGetEven : ∀ (m : ℕ) (hm : m < (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs).length), m % 2 = 0 →
        ∃ hr : m / 2 < ts.length,
          (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs)[m]'hm = tetFinset (ts[m / 2]'hr) := by
      intro m hm hp
      have hr : m / 2 < ts.length := by omega
      refine ⟨hr, ?_⟩
      simp [hch_def, hp, hr]
    have hGetOdd : ∀ (m : ℕ) (hm : m < (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs).length), m % 2 = 1 →
        ∃ hv1 : m / 2 + 1 < vs.length,
          vs[m / 2 + 1]'hv1 ∉ DVerts ∧
          vs[m / 2 + 1]'hv1 ∉ ({u, v} : Finset (Fin K₁.n)) ∧
          (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs)[m]'hm = {u, v} ∪ {vs[m / 2 + 1]'hv1} := by
      intro m hm hp
      have hv1 : m / 2 + 1 < vs.length := by omega
      have hnotD : vs[m / 2 + 1]'hv1 ∉ DVerts := by
        by_cases hlt : m / 2 + 1 < ts.length
        · exact (hInt (m / 2) hlt hv1).1
        · have hm_len := hm
          rw [hch_len] at hm_len
          have heqL : m / 2 + 1 = ts.length := by split_ifs at hm_len <;> omega
          have hvL_notD : vs[ts.length]'hL_vs ∉ DVerts := by
            intro hvL_D
            simp only [hvL_D, ↓reduceIte] at hm_len
            omega
          simpa [heqL] using hvL_notD
      have hnotE : vs[m / 2 + 1]'hv1 ∉ ({u, v} : Finset (Fin K₁.n)) :=
        fun he_in => hnotD (he_subD he_in)
      refine ⟨hv1, hnotD, hnotE, ?_⟩
      have hp0 : ¬ (m % 2 = 0) := by omega
      simp [hch_def, hp0, hv1]
    have hEval : ∀ (h0v : 0 < vs.length) (h0t : 0 < ts.length),
        zhWalkEdgeLink K₁ DVerts {u, v} K₁.tets.length ({u, v} ∪ {vs[0]'h0v}) (ts[0]'h0t) =
          zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs := by
      intro _h0v h0t
      have hSuf : ∀ rem : ℕ, ∀ r : ℕ, ∀ hr : r < ts.length, ts.length - 1 - r ≤ rem →
          ∀ fuel : ℕ, ts.length - r ≤ fuel →
            zhWalkEdgeLink K₁ DVerts {u, v} fuel ({u, v} ∪ {vs[r]'(by omega)}) (ts[r]'hr) =
              (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs).drop (2 * r) := by
        intro rem
        induction rem with
        | zero =>
          intro r hr hrem fuel hfuel
          have hr_eq : r = ts.length - 1 := by omega
          obtain ⟨f, hf_eq⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
          rw [hf_eq]
          obtain ⟨ht_r, _, hvr_e, hvr1_e, _, htet_r⟩ := hStep r hr (by omega) (by omega)
          have hsub_r : ({u, v} : Finset (Fin K₁.n)) ∪ {vs[r]'(by omega)} ⊆ tetFinset (ts[r]'hr) := by
            rw [htet_r]
            intro x hx
            simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
            rcases hx with hx_e | rfl
            · exact Or.inl hx_e
            · exact Or.inr (Or.inl rfl)
          have hf_next_eq : ({u, v} : Finset (Fin K₁.n)) ∪
              (tetFinset (ts[r]'hr) \ ({u, v} ∪ {vs[r]'(by omega)})) =
              {u, v} ∪ {vs[ts.length]'hL_vs} := by
            obtain ⟨y, hy_sdiff, _, hy_notf, _, htet_y, _⟩ :=
              hStepCompl (ts[r]'hr) ({u, v} ∪ {vs[r]'(by omega)}) ht_r
                Finset.subset_union_left hsub_r (he_union_card _ hvr_e)
            rw [hy_sdiff]
            have hy_in : y ∈ tetFinset (ts[r]'hr) := by rw [htet_y]; simp
            rw [htet_r] at hy_in
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hy_in
            rcases hy_in with h1 | h2 | h3
            · rcases h1 with rfl | rfl <;> exact absurd (by simp) hy_notf
            · exact absurd (Finset.mem_union_right _ (Finset.mem_singleton_self _)) (h2 ▸ hy_notf)
            · have hr1_L : r + 1 = ts.length := by omega
              congr 2
              simpa [hr1_L] using h3
          simp only [zhWalkEdgeLink, hf_next_eq]
          by_cases hvL_D : vs[ts.length]'hL_vs ∈ DVerts
          · have hsubD : ({u, v} : Finset (Fin K₁.n)) ∪ {vs[ts.length]'hL_vs} ⊆ DVerts :=
              (he_union_subD _).mpr hvL_D
            simp only [decide_eq_true hsubD, ↓reduceIte]
            have hlen_odd : (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs).length = 2 * ts.length - 1 := by
              rw [hch_len]; simp [hvL_D]
            have hdrop_len : ((zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs).drop (2 * r)).length = 1 := by
              simp [hlen_odd]; omega
            obtain ⟨s₀, hs₀⟩ := List.length_eq_one_iff.mp hdrop_len
            have hs₀_eq : s₀ = (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs)[2 * r]'(by omega) := by
              have hcons := @List.cons_getElem_drop_succ _
                (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs) (2 * r) (by omega)
              have hdrop_nil : (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs).drop (2 * r + 1) = [] := by
                rw [List.drop_eq_nil_iff]; omega
              rw [hdrop_nil, hs₀] at hcons
              exact (List.cons.inj hcons).1.symm
            obtain ⟨_, hEvEq⟩ := hGetEven (2 * r) (by omega) (by omega)
            have hd : (2 * r) / 2 = r := by omega
            rw [hs₀, hs₀_eq, hEvEq]
            simp [hd]
          · have hnot_subD : ¬ (({u, v} : Finset (Fin K₁.n)) ∪ {vs[ts.length]'hL_vs} ⊆ DVerts) :=
              fun h => hvL_D ((he_union_subD _).mp h)
            simp only [decide_eq_false hnot_subD, Bool.false_eq_true, ↓reduceIte]
            have hBdryL : K₁.isBdryFace (({u, v} : Finset (Fin K₁.n)) ∪ {vs[ts.length]'hL_vs}) := by
              rcases hMax hL_vs with h1 | h2
              · exact absurd h1 hvL_D
              · exact h2
            have hfL_sub : ({u, v} : Finset (Fin K₁.n)) ∪ {vs[ts.length]'hL_vs} ⊆
                tetFinset (ts[r]'hr) := by
              have hr1_L : r + 1 = ts.length := by omega
              rw [htet_r]
              intro x hx
              simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
              rcases hx with hx_e | rfl
              · exact Or.inl hx_e
              · right; right; simp [hr1_L]
            have hfL_card : (({u, v} : Finset (Fin K₁.n)) ∪ {vs[ts.length]'hL_vs}).card = 3 := by
              have hr1_L : r + 1 = ts.length := by omega
              exact he_union_card _ (by simpa [hr1_L] using hvr1_e)
            have hNil := ((hFilterStep (ts[r]'hr) ({u, v} ∪ {vs[ts.length]'hL_vs})
              ht_r hfL_card hfL_sub).1 hBdryL).1
            rw [hNil]
            have hlen_even : (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs).length = 2 * ts.length := by
              rw [hch_len]; simp [hvL_D]
            have h2r_lt : 2 * r + 1 < (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs).length := by omega
            have hdrop_nil : (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs).drop (2 * r + 2) = [] := by
              rw [List.drop_eq_nil_iff]; omega
            have h1 := @List.cons_getElem_drop_succ _
              (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs) (2 * r) (Nat.lt_of_succ_lt h2r_lt)
            have h2 := @List.cons_getElem_drop_succ _
              (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs) (2 * r + 1) h2r_lt
            rw [hdrop_nil] at h2
            obtain ⟨_, hEvEq⟩ := hGetEven (2 * r) (Nat.lt_of_succ_lt h2r_lt) (by omega)
            obtain ⟨_, _, _, hOdEq⟩ := hGetOdd (2 * r + 1) h2r_lt (by omega)
            rw [← h1, ← h2, hEvEq, hOdEq]
            have hd0 : (2 * r) / 2 = r := by omega
            have hd1 : (2 * r + 1) / 2 + 1 = ts.length := by omega
            simp [hd0, hd1]
        | succ rem ih =>
          intro r hr hrem fuel hfuel
          by_cases hr_end : r = ts.length - 1
          · exact ih r hr (by omega) fuel hfuel
          · have hr1_lt : r + 1 < ts.length := by omega
            obtain ⟨f, hf_eq⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
            rw [hf_eq]
            obtain ⟨ht_r, _, hvr_e, hvr1_e, _, htet_r⟩ := hStep r hr (by omega) (by omega)
            obtain ⟨hvr1_notD, hvr1_notBdry, hts_r1_ne⟩ := hInt r hr1_lt (by omega)
            have hsub_r : ({u, v} : Finset (Fin K₁.n)) ∪ {vs[r]'(by omega)} ⊆ tetFinset (ts[r]'hr) := by
              rw [htet_r]
              intro x hx
              simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
              rcases hx with hx_e | rfl
              · exact Or.inl hx_e
              · exact Or.inr (Or.inl rfl)
            have hf_next_eq : ({u, v} : Finset (Fin K₁.n)) ∪
                (tetFinset (ts[r]'hr) \ ({u, v} ∪ {vs[r]'(by omega)})) =
                {u, v} ∪ {vs[r + 1]'(by omega)} := by
              obtain ⟨y, hy_sdiff, _, hy_notf, _, htet_y, _⟩ :=
                hStepCompl (ts[r]'hr) ({u, v} ∪ {vs[r]'(by omega)}) ht_r
                  Finset.subset_union_left hsub_r (he_union_card _ hvr_e)
              rw [hy_sdiff]
              have hy_in : y ∈ tetFinset (ts[r]'hr) := by rw [htet_y]; simp
              rw [htet_r] at hy_in
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hy_in
              rcases hy_in with h1 | h2 | h3
              · rcases h1 with rfl | rfl <;> exact absurd (by simp) hy_notf
              · exact absurd (Finset.mem_union_right _ (Finset.mem_singleton_self _)) (h2 ▸ hy_notf)
              · rw [h3]
            simp only [zhWalkEdgeLink, hf_next_eq]
            have hnot_subD : ¬ (({u, v} : Finset (Fin K₁.n)) ∪ {vs[r + 1]'(by omega)} ⊆ DVerts) :=
              fun h => hvr1_notD ((he_union_subD _).mp h)
            simp only [decide_eq_false hnot_subD, Bool.false_eq_true, ↓reduceIte]
            have hsub_r_next : ({u, v} : Finset (Fin K₁.n)) ∪ {vs[r + 1]'(by omega)} ⊆
                tetFinset (ts[r]'hr) := by
              rw [htet_r]
              intro x hx
              simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
              rcases hx with hx_e | rfl
              · exact Or.inl hx_e
              · exact Or.inr (Or.inr rfl)
            obtain ⟨t_nx, _, hRemSingleton, _, _, _, hPairOnly⟩ :=
              (hFilterStep (ts[r]'hr) ({u, v} ∪ {vs[r + 1]'(by omega)}) ht_r
                (he_union_card _ hvr1_e) hsub_r_next).2 hvr1_notBdry
            have hsub_r1 : ({u, v} : Finset (Fin K₁.n)) ∪ {vs[r + 1]'(by omega)} ⊆
                tetFinset (ts[r + 1]'hr1_lt) := by
              rw [(hStep (r + 1) hr1_lt (by omega) (by omega)).2.2.2.2.2]
              intro x hx
              simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
              rcases hx with hx_e | rfl
              · exact Or.inl hx_e
              · exact Or.inr (Or.inl rfl)
            have htnx_eq : ts[r + 1]'hr1_lt = t_nx := by
              rcases hPairOnly _ (hStep (r + 1) hr1_lt (by omega) (by omega)).1 hsub_r1 with h1 | h2
              · exact absurd h1 hts_r1_ne
              · exact h2
            rw [hRemSingleton, ← htnx_eq]
            dsimp only
            have hRec := ih (r + 1) hr1_lt (by omega) f (by omega)
            rw [hRec]
            have h2r_lt : 2 * r + 1 < (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs).length := by omega
            have h1 := @List.cons_getElem_drop_succ _
              (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs) (2 * r) (Nat.lt_of_succ_lt h2r_lt)
            have h2 := @List.cons_getElem_drop_succ _
              (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs) (2 * r + 1) h2r_lt
            have h2r2 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
            obtain ⟨_, hEvEq⟩ := hGetEven (2 * r) (Nat.lt_of_succ_lt h2r_lt) (by omega)
            obtain ⟨_, _, _, hOdEq⟩ := hGetOdd (2 * r + 1) h2r_lt (by omega)
            rw [h2r2, ← h1, ← h2, hEvEq, hOdEq]
            have hd0 : (2 * r) / 2 = r := by omega
            have hd1 : (2 * r + 1) / 2 + 1 = r + 1 := by omega
            simp [hd0, hd1]
      have hFuel0 : ts.length - 0 ≤ K₁.tets.length := by
        have := hWalkFuelBound ts vs ⟨hL_ge1, hvs_len, hts_nodup, hvs_nodup, hv0_D, _hSeedU, hStep, hInt⟩
        omega
      simpa using hSuf (ts.length - 1) 0 h0t le_rfl K₁.tets.length hFuel0
    have hChProps : ∀ m : Fin (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs).length,
        (m.val % 2 = 0 →
          ((zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs)[m.val]'m.isLt).card = 4 ∧
          (∃ t₁ ∈ K₁.tets, sideOfTet t₁ = b ∧ ({u, v} : Finset (Fin K₁.n)) ⊆ tetFinset t₁ ∧
            (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs)[m.val]'m.isLt = tetFinset t₁ ∧
            ∃ w ∈ tetFinset t₁, w ∉ DVerts) ∧
          (0 < m.val → m.val + 1 < (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs).length →
            ((zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs)[m.val]'m.isLt) ∩ DVerts = {u, v})) ∧
        (m.val % 2 = 1 →
          ((zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs)[m.val]'m.isLt).card = 3 ∧
          ∃ w ∉ DVerts, (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs)[m.val]'m.isLt = {u, v, w}) := by
      intro m
      refine ⟨?_, ?_⟩
      · intro hp
        obtain ⟨hr, hEq⟩ := hGetEven m.val m.isLt hp
        obtain ⟨ht_r, hsb_r, _, _, _, htet_r⟩ := hStep (m.val / 2) hr (by omega) (by omega)
        have he_sub_r : ({u, v} : Finset (Fin K₁.n)) ⊆ tetFinset (ts[m.val / 2]'hr) := by
          rw [htet_r]; exact Finset.subset_union_left
        have hw_ex : ∃ w ∈ tetFinset (ts[m.val / 2]'hr), w ∉ DVerts := by
          by_contra hAll
          rw [not_exists] at hAll
          exact hNotSubD _ ht_r (fun x hx => Decidable.not_not.mp fun hnx => hAll x ⟨hx, hnx⟩)
        refine ⟨hEq ▸ hCard4 _ ht_r, ⟨ts[m.val / 2]'hr, ht_r, hsb_r, he_sub_r, hEq, hw_ex⟩, ?_⟩
        intro hm_pos hm1_lt
        have hvr_notD : vs[m.val / 2]'(by omega) ∉ DVerts := by
          simpa [show m.val / 2 - 1 + 1 = m.val / 2 by omega] using
            (hInt (m.val / 2 - 1) (by omega) (by omega)).1
        have hvr1_notD : vs[m.val / 2 + 1]'(by omega) ∉ DVerts := by
          obtain ⟨_, hnotD, _, _⟩ := hGetOdd (m.val + 1) hm1_lt (by omega)
          have hd : (m.val + 1) / 2 + 1 = m.val / 2 + 1 := by omega
          simpa [hd] using hnotD
        rw [hEq, htet_r]
        ext x
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx_e | rfl | rfl, hxD⟩
          · exact hx_e
          · exact absurd hxD hvr_notD
          · exact absurd hxD hvr1_notD
        · rintro (rfl | rfl)
          · exact ⟨Or.inl (Or.inl rfl), hu⟩
          · exact ⟨Or.inl (Or.inr rfl), hv⟩
      · intro hp
        obtain ⟨hv1, hnotD, hnotE, hEq⟩ := hGetOdd m.val m.isLt hp
        rw [hEq]
        exact ⟨he_union_card _ hnotE, ⟨vs[m.val / 2 + 1]'hv1, hnotD, he_union _⟩⟩
    have hChNodup : (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j hEq
      by_cases hpi : i.val % 2 = 0 <;> by_cases hpj : j.val % 2 = 0
      · obtain ⟨hri, hEqi⟩ := hGetEven i.val i.isLt hpi
        obtain ⟨hrj, hEqj⟩ := hGetEven j.val j.isLt hpj
        change (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs)[i.val]'i.isLt =
          (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs)[j.val]'j.isLt at hEq
        rw [hEqi, hEqj] at hEq
        have ht_eq := hTetInj _ (hStep _ hri (by omega) (by omega)).1 _
          (hStep _ hrj (by omega) (by omega)).1 hEq
        have hr_eq := (hts_nodup.getElem_inj_iff).mp ht_eq
        exact Fin.ext (by omega)
      · have hc4 := (hChProps i).1 hpi |>.1
        have hc3 := (hChProps j).2 (by omega) |>.1
        change (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs)[i.val]'i.isLt =
          (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs)[j.val]'j.isLt at hEq
        rw [hEq] at hc4; omega
      · have hc3 := (hChProps i).2 (by omega) |>.1
        have hc4 := (hChProps j).1 hpj |>.1
        change (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs)[i.val]'i.isLt =
          (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs)[j.val]'j.isLt at hEq
        rw [hEq] at hc3; omega
      · obtain ⟨_, _, hnotEi, hEqi⟩ := hGetOdd i.val i.isLt (by omega)
        obtain ⟨_, _, hnotEj, hEqj⟩ := hGetOdd j.val j.isLt (by omega)
        change (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs)[i.val]'i.isLt =
          (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs)[j.val]'j.isLt at hEq
        rw [hEqi, hEqj] at hEq
        have hv_eq := he_union_inj _ _ hnotEi hnotEj hEq
        have hidx := (hvs_nodup.getElem_inj_iff).mp hv_eq
        exact Fin.ext (by omega)
    refine ⟨hEval, hChNodup, ?_, hChProps, ?_, ?_, ?_⟩
    · intro h0 _ht0
      obtain ⟨_, hEq⟩ := hGetEven 0 h0 rfl
      exact hEq
    · intro m hm
      refine ⟨?_, ?_⟩
      · intro hp
        obtain ⟨hr, hEqi⟩ := hGetEven m (Nat.lt_of_succ_lt hm) hp
        obtain ⟨_, _, _, hEq1⟩ := hGetOdd (m + 1) hm (by omega)
        have hd : (m + 1) / 2 + 1 = m / 2 + 1 := by omega
        rw [hEqi, hEq1, Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · rw [(hStep (m / 2) hr (by omega) (by omega)).2.2.2.2.2]
          intro x hx
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
          rcases hx with hx_e | rfl
          · exact Or.inl hx_e
          · right; right; simp [hd]
        · intro hSame
          have hc3 := he_union_card _ (hStep (m / 2) hr (by omega) (by omega)).2.2.2.1
          have hc4 := hCard4 _ (hStep (m / 2) hr (by omega) (by omega)).1
          have hSame' : ({u, v} : Finset (Fin K₁.n)) ∪ {vs[m / 2 + 1]'(by omega)} =
              tetFinset (ts[m / 2]'hr) := by
            simpa [hd] using hSame
          rw [hSame'] at hc3; omega
      · intro hp
        obtain ⟨_, _, _, hEqi⟩ := hGetOdd m (Nat.lt_of_succ_lt hm) hp
        obtain ⟨hr1, hEq1⟩ := hGetEven (m + 1) hm (by omega)
        have hd : m / 2 + 1 = (m + 1) / 2 := by omega
        rw [hEqi, hEq1, Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · rw [(hStep ((m + 1) / 2) hr1 (by omega) (by omega)).2.2.2.2.2]
          intro x hx
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
          rcases hx with hx_e | rfl
          · exact Or.inl hx_e
          · right; left; simp [hd]
        · intro hSame
          have hc3 := he_union_card _ (hStep ((m + 1) / 2) hr1 (by omega) (by omega)).2.2.1
          have hc4 := hCard4 _ (hStep ((m + 1) / 2) hr1 (by omega) (by omega)).1
          have hSame' : ({u, v} : Finset (Fin K₁.n)) ∪ {vs[(m + 1) / 2]'(by omega)} =
              tetFinset (ts[(m + 1) / 2]'hr1) := by
            simpa [← hd] using hSame
          rw [hSame'] at hc3; omega
    · intro m hm hBdry
      by_cases hp : m % 2 = 0
      · have hc4 := ((hChProps ⟨m, Nat.lt_of_succ_lt hm⟩).1 hp).1
        have hc3 := hBdry.1
        dsimp at hc4; omega
      · obtain ⟨hv1, _, _, hEq⟩ := hGetOdd m (Nat.lt_of_succ_lt hm) (by omega)
        have hr1_lt : m / 2 + 1 < ts.length := by omega
        rw [hEq] at hBdry
        exact (hInt (m / 2) hr1_lt hv1).2.1 hBdry
    · intro hDVertsInTs t₁ ht₁ hsb₁ he_t₁ w hw_t₁ hw_notD
      have hTsSubVs : ∀ t ∈ ts, ∀ z ∈ tetFinset t \ {u, v}, z ∈ vs := by
        intro t ht z hz
        obtain ⟨r, hr, htr⟩ := List.mem_iff_getElem.mp ht
        rw [← htr, (hStep r hr (by omega) (by omega)).2.2.2.2.2, Finset.mem_sdiff] at hz
        rcases hz with ⟨hz_u, hz_ne⟩
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz_u
        rcases hz_u with h1 | rfl | rfl
        · rcases h1 with rfl | rfl <;> exact absurd (by simp) hz_ne
        · exact List.getElem_mem _
        · exact List.getElem_mem _
      have hNonDAllInTs : ∀ z ∈ vs, z ∉ DVerts →
          ∀ t ∈ K₁.tets, ({u, v} : Finset (Fin K₁.n)) ⊆ tetFinset t →
            z ∈ tetFinset t \ {u, v} → t ∈ ts := by
        intro z hz_vs hz_notD t ht het hzt
        obtain ⟨j, hj, hj_z⟩ := List.mem_iff_getElem.mp hz_vs
        have hj_pos : 0 < j := by
          rcases Nat.eq_zero_or_pos j with rfl | hp
          · exact absurd (hj_z ▸ hv0_D hj) hz_notD
          · exact hp
        have hfz_sub_t : ({u, v} : Finset (Fin K₁.n)) ∪ {vs[j]'hj} ⊆ tetFinset t := by
          rw [hj_z]
          intro x hx
          simp only [Finset.mem_union, Finset.mem_singleton] at hx
          rcases hx with hx_e | rfl
          · exact het hx_e
          · exact (Finset.mem_sdiff.mp hzt).1
        have hvj_notE : vs[j]'hj ∉ ({u, v} : Finset (Fin K₁.n)) :=
          hj_z ▸ (Finset.mem_sdiff.mp hzt).2
        by_cases hjL : j < ts.length
        · have hsub_jm1 : ({u, v} : Finset (Fin K₁.n)) ∪ {vs[j]'hj} ⊆
              tetFinset (ts[j - 1]'(by omega)) := by
            rw [(hStep (j - 1) (by omega) (by omega) (by omega)).2.2.2.2.2]
            have hjm1 : j - 1 + 1 = j := by omega
            intro x hx
            simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
            rcases hx with hx_e | rfl
            · exact Or.inl hx_e
            · right; right; simp [hjm1]
          have hsub_j : ({u, v} : Finset (Fin K₁.n)) ∪ {vs[j]'hj} ⊆ tetFinset (ts[j]'hjL) := by
            rw [(hStep j hjL (by omega) (by omega)).2.2.2.2.2]
            intro x hx
            simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
            rcases hx with hx_e | rfl
            · exact Or.inl hx_e
            · exact Or.inr (Or.inl rfl)
          by_contra ht_not
          have hne_12 : ts[j - 1]'(by omega) ≠ ts[j]'hjL :=
            fun h => by have := (hts_nodup.getElem_inj_iff).mp h; omega
          have hne_13 : ts[j - 1]'(by omega) ≠ t := fun h => ht_not (h ▸ List.getElem_mem _)
          have hne_23 : ts[j]'hjL ≠ t := fun h => ht_not (h ▸ List.getElem_mem _)
          exact hFaceAtMost2 ({u, v} ∪ {vs[j]'hj}) _ _ _
            (he_union_card _ hvj_notE)
            (hStep (j - 1) (by omega) (by omega) (by omega)).1
            (hStep j hjL (by omega) (by omega)).1 ht
            hsub_jm1 hsub_j hfz_sub_t hne_12 hne_13 hne_23
        · have hj_eq : j = ts.length := by omega
          have hvL_eq : vs[j]'hj = vs[ts.length]'hL_vs := by simp [hj_eq]
          have hBdryL : K₁.isBdryFace (({u, v} : Finset (Fin K₁.n)) ∪ {vs[ts.length]'hL_vs}) := by
            rcases hMax hL_vs with h1 | h2
            · exfalso
              have hzD : z ∈ DVerts := by rw [← hj_z, hvL_eq]; exact h1
              exact hz_notD hzD
            · exact h2
          have hsub_Lm1 : ({u, v} : Finset (Fin K₁.n)) ∪ {vs[ts.length]'hL_vs} ⊆
              tetFinset (ts[ts.length - 1]'(by omega)) := by
            rw [(hStep (ts.length - 1) (by omega) (by omega) (by omega)).2.2.2.2.2]
            have hLm1 : ts.length - 1 + 1 = ts.length := by omega
            intro x hx
            simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
            rcases hx with hx_e | rfl
            · exact Or.inl hx_e
            · right; right; simp [hLm1]
          have hOnly := ((hFilterStep (ts[ts.length - 1]'(by omega))
            ({u, v} ∪ {vs[ts.length]'hL_vs})
            (hStep (ts.length - 1) (by omega) (by omega) (by omega)).1
            (he_union_card _ (hvL_eq ▸ hvj_notE)) hsub_Lm1).1 hBdryL).2
          have ht_eq := hOnly t ht (hvL_eq ▸ hfz_sub_t)
          rw [ht_eq]
          exact List.getElem_mem _
      have ht₁_in_ts : t₁ ∈ ts := by
        by_contra ht₁_not_ts
        have hw_sdiff : w ∈ tetFinset t₁ \ {u, v} :=
          Finset.mem_sdiff.mpr ⟨hw_t₁, fun hwe => hw_notD (he_subD hwe)⟩
        have hw_not_vs : w ∉ vs :=
          fun hw_vs => ht₁_not_ts (hNonDAllInTs w hw_vs hw_notD t₁ ht₁ he_t₁ hw_sdiff)
        have hw_lk : w ∈ Finset.univ.filter (fun x =>
            ∃ s ∈ (K₁.tets.filter (fun t => decide (({u, v} : Finset (Fin K₁.n)) ⊆ tetFinset t))).map
              (fun t => tetFinset t \ {u, v}), x ∈ s) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map,
            List.mem_filter, decide_eq_true_eq]
          exact ⟨tetFinset t₁ \ {u, v}, ⟨t₁, ⟨ht₁, he_t₁⟩, rfl⟩, hw_sdiff⟩
        have hv1_sdiff : vs[1]'(by omega) ∈ tetFinset (ts[0]'hL_ge1) \ {u, v} := by
          rw [Finset.mem_sdiff, (hStep 0 hL_ge1 (by omega) (by omega)).2.2.2.2.2]
          exact ⟨by simp, (hStep 0 hL_ge1 (by omega) (by omega)).2.2.2.1⟩
        have hv1_lk : vs[1]'(by omega) ∈ Finset.univ.filter (fun x =>
            ∃ s ∈ (K₁.tets.filter (fun t => decide (({u, v} : Finset (Fin K₁.n)) ⊆ tetFinset t))).map
              (fun t => tetFinset t \ {u, v}), x ∈ s) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map,
            List.mem_filter, decide_eq_true_eq]
          exact ⟨tetFinset (ts[0]'hL_ge1) \ {u, v},
            ⟨ts[0]'hL_ge1, ⟨(hStep 0 hL_ge1 (by omega) (by omega)).1,
              by rw [(hStep 0 hL_ge1 (by omega) (by omega)).2.2.2.2.2]; exact Finset.subset_union_left⟩,
              rfl⟩, hv1_sdiff⟩
        have hPath := hEdgeConn.2 w hw_lk (vs[1]'(by omega)) hv1_lk
        have hStepP : ∀ x y : Fin K₁.n,
            (∃ s ∈ (K₁.tets.filter (fun t => decide (({u, v} : Finset (Fin K₁.n)) ⊆ tetFinset t))).map
              (fun t => tetFinset t \ {u, v}), x ∈ s ∧ y ∈ s) →
            (x ∉ vs ∧ ∃ t ∈ K₁.tets, ({u, v} : Finset (Fin K₁.n)) ⊆ tetFinset t ∧
              sideOfTet t = b ∧ x ∈ tetFinset t \ {u, v}) →
            (y ∉ vs ∧ ∃ t ∈ K₁.tets, ({u, v} : Finset (Fin K₁.n)) ⊆ tetFinset t ∧
              sideOfTet t = b ∧ y ∈ tetFinset t \ {u, v}) := by
          rintro x y ⟨s, hs, hxs, hys⟩ ⟨hx_not_vs, t_x, ht_x, he_tx, hsb_tx, hx_tx⟩
          simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hs
          obtain ⟨t_s, ⟨ht_s, he_ts⟩, hs_eq⟩ := hs
          rw [← hs_eq] at hxs hys
          have hx_notD : x ∉ DVerts := by
            intro hxD
            have htx_in := hDVertsInTs x hxD t_x ht_x he_tx hsb_tx hx_tx
            exact hx_not_vs (hTsSubVs t_x htx_in x hx_tx)
          have hsb_ts : sideOfTet t_s = b := by
            rw [← hsb_tx]
            exact hSideStep t_s ht_s t_x ht_x (he_ts (by simp)) (he_tx (by simp))
              x hx_notD (Finset.mem_sdiff.mp hxs).1 (Finset.mem_sdiff.mp hx_tx).1
          have hy_not_vs : y ∉ vs := by
            intro hy_vs
            by_cases hyD : y ∈ DVerts
            · have hts_in := hDVertsInTs y hyD t_s ht_s he_ts hsb_ts hys
              exact hx_not_vs (hTsSubVs t_s hts_in x hxs)
            · have hts_in := hNonDAllInTs y hy_vs hyD t_s ht_s he_ts hys
              exact hx_not_vs (hTsSubVs t_s hts_in x hxs)
          exact ⟨hy_not_vs, t_s, ht_s, he_ts, hsb_ts, hys⟩
        have hPropagate : ∀ x y : Fin K₁.n,
            Relation.ReflTransGen (fun a c =>
              ∃ s ∈ (K₁.tets.filter (fun t => decide (({u, v} : Finset (Fin K₁.n)) ⊆ tetFinset t))).map
                (fun t => tetFinset t \ {u, v}), a ∈ s ∧ c ∈ s) x y →
            (x ∉ vs ∧ ∃ t ∈ K₁.tets, ({u, v} : Finset (Fin K₁.n)) ⊆ tetFinset t ∧
              sideOfTet t = b ∧ x ∈ tetFinset t \ {u, v}) →
            (y ∉ vs ∧ ∃ t ∈ K₁.tets, ({u, v} : Finset (Fin K₁.n)) ⊆ tetFinset t ∧
              sideOfTet t = b ∧ y ∈ tetFinset t \ {u, v}) := by
          intro x y hrt hx
          induction hrt with
          | refl => exact hx
          | tail _ hstep ih => exact hStepP _ _ hstep ih
        have hPv1 := hPropagate w (vs[1]'(by omega)) hPath
          ⟨hw_not_vs, t₁, ht₁, he_t₁, hsb₁, hw_sdiff⟩
        exact hPv1.1 (List.getElem_mem _)
      obtain ⟨r, hr, hts_r_eq⟩ := List.mem_iff_getElem.mp ht₁_in_ts
      have hw_in_r : w ∈ ({u, v} : Finset (Fin K₁.n)) ∪ {vs[r]'(by omega), vs[r + 1]'(by omega)} := by
        rwa [← (hStep r hr (by omega) (by omega)).2.2.2.2.2, hts_r_eq]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw_in_r
      rcases hw_in_r with hw_e | hwr | hwr1
      · rcases hw_e with rfl | rfl
        · exact absurd hu hw_notD
        · exact absurd hv hw_notD
      · have hr_pos : 0 < r := by
          rcases Nat.eq_zero_or_pos r with rfl | hp
          · exact absurd (hwr ▸ hv0_D (by omega)) hw_notD
          · exact hp
        have hm1_lt : (2 * r - 1) + 1 < (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs).length := by omega
        refine ⟨2 * r - 1, hm1_lt, ?_⟩
        obtain ⟨hv_odd, _, _, hEqOdd⟩ := hGetOdd (2 * r - 1) (Nat.lt_of_succ_lt hm1_lt) (by omega)
        obtain ⟨hr_ev, hEqEv⟩ := hGetEven ((2 * r - 1) + 1) hm1_lt (by omega)
        have hd_odd : (2 * r - 1) / 2 + 1 = r := by omega
        have hd_ev : ((2 * r - 1) + 1) / 2 = r := by omega
        rw [hEqOdd, hEqEv]
        have h1 : ({u, v} : Finset (Fin K₁.n)) ∪ {vs[(2 * r - 1) / 2 + 1]'hv_odd} = {u, v, w} := by
          simp [hd_odd, ← hwr]
        have h2 : tetFinset (ts[((2 * r - 1) + 1) / 2]'hr_ev) = tetFinset t₁ := by
          rw [← hts_r_eq]; simp [hd_ev]
        rw [h1, h2]
      · have hm1_lt : 2 * r + 1 < (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs).length := by
          rw [hch_len]
          split_ifs with hvL_D
          · have hr1_ne : r + 1 ≠ ts.length := by
              intro hEqL
              have hwD : w ∈ DVerts := by rw [hwr1]; simpa [hEqL] using hvL_D
              exact hw_notD hwD
            omega
          · omega
        refine ⟨2 * r, hm1_lt, ?_⟩
        obtain ⟨hr_ev, hEqEv⟩ := hGetEven (2 * r) (Nat.lt_of_succ_lt hm1_lt) (by omega)
        obtain ⟨hv_odd, _, _, hEqOdd⟩ := hGetOdd (2 * r + 1) hm1_lt (by omega)
        have hd_ev : (2 * r) / 2 = r := by omega
        have hd_odd : (2 * r + 1) / 2 + 1 = r + 1 := by omega
        rw [hEqEv, hEqOdd, Set.pair_comm]
        have h1 : ({u, v} : Finset (Fin K₁.n)) ∪ {vs[(2 * r + 1) / 2 + 1]'hv_odd} = {u, v, w} := by
          simp [hd_odd, ← hwr1]
        have h2 : tetFinset (ts[(2 * r) / 2]'hr_ev) = tetFinset t₁ := by
          rw [← hts_r_eq]; simp [hd_ev]
        rw [h1, h2]
  have hWalkSpec : ∀ {N_base : ℕ} (K₁ : ZHLoopMan3 N_base) (DVerts : Finset (Fin K₁.n))
      (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
      (u v : Fin K₁.n) (b : Bool),
      u ∈ DVerts → v ∈ DVerts → u ≠ v →
      (K₁.tets.map tetFinset).Nodup →
      (∀ t ∈ K₁.tets, (tetFinset t).card = 4) →
      (∀ t ∈ K₁.tets, ¬ (tetFinset t ⊆ DVerts)) →
      (∀ f : Finset (Fin K₁.n), f.card = 3 → K₁.isSimplexOf f →
        (K₁.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 ∨
        (K₁.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 2) →
      (let e : Finset (Fin K₁.n) := {u, v}
       let lkEdges := (K₁.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
       let lkVerts := Finset.univ.filter (fun x => ∃ s ∈ lkEdges, x ∈ s)
       IsSimpleGraphConn lkVerts lkEdges) →
      (∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets,
        u ∈ tetFinset t₁ → u ∈ tetFinset t₂ →
        ∀ w : Fin K₁.n, w ∉ DVerts → w ∈ tetFinset t₁ → w ∈ tetFinset t₂ →
          sideOfTet t₁ = sideOfTet t₂) →
      (∃ t_opp ∈ K₁.tets, sideOfTet t_opp = !b) →
      (∀ (dTriSet : Finset (Fin K₁.n)) (t_seed : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
        dTriSet.card = 3 → ({u, v} : Finset (Fin K₁.n)) ⊆ dTriSet → dTriSet ⊆ DVerts →
        t_seed ∈ K₁.tets → dTriSet ⊆ tetFinset t_seed → sideOfTet t_seed = b →
        (∀ t ∈ K₁.tets, dTriSet ⊆ tetFinset t → sideOfTet t = b → t = t_seed) →
        (∀ x : Fin K₁.n, (∃ t ∈ K₁.tets, ({u, v} : Finset (Fin K₁.n)) ⊆ tetFinset t ∧ x ∈ tetFinset t \ {u, v}) →
          x ∈ DVerts → ({u, v} : Finset (Fin K₁.n)) ∪ {x} = dTriSet) →
        ∀ (raw : List (Finset (Fin K₁.n))),
          raw = zhWalkEdgeLink K₁ DVerts {u, v} K₁.tets.length dTriSet t_seed →
        raw.length % 2 = 0 ∧
        2 ≤ raw.length ∧
        raw.Nodup ∧
        (∀ h0 : 0 < raw.length, raw[0]'h0 = tetFinset t_seed) ∧
        (∀ m : Fin raw.length,
          (m.val % 2 = 0 →
            (raw[m.val]'m.isLt).card = 4 ∧
            (∃ t₁ ∈ K₁.tets, sideOfTet t₁ = b ∧ ({u, v} : Finset (Fin K₁.n)) ⊆ tetFinset t₁ ∧
              raw[m.val]'m.isLt = tetFinset t₁ ∧ ∃ w ∈ tetFinset t₁, w ∉ DVerts) ∧
            (0 < m.val → m.val + 1 < raw.length → raw[m.val]'m.isLt ∩ DVerts = {u, v})) ∧
          (m.val % 2 = 1 →
            (raw[m.val]'m.isLt).card = 3 ∧ ∃ w ∉ DVerts, raw[m.val]'m.isLt = {u, v, w})) ∧
        (∀ m : ℕ, ∀ hm : m + 1 < raw.length,
          (m % 2 = 0 → raw[m + 1]'hm ⊂ raw[m]'(Nat.lt_of_succ_lt hm)) ∧
          (m % 2 = 1 → raw[m]'(Nat.lt_of_succ_lt hm) ⊂ raw[m + 1]'hm)) ∧
        (∀ hlast : raw.length - 1 < raw.length,
          K₁.isBdryFace (raw[raw.length - 1]'hlast) ∧ ({u, v} : Finset (Fin K₁.n)) ⊆ raw[raw.length - 1]'hlast) ∧
        (∀ m : ℕ, ∀ hm : m + 1 < raw.length, ¬ K₁.isBdryFace (raw[m]'(Nat.lt_of_succ_lt hm))) ∧
        (∀ t₁ ∈ K₁.tets, sideOfTet t₁ = b → ({u, v} : Finset (Fin K₁.n)) ⊆ tetFinset t₁ →
          ∀ w ∈ tetFinset t₁, w ∉ DVerts →
            ∃ m : ℕ, ∃ hm : m + 1 < raw.length,
              ({raw[m]'(Nat.lt_of_succ_lt hm), raw[m + 1]'hm} : Set (Finset (Fin K₁.n))) =
                ({({u, v, w} : Finset (Fin K₁.n)), tetFinset t₁} : Set (Finset (Fin K₁.n))))) ∧
      (∀ (dTriSet₁ dTriSet₂ : Finset (Fin K₁.n))
         (t_seed₁ t_seed₂ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
        (¬ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ ({u, v} : Finset (Fin K₁.n)) ⊆ f) →
        dTriSet₁ ≠ dTriSet₂ →
        dTriSet₁.card = 3 → ({u, v} : Finset (Fin K₁.n)) ⊆ dTriSet₁ → dTriSet₁ ⊆ DVerts →
        dTriSet₂.card = 3 → ({u, v} : Finset (Fin K₁.n)) ⊆ dTriSet₂ → dTriSet₂ ⊆ DVerts →
        t_seed₁ ∈ K₁.tets → dTriSet₁ ⊆ tetFinset t_seed₁ → sideOfTet t_seed₁ = b →
        (∀ t ∈ K₁.tets, dTriSet₁ ⊆ tetFinset t → sideOfTet t = b → t = t_seed₁) →
        t_seed₂ ∈ K₁.tets → dTriSet₂ ⊆ tetFinset t_seed₂ → sideOfTet t_seed₂ = b →
        (∀ t ∈ K₁.tets, dTriSet₂ ⊆ tetFinset t → sideOfTet t = b → t = t_seed₂) →
        (∀ x : Fin K₁.n, (∃ t ∈ K₁.tets, ({u, v} : Finset (Fin K₁.n)) ⊆ tetFinset t ∧ x ∈ tetFinset t \ {u, v}) →
          x ∈ DVerts → ({u, v} : Finset (Fin K₁.n)) ∪ {x} = dTriSet₁ ∨ ({u, v} : Finset (Fin K₁.n)) ∪ {x} = dTriSet₂) →
        ∀ (raw₁ raw₂ : List (Finset (Fin K₁.n))),
          raw₁ = zhWalkEdgeLink K₁ DVerts {u, v} K₁.tets.length dTriSet₁ t_seed₁ →
          raw₂ = zhWalkEdgeLink K₁ DVerts {u, v} K₁.tets.length dTriSet₂ t_seed₂ →
        raw₁.length % 2 = 1 ∧
        3 ≤ raw₁.length ∧
        raw₂ = raw₁.reverse ∧
        raw₁.Nodup ∧
        (∀ h0 : 0 < raw₁.length, raw₁[0]'h0 = tetFinset t_seed₁) ∧
        (∀ m : Fin raw₁.length,
          (m.val % 2 = 0 →
            (raw₁[m.val]'m.isLt).card = 4 ∧
            (∃ t₁ ∈ K₁.tets, sideOfTet t₁ = b ∧ ({u, v} : Finset (Fin K₁.n)) ⊆ tetFinset t₁ ∧
              raw₁[m.val]'m.isLt = tetFinset t₁ ∧ ∃ w ∈ tetFinset t₁, w ∉ DVerts) ∧
            (0 < m.val → m.val + 1 < raw₁.length → raw₁[m.val]'m.isLt ∩ DVerts = {u, v})) ∧
          (m.val % 2 = 1 →
            (raw₁[m.val]'m.isLt).card = 3 ∧ ∃ w ∉ DVerts, raw₁[m.val]'m.isLt = {u, v, w})) ∧
        (∀ m : ℕ, ∀ hm : m + 1 < raw₁.length,
          (m % 2 = 0 → raw₁[m + 1]'hm ⊂ raw₁[m]'(Nat.lt_of_succ_lt hm)) ∧
          (m % 2 = 1 → raw₁[m]'(Nat.lt_of_succ_lt hm) ⊂ raw₁[m + 1]'hm)) ∧
        (∀ s ∈ raw₁, ¬ K₁.isBdryFace s) ∧
        (∀ t₁ ∈ K₁.tets, sideOfTet t₁ = b → ({u, v} : Finset (Fin K₁.n)) ⊆ tetFinset t₁ →
          ∀ w ∈ tetFinset t₁, w ∉ DVerts →
            ∃ m : ℕ, ∃ hm : m + 1 < raw₁.length,
              ({raw₁[m]'(Nat.lt_of_succ_lt hm), raw₁[m + 1]'hm} : Set (Finset (Fin K₁.n))) =
                ({({u, v, w} : Finset (Fin K₁.n)), tetFinset t₁} : Set (Finset (Fin K₁.n))))) := by
    intro N_base K₁ DVerts sideOfTet u v b hu hv huv hNodupMap hCard4 hNotSubD hFaceDeg
      hEdgeConn hSideStep hOpp
    have hBuild := (hS3Build K₁ DVerts sideOfTet u v b huv
      hNodupMap hCard4 hNotSubD hFaceDeg hSideStep hOpp).2
    refine ⟨?_, ?_⟩
    · intro dTriSet t_seed hdc3 he_d hd_D ht_seed hd_tseed hsb_seed hSeedU hOnlyTri raw hraw_def
      obtain ⟨c₀, ts, vs, hd_eq, hW, ht0_s, hv0_c, hMax⟩ :=
        hBuild dTriSet t_seed hdc3 he_d hd_D ht_seed hd_tseed hsb_seed hSeedU
      have hL_ge1 : 1 ≤ ts.length := hW.1
      have hL_vs : ts.length < vs.length := by have := hW.2.1; omega
      have hvL_notD : vs[ts.length]'hL_vs ∉ DVerts := by
        intro hvL_D
        obtain ⟨ht_Lm1, hsb_Lm1, _, hvL_e, _, htet_Lm1⟩ :=
          hW.2.2.2.2.2.2.1 (ts.length - 1) (by omega) (by have := hW.2.1; omega)
            (by have := hW.2.1; omega)
        have hLm1_1 : ts.length - 1 + 1 = ts.length := by omega
        have hvL_sdiff : vs[ts.length]'hL_vs ∈ tetFinset (ts[ts.length - 1]'(by omega)) \ {u, v} := by
          rw [Finset.mem_sdiff, htet_Lm1]
          exact ⟨by simp [hLm1_1], by simpa [hLm1_1] using hvL_e⟩
        have he_Lm1 : ({u, v} : Finset (Fin K₁.n)) ⊆ tetFinset (ts[ts.length - 1]'(by omega)) := by
          rw [htet_Lm1]; exact Finset.subset_union_left
        have hTriEq := hOnlyTri (vs[ts.length]'hL_vs) ⟨_, ht_Lm1, he_Lm1, hvL_sdiff⟩ hvL_D
        have hd_sub_Lm1 : dTriSet ⊆ tetFinset (ts[ts.length - 1]'(by omega)) := by
          rw [← hTriEq]
          intro x hx
          simp only [Finset.mem_union, Finset.mem_singleton] at hx
          rcases hx with hx_e | rfl
          · exact he_Lm1 hx_e
          · exact (Finset.mem_sdiff.mp hvL_sdiff).1
        have hts_eq_seed := hSeedU _ ht_Lm1 hd_sub_Lm1 hsb_Lm1
        have hIdx0 : ts.length - 1 = 0 :=
          (hW.2.2.1.getElem_inj_iff).mp (hts_eq_seed.trans (ht0_s hL_ge1).symm)
        have hL1 : ts.length = 1 := by omega
        obtain ⟨ht_0, _, _, _, _, htet_0⟩ :=
          hW.2.2.2.2.2.2.1 0 hL_ge1 (by have := hW.2.1; omega) (by have := hW.2.1; omega)
        apply hNotSubD (ts[0]'hL_ge1) ht_0
        rw [htet_0]
        intro x hx
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with (rfl | rfl) | rfl | rfl
        · exact hu
        · exact hv
        · exact hW.2.2.2.2.1 (by have := hW.2.1; omega)
        · simpa [hL1] using hvL_D
      have hBdryL : K₁.isBdryFace (({u, v} : Finset (Fin K₁.n)) ∪ {vs[ts.length]'hL_vs}) := by
        rcases hMax hL_vs with h1 | h2
        · exact absurd h1 hvL_notD
        · exact h2
      obtain ⟨hEval, hChNodup, hCh0, hChProps, hChSub, hChNonBdry, hChExh⟩ :=
        hS3Eval K₁ DVerts sideOfTet u v b hu hv huv
          hNodupMap hCard4 hNotSubD hFaceDeg hEdgeConn hSideStep hOpp ts vs hW hMax
      have hRawEq : zhWalkEdgeLink K₁ DVerts {u, v} K₁.tets.length dTriSet t_seed =
          zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs := by
        have hEv := hEval (by omega) hL_ge1
        simpa [hv0_c (by omega), ht0_s hL_ge1, ← hd_eq] using hEv
      have hChDef : zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs =
          (List.range (2 * ts.length)).map (fun m =>
            if m % 2 = 0 then
              if hm : m / 2 < ts.length then tetFinset (ts[m / 2]'hm) else ∅
            else
              if hm : m / 2 + 1 < vs.length then {u, v} ∪ {vs[m / 2 + 1]'hm} else ∅) := by
        simp only [zhUdebhcMkAltChain, hL_vs, hvL_notD, ↓reduceDIte, ↓reduceIte]
      have hChLen : (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs).length = 2 * ts.length := by
        rw [hChDef, List.length_map, List.length_range]
      have hDVertsInTs : ∀ z ∈ DVerts, ∀ t ∈ K₁.tets,
          ({u, v} : Finset (Fin K₁.n)) ⊆ tetFinset t → sideOfTet t = b →
          z ∈ tetFinset t \ {u, v} → t ∈ ts := by
        intro z hzD t ht het hsb hzt
        have hTriEq := hOnlyTri z ⟨t, ht, het, hzt⟩ hzD
        have hd_sub : dTriSet ⊆ tetFinset t := by
          rw [← hTriEq]
          intro x hx
          simp only [Finset.mem_union, Finset.mem_singleton] at hx
          rcases hx with hx_e | rfl
          · exact het hx_e
          · exact (Finset.mem_sdiff.mp hzt).1
        have ht_eq := hSeedU t ht hd_sub hsb
        rw [ht_eq, ← ht0_s hL_ge1]
        exact List.getElem_mem _
      rw [hraw_def, hRawEq]
      refine ⟨by omega, by omega, hChNodup, ?_, hChProps, hChSub, ?_, hChNonBdry,
        hChExh hDVertsInTs⟩
      · intro h0
        rw [hCh0 h0 hL_ge1, ht0_s hL_ge1]
      · intro hlast
        have hlast_eq : (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs)[
            (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs).length - 1]'hlast =
            {u, v} ∪ {vs[ts.length]'hL_vs} := by
          simp only [hChDef, List.getElem_map, List.getElem_range]
          have hp : ¬ ((2 * ts.length - 1) % 2 = 0) := by omega
          have hd : (2 * ts.length - 1) / 2 + 1 = ts.length := by omega
          simp [hp, hd, hL_vs]
        rw [hlast_eq]
        exact ⟨hBdryL, Finset.subset_union_left⟩
    · intro dTriSet₁ dTriSet₂ t_seed₁ t_seed₂ hNoBdry _hd12_ne
        hdc3₁ he_d₁ hd₁_D _hdc3₂ _he_d₂ _hd₂_D
        ht_seed₁ hd₁_tseed₁ hsb_seed₁ hSeedU₁
        _ht_seed₂ _hd₂_tseed₂ _hsb_seed₂ hSeedU₂ hTwoTri raw₁ raw₂ hraw₁_def hraw₂_def
      obtain ⟨c₀, ts, vs, hd₁_eq, hW, ht0_s, hv0_c, hMax⟩ :=
        hBuild dTriSet₁ t_seed₁ hdc3₁ he_d₁ hd₁_D ht_seed₁ hd₁_tseed₁ hsb_seed₁ hSeedU₁
      have hL_ge1 : 1 ≤ ts.length := hW.1
      have hL_vs : ts.length < vs.length := by have := hW.2.1; omega
      have hvL_D : vs[ts.length]'hL_vs ∈ DVerts := by
        rcases hMax hL_vs with h1 | h2
        · exact h1
        · exfalso
          exact hNoBdry ⟨{u, v} ∪ {vs[ts.length]'hL_vs}, h2, Finset.subset_union_left⟩
      have hL_ge2 : 2 ≤ ts.length := by
        by_contra hlt2
        have hL1 : ts.length = 1 := by omega
        obtain ⟨ht_0, _, _, _, _, htet_0⟩ :=
          hW.2.2.2.2.2.2.1 0 hL_ge1 (by have := hW.2.1; omega) (by have := hW.2.1; omega)
        apply hNotSubD (ts[0]'hL_ge1) ht_0
        rw [htet_0]
        intro x hx
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with (rfl | rfl) | rfl | rfl
        · exact hu
        · exact hv
        · exact hW.2.2.2.2.1 (by have := hW.2.1; omega)
        · simpa [hL1] using hvL_D
      obtain ⟨ht_Lm1, hsb_Lm1, _, hvL_e, _, htet_Lm1⟩ :=
        hW.2.2.2.2.2.2.1 (ts.length - 1) (by omega) (by have := hW.2.1; omega)
          (by have := hW.2.1; omega)
      have hLm1_1 : ts.length - 1 + 1 = ts.length := by omega
      have hvL_sdiff : vs[ts.length]'hL_vs ∈ tetFinset (ts[ts.length - 1]'(by omega)) \ {u, v} := by
        rw [Finset.mem_sdiff, htet_Lm1]
        exact ⟨by simp [hLm1_1], by simpa [hLm1_1] using hvL_e⟩
      have he_Lm1 : ({u, v} : Finset (Fin K₁.n)) ⊆ tetFinset (ts[ts.length - 1]'(by omega)) := by
        rw [htet_Lm1]; exact Finset.subset_union_left
      have hd₂_eq_vL : ({u, v} : Finset (Fin K₁.n)) ∪ {vs[ts.length]'hL_vs} = dTriSet₂ := by
        rcases hTwoTri (vs[ts.length]'hL_vs) ⟨_, ht_Lm1, he_Lm1, hvL_sdiff⟩ hvL_D with h1 | h2
        · exfalso
          have hd₁_sub : dTriSet₁ ⊆ tetFinset (ts[ts.length - 1]'(by omega)) := by
            rw [← h1]
            intro x hx
            simp only [Finset.mem_union, Finset.mem_singleton] at hx
            rcases hx with hx_e | rfl
            · exact he_Lm1 hx_e
            · exact (Finset.mem_sdiff.mp hvL_sdiff).1
          have hts_eq := hSeedU₁ _ ht_Lm1 hd₁_sub hsb_Lm1
          have hIdx := (hW.2.2.1.getElem_inj_iff).mp (hts_eq.trans (ht0_s hL_ge1).symm)
          omega
        · exact h2
      have hts_last_eq : ts[ts.length - 1]'(by omega) = t_seed₂ := by
        apply hSeedU₂ _ ht_Lm1 _ hsb_Lm1
        rw [← hd₂_eq_vL]
        intro x hx
        simp only [Finset.mem_union, Finset.mem_singleton] at hx
        rcases hx with hx_e | rfl
        · exact he_Lm1 hx_e
        · exact (Finset.mem_sdiff.mp hvL_sdiff).1
      have hW_rev : zhUdebhcIsEdgeWalk K₁ DVerts sideOfTet {u, v} b ts.reverse vs.reverse := by
        obtain ⟨_, hvs_len, hts_nodup, hvs_nodup, _hv0_D, _hSeedU, hStep, hInt⟩ := hW
        refine ⟨by simp; omega, by simp [hvs_len], List.nodup_reverse.mpr hts_nodup,
          List.nodup_reverse.mpr hvs_nodup, ?_, ?_, ?_, ?_⟩
        · intro _h0
          rw [List.getElem_reverse]
          have hidx : vs.length - 1 - 0 = ts.length := by omega
          simpa [hidx] using hvL_D
        · intro _h0v _h0t t ht hsub hsb
          rw [List.getElem_reverse] at hsub
          rw [List.getElem_reverse]
          have hidx_v : vs.length - 1 - 0 = ts.length := by omega
          simp only [hidx_v] at hsub
          rw [hd₂_eq_vL] at hsub
          simp only [Nat.sub_zero, hts_last_eq]
          exact hSeedU₂ t ht hsub hsb
        · intro r hr _hv0 _hv1
          rw [List.length_reverse] at hr
          obtain ⟨ht_r, hsb_r, hvr_e, hvr1_e, hvr_ne, htet_r⟩ :=
            hStep (ts.length - 1 - r) (by omega) (by omega) (by omega)
          simp only [List.getElem_reverse]
          have hidx_v0 : vs.length - 1 - r = ts.length - 1 - r + 1 := by omega
          have hidx_v1 : vs.length - 1 - (r + 1) = ts.length - 1 - r := by omega
          simp only [hidx_v0, hidx_v1]
          refine ⟨ht_r, hsb_r, hvr1_e, hvr_e, hvr_ne.symm, ?_⟩
          rw [htet_r]; congr 1; exact Finset.pair_comm _ _
        · intro r hr _hv1
          rw [List.length_reverse] at hr
          obtain ⟨hnotD, hnotBdry, hne_t⟩ := hInt (ts.length - 2 - r) (by omega) (by omega)
          simp only [List.getElem_reverse]
          have hidx_v : vs.length - 1 - (r + 1) = ts.length - 2 - r + 1 := by omega
          have hidx_t1 : ts.length - 1 - (r + 1) = ts.length - 2 - r := by omega
          have hidx_t0 : ts.length - 1 - r = ts.length - 2 - r + 1 := by omega
          simp only [hidx_v, hidx_t1, hidx_t0]
          exact ⟨hnotD, hnotBdry, hne_t.symm⟩
      have hMax_rev : ∀ hLr : ts.reverse.length < vs.reverse.length,
          vs.reverse[ts.reverse.length]'hLr ∈ DVerts ∨
            K₁.isBdryFace (({u, v} : Finset (Fin K₁.n)) ∪ {vs.reverse[ts.reverse.length]'hLr}) := by
        intro _hLr; left
        rw [List.getElem_reverse]
        have hidx : vs.length - 1 - ts.length = 0 := by have := hW.2.1; omega
        simpa [List.length_reverse, hidx] using hW.2.2.2.2.1 (by omega)
      obtain ⟨hEval1, hChNodup, hCh0, hChProps, hChSub, hChNonBdry, hChExh⟩ :=
        hS3Eval K₁ DVerts sideOfTet u v b hu hv huv
          hNodupMap hCard4 hNotSubD hFaceDeg hEdgeConn hSideStep hOpp ts vs hW hMax
      obtain ⟨hEval2, _, _, _, _, _, _⟩ :=
        hS3Eval K₁ DVerts sideOfTet u v b hu hv huv
          hNodupMap hCard4 hNotSubD hFaceDeg hEdgeConn hSideStep hOpp
          ts.reverse vs.reverse hW_rev hMax_rev
      have hRaw1Eq : zhWalkEdgeLink K₁ DVerts {u, v} K₁.tets.length dTriSet₁ t_seed₁ =
          zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs := by
        have hEv := hEval1 (by omega) hL_ge1
        simpa [hv0_c (by omega), ht0_s hL_ge1, ← hd₁_eq] using hEv
      have hRaw2Eq : zhWalkEdgeLink K₁ DVerts {u, v} K₁.tets.length dTriSet₂ t_seed₂ =
          zhUdebhcMkAltChain K₁ DVerts {u, v} ts.reverse vs.reverse := by
        have hEv := hEval2 (by simp [hW.2.1]) (by simp; omega)
        have hv0_rev : vs.reverse[0]'(by simp [hW.2.1]) = vs[ts.length]'hL_vs := by
          rw [List.getElem_reverse]
          have h_idx : vs.length - 1 - 0 = ts.length := by have := hW.2.1; omega
          simp only [h_idx]
        have ht0_rev : ts.reverse[0]'(by simp; omega) = t_seed₂ := by
          rw [List.getElem_reverse]; simpa using hts_last_eq
        simpa [hv0_rev, ht0_rev, hd₂_eq_vL] using hEv
      have hCh1Def : zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs =
          (List.range (2 * ts.length - 1)).map (fun m =>
            if m % 2 = 0 then
              if hm : m / 2 < ts.length then tetFinset (ts[m / 2]'hm) else ∅
            else
              if hm : m / 2 + 1 < vs.length then {u, v} ∪ {vs[m / 2 + 1]'hm} else ∅) := by
        simp only [zhUdebhcMkAltChain, hL_vs, hvL_D, ↓reduceDIte, ↓reduceIte]
      have hCh2Def : zhUdebhcMkAltChain K₁ DVerts {u, v} ts.reverse vs.reverse =
          (List.range (2 * ts.length - 1)).map (fun m =>
            if m % 2 = 0 then
              if hm : m / 2 < ts.reverse.length then tetFinset (ts.reverse[m / 2]'hm) else ∅
            else
              if hm : m / 2 + 1 < vs.reverse.length then {u, v} ∪ {vs.reverse[m / 2 + 1]'hm} else ∅) := by
        have hLr : ts.reverse.length < vs.reverse.length := by simp [hW.2.1]
        have hvLr_D : vs.reverse[ts.reverse.length]'hLr ∈ DVerts := by
          rw [List.getElem_reverse]
          have hidx : vs.length - 1 - ts.length = 0 := by have := hW.2.1; omega
          simpa [List.length_reverse, hidx] using hW.2.2.2.2.1 (by omega)
        simp only [zhUdebhcMkAltChain, hLr, hvLr_D, ↓reduceDIte, ↓reduceIte]
        have hRange : List.range (2 * ts.reverse.length - 1) = List.range (2 * ts.length - 1) := by
          rw [List.length_reverse]
        rw [hRange]
      have hRevEq : zhUdebhcMkAltChain K₁ DVerts {u, v} ts.reverse vs.reverse =
          (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs).reverse := by
        apply List.ext_getElem
        · simp [hCh1Def, hCh2Def]
        · intro m hm₁ _hm₂
          have hm_bound : m < 2 * ts.length - 1 := by simpa [hCh2Def] using hm₁
          simp only [hCh1Def, hCh2Def, List.getElem_reverse, List.length_map, List.length_range,
            List.getElem_map, List.getElem_range]
          by_cases hp : m % 2 = 0
          · have hp' : (2 * ts.length - 1 - 1 - m) % 2 = 0 := by omega
            have hr1 : m / 2 < ts.reverse.length := by simp; omega
            have hr2 : (2 * ts.length - 1 - 1 - m) / 2 < ts.length := by omega
            simp only [hp, hp', hr1, hr2, ↓reduceIte, ↓reduceDIte]
            have h_idx : ts.length - 1 - m / 2 = (2 * ts.length - 1 - 1 - m) / 2 := by omega
            simp only [h_idx]
          · have hp' : ¬ ((2 * ts.length - 1 - 1 - m) % 2 = 0) := by omega
            have hv1 : m / 2 + 1 < vs.reverse.length := by simp [hW.2.1]; omega
            have hv2 : (2 * ts.length - 1 - 1 - m) / 2 + 1 < vs.length := by
              have := hW.2.1; omega
            simp only [hp, hp', hv1, hv2, ↓reduceIte, ↓reduceDIte]
            have h_idx : vs.length - 1 - (m / 2 + 1) = (2 * ts.length - 1 - 1 - m) / 2 + 1 := by
              have := hW.2.1; omega
            simp only [h_idx]
      have hChLen : (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs).length = 2 * ts.length - 1 := by
        rw [hCh1Def, List.length_map, List.length_range]
      have hDVertsInTs : ∀ z ∈ DVerts, ∀ t ∈ K₁.tets,
          ({u, v} : Finset (Fin K₁.n)) ⊆ tetFinset t → sideOfTet t = b →
          z ∈ tetFinset t \ {u, v} → t ∈ ts := by
        intro z hzD t ht het hsb hzt
        rcases hTwoTri z ⟨t, ht, het, hzt⟩ hzD with h1 | h2
        · have hd_sub : dTriSet₁ ⊆ tetFinset t := by
            rw [← h1]
            intro x hx
            simp only [Finset.mem_union, Finset.mem_singleton] at hx
            rcases hx with hx_e | rfl
            · exact het hx_e
            · exact (Finset.mem_sdiff.mp hzt).1
          have ht_eq := hSeedU₁ t ht hd_sub hsb
          rw [ht_eq, ← ht0_s hL_ge1]
          exact List.getElem_mem _
        · have hd_sub : dTriSet₂ ⊆ tetFinset t := by
            rw [← h2]
            intro x hx
            simp only [Finset.mem_union, Finset.mem_singleton] at hx
            rcases hx with hx_e | rfl
            · exact het hx_e
            · exact (Finset.mem_sdiff.mp hzt).1
          have ht_eq := hSeedU₂ t ht hd_sub hsb
          rw [ht_eq, ← hts_last_eq]
          exact List.getElem_mem _
      rw [hraw₁_def, hraw₂_def, hRaw1Eq, hRaw2Eq, hRevEq]
      refine ⟨by omega, by omega, rfl, hChNodup, ?_, hChProps, hChSub, ?_, hChExh hDVertsInTs⟩
      · intro h0
        rw [hCh0 h0 hL_ge1, ht0_s hL_ge1]
      · intro s hs
        obtain ⟨m, hm, hs_eq⟩ := List.mem_iff_getElem.mp hs
        rw [← hs_eq]
        by_cases hm1 : m + 1 < (zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs).length
        · exact hChNonBdry m hm1
        · have hm_last : m = 2 * ts.length - 2 := by omega
          have hp : m % 2 = 0 := by omega
          have hc4 : ((zhUdebhcMkAltChain K₁ DVerts {u, v} ts vs)[m]'hm).card = 4 :=
            ((hChProps ⟨m, hm⟩).1 hp).1
          intro hBdry
          have hc3 := hBdry.1
          omega
  have hSeedDichot : ∀ {N_base : ℕ} (K₁ : ZHLoopMan3 N_base)
      (DVerts : Finset (Fin K₁.n))
      (qPos : Fin K₁.n → ℝ × ℝ)
      (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
      (dStarVerts : Fin K₁.n → List (Fin K₁.n)),
      (K₁.tets.map tetFinset).Nodup →
      (∀ t₁ ∈ K₁.tets, (tetFinset t₁).card = 4) →
      (∀ f : Finset (Fin K₁.n), f.card = 3 → K₁.isSimplexOf f →
        (K₁.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 ∨
        (K₁.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 2) →
      IsSquareTri2 (dTris.map (fun τ => (qPos τ.1, qPos τ.2.1, qPos τ.2.2))) →
      Set.InjOn qPos DVerts →
      (∀ u : Fin K₁.n, u ∈ DVerts ↔ ∃ τ ∈ dTris, u ∈ dTriFinset τ) →
      (∀ τ ∈ dTris, K₁.isSimplexOf (dTriFinset τ) ∧ ¬ K₁.isBdryFace (dTriFinset τ)) →
      (∀ s : Finset (Fin K₁.n), s.card = 3 → s ⊆ DVerts → K₁.isSimplexOf s →
        ∃ τ ∈ dTris, s = dTriFinset τ) →
      (∀ u ∈ DVerts, ∀ v ∈ DVerts, u ≠ v →
        (∃ τ ∈ dTris, ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ) →
        ((∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ ({u, v} : Finset (Fin K₁.n)) ⊆ f) ↔
          segment ℝ (qPos u) (qPos v) ⊆ {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ max (|p.1|) (|p.2|) = 1})) →
      (∀ τ ∈ dTris, ∀ b : Bool,
        ∃ t₁ ∈ K₁.tets, dTriFinset τ ⊆ tetFinset t₁ ∧ sideOfTet t₁ = b ∧
          ∀ w ∈ tetFinset t₁ \ dTriFinset τ, w ∉ DVerts) →
      ZHValidDiskStarFans K₁ DVerts qPos dTris dStarVerts →
      (∀ τ'' ∈ dTris, ∀ b : Bool,
        (dTriFinset τ'').card = 3 ∧
        dTriFinset τ'' ⊆ DVerts ∧
        ¬ K₁.isBdryFace (dTriFinset τ'') ∧
        ∃ t_s ∈ K₁.tets,
          K₁.tets.filter (fun t => decide (dTriFinset τ'' ⊆ tetFinset t) && (sideOfTet t == b)) = [t_s] ∧
          dTriFinset τ'' ⊆ tetFinset t_s ∧
          sideOfTet t_s = b ∧
          (∀ t ∈ K₁.tets, dTriFinset τ'' ⊆ tetFinset t → sideOfTet t = b → t = t_s) ∧
          tetFinset t_s ∩ DVerts = dTriFinset τ'' ∧
          (∃ w_s ∈ tetFinset t_s, w_s ∉ DVerts)) ∧
      (∀ u ∈ DVerts, ∀ v ∈ DVerts, u ≠ v →
        ∀ τ ∈ dTris, ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ →
        let e : Finset (Fin K₁.n) := {u, v}
        (∀ x : Fin K₁.n, (∃ t ∈ K₁.tets, e ⊆ tetFinset t ∧ x ∈ tetFinset t \ e) →
          (x ∈ DVerts ↔ ∃ τ'' ∈ dTris, e ∪ {x} = dTriFinset τ'')) ∧
        ((∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ e ⊆ f) →
          ∀ τ'' ∈ dTris, e ⊆ dTriFinset τ'' → dTriFinset τ'' = dTriFinset τ) ∧
        ((¬ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ e ⊆ f) →
          ∃ τ' ∈ dTris, dTriFinset τ' ≠ dTriFinset τ ∧ e ⊆ dTriFinset τ' ∧
            ∀ τ'' ∈ dTris, e ⊆ dTriFinset τ'' →
              dTriFinset τ'' = dTriFinset τ ∨ dTriFinset τ'' = dTriFinset τ')) := by
    intro N_base K₁ DVerts qPos dTris sideOfTet dStarVerts
      hTetNodupMap hTetCard4 hFaceDeg hSqTri hQInj hDVertsIff hdTriSimp hFull2D hEdgeBdryIff
      hSeedPair hFans
    have hTetsNodup : K₁.tets.Nodup := List.Nodup.of_map tetFinset hTetNodupMap
    have hdTriSubD : ∀ τ'' ∈ dTris, dTriFinset τ'' ⊆ DVerts :=
      fun τ'' hτ'' x hx => (hDVertsIff x).mpr ⟨τ'', hτ'', hx⟩
    have hdTriCard3 : ∀ τ'' ∈ dTris, (dTriFinset τ'').card = 3 := by
      intro τ'' hτ''
      have hT_mem : (qPos τ''.1, qPos τ''.2.1, qPos τ''.2.2) ∈
          dTris.map (fun τ => (qPos τ.1, qPos τ.2.1, qPos τ.2.2)) :=
        List.mem_map_of_mem hτ''
      have hdet : 0 < det2D (qPos τ''.2.1 - qPos τ''.1) (qPos τ''.2.2 - qPos τ''.1) :=
        hSqTri.1 _ hT_mem
      have h12 : τ''.1 ≠ τ''.2.1 := by intro hEq; rw [hEq] at hdet; simp [det2D] at hdet
      have h13 : τ''.1 ≠ τ''.2.2 := by intro hEq; rw [hEq] at hdet; simp [det2D] at hdet
      have h23 : τ''.2.1 ≠ τ''.2.2 := by
        intro hEq
        have h0 : det2D (qPos τ''.2.1 - qPos τ''.1) (qPos τ''.2.2 - qPos τ''.1) = 0 := by
          rw [hEq]; dsimp [det2D]; ring
        linarith
      unfold dTriFinset
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
    refine ⟨?_, ?_⟩
    · intro τ'' hτ'' b
      have hc3 := hdTriCard3 τ'' hτ''
      obtain ⟨t_pos, ht_pos_mem, ht_pos_sub, ht_pos_side, ht_pos_w⟩ := hSeedPair τ'' hτ'' true
      obtain ⟨t_neg, ht_neg_mem, ht_neg_sub, ht_neg_side, ht_neg_w⟩ := hSeedPair τ'' hτ'' false
      have hpos_ne_neg : t_pos ≠ t_neg := by
        intro hEq; rw [hEq, ht_neg_side] at ht_pos_side; simp at ht_pos_side
      let L_τ := K₁.tets.filter (fun t => decide (dTriFinset τ'' ⊆ tetFinset t))
      have hLτ_nodup : L_τ.Nodup := hTetsNodup.filter _
      have hLτ_len : L_τ.length ≤ 2 := by
        dsimp only [L_τ]
        rcases hFaceDeg (dTriFinset τ'') hc3 (hdTriSimp τ'' hτ'').1 with h1 | h2 <;> omega
      have hPairSub : ({t_pos, t_neg} : Finset _) ⊆ L_τ.toFinset := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rw [List.mem_toFinset, List.mem_filter]
        rcases ht with rfl | rfl
        · exact ⟨ht_pos_mem, decide_eq_true ht_pos_sub⟩
        · exact ⟨ht_neg_mem, decide_eq_true ht_neg_sub⟩
      have hPairEq : ({t_pos, t_neg} : Finset _) = L_τ.toFinset := by
        apply Finset.eq_of_subset_of_card_le hPairSub
        rw [List.toFinset_card_of_nodup hLτ_nodup, Finset.card_pair hpos_ne_neg]
        exact hLτ_len
      let t_s := if b then t_pos else t_neg
      have hts_props : t_s ∈ K₁.tets ∧ dTriFinset τ'' ⊆ tetFinset t_s ∧ sideOfTet t_s = b ∧
          (∀ w ∈ tetFinset t_s \ dTriFinset τ'', w ∉ DVerts) := by
        dsimp [t_s]
        cases b
        · exact ⟨ht_neg_mem, ht_neg_sub, ht_neg_side, ht_neg_w⟩
        · exact ⟨ht_pos_mem, ht_pos_sub, ht_pos_side, ht_pos_w⟩
      have hts_uniq : ∀ t ∈ K₁.tets, dTriFinset τ'' ⊆ tetFinset t → sideOfTet t = b → t = t_s := by
        intro t ht hsub hsb
        have ht_in : t ∈ ({t_pos, t_neg} : Finset _) := by
          rw [hPairEq, List.mem_toFinset, List.mem_filter]
          exact ⟨ht, decide_eq_true hsub⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_in
        dsimp [t_s]
        rcases ht_in with rfl | rfl
        · rw [ht_pos_side] at hsb; rw [← hsb]; rfl
        · rw [ht_neg_side] at hsb; rw [← hsb]; rfl
      let L_b := K₁.tets.filter (fun t => decide (dTriFinset τ'' ⊆ tetFinset t) && (sideOfTet t == b))
      have hLb_nodup : L_b.Nodup := hTetsNodup.filter _
      have hts_in_Lb : t_s ∈ L_b := by
        rw [List.mem_filter]
        simp [hts_props.1, hts_props.2.1, hts_props.2.2.1]
      have hAllLb : ∀ t ∈ L_b, t = t_s := by
        intro t ht
        rw [List.mem_filter] at ht
        rcases ht with ⟨ht_mem, hcond⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        exact hts_uniq t ht_mem hcond.1 hcond.2
      have hLb_eq : L_b = [t_s] := by
        rcases hLb_cases : L_b with _ | ⟨x, _ | ⟨y, tl⟩⟩
        · rw [hLb_cases] at hts_in_Lb; simp at hts_in_Lb
        · have hx : x = t_s := hAllLb x (by simp [hLb_cases])
          rw [hx]
        · have hx : x = t_s := hAllLb x (by simp [hLb_cases])
          have hy : y = t_s := hAllLb y (by simp [hLb_cases])
          rw [hLb_cases, hx, hy] at hLb_nodup
          exact absurd (by simp : t_s ∈ t_s :: tl) (List.nodup_cons.mp hLb_nodup).1
      have hsdiff1 : (tetFinset t_s \ dTriFinset τ'').card = 1 := by
        have hadd := Finset.card_sdiff_add_card_eq_card hts_props.2.1
        have hc4 := hTetCard4 t_s hts_props.1
        omega
      obtain ⟨w_s, hws_eq⟩ := Finset.card_eq_one.mp hsdiff1
      have hws_mem : w_s ∈ tetFinset t_s \ dTriFinset τ'' := by rw [hws_eq]; simp
      have hws_notD : w_s ∉ DVerts := hts_props.2.2.2 w_s hws_mem
      have hInterD : tetFinset t_s ∩ DVerts = dTriFinset τ'' := by
        ext x
        simp only [Finset.mem_inter]
        constructor
        · rintro ⟨hx_tet, hx_D⟩
          by_contra hx_not
          exact hts_props.2.2.2 x (Finset.mem_sdiff.mpr ⟨hx_tet, hx_not⟩) hx_D
        · intro hx_tri
          exact ⟨hts_props.2.1 hx_tri, hdTriSubD τ'' hτ'' hx_tri⟩
      exact ⟨hc3, hdTriSubD τ'' hτ'', (hdTriSimp τ'' hτ'').2,
        t_s, hts_props.1, hLb_eq, hts_props.2.1, hts_props.2.2.1, hts_uniq,
        hInterD, ⟨w_s, (Finset.mem_sdiff.mp hws_mem).1, hws_notD⟩⟩
    · intro u hu v hv huv τ hτ he_τ
      dsimp only
      let e : Finset (Fin K₁.n) := {u, v}
      have he_card : e.card = 2 := Finset.card_pair huv
      have he_subD : e ⊆ DVerts := by
        intro x hx; simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hLinkD : ∀ x : Fin K₁.n, (∃ t ∈ K₁.tets, e ⊆ tetFinset t ∧ x ∈ tetFinset t \ e) →
          (x ∈ DVerts ↔ ∃ τ'' ∈ dTris, e ∪ {x} = dTriFinset τ'') := by
        rintro x ⟨t, ht, het, hxt⟩
        rw [Finset.mem_sdiff] at hxt
        constructor
        · intro hxD
          have hc3 : (e ∪ {x}).card = 3 := by
            have heq : e ∪ {x} = insert x e := by ext z; simp
            rw [heq, Finset.card_insert_of_notMem hxt.2, he_card]
          have hsubD : e ∪ {x} ⊆ DVerts := by
            intro z hz; simp only [Finset.mem_union, Finset.mem_singleton] at hz
            rcases hz with hze | rfl
            · exact he_subD hze
            · exact hxD
          have hsubT : e ∪ {x} ⊆ tetFinset t := by
            intro z hz; simp only [Finset.mem_union, Finset.mem_singleton] at hz
            rcases hz with hze | rfl
            · exact het hze
            · exact hxt.1
          have hSimp : K₁.isSimplexOf (e ∪ {x}) := ⟨⟨x, by simp⟩, t, ht, hsubT⟩
          exact hFull2D (e ∪ {x}) hc3 hsubD hSimp
        · rintro ⟨τ'', hτ'', hEq⟩
          have hx_in : x ∈ dTriFinset τ'' := by rw [← hEq]; simp
          exact hdTriSubD τ'' hτ'' hx_in
      let p := qPos u
      let q := qPos v
      have hpq_ne : p ≠ q := fun hEq => huv (hQInj hu hv hEq)
      let dx : ℝ := q.1 - p.1
      let dy : ℝ := q.2 - p.2
      let S_sq : ℝ := dx * dx + dy * dy
      have hS_pos : 0 < S_sq := by
        dsimp [S_sq, dx, dy]
        by_contra hle
        have hdx0 : q.1 - p.1 = 0 := by nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2 - p.2)]
        have hdy0 : q.2 - p.2 = 0 := by nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2 - p.2)]
        apply hpq_ne
        ext <;> linarith
      let m_uv : ℝ × ℝ := ((1 / 2 : ℝ) * (p.1 + q.1), (1 / 2 : ℝ) * (p.2 + q.2))
      let n_L : ℝ × ℝ := (-dy, dx)
      have hTriRay : ∀ σ ∈ dTris, e ⊆ dTriFinset σ →
          ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
            ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
              (m_uv.1 + δ * sgn * n_L.1, m_uv.2 + δ * sgn * n_L.2) ∈
                interior (triHull2D (qPos σ.1, qPos σ.2.1, qPos σ.2.2)) := by
        intro σ hσ he_σ
        have hc3 := hdTriCard3 σ hσ
        have hsdiff1 : (dTriFinset σ \ e).card = 1 := by
          have hadd := Finset.card_sdiff_add_card_eq_card he_σ
          omega
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hsdiff1
        have hd_eq : dTriFinset σ = {u, v, w} := by
          have hun := Finset.union_sdiff_of_subset he_σ
          rw [hw_eq] at hun
          simpa [e] using hun.symm
        have hSetEq : ({qPos σ.1, qPos σ.2.1, qPos σ.2.2} : Set (ℝ × ℝ)) = {p, q, qPos w} := by
          have himg : qPos '' (dTriFinset σ : Set (Fin K₁.n)) =
              qPos '' (({u, v, w} : Finset (Fin K₁.n)) : Set (Fin K₁.n)) := by
            rw [hd_eq]
          simpa [dTriFinset, p, q, Set.image_insert_eq, Set.image_singleton] using himg
        have hHullEq : triHull2D (qPos σ.1, qPos σ.2.1, qPos σ.2.2) =
            convexHull ℝ ({p, q, qPos w} : Set (ℝ × ℝ)) := by
          unfold triHull2D; rw [hSetEq]
        let r := qPos w
        set D : ℝ := det2D (q - p) (r - p)
        have hD_ne : D ≠ 0 := by
          intro hD0
          have hT_mem : (qPos σ.1, qPos σ.2.1, qPos σ.2.2) ∈
              dTris.map (fun τ' => (qPos τ'.1, qPos τ'.2.1, qPos τ'.2.2)) :=
            List.mem_map_of_mem hσ
          have hdet_pos : 0 < det2D (qPos σ.2.1 - qPos σ.1) (qPos σ.2.2 - qPos σ.1) :=
            hSqTri.1 _ hT_mem
          have h1 : qPos σ.1 ∈ ({p, q, r} : Set (ℝ × ℝ)) := by rw [← hSetEq]; simp
          have h2 : qPos σ.2.1 ∈ ({p, q, r} : Set (ℝ × ℝ)) := by rw [← hSetEq]; simp
          have h3 : qPos σ.2.2 ∈ ({p, q, r} : Set (ℝ × ℝ)) := by rw [← hSetEq]; simp
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 h3
          have hdet0 : det2D (qPos σ.2.1 - qPos σ.1) (qPos σ.2.2 - qPos σ.1) = 0 := by
            dsimp [D, det2D] at hD0
            rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
              rcases h3 with h3 | h3 | h3 <;> rw [h1, h2, h3] <;> dsimp [det2D] <;> linarith
          linarith
        let γ_fn : ℝ × ℝ → ℝ := fun x => det2D (q - p) (x - p) / D
        let β_fn : ℝ × ℝ → ℝ := fun x => det2D (x - p) (r - p) / D
        let α_fn : ℝ × ℝ → ℝ := fun x => 1 - β_fn x - γ_fn x
        let U : Set (ℝ × ℝ) := {x | 0 < α_fn x ∧ 0 < β_fn x ∧ 0 < γ_fn x}
        have hCont_γ : Continuous γ_fn := by
          dsimp [γ_fn, det2D]
          exact (((continuous_const.mul (continuous_snd.sub continuous_const)).sub
            (continuous_const.mul (continuous_fst.sub continuous_const))).div_const D)
        have hCont_β : Continuous β_fn := by
          dsimp [β_fn, det2D]
          exact ((((continuous_fst.sub continuous_const).mul continuous_const).sub
            ((continuous_snd.sub continuous_const).mul continuous_const)).div_const D)
        have hCont_α : Continuous α_fn := (continuous_const.sub hCont_β).sub hCont_γ
        have hU_open : IsOpen U :=
          (isOpen_lt continuous_const hCont_α).inter
            ((isOpen_lt continuous_const hCont_β).inter (isOpen_lt continuous_const hCont_γ))
        have hU_sub : U ⊆ convexHull ℝ ({p, q, r} : Set (ℝ × ℝ)) := by
          rintro x ⟨hα, hβ, hγ⟩
          have hBary : α_fn x • p + β_fn x • q + γ_fn x • r = x := by
            have hD_def : D = (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) := rfl
            ext
            · dsimp [α_fn, β_fn, γ_fn, det2D]
              field_simp [hD_ne]
              rw [hD_def]; ring
            · dsimp [α_fn, β_fn, γ_fn, det2D]
              field_simp [hD_ne]
              rw [hD_def]; ring
          have hConv := convex_convexHull ℝ ({p, q, r} : Set (ℝ × ℝ))
          have hp_in : p ∈ convexHull ℝ ({p, q, r} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
          have hq_in : q ∈ convexHull ℝ ({p, q, r} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
          have hr_in : r ∈ convexHull ℝ ({p, q, r} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
          have hab_pos : 0 < α_fn x + β_fn x := by linarith
          have hpq_in : (α_fn x / (α_fn x + β_fn x)) • p + (β_fn x / (α_fn x + β_fn x)) • q ∈
              convexHull ℝ ({p, q, r} : Set (ℝ × ℝ)) :=
            hConv hp_in hq_in (div_nonneg (le_of_lt hα) (le_of_lt hab_pos))
              (div_nonneg (le_of_lt hβ) (le_of_lt hab_pos))
              (by field_simp [ne_of_gt hab_pos])
          have hcomb := hConv hpq_in hr_in (le_of_lt hab_pos) (le_of_lt hγ)
            (by dsimp [α_fn]; ring)
          have hEq_comb : (α_fn x + β_fn x) • ((α_fn x / (α_fn x + β_fn x)) • p +
              (β_fn x / (α_fn x + β_fn x)) • q) + γ_fn x • r =
              α_fn x • p + β_fn x • q + γ_fn x • r := by
            rw [smul_add, smul_smul, smul_smul]
            have h1 : (α_fn x + β_fn x) * (α_fn x / (α_fn x + β_fn x)) = α_fn x := by
              field_simp [ne_of_gt hab_pos]
            have h2 : (α_fn x + β_fn x) * (β_fn x / (α_fn x + β_fn x)) = β_fn x := by
              field_simp [ne_of_gt hab_pos]
            rw [h1, h2]
          rwa [hEq_comb, hBary] at hcomb
        have hU_int : U ⊆ interior (triHull2D (qPos σ.1, qPos σ.2.1, qPos σ.2.2)) := by
          rw [hHullEq]
          exact interior_maximal hU_sub hU_open
        let sgn : ℝ := if 0 < D then 1 else -1
        have hsgn_cases : sgn = 1 ∨ sgn = -1 := by dsimp [sgn]; split_ifs <;> simp
        let K_γ : ℝ := sgn * S_sq / D
        have hKγ_pos : 0 < K_γ := by
          dsimp [K_γ]
          have h1 : 0 < (sgn / D) * S_sq := by
            have hsD : 0 < sgn / D := by
              dsimp [sgn]; split_ifs with hpos
              · exact div_pos one_pos hpos
              · have hneg : D < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hD_ne
                exact div_pos_of_neg_of_neg (by norm_num) hneg
            exact mul_pos hsD hS_pos
          linarith [show sgn * S_sq / D = (sgn / D) * S_sq by ring]
        let K_β : ℝ := sgn * det2D n_L (r - p) / D
        let M_bound : ℝ := |K_β| + K_γ + 1
        have hM_pos : 0 < M_bound := by dsimp [M_bound]; linarith [abs_nonneg K_β]
        refine ⟨sgn, hsgn_cases, (1 / 4 : ℝ) / M_bound, div_pos (by norm_num) hM_pos, ?_⟩
        intro δ hδ_pos hδ_lt
        apply hU_int
        set x_δ : ℝ × ℝ := (m_uv.1 + δ * sgn * n_L.1, m_uv.2 + δ * sgn * n_L.2)
        have hδM : δ * M_bound < 1 / 4 := (lt_div_iff₀ hM_pos).mp hδ_lt
        have hγ_val : γ_fn x_δ = δ * K_γ := by
          dsimp [γ_fn, K_γ, x_δ, m_uv, n_L, S_sq, dx, dy, det2D]
          field_simp [hD_ne]
          ring
        have hβ_val : β_fn x_δ = 1 / 2 + δ * K_β := by
          have hD_def : D = (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) := rfl
          dsimp [β_fn, K_β, x_δ, m_uv, n_L, dx, dy, det2D]
          field_simp [hD_ne]
          rw [hD_def]; ring
        have hKβ_abs : |δ * K_β| ≤ δ * |K_β| := by
          rw [abs_mul, abs_of_pos hδ_pos]
        have h1 : δ * |K_β| + δ * K_γ < 1 / 4 := by
          dsimp [M_bound] at hδM
          nlinarith [abs_nonneg K_β]
        have hγ_pos : 0 < γ_fn x_δ := by rw [hγ_val]; exact mul_pos hδ_pos hKγ_pos
        have hβ_pos : 0 < β_fn x_δ := by
          rw [hβ_val]
          linarith [neg_abs_le (δ * K_β)]
        have hα_pos : 0 < α_fn x_δ := by
          dsimp [α_fn]
          rw [hβ_val, hγ_val]
          linarith [le_abs_self (δ * K_β)]
        exact ⟨hα_pos, hβ_pos, hγ_pos⟩
      have hSameSignEq : ∀ σ₁ ∈ dTris, ∀ σ₂ ∈ dTris,
          ∀ sgn : ℝ, ∀ δ₁ > 0, ∀ δ₂ > 0,
            (∀ δ : ℝ, 0 < δ → δ < δ₁ →
              (m_uv.1 + δ * sgn * n_L.1, m_uv.2 + δ * sgn * n_L.2) ∈
                interior (triHull2D (qPos σ₁.1, qPos σ₁.2.1, qPos σ₁.2.2))) →
            (∀ δ : ℝ, 0 < δ → δ < δ₂ →
              (m_uv.1 + δ * sgn * n_L.1, m_uv.2 + δ * sgn * n_L.2) ∈
                interior (triHull2D (qPos σ₂.1, qPos σ₂.2.1, qPos σ₂.2.2))) →
            dTriFinset σ₁ = dTriFinset σ₂ := by
        intro σ₁ hσ₁ σ₂ hσ₂ sgn δ₁ hδ₁ δ₂ hδ₂ hIn₁ hIn₂
        let δ := min δ₁ δ₂ / 2
        have hδ_pos : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
        have hδ_lt₁ : δ < δ₁ := lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _)
        have hδ_lt₂ : δ < δ₂ := lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _)
        obtain ⟨i₁, hi₁, hσ₁_idx⟩ := List.mem_iff_getElem.mp hσ₁
        obtain ⟨i₂, hi₂, hσ₂_idx⟩ := List.mem_iff_getElem.mp hσ₂
        let tris2 := dTris.map (fun τ' => (qPos τ'.1, qPos τ'.2.1, qPos τ'.2.2))
        have hi₁' : i₁ < tris2.length := by simp [tris2, hi₁]
        have hi₂' : i₂ < tris2.length := by simp [tris2, hi₂]
        have hpt₁ : (m_uv.1 + δ * sgn * n_L.1, m_uv.2 + δ * sgn * n_L.2) ∈
            interior (triHull2D (tris2[i₁]'hi₁')) := by
          simpa [tris2, hσ₁_idx] using hIn₁ δ hδ_pos hδ_lt₁
        have hpt₂ : (m_uv.1 + δ * sgn * n_L.1, m_uv.2 + δ * sgn * n_L.2) ∈
            interior (triHull2D (tris2[i₂]'hi₂')) := by
          simpa [tris2, hσ₂_idx] using hIn₂ δ hδ_pos hδ_lt₂
        have hi_eq : (⟨i₁, hi₁'⟩ : Fin tris2.length) = ⟨i₂, hi₂'⟩ := by
          by_contra hne
          exact Set.disjoint_left.mp (hSqTri.2.1 ⟨i₁, hi₁'⟩ ⟨i₂, hi₂'⟩ hne) hpt₁ hpt₂
        have hT_eq : (qPos σ₁.1, qPos σ₁.2.1, qPos σ₁.2.2) =
            (qPos σ₂.1, qPos σ₂.2.1, qPos σ₂.2.2) := by
          have hidx_val : i₁ = i₂ := Fin.mk.inj hi_eq
          have hmap_eq : tris2[i₁]'hi₁' = tris2[i₂]'hi₂' := by simp [hidx_val]
          simpa [tris2, hσ₁_idx, hσ₂_idx] using hmap_eq
        have h1 : σ₁.1 = σ₂.1 := hQInj (hdTriSubD σ₁ hσ₁ (by simp [dTriFinset]))
          (hdTriSubD σ₂ hσ₂ (by simp [dTriFinset])) (congrArg Prod.fst hT_eq)
        have h2 : σ₁.2.1 = σ₂.2.1 := hQInj (hdTriSubD σ₁ hσ₁ (by simp [dTriFinset]))
          (hdTriSubD σ₂ hσ₂ (by simp [dTriFinset])) (congrArg (Prod.fst ∘ Prod.snd) hT_eq)
        have h3 : σ₁.2.2 = σ₂.2.2 := hQInj (hdTriSubD σ₁ hσ₁ (by simp [dTriFinset]))
          (hdTriSubD σ₂ hσ₂ (by simp [dTriFinset])) (congrArg (Prod.snd ∘ Prod.snd) hT_eq)
        have hσ_eq : σ₁ = σ₂ := Prod.ext h1 (Prod.ext h2 h3)
        rw [hσ_eq]
      have hu_in_sq : qPos u ∈ closedSquare2 1 := by
        have hu_τ : u ∈ dTriFinset τ := he_τ (by simp)
        have hT_mem : (qPos τ.1, qPos τ.2.1, qPos τ.2.2) ∈
            dTris.map (fun σ => (qPos σ.1, qPos σ.2.1, qPos σ.2.2)) :=
          List.mem_map_of_mem hτ
        have hqu_vert : qPos u ∈ ({qPos τ.1, qPos τ.2.1, qPos τ.2.2} : Set (ℝ × ℝ)) := by
          simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu_τ
          rcases hu_τ with rfl | rfl | rfl <;> simp
        have hqu_hull : qPos u ∈ triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2) :=
          subset_convexHull ℝ _ hqu_vert
        rw [hSqTri.2.2]
        exact ⟨_, hT_mem, hqu_hull⟩
      have hv_in_sq : qPos v ∈ closedSquare2 1 := by
        have hv_τ : v ∈ dTriFinset τ := he_τ (by simp)
        have hT_mem : (qPos τ.1, qPos τ.2.1, qPos τ.2.2) ∈
            dTris.map (fun σ => (qPos σ.1, qPos σ.2.1, qPos σ.2.2)) :=
          List.mem_map_of_mem hτ
        have hqv_vert : qPos v ∈ ({qPos τ.1, qPos τ.2.1, qPos τ.2.2} : Set (ℝ × ℝ)) := by
          simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hv_τ
          rcases hv_τ with rfl | rfl | rfl <;> simp
        have hqv_hull : qPos v ∈ triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2) :=
          subset_convexHull ℝ _ hqv_vert
        rw [hSqTri.2.2]
        exact ⟨_, hT_mem, hqv_hull⟩
      have hMaxLe1 : max (|(qPos u).1|) (|(qPos u).2|) ≤ 1 :=
        max_le hu_in_sq.1 hu_in_sq.2
      obtain ⟨hzs_nodup, hu_not_zs, _, hzs_int, hzs_bdry⟩ := hFans u hu
      refine ⟨hLinkD, ?_, ?_⟩
      · intro hBdry τ'' hτ'' he_τ''
        have hSegBdry := (hEdgeBdryIff u hu v hv huv ⟨τ, hτ, he_τ⟩).mp hBdry
        have hm_seg : m_uv ∈ segment ℝ p q := by
          rw [segment_eq_image]
          refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
          ext <;> dsimp [m_uv, p, q] <;> ring
        have hm_bdry := hSegBdry hm_seg
        obtain ⟨sgn₁, hsgn₁, δ₁, hδ₁, hIn₁⟩ := hTriRay τ'' hτ'' he_τ''
        obtain ⟨sgn₂, hsgn₂, δ₂, hδ₂, hIn₂⟩ := hTriRay τ hτ he_τ
        by_cases hsgn_eq : sgn₁ = sgn₂
        · rw [hsgn_eq] at hIn₁
          exact hSameSignEq τ'' hτ'' τ hτ sgn₂ δ₁ hδ₁ δ₂ hδ₂ hIn₁ hIn₂
        · exfalso
          let δ := min δ₁ δ₂ / 2
          have hδ_pos : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
          have hδ_lt₁ : δ < δ₁ := lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _)
          have hδ_lt₂ : δ < δ₂ := lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _)
          have hsq₁ : (m_uv.1 + δ * sgn₁ * n_L.1, m_uv.2 + δ * sgn₁ * n_L.2) ∈ closedSquare2 1 := by
            rw [hSqTri.2.2]
            exact ⟨_, List.mem_map_of_mem hτ'', interior_subset (hIn₁ δ hδ_pos hδ_lt₁)⟩
          have hsq₂ : (m_uv.1 + δ * sgn₂ * n_L.1, m_uv.2 + δ * sgn₂ * n_L.2) ∈ closedSquare2 1 := by
            rw [hSqTri.2.2]
            exact ⟨_, List.mem_map_of_mem hτ, interior_subset (hIn₂ δ hδ_pos hδ_lt₂)⟩
          have hsgn_neg : sgn₂ = -sgn₁ := by
            rcases hsgn₁ with h1 | h1 <;> rcases hsgn₂ with h2 | h2 <;>
              first | exact absurd (h1.trans h2.symm) hsgn_eq | linarith
          have hsgn₁_ne : sgn₁ ≠ 0 := by rcases hsgn₁ with h1 | h1 <;> linarith
          rw [hsgn_neg] at hsq₂
          have hp_abs1 := abs_le.mp hu_in_sq.1
          have hp_abs2 := abs_le.mp hu_in_sq.2
          have hq_abs1 := abs_le.mp hv_in_sq.1
          have hq_abs2 := abs_le.mp hv_in_sq.2
          have h1_abs1 := abs_le.mp hsq₁.1
          have h1_abs2 := abs_le.mp hsq₁.2
          have h2_abs1 := abs_le.mp hsq₂.1
          have h2_abs2 := abs_le.mp hsq₂.2
          rcases max_choice (|m_uv.1|) (|m_uv.2|) with hmax1 | hmax2
          · have hm1 : |m_uv.1| = 1 := by rw [← hmax1]; exact hm_bdry.2
            have hn1_zero : δ * sgn₁ * n_L.1 = 0 := by
              rcases eq_or_eq_neg_of_abs_eq hm1 with hm_pos | hm_neg <;> linarith
            have hd2_zero : n_L.1 = 0 := by
              rcases mul_eq_zero.mp hn1_zero with hδs | hn
              · exfalso; exact mul_ne_zero (ne_of_gt hδ_pos) hsgn₁_ne hδs
              · exact hn
            have hpq2 : p.2 = q.2 := by dsimp [n_L, dy] at hd2_zero; linarith
            have hpq1 : p.1 = q.1 := by
              dsimp [m_uv] at hm1
              rcases eq_or_eq_neg_of_abs_eq hm1 with hm_pos | hm_neg <;> linarith
            exact hpq_ne (Prod.ext hpq1 hpq2)
          · have hm2 : |m_uv.2| = 1 := by rw [← hmax2]; exact hm_bdry.2
            have hn2_zero : δ * sgn₁ * n_L.2 = 0 := by
              rcases eq_or_eq_neg_of_abs_eq hm2 with hm_pos | hm_neg <;> linarith
            have hd1_zero : n_L.2 = 0 := by
              rcases mul_eq_zero.mp hn2_zero with hδs | hn
              · exfalso; exact mul_ne_zero (ne_of_gt hδ_pos) hsgn₁_ne hδs
              · exact hn
            have hpq1 : p.1 = q.1 := by dsimp [n_L, dx] at hd1_zero; linarith
            have hpq2 : p.2 = q.2 := by
              dsimp [m_uv] at hm2
              rcases eq_or_eq_neg_of_abs_eq hm2 with hm_pos | hm_neg <;> linarith
            exact hpq_ne (Prod.ext hpq1 hpq2)
      · intro hNoBdry
        have hTwoPigeon : ∀ τ₁ ∈ dTris, ∀ τ₂ ∈ dTris,
            e ⊆ dTriFinset τ₁ → e ⊆ dTriFinset τ₂ → dTriFinset τ₁ ≠ dTriFinset τ₂ →
            ∀ σ ∈ dTris, e ⊆ dTriFinset σ →
              dTriFinset σ = dTriFinset τ₁ ∨ dTriFinset σ = dTriFinset τ₂ := by
          intro τ₁ hτ₁ τ₂ hτ₂ he_τ₁ he_τ₂ hd12_ne σ hσ he_σ
          obtain ⟨s₁, hs₁, δ₁, hδ₁, hIn₁⟩ := hTriRay τ₁ hτ₁ he_τ₁
          obtain ⟨s₂, hs₂, δ₂, hδ₂, hIn₂⟩ := hTriRay τ₂ hτ₂ he_τ₂
          obtain ⟨s₀, hs₀, δ₀, hδ₀, hIn₀⟩ := hTriRay σ hσ he_σ
          have hs12_ne : s₁ ≠ s₂ := by
            intro hEq
            rw [hEq] at hIn₁
            exact hd12_ne (hSameSignEq τ₁ hτ₁ τ₂ hτ₂ s₂ δ₁ hδ₁ δ₂ hδ₂ hIn₁ hIn₂)
          have hs₀_match : s₀ = s₁ ∨ s₀ = s₂ := by
            rcases hs₁ with h1 | h1 <;> rcases hs₂ with h2 | h2 <;> rcases hs₀ with h0 | h0
            · exact absurd (h1.trans h2.symm) hs12_ne
            · exact absurd (h1.trans h2.symm) hs12_ne
            · exact Or.inl (h0.trans h1.symm)
            · exact Or.inr (h0.trans h2.symm)
            · exact Or.inr (h0.trans h2.symm)
            · exact Or.inl (h0.trans h1.symm)
            · exact absurd (h1.trans h2.symm) hs12_ne
            · exact absurd (h1.trans h2.symm) hs12_ne
          rcases hs₀_match with h01 | h02
          · rw [h01] at hIn₀
            exact Or.inl (hSameSignEq σ hσ τ₁ hτ₁ s₁ δ₀ hδ₀ δ₁ hδ₁ hIn₀ hIn₁)
          · rw [h02] at hIn₀
            exact Or.inr (hSameSignEq σ hσ τ₂ hτ₂ s₂ δ₀ hδ₀ δ₂ hδ₂ hIn₀ hIn₂)
        rcases lt_or_eq_of_le hMaxLe1 with hMaxLt1 | hMaxEq1
        · obtain ⟨hzs_len3, hzs_iff, hzs_sec⟩ := hzs_int hMaxLt1
          have hv_in_zs : v ∈ dStarVerts u := (hzs_iff v hv huv.symm).mpr ⟨τ, hτ, he_τ⟩
          obtain ⟨idx, hidx, hv_idx⟩ := List.mem_iff_getElem.mp hv_in_zs
          let k₂_val : ℕ := if idx = 0 then (dStarVerts u).length - 1 else idx - 1
          have hk₂_lt : k₂_val < (dStarVerts u).length := by dsimp [k₂_val]; split_ifs <;> omega
          have hk₂_mod : (k₂_val + 1) % (dStarVerts u).length = idx := by
            dsimp [k₂_val]
            split_ifs with h0
            · rw [show (dStarVerts u).length - 1 + 1 = (dStarVerts u).length by omega,
                Nat.mod_self, h0]
            · rw [show idx - 1 + 1 = idx by omega, Nat.mod_eq_of_lt hidx]
          obtain ⟨_, τ₁, hτ₁, hdτ₁⟩ := hzs_sec ⟨idx, hidx⟩
          obtain ⟨_, τ₂, hτ₂, hdτ₂⟩ := hzs_sec ⟨k₂_val, hk₂_lt⟩
          have he_τ₁ : e ⊆ dTriFinset τ₁ := by
            rw [hdτ₁]; intro x hx
            simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact Or.inl rfl
            · right; left; exact hv_idx.symm
          have he_τ₂ : e ⊆ dTriFinset τ₂ := by
            rw [hdτ₂]; intro x hx
            simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact Or.inl rfl
            · right; right; simpa [hk₂_mod] using hv_idx.symm
          have hd12_ne : dTriFinset τ₁ ≠ dTriFinset τ₂ := by
            intro hEq
            have hm : (dStarVerts u)[(idx + 1) % (dStarVerts u).length]'(Nat.mod_lt _ (by omega)) ∈
                dTriFinset τ₂ := by
              rw [← hEq, hdτ₁]; simp
            rw [hdτ₂] at hm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h_u | h_k2 | h_next
            · have hmem : (dStarVerts u)[(idx + 1) % (dStarVerts u).length]'(Nat.mod_lt _ (by omega)) ∈
                  dStarVerts u := List.getElem_mem _
              rw [h_u] at hmem
              exact hu_not_zs hmem
            · have hmod_eq := (hzs_nodup.getElem_inj_iff).mp h_k2
              dsimp [k₂_val] at hmod_eq
              by_cases h0 : idx = 0
              · simp only [h0, ↓reduceIte, zero_add] at hmod_eq
                rw [Nat.mod_eq_of_lt (by omega : 1 < (dStarVerts u).length)] at hmod_eq
                omega
              · simp only [h0, ↓reduceIte] at hmod_eq
                by_cases hlast : idx + 1 = (dStarVerts u).length
                · rw [hlast, Nat.mod_self] at hmod_eq; omega
                · rw [Nat.mod_eq_of_lt (by omega : idx + 1 < (dStarVerts u).length)] at hmod_eq
                  omega
            · have hmod_eq := (hzs_nodup.getElem_inj_iff).mp h_next
              rw [hk₂_mod] at hmod_eq
              by_cases hlast : idx + 1 = (dStarVerts u).length
              · rw [hlast, Nat.mod_self] at hmod_eq; omega
              · rw [Nat.mod_eq_of_lt (by omega : idx + 1 < (dStarVerts u).length)] at hmod_eq
                omega
          have hTwoAll := hTwoPigeon τ₁ hτ₁ τ₂ hτ₂ he_τ₁ he_τ₂ hd12_ne
          rcases hTwoAll τ hτ he_τ with hτ_eq1 | hτ_eq2
          · refine ⟨τ₂, hτ₂, fun hEq => hd12_ne (hτ_eq1.symm.trans hEq.symm), he_τ₂, ?_⟩
            intro τ'' hτ'' he_τ''
            rcases hTwoAll τ'' hτ'' he_τ'' with h1 | h2
            · exact Or.inl (h1.trans hτ_eq1.symm)
            · exact Or.inr h2
          · refine ⟨τ₁, hτ₁, fun hEq => hd12_ne (hEq.trans hτ_eq2), he_τ₁, ?_⟩
            intro τ'' hτ'' he_τ''
            rcases hTwoAll τ'' hτ'' he_τ'' with h1 | h2
            · exact Or.inr h1
            · exact Or.inl (h2.trans hτ_eq2.symm)
        · obtain ⟨_, hzs_iff, hzs_sec, hzs_end_iff⟩ := hzs_bdry hMaxEq1
          have hv_in_zs : v ∈ dStarVerts u := (hzs_iff v hv huv.symm).mpr ⟨τ, hτ, he_τ⟩
          obtain ⟨idx, hidx, hv_idx⟩ := List.mem_iff_getElem.mp hv_in_zs
          have hNotEnd : ¬ (idx = 0 ∨ idx + 1 = (dStarVerts u).length) := by
            intro hEnd
            obtain ⟨f_b, hf_b, hsub_b⟩ := (hzs_end_iff ⟨idx, hidx⟩).mpr hEnd
            exact hNoBdry ⟨f_b, hf_b, by simpa [hv_idx] using hsub_b⟩
          have hidx_pos : 0 < idx := by omega
          have hidx1_lt : idx + 1 < (dStarVerts u).length := by omega
          obtain ⟨_, τ₁, hτ₁, hdτ₁⟩ := hzs_sec idx hidx1_lt
          obtain ⟨_, τ₂, hτ₂, hdτ₂⟩ := hzs_sec (idx - 1) (by omega)
          have hm1_eq : idx - 1 + 1 = idx := by omega
          have he_τ₁ : e ⊆ dTriFinset τ₁ := by
            rw [hdτ₁]; intro x hx
            simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact Or.inl rfl
            · right; left; exact hv_idx.symm
          have he_τ₂ : e ⊆ dTriFinset τ₂ := by
            rw [hdτ₂]; intro x hx
            simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact Or.inl rfl
            · right; right; simpa [hm1_eq] using hv_idx.symm
          have hd12_ne : dTriFinset τ₁ ≠ dTriFinset τ₂ := by
            intro hEq
            have hm : (dStarVerts u)[idx + 1]'hidx1_lt ∈ dTriFinset τ₂ := by
              rw [← hEq, hdτ₁]; simp
            rw [hdτ₂] at hm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h_u | h_m1 | h_id
            · have hmem : (dStarVerts u)[idx + 1]'hidx1_lt ∈ dStarVerts u := List.getElem_mem _
              rw [h_u] at hmem
              exact hu_not_zs hmem
            · have := (hzs_nodup.getElem_inj_iff).mp h_m1; omega
            · have := (hzs_nodup.getElem_inj_iff).mp h_id; omega
          have hTwoAll := hTwoPigeon τ₁ hτ₁ τ₂ hτ₂ he_τ₁ he_τ₂ hd12_ne
          rcases hTwoAll τ hτ he_τ with hτ_eq1 | hτ_eq2
          · refine ⟨τ₂, hτ₂, fun hEq => hd12_ne (hτ_eq1.symm.trans hEq.symm), he_τ₂, ?_⟩
            intro τ'' hτ'' he_τ''
            rcases hTwoAll τ'' hτ'' he_τ'' with h1 | h2
            · exact Or.inl (h1.trans hτ_eq1.symm)
            · exact Or.inr h2
          · refine ⟨τ₁, hτ₁, fun hEq => hd12_ne (hEq.trans hτ_eq2), he_τ₁, ?_⟩
            intro τ'' hτ'' he_τ''
            rcases hTwoAll τ'' hτ'' he_τ'' with h1 | h2
            · exact Or.inr h1
            · exact Or.inl (h2.trans hτ_eq2.symm)
  intro N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁ sideOfTet dStarVerts _puncData hConf hSide
  obtain ⟨_, _, _, _, _, _, hTetNodupMap, hTetCard4, _, _, hFaceDeg, hEdgeLink, hSqTri, hQInj,
    hDVertsIff, hdTriAll, _, _, hFull2D, hNotSubD, _, hEdgeBdryIff, _, _⟩ := hConf
  obtain ⟨hSideSeed, hFans, hSideHemi⟩ := hSide
  have hdTriSimp : ∀ τ ∈ dTris, K₁.isSimplexOf (dTriFinset τ) ∧ ¬ K₁.isBdryFace (dTriFinset τ) :=
    fun τ hτ => ⟨(hdTriAll τ hτ).1, (hdTriAll τ hτ).2.1⟩
  have hSeedPair : ∀ τ ∈ dTris, ∀ b : Bool,
      ∃ t₁ ∈ K₁.tets, dTriFinset τ ⊆ tetFinset t₁ ∧ sideOfTet t₁ = b ∧
        ∀ w ∈ tetFinset t₁ \ dTriFinset τ, w ∉ DVerts := by
    intro τ hτ b
    obtain ⟨t₁, ⟨ht₁, hsub, hsb, hw⟩, _⟩ := hSideSeed τ hτ b
    exact ⟨t₁, ht₁, hsub, hsb, fun w hwm => (hw w hwm).1⟩
  have hSideStepAll : ∀ u ∈ DVerts, ∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets,
      u ∈ tetFinset t₁ → u ∈ tetFinset t₂ →
      ∀ w : Fin K₁.n, w ∉ DVerts → w ∈ tetFinset t₁ → w ∈ tetFinset t₂ →
        sideOfTet t₁ = sideOfTet t₂ :=
    fun u hu => (hSideHemi u hu true).2.2.1
  obtain ⟨hSeedSpec, hEdgeDichot⟩ :=
    hSeedDichot K₁ DVerts qPos dTris sideOfTet dStarVerts
      hTetNodupMap hTetCard4 hFaceDeg hSqTri hQInj hDVertsIff hdTriSimp hFull2D hEdgeBdryIff
      hSeedPair hFans
  intro u hu v hv huv τ hτ he_τ b e W
  obtain ⟨hd_c3, hd_D, _, t_s, ht_s, hSeedFilter, hd_sub_ts, hsb_ts, hSeedU, hts_interD, hws⟩ :=
    hSeedSpec τ hτ b
  obtain ⟨_, _, _, t_opp, ht_opp, _, _, hsb_opp, _, _, _⟩ := hSeedSpec τ hτ (!b)
  have hOpp : ∃ t_o ∈ K₁.tets, sideOfTet t_o = !b := ⟨t_opp, ht_opp, hsb_opp⟩
  have he_sim : K₁.isSimplexOf {u, v} := by
    obtain ⟨_, t₀, ht₀, hsub₀⟩ := (hdTriSimp τ hτ).1
    exact ⟨⟨u, by simp⟩, t₀, ht₀, Finset.Subset.trans he_τ hsub₀⟩
  have hEdgeConn := (hEdgeLink {u, v} (Finset.card_pair huv) he_sim).1
  have hWS := hWalkSpec K₁ DVerts sideOfTet u v b hu hv huv
    hTetNodupMap hTetCard4 hNotSubD hFaceDeg hEdgeConn (hSideStepAll u hu) hOpp
  obtain ⟨hLkD, hBdryUniq, hIntPair⟩ := hEdgeDichot u hu v hv huv τ hτ he_τ
  have hw_card3 : ∀ w : Fin K₁.n, w ∉ DVerts → ({u, v, w} : Finset (Fin K₁.n)).card = 3 := by
    intro w hw_notD
    have hw_ne_u : w ≠ u := fun h => hw_notD (h ▸ hu)
    have hw_ne_v : w ≠ v := fun h => hw_notD (h ▸ hv)
    have hnot_mem : w ∉ ({u, v} : Finset (Fin K₁.n)) := by simp [hw_ne_u, hw_ne_v]
    have heq : ({u, v, w} : Finset (Fin K₁.n)) = insert w {u, v} := by ext x; simp; tauto
    rw [heq, Finset.card_insert_of_notMem hnot_mem, Finset.card_pair huv]
  set raw := zhWalkEdgeLink K₁ DVerts {u, v} K₁.tets.length (dTriFinset τ) t_s
  have hW_def : W = (if raw.length % 2 = 1 then (raw.take ((raw.length + 1) / 2)).reverse else raw.reverse) := by
    change zhEdgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b = _
    unfold zhEdgeHalfChain
    rw [hSeedFilter]
  have hRawCore :
      2 ≤ raw.length ∧
      raw.Nodup ∧
      (∀ h0 : 0 < raw.length, raw[0]'h0 = tetFinset t_s) ∧
      (∀ m : Fin raw.length,
        (m.val % 2 = 0 →
          (raw[m.val]'m.isLt).card = 4 ∧
          (∃ t₁ ∈ K₁.tets, sideOfTet t₁ = b ∧ ({u, v} : Finset (Fin K₁.n)) ⊆ tetFinset t₁ ∧
            raw[m.val]'m.isLt = tetFinset t₁ ∧ ∃ w ∈ tetFinset t₁, w ∉ DVerts) ∧
          (0 < m.val → m.val + 1 < raw.length → raw[m.val]'m.isLt ∩ DVerts = {u, v})) ∧
        (m.val % 2 = 1 →
          (raw[m.val]'m.isLt).card = 3 ∧ ∃ w ∉ DVerts, raw[m.val]'m.isLt = {u, v, w})) ∧
      (∀ m : ℕ, ∀ hm : m + 1 < raw.length,
        (m % 2 = 0 → raw[m + 1]'hm ⊂ raw[m]'(Nat.lt_of_succ_lt hm)) ∧
        (m % 2 = 1 → raw[m]'(Nat.lt_of_succ_lt hm) ⊂ raw[m + 1]'hm)) := by
    by_cases hBdry : ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ ({u, v} : Finset (Fin K₁.n)) ⊆ f
    · have hOnlyTri : ∀ x : Fin K₁.n,
          (∃ t ∈ K₁.tets, ({u, v} : Finset (Fin K₁.n)) ⊆ tetFinset t ∧ x ∈ tetFinset t \ {u, v}) →
          x ∈ DVerts → ({u, v} : Finset (Fin K₁.n)) ∪ {x} = dTriFinset τ := by
        intro x hx_lk hxD
        obtain ⟨τ'', hτ'', hEq⟩ := (hLkD x hx_lk).mp hxD
        have he_τ'' : ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ'' := by
          rw [← hEq]; exact Finset.subset_union_left
        exact hEq.trans (hBdryUniq hBdry τ'' hτ'' he_τ'')
      obtain ⟨_, hlen2, hNod, h0, hPr, hSb, _, _, _⟩ :=
        hWS.1 (dTriFinset τ) t_s hd_c3 he_τ hd_D ht_s hd_sub_ts hsb_ts hSeedU hOnlyTri raw rfl
      exact ⟨hlen2, hNod, h0, hPr, hSb⟩
    · obtain ⟨τ', hτ', hd'_ne, he_τ', hTwoAll⟩ := hIntPair hBdry
      obtain ⟨hd'_c3, hd'_D, _, t_s', ht_s', _, hd'_sub_ts', hsb_ts', hSeedU', _, _⟩ :=
        hSeedSpec τ' hτ' b
      have hTwoTri : ∀ x : Fin K₁.n,
          (∃ t ∈ K₁.tets, ({u, v} : Finset (Fin K₁.n)) ⊆ tetFinset t ∧ x ∈ tetFinset t \ {u, v}) →
          x ∈ DVerts → ({u, v} : Finset (Fin K₁.n)) ∪ {x} = dTriFinset τ ∨
            ({u, v} : Finset (Fin K₁.n)) ∪ {x} = dTriFinset τ' := by
        intro x hx_lk hxD
        obtain ⟨τ'', hτ'', hEq⟩ := (hLkD x hx_lk).mp hxD
        have he_τ'' : ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ'' := by
          rw [← hEq]; exact Finset.subset_union_left
        rcases hTwoAll τ'' hτ'' he_τ'' with h1 | h2
        · exact Or.inl (hEq.trans h1)
        · exact Or.inr (hEq.trans h2)
      obtain ⟨_, hlen3, _, hNod, h0, hPr, hSb, _, _⟩ :=
        hWS.2 (dTriFinset τ) (dTriFinset τ') t_s t_s' hBdry hd'_ne.symm
          hd_c3 he_τ hd_D hd'_c3 he_τ' hd'_D
          ht_s hd_sub_ts hsb_ts hSeedU ht_s' hd'_sub_ts' hsb_ts' hSeedU' hTwoTri raw _ rfl rfl
      exact ⟨by omega, hNod, h0, hPr, hSb⟩
  obtain ⟨hlen2, hrawNodup, hraw0, hrawProps, hrawSub⟩ := hRawCore
  have hHS := hHalfSplit K₁.n DVerts u v raw hu hv huv hlen2 hrawNodup
    (fun m hm_ev =>
      let ⟨hc4, ⟨_, _, _, he_t, hraw_eq, _⟩, hinter⟩ := (hrawProps m).1 hm_ev
      ⟨hc4, hraw_eq ▸ he_t, hinter⟩)
    (fun m hm_od => (hrawProps m).2 hm_od)
    (fun m hm hm_ev => (hrawSub m hm).1 hm_ev)
    (fun m hm hm_od => (hrawSub m hm).2 hm_od)
  rw [← hW_def] at hHS
  obtain ⟨hW_len2, hW_nodup, hW_last, hW_sub_raw, hW_adj, hW_elem, hHS_odd, hHS_even⟩ := hHS
  refine ⟨hW_len2, hW_nodup, ?_, ?_, ?_, ?_, ?_⟩
  · intro hlast
    have h0raw : 0 < raw.length := by omega
    refine ⟨t_s, ht_s, hd_sub_ts, hsb_ts, ?_, ?_, hws⟩
    · exact (hW_last hlast h0raw).trans (hraw0 h0raw)
    · rw [hW_last hlast h0raw, hraw0 h0raw]
      exact hts_interD
  · intro k hk
    obtain ⟨hCards, ⟨m, hm_ev, hm_or⟩, hw_inter⟩ := hW_adj k hk
    obtain ⟨_, ⟨t₁, ht₁, hsb₁, he_t₁, hraw_m, _⟩, _⟩ := (hrawProps m).1 hm_ev
    refine ⟨hCards, t₁, ht₁, hsb₁, he_t₁, ?_, hw_inter⟩
    rcases hm_or with h1 | h2
    · exact Or.inl (h1.trans hraw_m)
    · exact Or.inr (h2.trans hraw_m)
  · intro j
    obtain ⟨hj3, hj4⟩ := hW_elem j
    refine ⟨hj3, fun hc4 => ?_⟩
    obtain ⟨⟨m, hm_ev, hWj_m⟩, hj_inter⟩ := hj4 hc4
    obtain ⟨_, ⟨t₁, ht₁, hsb₁, _, hraw_m, hw₁⟩, _⟩ := (hrawProps m).1 hm_ev
    exact ⟨⟨t₁, ht₁, hsb₁, hWj_m.trans hraw_m, hw₁⟩, hj_inter⟩
  · intro hNoBdry
    obtain ⟨τ', hτ', hd'_ne, he_τ', hTwoAll⟩ := hIntPair hNoBdry
    obtain ⟨hd'_c3, hd'_D, _, t_s', ht_s', hSeedFilter', hd'_sub_ts', hsb_ts', hSeedU', _, _⟩ :=
      hSeedSpec τ' hτ' b
    have hTwoTri : ∀ x : Fin K₁.n,
        (∃ t ∈ K₁.tets, ({u, v} : Finset (Fin K₁.n)) ⊆ tetFinset t ∧ x ∈ tetFinset t \ {u, v}) →
        x ∈ DVerts → ({u, v} : Finset (Fin K₁.n)) ∪ {x} = dTriFinset τ ∨
          ({u, v} : Finset (Fin K₁.n)) ∪ {x} = dTriFinset τ' := by
      intro x hx_lk hxD
      obtain ⟨τ'', hτ'', hEq⟩ := (hLkD x hx_lk).mp hxD
      have he_τ'' : ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ'' := by
        rw [← hEq]; exact Finset.subset_union_left
      rcases hTwoAll τ'' hτ'' he_τ'' with h1 | h2
      · exact Or.inl (hEq.trans h1)
      · exact Or.inr (hEq.trans h2)
    set raw' := zhWalkEdgeLink K₁ DVerts {u, v} K₁.tets.length (dTriFinset τ') t_s'
    obtain ⟨hOddLen, _, hraw'_rev, _, _, _, _, hrawAllNonBdry, hrawExh⟩ :=
      hWS.2 (dTriFinset τ) (dTriFinset τ') t_s t_s' hNoBdry hd'_ne.symm
        hd_c3 he_τ hd_D hd'_c3 he_τ' hd'_D
        ht_s hd_sub_ts hsb_ts hSeedU ht_s' hd'_sub_ts' hsb_ts' hSeedU' hTwoTri raw raw' rfl rfl
    refine ⟨fun s hs => hrawAllNonBdry s (hW_sub_raw s hs),
      τ', hτ', hd'_ne, he_τ', hTwoAll, ?_⟩
    intro W'
    have hW'_def : W' = (raw.reverse.take ((raw.length + 1) / 2)).reverse := by
      change zhEdgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ') b = _
      unfold zhEdgeHalfChain
      rw [hSeedFilter']
      change (if raw'.length % 2 = 1 then (raw'.take ((raw'.length + 1) / 2)).reverse else raw'.reverse) = _
      rw [hraw'_rev]
      simp only [List.length_reverse, hOddLen, ↓reduceIte]
    have hOddOut := hHS_odd hOddLen
    dsimp only at hOddOut
    rw [← hW'_def] at hOddOut
    obtain ⟨hW'_len2, hW0_eq, hDropDisj, hPairBij⟩ := hOddOut
    refine ⟨hW'_len2, hW0_eq, hDropDisj, ?_⟩
    intro t₁ ht₁ hsb₁ he_t₁ w hw_t₁ hw_notD
    exact hPairBij {u, v, w} (tetFinset t₁) (hw_card3 w hw_notD) (hTetCard4 t₁ ht₁)
      (hrawExh t₁ ht₁ hsb₁ he_t₁ w hw_t₁ hw_notD)
  · intro hBdry
    have hOnlyTri : ∀ x : Fin K₁.n,
        (∃ t ∈ K₁.tets, ({u, v} : Finset (Fin K₁.n)) ⊆ tetFinset t ∧ x ∈ tetFinset t \ {u, v}) →
        x ∈ DVerts → ({u, v} : Finset (Fin K₁.n)) ∪ {x} = dTriFinset τ := by
      intro x hx_lk hxD
      obtain ⟨τ'', hτ'', hEq⟩ := (hLkD x hx_lk).mp hxD
      have he_τ'' : ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ'' := by
        rw [← hEq]; exact Finset.subset_union_left
      exact hEq.trans (hBdryUniq hBdry τ'' hτ'' he_τ'')
    obtain ⟨hEvenLen, _, _, _, _, _, hrawLastBdry, hrawInitNonBdry, hrawExh⟩ :=
      hWS.1 (dTriFinset τ) t_s hd_c3 he_τ hd_D ht_s hd_sub_ts hsb_ts hSeedU hOnlyTri raw rfl
    obtain ⟨hW0_last, hWj_init, hPairBij⟩ := hHS_even hEvenLen
    refine ⟨hBdryUniq hBdry, ?_, ?_, ?_⟩
    · intro h0W
      have hlast_raw : raw.length - 1 < raw.length := by omega
      rw [hW0_last h0W hlast_raw]
      exact hrawLastBdry hlast_raw
    · intro j hj_pos
      obtain ⟨m, hm1, hWj_m⟩ := hWj_init j hj_pos
      rw [hWj_m]
      exact hrawInitNonBdry m hm1
    · intro t₁ ht₁ hsb₁ he_t₁ w hw_t₁ hw_notD
      exact hPairBij {u, v, w} (tetFinset t₁) (hw_card3 w hw_notD) (hTetCard4 t₁ ht₁)
        (hrawExh t₁ ht₁ hsb₁ he_t₁ w hw_t₁ hw_notD)


theorem zh_vertical_wall_fan_rect_geometry_and_bary_eval : ∀ (n : ℕ) (q_u m_e c_τ : ℝ × ℝ) (z_b : ℝ)
      (e dTriSet : Finset (Fin n)) (W : List (Finset (Fin n))),
      det2D (m_e - q_u) (c_τ - q_u) ≠ 0 →
      (z_b = 1 ∨ z_b = -1) →
      e.card = 2 →
      dTriSet.card = 3 →
      2 ≤ W.length →
      W.Nodup →
      (∀ s ∈ W, s ≠ e ∧ s ≠ dTriSet) →
      (∀ k : ℕ, ∀ hk : k + 1 < W.length,
        let s_a := W[k]'(Nat.lt_of_succ_lt hk)
        let s_b := W[k + 1]'hk
        (s_a.card = 3 ∧ s_b.card = 4 ∧ e ⊂ s_a ∧ s_a ⊂ s_b) ∨
        (s_a.card = 4 ∧ s_b.card = 3 ∧ e ⊂ s_b ∧ s_b ⊂ s_a)) →
      e ⊂ dTriSet →
      (∀ hlast : W.length - 1 < W.length,
        dTriSet ⊂ W[W.length - 1]'hlast ∧ (W[W.length - 1]'hlast).card = 4) →
      let O_u := BraidClosure.mkR3 q_u.1 q_u.2 0
      let N := W.length - 1
      let R_rect : Set R3 := {y : R3 | (y 0, y 1) ∈ segment ℝ m_e c_τ ∧
        (if 0 < z_b then 0 ≤ y 2 ∧ y 2 ≤ 1 else -1 ≤ y 2 ∧ y 2 ≤ 0)}
      let tris := zhRectWallFanTris O_u m_e c_τ z_b N
      let Φ := zhRectWallFanEval n m_e c_τ z_b e dTriSet W
      R_rect = (⋃ F ∈ tris, surfTriHull F) ∧
      Continuous Φ ∧
      (∀ F ∈ tris,
        0 < tetDet (O_u, F.1, F.2.1, F.2.2) ∧
        (∀ x ∈ interior (polyCellSet (tetCell (O_u, F.1, F.2.1, F.2.2))),
          ∃ μ₀ μ₁ μ₂ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
            0 < μ₀ ∧ 0 < μ₁ ∧ 0 < μ₂ ∧
            (x 0, x 1) = μ₀ • q_u + μ₁ • m_e + μ₂ • c_τ ∧
            |x 2| < μ₁ + μ₂) ∧
        (∃ A : R3 →ᵃ[ℝ] (Fin n → ℝ), Set.EqOn Φ A (surfTriHull F)) ∧
        (∃ s₂ s₃ : Finset (Fin n),
          ((s₂ = dTriSet ∧ s₃ = W.getD N ∅) ∨
           ∃ k : ℕ, ∃ hk : k + 1 < W.length,
             (s₂ = W[k]'(Nat.lt_of_succ_lt hk) ∧ s₃ = W[k + 1]'hk) ∨
             (s₂ = W[k + 1]'hk ∧ s₃ = W[k]'(Nat.lt_of_succ_lt hk))) ∧
          e ⊂ s₂ ∧ s₂ ⊂ s₃ ∧
          Φ '' (surfTriHull F) ⊆
            convexHull ℝ ({simpBarycenter n e, simpBarycenter n s₂,
              simpBarycenter n s₃} : Set (Fin n → ℝ)))) ∧
      (∀ i j : Fin tris.length, i ≠ j →
        Disjoint
          (interior (polyCellSet (tetCell (O_u, (tris[i.val]'i.isLt).1,
            (tris[i.val]'i.isLt).2.1, (tris[i.val]'i.isLt).2.2))))
          (interior (polyCellSet (tetCell (O_u, (tris[j.val]'j.isLt).1,
            (tris[j.val]'j.isLt).2.1, (tris[j.val]'j.isLt).2.2))))) ∧
      (∀ y ∈ R_rect,
        let lam := zhSegCoord2D m_e c_τ (y 0, y 1)
        let t := z_b * (y 2)
        0 ≤ lam ∧ lam ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
        (y 0, y 1) = (1 - lam) • m_e + lam • c_τ ∧
        y 2 = t * z_b ∧
        ((t ≤ lam ∧
          Φ y = (1 - lam) • simpBarycenter n e +
            (lam - t) • simpBarycenter n dTriSet +
            t • simpBarycenter n (W.getD N ∅)) ∨
         (∃ k : ℕ, ∃ hk : k + 1 < W.length,
           (k : ℝ) * t ≤ (N : ℝ) * lam ∧ (N : ℝ) * lam ≤ ((k + 1 : ℕ) : ℝ) * t ∧
           Φ y = (1 - t) • simpBarycenter n e +
             (((k + 1 : ℕ) : ℝ) * t - (N : ℝ) * lam) •
               simpBarycenter n (W[k]'(Nat.lt_of_succ_lt hk)) +
             ((N : ℝ) * lam - (k : ℝ) * t) • simpBarycenter n (W[k + 1]'hk)))) ∧
      (∀ lam ∈ Set.Icc (0 : ℝ) 1,
        let p := (1 - lam) • m_e + lam • c_τ
        Φ (BraidClosure.mkR3 p.1 p.2 0) =
          (1 - lam) • simpBarycenter n e + lam • simpBarycenter n dTriSet) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        Φ (BraidClosure.mkR3 m_e.1 m_e.2 (t * z_b)) =
          (1 - t) • simpBarycenter n e + t • simpBarycenter n (W.headD ∅) ∧
        Φ (BraidClosure.mkR3 c_τ.1 c_τ.2 (t * z_b)) =
          (1 - t) • simpBarycenter n dTriSet + t • simpBarycenter n (W.getD N ∅)) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < W.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        let p := (1 - α) • zhWallFanPt2D m_e c_τ N k + α • zhWallFanPt2D m_e c_τ N (k + 1)
        Φ (BraidClosure.mkR3 p.1 p.2 z_b) =
          (1 - α) • simpBarycenter n (W[k]'(Nat.lt_of_succ_lt hk)) +
            α • simpBarycenter n (W[k + 1]'hk)) :=
by
  intro n q_u m_e c_τ z_b e dTriSet W hDet2D hz_b _he_card _hd_card hW_len _hW_nodup _hW_ne
    hW_adj he_sub_d hW_last O_u N R_rect tris Φ
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hN_pos_nat : 0 < N := by omega
  have hlast : W.length - 1 < W.length := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_sub1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub hN1]
    simp
  have hmk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a :=
    fun a b c => by simp [BraidClosure.mkR3]
  have hmk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b :=
    fun a b c => by simp [BraidClosure.mkR3]
  have hmk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c :=
    fun a b c => by simp [BraidClosure.mkR3]
  have hR3_ext : ∀ {u v : R3}, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hz_b_sq : z_b * z_b = 1 := by
    rcases hz_b with rfl | rfl <;> norm_num
  have hz_b_ne : z_b ≠ 0 := by
    rcases hz_b with rfl | rfl <;> norm_num
  have hz_b_abs : |z_b| = 1 := by
    rcases hz_b with rfl | rfl <;> norm_num
  have hz_rect_iff : ∀ z : ℝ,
      (if 0 < z_b then 0 ≤ z ∧ z ≤ 1 else -1 ≤ z ∧ z ≤ 0) ↔
        (0 ≤ z_b * z ∧ z_b * z ≤ 1) := by
    intro z
    rcases hz_b with rfl | rfl
    · norm_num
    · norm_num
      constructor <;> intro h <;> constructor <;> linarith
  have hne_mc : m_e ≠ c_τ := by
    intro hEq
    apply hDet2D
    rw [hEq]
    unfold det2D
    ring
  let L2 : ℝ := (c_τ.1 - m_e.1) ^ 2 + (c_τ.2 - m_e.2) ^ 2
  have hL2_pos : 0 < L2 := by
    by_contra hle
    rw [not_lt] at hle
    have hsq1 : 0 ≤ (c_τ.1 - m_e.1) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (c_τ.2 - m_e.2) ^ 2 := sq_nonneg _
    have hz1 : (c_τ.1 - m_e.1) ^ 2 = 0 := by dsimp only [L2] at hle; linarith
    have hz2 : (c_τ.2 - m_e.2) ^ 2 = 0 := by dsimp only [L2] at hle; linarith
    have he1 : m_e.1 = c_τ.1 := by linarith [sq_eq_zero_iff.mp hz1]
    have he2 : m_e.2 = c_τ.2 := by linarith [sq_eq_zero_iff.mp hz2]
    exact hne_mc (Prod.ext he1 he2)
  have hSegCoord_interp : ∀ θ : ℝ,
      zhSegCoord2D m_e c_τ ((1 - θ) • m_e + θ • c_τ) = θ := by
    intro θ
    unfold zhSegCoord2D
    change (((((1 - θ) * m_e.1 + θ * c_τ.1) - m_e.1) * (c_τ.1 - m_e.1) +
        (((1 - θ) * m_e.2 + θ * c_τ.2) - m_e.2) * (c_τ.2 - m_e.2)) / L2) = θ
    have hnum : (((1 - θ) * m_e.1 + θ * c_τ.1) - m_e.1) * (c_τ.1 - m_e.1) +
        (((1 - θ) * m_e.2 + θ * c_τ.2) - m_e.2) * (c_τ.2 - m_e.2) = θ * L2 := by
      dsimp only [L2]
      ring
    rw [hnum]
    exact mul_div_cancel_right₀ θ (ne_of_gt hL2_pos)
  have hThreeMemHull : ∀ {E : Type} [AddCommGroup E] [Module ℝ E]
      (v₁ v₂ v₃ : E) (c₁ c₂ c₃ : ℝ),
      0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → c₁ + c₂ + c₃ = 1 →
      c₁ • v₁ + c₂ • v₂ + c₃ • v₃ ∈ convexHull ℝ ({v₁, v₂, v₃} : Set E) := by
    intro E _ _ v₁ v₂ v₃ c₁ c₂ c₃ hc₁ hc₂ hc₃ hsum
    have hv₁ : v₁ ∈ convexHull ℝ ({v₁, v₂, v₃} : Set E) :=
      subset_convexHull ℝ _ (by simp)
    have hv₂ : v₂ ∈ convexHull ℝ ({v₁, v₂, v₃} : Set E) :=
      subset_convexHull ℝ _ (by simp)
    have hv₃ : v₃ ∈ convexHull ℝ ({v₁, v₂, v₃} : Set E) :=
      subset_convexHull ℝ _ (by simp)
    have hConv : Convex ℝ (convexHull ℝ ({v₁, v₂, v₃} : Set E)) :=
      convex_convexHull ℝ _
    rcases eq_or_lt_of_le (add_nonneg hc₂ hc₃) with hzero | hpos
    · have hc₂0 : c₂ = 0 := by linarith
      have hc₃0 : c₃ = 0 := by linarith
      have hc₁1 : c₁ = 1 := by linarith
      simpa [hc₁1, hc₂0, hc₃0] using hv₁
    · have hne23 : c₂ + c₃ ≠ 0 := ne_of_gt hpos
      let q : E := (c₂ / (c₂ + c₃)) • v₂ + (c₃ / (c₂ + c₃)) • v₃
      have hq : q ∈ convexHull ℝ ({v₁, v₂, v₃} : Set E) := by
        refine hConv hv₂ hv₃ (div_nonneg hc₂ (le_of_lt hpos))
          (div_nonneg hc₃ (le_of_lt hpos)) ?_
        rw [← add_div, div_self hne23]
      have hcomb : c₁ • v₁ + (c₂ + c₃) • q ∈ convexHull ℝ ({v₁, v₂, v₃} : Set E) :=
        hConv hv₁ hq hc₁ (le_of_lt hpos) (by linarith)
      have hq_eq : (c₂ + c₃) • q = c₂ • v₂ + c₃ • v₃ := by
        dsimp only [q]
        rw [smul_add, smul_smul, smul_smul,
          mul_div_cancel₀ c₂ hne23, mul_div_cancel₀ c₃ hne23]
      rwa [hq_eq, ← add_assoc] at hcomb
  have hSurfTriHullIff : ∀ (G : R3 × R3 × R3) (y : R3),
      y ∈ surfTriHull G ↔
        ∃ c₁ c₂ c₃ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧ c₁ + c₂ + c₃ = 1 ∧
          y = c₁ • G.1 + c₂ • G.2.1 + c₃ • G.2.2 := by
    intro G y
    constructor
    · intro hy
      let S_comb : Set R3 := {z : R3 | ∃ c₁ c₂ c₃ : ℝ,
        0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧ c₁ + c₂ + c₃ = 1 ∧
          z = c₁ • G.1 + c₂ • G.2.1 + c₃ • G.2.2}
      suffices hSub : surfTriHull G ⊆ S_comb from hSub hy
      refine convexHull_min ?_ ?_
      · intro z hz
        simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · intro z₁ hz₁ z₂ hz₂ α β hα hβ hαβ
        rcases hz₁ with ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, hasum, rfl⟩
        rcases hz₂ with ⟨b₁, b₂, b₃, hb₁, hb₂, hb₃, hbsum, rfl⟩
        refine ⟨α * a₁ + β * b₁, α * a₂ + β * b₂, α * a₃ + β * b₃,
          add_nonneg (mul_nonneg hα ha₁) (mul_nonneg hβ hb₁),
          add_nonneg (mul_nonneg hα ha₂) (mul_nonneg hβ hb₂),
          add_nonneg (mul_nonneg hα ha₃) (mul_nonneg hβ hb₃),
          by nlinarith, ?_⟩
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
    · rintro ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hsum, rfl⟩
      exact hThreeMemHull G.1 G.2.1 G.2.2 c₁ c₂ c₃ hc₁ hc₂ hc₃ hsum
  have hOrientHull : ∀ G : R3 × R3 × R3,
      surfTriHull (zhOrientWallTri3D O_u G) = surfTriHull G := by
    intro G
    unfold zhOrientWallTri3D
    split_ifs
    · rfl
    · unfold surfTriHull surfTriVerts
      congr 1
      ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
  let F₀_raw : R3 × R3 × R3 :=
    (BraidClosure.mkR3 m_e.1 m_e.2 0,
     BraidClosure.mkR3 c_τ.1 c_τ.2 0,
     BraidClosure.mkR3 c_τ.1 c_τ.2 z_b)
  let F_fan_raw : ℕ → R3 × R3 × R3 := fun j =>
    let p_hi := zhWallFanPt2D m_e c_τ N (j + 1)
    let p_lo := zhWallFanPt2D m_e c_τ N j
    (BraidClosure.mkR3 m_e.1 m_e.2 0,
     BraidClosure.mkR3 p_hi.1 p_hi.2 z_b,
     BraidClosure.mkR3 p_lo.1 p_lo.2 z_b)
  have hTris_eq : tris = zhOrientWallTri3D O_u F₀_raw ::
      (List.range N).map (fun j => zhOrientWallTri3D O_u (F_fan_raw j)) := rfl
  have hF0_hull : ∀ y ∈ surfTriHull F₀_raw,
      y ∈ R_rect ∧
      0 ≤ z_b * (y 2) ∧
      z_b * (y 2) ≤ zhSegCoord2D m_e c_τ (y 0, y 1) ∧
      zhSegCoord2D m_e c_τ (y 0, y 1) ≤ 1 := by
    intro y hy
    obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hsum, rfl⟩ := (hSurfTriHullIff F₀_raw y).mp hy
    let y₀ : R3 := c₁ • F₀_raw.1 + c₂ • F₀_raw.2.1 + c₃ • F₀_raw.2.2
    have hy01 : (y₀ 0, y₀ 1) = (1 - (c₂ + c₃)) • m_e + (c₂ + c₃) • c_τ := by
      have hc1_eq : c₁ = 1 - (c₂ + c₃) := by linarith
      ext <;> dsimp only [y₀, F₀_raw] <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, hmk0, hmk1] <;>
        rw [hc1_eq] <;> ring
    have hy2 : y₀ 2 = c₃ * z_b := by
      dsimp only [y₀, F₀_raw]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hmk2]
      ring
    have hseg : (y₀ 0, y₀ 1) ∈ segment ℝ m_e c_τ := by
      rw [hy01, segment_eq_image]
      exact ⟨c₂ + c₃, ⟨by linarith, by linarith⟩, rfl⟩
    have hlam_eq : zhSegCoord2D m_e c_τ (y₀ 0, y₀ 1) = c₂ + c₃ := by
      rw [hy01, hSegCoord_interp]
    have ht_eq : z_b * (y₀ 2) = c₃ := by
      rw [hy2]
      calc z_b * (c₃ * z_b) = c₃ * (z_b * z_b) := by ring
        _ = c₃ := by rw [hz_b_sq]; ring
    have hz_in : if 0 < z_b then 0 ≤ y₀ 2 ∧ y₀ 2 ≤ 1 else -1 ≤ y₀ 2 ∧ y₀ 2 ≤ 0 := by
      rw [hz_rect_iff, ht_eq]
      exact ⟨hc₃, by linarith⟩
    refine ⟨⟨hseg, hz_in⟩, ?_, ?_, ?_⟩
    · rw [ht_eq]; exact hc₃
    · rw [ht_eq, hlam_eq]; linarith
    · rw [hlam_eq]; linarith
  have hFan_hull : ∀ k : ℕ, k < N → ∀ y ∈ surfTriHull (F_fan_raw k),
      y ∈ R_rect ∧
      0 ≤ z_b * (y 2) ∧
      z_b * (y 2) ≤ 1 ∧
      (k : ℝ) * (z_b * (y 2)) ≤ (N : ℝ) * zhSegCoord2D m_e c_τ (y 0, y 1) ∧
      (N : ℝ) * zhSegCoord2D m_e c_τ (y 0, y 1) ≤ ((k + 1 : ℕ) : ℝ) * (z_b * (y 2)) := by
    intro k hk_lt y hy
    obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hsum, rfl⟩ := (hSurfTriHullIff (F_fan_raw k) y).mp hy
    let y₀ : R3 := c₁ • (F_fan_raw k).1 + c₂ • (F_fan_raw k).2.1 + c₃ • (F_fan_raw k).2.2
    let θ : ℝ := (((k + 1 : ℕ) : ℝ) * c₂ + (k : ℝ) * c₃) / (N : ℝ)
    have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
    have hk_le : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
    have hθ0 : 0 ≤ θ := by
      dsimp only [θ]
      exact div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hc₂)
        (mul_nonneg (Nat.cast_nonneg _) hc₃)) (le_of_lt hN_pos)
    have hθ1 : θ ≤ 1 := by
      dsimp only [θ]
      rw [div_le_one hN_pos]
      have h1 : ((k + 1 : ℕ) : ℝ) * c₂ ≤ (N : ℝ) * c₂ :=
        mul_le_mul_of_nonneg_right hk1_le hc₂
      have h2 : (k : ℝ) * c₃ ≤ (N : ℝ) * c₃ :=
        mul_le_mul_of_nonneg_right hk_le hc₃
      have h23 : c₂ + c₃ ≤ 1 := by linarith
      nlinarith
    have hy01 : (y₀ 0, y₀ 1) = (1 - θ) • m_e + θ • c_τ := by
      have hc1_eq : c₁ = 1 - c₂ - c₃ := by linarith
      ext <;> dsimp only [y₀, F_fan_raw, zhWallFanPt2D, θ] <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, hmk0, hmk1] <;>
        rw [hc1_eq] <;> field_simp [hN_ne] <;> ring
    have hy2 : y₀ 2 = (c₂ + c₃) * z_b := by
      dsimp only [y₀, F_fan_raw]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hmk2]
      ring
    have hseg : (y₀ 0, y₀ 1) ∈ segment ℝ m_e c_τ := by
      rw [hy01, segment_eq_image]
      exact ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    have hlam_eq : zhSegCoord2D m_e c_τ (y₀ 0, y₀ 1) = θ := by
      rw [hy01, hSegCoord_interp]
    have hs_eq : (N : ℝ) * zhSegCoord2D m_e c_τ (y₀ 0, y₀ 1) =
        ((k + 1 : ℕ) : ℝ) * c₂ + (k : ℝ) * c₃ := by
      rw [hlam_eq]
      dsimp only [θ]
      exact mul_div_cancel₀ _ hN_ne
    have ht_eq : z_b * (y₀ 2) = c₂ + c₃ := by
      rw [hy2]
      calc z_b * ((c₂ + c₃) * z_b) = (c₂ + c₃) * (z_b * z_b) := by ring
        _ = c₂ + c₃ := by rw [hz_b_sq]; ring
    have hz_in : if 0 < z_b then 0 ≤ y₀ 2 ∧ y₀ 2 ≤ 1 else -1 ≤ y₀ 2 ∧ y₀ 2 ≤ 0 := by
      rw [hz_rect_iff, ht_eq]
      exact ⟨by linarith, by linarith⟩
    have hk1_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    refine ⟨⟨hseg, hz_in⟩, ?_, ?_, ?_, ?_⟩
    · rw [ht_eq]; linarith
    · rw [ht_eq]; linarith
    · rw [ht_eq, hs_eq, hk1_cast]; linarith
    · rw [ht_eq, hs_eq, hk1_cast]; linarith
  have hRectDich : ∀ y ∈ R_rect,
      let lam := zhSegCoord2D m_e c_τ (y 0, y 1)
      let t := z_b * (y 2)
      0 ≤ lam ∧ lam ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
      (y 0, y 1) = (1 - lam) • m_e + lam • c_τ ∧
      y 2 = t * z_b ∧
      (t ≤ lam ∨
        ∃ k : ℕ, k < N ∧ (k : ℝ) * t ≤ (N : ℝ) * lam ∧
          (N : ℝ) * lam ≤ ((k + 1 : ℕ) : ℝ) * t) := by
    intro y hy
    rcases hy with ⟨hseg, hz_in⟩
    rw [segment_eq_image] at hseg
    obtain ⟨θ, ⟨hθ0, hθ1⟩, hθ_eq⟩ := hseg
    dsimp only at hθ_eq
    have hlam_eq : zhSegCoord2D m_e c_τ (y 0, y 1) = θ := by
      rw [← hθ_eq, hSegCoord_interp]
    rcases (hz_rect_iff (y 2)).mp hz_in with ⟨ht0, ht1⟩
    have hy2_eq : y 2 = (z_b * (y 2)) * z_b := by
      calc y 2 = (y 2) * (z_b * z_b) := by rw [hz_b_sq]; ring
        _ = (z_b * (y 2)) * z_b := by ring
    refine ⟨hlam_eq ▸ hθ0, hlam_eq ▸ hθ1, ht0, ht1, ?_, hy2_eq, ?_⟩
    · rw [hlam_eq, ← hθ_eq]
    · rcases le_or_gt (z_b * (y 2)) (zhSegCoord2D m_e c_τ (y 0, y 1)) with htl | hlt
      · exact Or.inl htl
      · right
        set lam := zhSegCoord2D m_e c_τ (y 0, y 1)
        set t := z_b * (y 2)
        have hlam0 : 0 ≤ lam := hlam_eq ▸ hθ0
        have ht_pos : 0 < t := lt_of_le_of_lt hlam0 hlt
        let q : ℝ := ((N : ℝ) * lam) / t
        have hq0 : 0 ≤ q := div_nonneg (mul_nonneg (le_of_lt hN_pos) hlam0) (le_of_lt ht_pos)
        let k : ℕ := min (N - 1) (Nat.floor q)
        have hk_lt_N : k < N := by
          have hk_le : k ≤ N - 1 := Nat.min_le_left _ _
          omega
        refine ⟨k, hk_lt_N, ?_, ?_⟩
        · have hk_le_fl : (k : ℝ) ≤ (Nat.floor q : ℝ) :=
            Nat.cast_le.mpr (Nat.min_le_right _ _)
          have hfl_le_q : (Nat.floor q : ℝ) ≤ q := Nat.floor_le hq0
          exact (le_div_iff₀ ht_pos).mp (le_trans hk_le_fl hfl_le_q)
        · by_cases hfl : Nat.floor q ≤ N - 1
          · have hk_eq : k = Nat.floor q := Nat.min_eq_right hfl
            have hq_lt : q < ((k + 1 : ℕ) : ℝ) := by
              rw [hk_eq, Nat.cast_add, Nat.cast_one]
              exact Nat.lt_floor_add_one q
            exact (div_le_iff₀ ht_pos).mp (le_of_lt hq_lt)
          · have hk_eq : k = N - 1 := Nat.min_eq_left (by omega)
            have hk1_N : k + 1 = N := by omega
            rw [hk1_N]
            exact mul_le_mul_of_nonneg_left (le_of_lt hlt) (le_of_lt hN_pos)
  have hCover : R_rect = (⋃ F ∈ tris, surfTriHull F) := by
    apply Set.Subset.antisymm
    · intro y hy
      obtain ⟨hlam0, hlam1, ht0, ht1, hy01, hy2, hDich⟩ := hRectDich y hy
      set lam := zhSegCoord2D m_e c_τ (y 0, y 1)
      set t := z_b * (y 2)
      rw [Set.mem_iUnion₂]
      rcases hDich with htl | ⟨k, hk_lt, hk_lo, hk_hi⟩
      · refine ⟨zhOrientWallTri3D O_u F₀_raw, by rw [hTris_eq]; simp, ?_⟩
        rw [hOrientHull, hSurfTriHullIff]
        refine ⟨1 - lam, lam - t, t, by linarith, by linarith, ht0, by ring, ?_⟩
        have h0 : y 0 = ((1 - lam) • m_e + lam • c_τ).1 := congrArg Prod.fst hy01
        have h1 : y 1 = ((1 - lam) • m_e + lam • c_τ).2 := congrArg Prod.snd hy01
        apply hR3_ext
        · rw [h0]
          dsimp only [F₀_raw]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Prod.fst_add,
            Prod.smul_fst, hmk0]
          ring
        · rw [h1]
          dsimp only [F₀_raw]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Prod.snd_add,
            Prod.smul_snd, hmk1]
          ring
        · rw [hy2]
          dsimp only [F₀_raw]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hmk2]
          ring
      · refine ⟨zhOrientWallTri3D O_u (F_fan_raw k), ?_, ?_⟩
        · rw [hTris_eq]
          exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk_lt, rfl⟩)
        · rw [hOrientHull, hSurfTriHullIff]
          have hk1_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          refine ⟨1 - t, (N : ℝ) * lam - (k : ℝ) * t, ((k + 1 : ℕ) : ℝ) * t - (N : ℝ) * lam,
            by linarith, by linarith, by linarith, by rw [hk1_cast]; ring, ?_⟩
          have h0 : y 0 = ((1 - lam) • m_e + lam • c_τ).1 := congrArg Prod.fst hy01
          have h1 : y 1 = ((1 - lam) • m_e + lam • c_τ).2 := congrArg Prod.snd hy01
          apply hR3_ext
          · rw [h0]
            dsimp only [F_fan_raw, zhWallFanPt2D]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Prod.fst_add,
              Prod.smul_fst, hmk0]
            rw [hk1_cast]
            field_simp [hN_ne]
            ring
          · rw [h1]
            dsimp only [F_fan_raw, zhWallFanPt2D]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Prod.snd_add,
              Prod.smul_snd, hmk1]
            rw [hk1_cast]
            field_simp [hN_ne]
            ring
          · rw [hy2]
            dsimp only [F_fan_raw]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hmk2]
            rw [hk1_cast]
            ring
    · intro y hy
      rw [Set.mem_iUnion₂] at hy
      obtain ⟨F, hF, hyF⟩ := hy
      rw [hTris_eq, List.mem_cons] at hF
      rcases hF with rfl | hF_fan
      · rw [hOrientHull] at hyF
        exact (hF0_hull y hyF).1
      · rw [List.mem_map] at hF_fan
        obtain ⟨k, hk_mem, rfl⟩ := hF_fan
        rw [hOrientHull] at hyF
        exact (hFan_hull k (List.mem_range.mp hk_mem) y hyF).1
  have hDetSwap : ∀ A B C : R3, tetDet (O_u, A, C, B) = -tetDet (O_u, A, B, C) := by
    intro A B C
    unfold tetDet det3Vec
    simp only [PiLp.sub_apply]
    ring
  have hOrientDetPos : ∀ G : R3 × R3 × R3,
      tetDet (O_u, G.1, G.2.1, G.2.2) ≠ 0 →
      let F := zhOrientWallTri3D O_u G
      0 < tetDet (O_u, F.1, F.2.1, F.2.2) := by
    intro G hne
    dsimp only
    unfold zhOrientWallTri3D
    split_ifs with hpos
    · exact hpos
    · rw [hDetSwap]
      rcases lt_trichotomy (tetDet (O_u, G.1, G.2.1, G.2.2)) 0 with hlt | heq | hgt
      · linarith
      · exact absurd heq hne
      · exact absurd hgt hpos
  have hDetF0_ne : tetDet (O_u, F₀_raw.1, F₀_raw.2.1, F₀_raw.2.2) ≠ 0 := by
    have hEq : tetDet (O_u, F₀_raw.1, F₀_raw.2.1, F₀_raw.2.2) =
        z_b * det2D (m_e - q_u) (c_τ - q_u) := by
      unfold tetDet det3Vec det2D
      dsimp only [O_u, F₀_raw]
      simp only [PiLp.sub_apply, Prod.fst_sub, Prod.snd_sub, hmk0, hmk1, hmk2]
      ring
    rw [hEq]
    exact mul_ne_zero hz_b_ne hDet2D
  have hDetFan_ne : ∀ j : ℕ,
      tetDet (O_u, (F_fan_raw j).1, (F_fan_raw j).2.1, (F_fan_raw j).2.2) ≠ 0 := by
    intro j hZero
    have hEq : (N : ℝ) * tetDet (O_u, (F_fan_raw j).1, (F_fan_raw j).2.1, (F_fan_raw j).2.2) =
        z_b * det2D (m_e - q_u) (c_τ - q_u) := by
      unfold tetDet det3Vec det2D
      dsimp only [O_u, F_fan_raw, zhWallFanPt2D]
      simp only [PiLp.sub_apply, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hmk0, hmk1, hmk2]
      have hj1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      rw [hj1]
      field_simp [hN_ne]
      ring
    rw [hZero, mul_zero] at hEq
    exact mul_ne_zero hz_b_ne hDet2D hEq.symm
  have hInner3 : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp
    ring
  have hCrossInner : ∀ a b c : R3, inner ℝ (crossR3 b c) a = det3Vec a b c := by
    intro a b c
    rw [hInner3]
    unfold crossR3 det3Vec
    simp only [hmk0, hmk1, hmk2]
    ring
  have hTetIntBaryPos : ∀ (T : Tet3), 0 < tetDet T →
      ∀ x ∈ interior (polyCellSet (tetCell T)),
        0 < tetBary0 T x ∧ 0 < tetBary1 T x ∧ 0 < tetBary2 T x ∧ 0 < tetBary3 T x ∧
        tetBary0 T x + tetBary1 T x + tetBary2 T x + tetBary3 T x = 1 ∧
        tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
          tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2 = x := by
    intro T hDet x hx
    have hDet_ne : tetDet T ≠ 0 := ne_of_gt hDet
    have hCramer : tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
        tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2 = x := by
      unfold tetBary0 tetBary1 tetBary2 tetBary3
      apply hR3_ext <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
        field_simp [hDet_ne] <;>
        (unfold tetNormal1 tetNormal2 tetNormal3 tetDet
         rw [hInner3, hInner3, hInner3]
         unfold crossR3 det3Vec
         simp only [PiLp.sub_apply, hmk0, hmk1, hmk2]
         ring)
    have hCellNonneg : ∀ y ∈ polyCellSet (tetCell T),
        0 ≤ tetBary0 T y ∧ 0 ≤ tetBary1 T y ∧ 0 ≤ tetBary2 T y ∧ 0 ≤ tetBary3 T y := by
      intro y hy
      have h1_raw : inner ℝ (-tetNormal1 T) y ≤ inner ℝ (-tetNormal1 T) T.1 :=
        hy (-tetNormal1 T, inner ℝ (-tetNormal1 T) T.1) (by simp [tetCell])
      have h2_raw : inner ℝ (-tetNormal2 T) y ≤ inner ℝ (-tetNormal2 T) T.1 :=
        hy (-tetNormal2 T, inner ℝ (-tetNormal2 T) T.1) (by simp [tetCell])
      have h3_raw : inner ℝ (-tetNormal3 T) y ≤ inner ℝ (-tetNormal3 T) T.1 :=
        hy (-tetNormal3 T, inner ℝ (-tetNormal3 T) T.1) (by simp [tetCell])
      have h0_raw : inner ℝ (tetNormal0 T) y ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T :=
        hy (tetNormal0 T, inner ℝ (tetNormal0 T) T.1 + tetDet T) (by simp [tetCell])
      rw [inner_neg_left, inner_neg_left] at h1_raw h2_raw h3_raw
      have hb1 : 0 ≤ tetBary1 T y := by
        unfold tetBary1
        refine div_nonneg ?_ (le_of_lt hDet)
        rw [inner_sub_right]
        linarith
      have hb2 : 0 ≤ tetBary2 T y := by
        unfold tetBary2
        refine div_nonneg ?_ (le_of_lt hDet)
        rw [inner_sub_right]
        linarith
      have hb3 : 0 ≤ tetBary3 T y := by
        unfold tetBary3
        refine div_nonneg ?_ (le_of_lt hDet)
        rw [inner_sub_right]
        linarith
      have hb0 : 0 ≤ tetBary0 T y := by
        have hsum_in : inner ℝ (tetNormal0 T) (y - T.1) ≤ tetDet T := by
          rw [inner_sub_right]
          linarith
        unfold tetNormal0 at hsum_in
        rw [inner_add_left, inner_add_left] at hsum_in
        have hsum_le : tetBary1 T y + tetBary2 T y + tetBary3 T y ≤ 1 := by
          unfold tetBary1 tetBary2 tetBary3
          rw [← add_div, ← add_div, div_le_one hDet]
          exact hsum_in
        unfold tetBary0
        linarith
      exact ⟨hb0, hb1, hb2, hb3⟩
    obtain ⟨ε, hε_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hStepInCell : ∀ v : R3, ∃ δ : ℝ, 0 < δ ∧
        x + δ • v ∈ polyCellSet (tetCell T) ∧ x - δ • v ∈ polyCellSet (tetCell T) := by
      intro v
      let den : ℝ := 2 * (‖v‖ + 1)
      have hden_pos : 0 < den := by dsimp only [den]; linarith [norm_nonneg v]
      let δ : ℝ := ε / den
      have hδ_pos : 0 < δ := div_pos hε_pos hden_pos
      have hδ_mul : δ * den = ε := div_mul_cancel₀ ε (ne_of_gt hden_pos)
      have hδ_norm : δ * ‖v‖ < ε := by
        have hnn : 0 ≤ δ * ‖v‖ := mul_nonneg (le_of_lt hδ_pos) (norm_nonneg v)
        dsimp only [den] at hδ_mul
        linarith
      have hPlus : x + δ • v ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt hδ_pos)]
        exact hδ_norm
      have hMinus : x - δ • v ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (le_of_lt hδ_pos)]
        exact hδ_norm
      exact ⟨δ, hδ_pos, interior_subset (hBall hPlus), interior_subset (hBall hMinus)⟩
    have hb1_pos : 0 < tetBary1 T x := by
      obtain ⟨δ, hδ, _, hMem⟩ := hStepInCell (T.2.1 - T.1)
      have hge := (hCellNonneg _ hMem).2.1
      have hDiag : inner ℝ (tetNormal1 T) (T.2.1 - T.1) = tetDet T := by
        unfold tetNormal1 tetDet
        exact hCrossInner (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1)
      have hEval : tetBary1 T (x - δ • (T.2.1 - T.1)) = tetBary1 T x - δ := by
        unfold tetBary1
        rw [show x - δ • (T.2.1 - T.1) - T.1 = (x - T.1) - δ • (T.2.1 - T.1) by abel,
          inner_sub_right, inner_smul_right, hDiag, sub_div,
          mul_div_cancel_right₀ δ hDet_ne]
      linarith
    have hb2_pos : 0 < tetBary2 T x := by
      obtain ⟨δ, hδ, _, hMem⟩ := hStepInCell (T.2.2.1 - T.1)
      have hge := (hCellNonneg _ hMem).2.2.1
      have hDiag : inner ℝ (tetNormal2 T) (T.2.2.1 - T.1) = tetDet T := by
        unfold tetNormal2 tetDet
        rw [hCrossInner]
        unfold det3Vec
        ring
      have hEval : tetBary2 T (x - δ • (T.2.2.1 - T.1)) = tetBary2 T x - δ := by
        unfold tetBary2
        rw [show x - δ • (T.2.2.1 - T.1) - T.1 = (x - T.1) - δ • (T.2.2.1 - T.1) by abel,
          inner_sub_right, inner_smul_right, hDiag, sub_div,
          mul_div_cancel_right₀ δ hDet_ne]
      linarith
    have hb3_pos : 0 < tetBary3 T x := by
      obtain ⟨δ, hδ, _, hMem⟩ := hStepInCell (T.2.2.2 - T.1)
      have hge := (hCellNonneg _ hMem).2.2.2
      have hDiag : inner ℝ (tetNormal3 T) (T.2.2.2 - T.1) = tetDet T := by
        unfold tetNormal3 tetDet
        rw [hCrossInner]
        unfold det3Vec
        ring
      have hEval : tetBary3 T (x - δ • (T.2.2.2 - T.1)) = tetBary3 T x - δ := by
        unfold tetBary3
        rw [show x - δ • (T.2.2.2 - T.1) - T.1 = (x - T.1) - δ • (T.2.2.2 - T.1) by abel,
          inner_sub_right, inner_smul_right, hDiag, sub_div,
          mul_div_cancel_right₀ δ hDet_ne]
      linarith
    have hb0_pos : 0 < tetBary0 T x := by
      obtain ⟨δ, hδ, hMem, _⟩ := hStepInCell (x - T.1)
      have hge := (hCellNonneg _ hMem).1
      have hSub : x + δ • (x - T.1) - T.1 = (1 + δ) • (x - T.1) := by module
      have hEval : tetBary0 T (x + δ • (x - T.1)) = (1 + δ) * tetBary0 T x - δ := by
        unfold tetBary0 tetBary1 tetBary2 tetBary3
        rw [hSub, inner_smul_right, inner_smul_right, inner_smul_right]
        ring
      rw [hEval] at hge
      nlinarith
    exact ⟨hb0_pos, hb1_pos, hb2_pos, hb3_pos, by unfold tetBary0; ring, hCramer⟩
  have hConeF0 : ∀ x ∈ interior (polyCellSet (tetCell
      (O_u, (zhOrientWallTri3D O_u F₀_raw).1,
        (zhOrientWallTri3D O_u F₀_raw).2.1,
        (zhOrientWallTri3D O_u F₀_raw).2.2))),
      ∃ μ₀ μ₁ μ₂ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
        0 < μ₀ ∧ 0 < μ₁ ∧ 0 < μ₂ ∧
        (x 0, x 1) = μ₀ • q_u + μ₁ • m_e + μ₂ • c_τ ∧
        |x 2| < μ₁ + μ₂ ∧
        (N : ℝ) * |x 2| < (N : ℝ) * μ₂ := by
    intro x hx
    set F := zhOrientWallTri3D O_u F₀_raw
    obtain ⟨hb0, hb1, hb2, hb3, hbsum, hCramer⟩ :=
      hTetIntBaryPos (O_u, F.1, F.2.1, F.2.2) (hOrientDetPos F₀_raw hDetF0_ne) x hx
    set b₀ := tetBary0 (O_u, F.1, F.2.1, F.2.2) x
    set b₁ := tetBary1 (O_u, F.1, F.2.1, F.2.2) x
    set b₂ := tetBary2 (O_u, F.1, F.2.1, F.2.2) x
    set b₃ := tetBary3 (O_u, F.1, F.2.1, F.2.2) x
    let β_bot : ℝ := if 0 < tetDet (O_u, F₀_raw.1, F₀_raw.2.1, F₀_raw.2.2) then b₂ else b₃
    let β_top : ℝ := if 0 < tetDet (O_u, F₀_raw.1, F₀_raw.2.1, F₀_raw.2.2) then b₃ else b₂
    have hβ_bot : 0 < β_bot := by dsimp only [β_bot]; split_ifs <;> assumption
    have hβ_top : 0 < β_top := by dsimp only [β_top]; split_ifs <;> assumption
    have hβ_sum : b₀ + b₁ + β_bot + β_top = 1 := by
      dsimp only [β_bot, β_top]; split_ifs <;> linarith
    have hx_raw : b₀ • O_u + b₁ • F₀_raw.1 + β_bot • F₀_raw.2.1 + β_top • F₀_raw.2.2 = x := by
      dsimp only [β_bot, β_top]
      have hCr : b₀ • O_u + b₁ • F.1 + b₂ • F.2.1 + b₃ • F.2.2 = x := hCramer
      dsimp only [F] at hCr
      unfold zhOrientWallTri3D at hCr
      split_ifs at hCr ⊢
      · exact hCr
      · convert hCr using 1
        abel
    let μ₀ : ℝ := b₀
    let μ₁ : ℝ := b₁
    let μ₂ : ℝ := β_bot + β_top
    have hμ₂_pos : 0 < μ₂ := by dsimp only [μ₂]; linarith
    have hx2 : x 2 = β_top * z_b := by
      rw [← hx_raw]
      dsimp only [O_u, F₀_raw]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hmk2]
      ring
    have hx2_abs : |x 2| = β_top := by
      rw [hx2, abs_mul, abs_of_pos hβ_top, hz_b_abs, mul_one]
    refine ⟨μ₀, μ₁, μ₂, le_of_lt hb0, le_of_lt hb1, le_of_lt hμ₂_pos,
      by dsimp only [μ₀, μ₁, μ₂]; linarith,
      hb0, hb1, hμ₂_pos, ?_, ?_, ?_⟩
    · rw [← hx_raw]
      ext <;> dsimp only [O_u, F₀_raw, μ₀, μ₁, μ₂] <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, hmk0, hmk1] <;>
        ring
    · rw [hx2_abs]; dsimp only [μ₁, μ₂]; linarith
    · rw [hx2_abs]
      exact mul_lt_mul_of_pos_left (by dsimp only [μ₂]; linarith) hN_pos
  have hConeFan : ∀ j : ℕ, j < N →
      ∀ x ∈ interior (polyCellSet (tetCell
        (O_u, (zhOrientWallTri3D O_u (F_fan_raw j)).1,
          (zhOrientWallTri3D O_u (F_fan_raw j)).2.1,
          (zhOrientWallTri3D O_u (F_fan_raw j)).2.2))),
      ∃ μ₀ μ₁ μ₂ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
        0 < μ₀ ∧ 0 < μ₁ ∧ 0 < μ₂ ∧
        (x 0, x 1) = μ₀ • q_u + μ₁ • m_e + μ₂ • c_τ ∧
        |x 2| < μ₁ + μ₂ ∧
        (j : ℝ) * |x 2| < (N : ℝ) * μ₂ ∧
        (N : ℝ) * μ₂ < ((j + 1 : ℕ) : ℝ) * |x 2| := by
    intro j hj_lt x hx
    set F := zhOrientWallTri3D O_u (F_fan_raw j)
    obtain ⟨hb0, hb1, hb2, hb3, hbsum, hCramer⟩ :=
      hTetIntBaryPos (O_u, F.1, F.2.1, F.2.2) (hOrientDetPos (F_fan_raw j) (hDetFan_ne j)) x hx
    set b₀ := tetBary0 (O_u, F.1, F.2.1, F.2.2) x
    set b₁ := tetBary1 (O_u, F.1, F.2.1, F.2.2) x
    set b₂ := tetBary2 (O_u, F.1, F.2.1, F.2.2) x
    set b₃ := tetBary3 (O_u, F.1, F.2.1, F.2.2) x
    let β_hi : ℝ := if 0 < tetDet (O_u, (F_fan_raw j).1, (F_fan_raw j).2.1, (F_fan_raw j).2.2)
      then b₂ else b₃
    let β_lo : ℝ := if 0 < tetDet (O_u, (F_fan_raw j).1, (F_fan_raw j).2.1, (F_fan_raw j).2.2)
      then b₃ else b₂
    have hβ_hi : 0 < β_hi := by dsimp only [β_hi]; split_ifs <;> assumption
    have hβ_lo : 0 < β_lo := by dsimp only [β_lo]; split_ifs <;> assumption
    have hβ_sum : b₀ + b₁ + β_hi + β_lo = 1 := by
      dsimp only [β_hi, β_lo]; split_ifs <;> linarith
    have hx_raw :
        b₀ • O_u + b₁ • (F_fan_raw j).1 + β_hi • (F_fan_raw j).2.1 + β_lo • (F_fan_raw j).2.2 = x := by
      dsimp only [β_hi, β_lo]
      have hCr : b₀ • O_u + b₁ • F.1 + b₂ • F.2.1 + b₃ • F.2.2 = x := hCramer
      dsimp only [F] at hCr
      unfold zhOrientWallTri3D at hCr
      split_ifs at hCr ⊢
      · exact hCr
      · convert hCr using 1
        abel
    let r_hi : ℝ := ((j + 1 : ℕ) : ℝ) / (N : ℝ)
    let r_lo : ℝ := (j : ℝ) / (N : ℝ)
    have hr_hi_pos : 0 < r_hi := div_pos (Nat.cast_pos.mpr (by omega)) hN_pos
    have hr_hi_le : r_hi ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr (by omega))
    have hr_lo_nn : 0 ≤ r_lo := div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos)
    have hr_lo_le : r_lo ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr (by omega))
    let μ₀ : ℝ := b₀
    let μ₁ : ℝ := b₁ + β_hi * (1 - r_hi) + β_lo * (1 - r_lo)
    let μ₂ : ℝ := β_hi * r_hi + β_lo * r_lo
    have hμ₁_pos : 0 < μ₁ := by
      have h1 : 0 ≤ β_hi * (1 - r_hi) := mul_nonneg (le_of_lt hβ_hi) (by linarith)
      have h2 : 0 ≤ β_lo * (1 - r_lo) := mul_nonneg (le_of_lt hβ_lo) (by linarith)
      dsimp only [μ₁]; linarith
    have hμ₂_pos : 0 < μ₂ := by
      have h1 : 0 < β_hi * r_hi := mul_pos hβ_hi hr_hi_pos
      have h2 : 0 ≤ β_lo * r_lo := mul_nonneg (le_of_lt hβ_lo) hr_lo_nn
      dsimp only [μ₂]; linarith
    have hx2 : x 2 = (β_hi + β_lo) * z_b := by
      rw [← hx_raw]
      dsimp only [O_u, F_fan_raw]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hmk2]
      ring
    have hx2_abs : |x 2| = β_hi + β_lo := by
      rw [hx2, abs_mul, abs_of_pos (by linarith), hz_b_abs, mul_one]
    have hN_μ₂ : (N : ℝ) * μ₂ = β_hi * ((j + 1 : ℕ) : ℝ) + β_lo * (j : ℝ) := by
      dsimp only [μ₂, r_hi, r_lo]
      field_simp [hN_ne]
    have hj1_cast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    refine ⟨μ₀, μ₁, μ₂, le_of_lt hb0, le_of_lt hμ₁_pos, le_of_lt hμ₂_pos,
      by dsimp only [μ₀, μ₁, μ₂]; linarith,
      hb0, hμ₁_pos, hμ₂_pos, ?_, ?_, ?_, ?_⟩
    · rw [← hx_raw]
      ext <;> dsimp only [O_u, F_fan_raw, zhWallFanPt2D, μ₀, μ₁, μ₂, r_hi, r_lo] <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, hmk0, hmk1] <;>
        ring
    · rw [hx2_abs]; dsimp only [μ₁, μ₂]; linarith
    · rw [hx2_abs, hN_μ₂, hj1_cast]; linarith
    · rw [hx2_abs, hN_μ₂, hj1_cast]; linarith
  have hMu2Uniq : ∀ (μ₀ μ₁ μ₂ ν₀ ν₁ ν₂ : ℝ),
      μ₀ + μ₁ + μ₂ = 1 → ν₀ + ν₁ + ν₂ = 1 →
      μ₀ • q_u + μ₁ • m_e + μ₂ • c_τ = ν₀ • q_u + ν₁ • m_e + ν₂ • c_τ →
      μ₂ = ν₂ := by
    intro μ₀ μ₁ μ₂ ν₀ ν₁ ν₂ hμ hν hEq
    have hμ₀ : μ₀ = 1 - μ₁ - μ₂ := by linarith
    have hν₀ : ν₀ = 1 - ν₁ - ν₂ := by linarith
    have h1 : (μ₀ • q_u + μ₁ • m_e + μ₂ • c_τ).1 = (ν₀ • q_u + ν₁ • m_e + ν₂ • c_τ).1 :=
      congrArg Prod.fst hEq
    have h2 : (μ₀ • q_u + μ₁ • m_e + μ₂ • c_τ).2 = (ν₀ • q_u + ν₁ • m_e + ν₂ • c_τ).2 :=
      congrArg Prod.snd hEq
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    have hDetDiff : (μ₂ - ν₂) * det2D (m_e - q_u) (c_τ - q_u) = 0 := by
      unfold det2D
      simp only [Prod.fst_sub, Prod.snd_sub]
      rw [hμ₀] at h1 h2
      rw [hν₀] at h1 h2
      linear_combination -(m_e.2 - q_u.2) * h1 + (m_e.1 - q_u.1) * h2
    rcases mul_eq_zero.mp hDetDiff with hsub | hdet0
    · linarith
    · exact absurd hdet0 hDet2D
  have hTris_len : tris.length = N + 1 := by
    rw [hTris_eq]
    simp
  have hDisjCones : ∀ i j : Fin tris.length, i ≠ j →
      Disjoint
        (interior (polyCellSet (tetCell (O_u, (tris[i.val]'i.isLt).1,
          (tris[i.val]'i.isLt).2.1, (tris[i.val]'i.isLt).2.2))))
        (interior (polyCellSet (tetCell (O_u, (tris[j.val]'j.isLt).1,
          (tris[j.val]'j.isLt).2.1, (tris[j.val]'j.isLt).2.2)))) := by
    have hIdxSep : ∀ (r : Fin tris.length) (x : R3),
        x ∈ interior (polyCellSet (tetCell (O_u, (tris[r.val]'r.isLt).1,
          (tris[r.val]'r.isLt).2.1, (tris[r.val]'r.isLt).2.2))) →
        ∃ μ₀ μ₁ μ₂ : ℝ, μ₀ + μ₁ + μ₂ = 1 ∧
          (x 0, x 1) = μ₀ • q_u + μ₁ • m_e + μ₂ • c_τ ∧
          (if r.val = 0 then (N : ℝ) * |x 2| < (N : ℝ) * μ₂
           else ((r.val - 1 : ℕ) : ℝ) * |x 2| < (N : ℝ) * μ₂ ∧
                (N : ℝ) * μ₂ < (r.val : ℝ) * |x 2|) := by
      intro r x hx
      rcases Nat.eq_zero_or_pos r.val with hr0 | hr_pos
      · have hAt0 : ∀ (k : ℕ) (hk : k < tris.length),
            k = 0 → tris[k]'hk = zhOrientWallTri3D O_u F₀_raw := by
          rintro _ hk rfl
          simp [hTris_eq]
        have hGet : tris[r.val]'r.isLt = zhOrientWallTri3D O_u F₀_raw :=
          hAt0 r.val r.isLt hr0
        rw [hGet] at hx
        obtain ⟨μ₀, μ₁, μ₂, _, _, _, hsum, _, _, _, hxy, _, hsep⟩ := hConeF0 x hx
        exact ⟨μ₀, μ₁, μ₂, hsum, hxy, by simp [hr0, hsep]⟩
      · let m : ℕ := r.val - 1
        have hm_lt : m < N := by dsimp only [m]; omega
        have hr_eq : r.val = m + 1 := by dsimp only [m]; omega
        have hAtFan : ∀ (k : ℕ) (hk : k < tris.length),
            k = m + 1 → tris[k]'hk = zhOrientWallTri3D O_u (F_fan_raw m) := by
          rintro _ hk rfl
          simp [hTris_eq]
        have hGet : tris[r.val]'r.isLt = zhOrientWallTri3D O_u (F_fan_raw m) :=
          hAtFan r.val r.isLt hr_eq
        rw [hGet] at hx
        obtain ⟨μ₀, μ₁, μ₂, _, _, _, hsum, _, _, _, hxy, _, hlo, hhi⟩ := hConeFan m hm_lt x hx
        have hr_ne0 : r.val ≠ 0 := by omega
        refine ⟨μ₀, μ₁, μ₂, hsum, hxy, ?_⟩
        simp only [hr_ne0, ↓reduceIte]
        exact ⟨by simpa only [m] using hlo, by simpa only [hr_eq] using hhi⟩
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    obtain ⟨μ₀, μ₁, μ₂, hsum_i, hxy_i, hsep_i⟩ := hIdxSep i x hxi
    obtain ⟨ν₀, ν₁, ν₂, hsum_j, hxy_j, hsep_j⟩ := hIdxSep j x hxj
    have hμeq : ν₂ = μ₂ := hMu2Uniq ν₀ ν₁ ν₂ μ₀ μ₁ μ₂ hsum_j hsum_i (hxy_j.symm.trans hxy_i)
    rw [hμeq] at hsep_j
    have hx2_nn : 0 ≤ |x 2| := abs_nonneg _
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact hij (Fin.ext (hi0.trans hj0.symm))
    · simp only [hi0, ↓reduceIte] at hsep_i
      simp only [hj0, ↓reduceIte] at hsep_j
      have hj_le : (j.val : ℝ) * |x 2| ≤ (N : ℝ) * |x 2| :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hx2_nn
      linarith [hsep_j.2]
    · simp only [hi0, ↓reduceIte] at hsep_i
      simp only [hj0, ↓reduceIte] at hsep_j
      have hi_le : (i.val : ℝ) * |x 2| ≤ (N : ℝ) * |x 2| :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hx2_nn
      linarith [hsep_i.2]
    · simp only [hi0, ↓reduceIte] at hsep_i
      simp only [hj0, ↓reduceIte] at hsep_j
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · have hij_le : (i.val : ℝ) * |x 2| ≤ ((j.val - 1 : ℕ) : ℝ) * |x 2| :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hx2_nn
        linarith [hsep_i.2, hsep_j.1]
      · exact hij (Fin.ext heq)
      · have hji_le : (j.val : ℝ) * |x 2| ≤ ((i.val - 1 : ℕ) : ℝ) * |x 2| :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hx2_nn
        linarith [hsep_j.2, hsep_i.1]
  have hCont0 : Continuous (fun y : R3 => y 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
  have hCont1 : Continuous (fun y : R3 => y 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
  have hCont2 : Continuous (fun y : R3 => y 2) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
  have hCont_lam : Continuous (fun y : R3 => zhSegCoord2D m_e c_τ (y 0, y 1)) := by
    unfold zhSegCoord2D
    exact (((hCont0.sub continuous_const).mul continuous_const).add
      ((hCont1.sub continuous_const).mul continuous_const)).div_const _
  have hCont_t : Continuous (fun y : R3 => z_b * (y 2)) :=
    continuous_const.mul hCont2
  have hCont_s : Continuous (fun y : R3 => (N : ℝ) * zhSegCoord2D m_e c_τ (y 0, y 1)) :=
    continuous_const.mul hCont_lam
  have hContΦ : Continuous Φ := by
    dsimp only [Φ]
    unfold zhRectWallFanEval
    change Continuous (fun y : R3 =>
      (1 - max (zhSegCoord2D m_e c_τ (y 0, y 1)) (z_b * (y 2))) • simpBarycenter n e +
      max 0 (zhSegCoord2D m_e c_τ (y 0, y 1) - z_b * (y 2)) • simpBarycenter n dTriSet +
      max 0 (min (z_b * (y 2))
        (z_b * (y 2) - (N : ℝ) * zhSegCoord2D m_e c_τ (y 0, y 1))) •
          simpBarycenter n (W.headD ∅) +
      ((List.range (N - 1)).map (fun r =>
        max 0 (z_b * (y 2) -
          |(N : ℝ) * zhSegCoord2D m_e c_τ (y 0, y 1) - ((r + 1 : ℕ) : ℝ) * (z_b * (y 2))|) •
          simpBarycenter n (W.getD (r + 1) ∅))).sum +
      max 0 (min (z_b * (y 2))
        ((N : ℝ) * zhSegCoord2D m_e c_τ (y 0, y 1) - ((N - 1 : ℕ) : ℝ) * (z_b * (y 2)))) •
          simpBarycenter n (W.getD N ∅))
    have hc1 : Continuous (fun y : R3 =>
        (1 - max (zhSegCoord2D m_e c_τ (y 0, y 1)) (z_b * (y 2))) • simpBarycenter n e) :=
      (continuous_const.sub (hCont_lam.max hCont_t)).smul continuous_const
    have hc2 : Continuous (fun y : R3 =>
        max 0 (zhSegCoord2D m_e c_τ (y 0, y 1) - z_b * (y 2)) • simpBarycenter n dTriSet) :=
      (continuous_const.max (hCont_lam.sub hCont_t)).smul continuous_const
    have hc3 : Continuous (fun y : R3 =>
        max 0 (min (z_b * (y 2))
          (z_b * (y 2) - (N : ℝ) * zhSegCoord2D m_e c_τ (y 0, y 1))) •
            simpBarycenter n (W.headD ∅)) :=
      (continuous_const.max (hCont_t.min (hCont_t.sub hCont_s))).smul continuous_const
    have hc4 : Continuous (fun y : R3 =>
        ((List.range (N - 1)).map (fun r =>
          max 0 (z_b * (y 2) -
            |(N : ℝ) * zhSegCoord2D m_e c_τ (y 0, y 1) - ((r + 1 : ℕ) : ℝ) * (z_b * (y 2))|) •
            simpBarycenter n (W.getD (r + 1) ∅))).sum) := by
      refine continuous_list_sum _ ?_
      intro r _
      exact (continuous_const.max
        (hCont_t.sub (hCont_s.sub (continuous_const.mul hCont_t)).abs)).smul continuous_const
    have hc5 : Continuous (fun y : R3 =>
        max 0 (min (z_b * (y 2))
          ((N : ℝ) * zhSegCoord2D m_e c_τ (y 0, y 1) - ((N - 1 : ℕ) : ℝ) * (z_b * (y 2)))) •
            simpBarycenter n (W.getD N ∅)) :=
      (continuous_const.max
        (hCont_t.min (hCont_s.sub (continuous_const.mul hCont_t)))).smul continuous_const
    exact (((hc1.add hc2).add hc3).add hc4).add hc5
  let lam_lin : R3 →ₗ[ℝ] ℝ := {
    toFun := fun y => ((y 0) * (c_τ.1 - m_e.1) + (y 1) * (c_τ.2 - m_e.2)) / L2
    map_add' := fun x y => by simp only [PiLp.add_apply]; ring
    map_smul' := fun r x => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  }
  have hLamLinApp : ∀ y : R3,
      lam_lin y = ((y 0) * (c_τ.1 - m_e.1) + (y 1) * (c_τ.2 - m_e.2)) / L2 := fun _ => rfl
  let lam_c0 : ℝ := zhSegCoord2D m_e c_τ (0, 0)
  have hLamDecomp : ∀ y : R3, zhSegCoord2D m_e c_τ (y 0, y 1) = lam_lin y + lam_c0 := by
    intro y
    rw [hLamLinApp]
    dsimp only [lam_c0]
    unfold zhSegCoord2D
    change (((y 0 - m_e.1) * (c_τ.1 - m_e.1) + (y 1 - m_e.2) * (c_τ.2 - m_e.2)) / L2) =
      (((y 0) * (c_τ.1 - m_e.1) + (y 1) * (c_τ.2 - m_e.2)) / L2) +
      (((0 - m_e.1) * (c_τ.1 - m_e.1) + (0 - m_e.2) * (c_τ.2 - m_e.2)) / L2)
    ring
  let t_lin : R3 →ₗ[ℝ] ℝ := {
    toFun := fun y => z_b * (y 2)
    map_add' := fun x y => by simp only [PiLp.add_apply]; ring
    map_smul' := fun r x => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  }
  have hTLinApp : ∀ y : R3, t_lin y = z_b * (y 2) := fun _ => rfl
  have hMkAff : ∀ (a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℝ) (v₁ v₂ v₃ : Fin n → ℝ),
      ∃ A : R3 →ᵃ[ℝ] (Fin n → ℝ), ∀ y : R3,
        let lam := zhSegCoord2D m_e c_τ (y 0, y 1)
        let t := z_b * (y 2)
        A y = (a₁ * lam + b₁ * t + c₁) • v₁ +
              (a₂ * lam + b₂ * t + c₂) • v₂ +
              (a₃ * lam + b₃ * t + c₃) • v₃ := by
    intro a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ v₁ v₂ v₃
    let L : R3 →ₗ[ℝ] (Fin n → ℝ) := {
      toFun := fun y =>
        (a₁ * lam_lin y + b₁ * t_lin y) • v₁ +
        (a₂ * lam_lin y + b₂ * t_lin y) • v₂ +
        (a₃ * lam_lin y + b₃ * t_lin y) • v₃
      map_add' := fun x y => by
        ext i
        simp only [map_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      map_smul' := fun r x => by
        ext i
        simp only [map_smul, RingHom.id_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
    }
    have hLApp : ∀ y : R3, L y =
        (a₁ * lam_lin y + b₁ * t_lin y) • v₁ +
        (a₂ * lam_lin y + b₂ * t_lin y) • v₂ +
        (a₃ * lam_lin y + b₃ * t_lin y) • v₃ := fun _ => rfl
    let v₀ : Fin n → ℝ :=
      (a₁ * lam_c0 + c₁) • v₁ + (a₂ * lam_c0 + c₂) • v₂ + (a₃ * lam_c0 + c₃) • v₃
    refine ⟨L.toAffineMap + AffineMap.const ℝ R3 v₀, ?_⟩
    intro y
    have hApp : (L.toAffineMap + AffineMap.const ℝ R3 v₀) y = L y + v₀ := by simp
    rw [hApp, hLApp]
    ext i
    dsimp only [v₀]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hLamDecomp y, hTLinApp y]
    ring
  obtain ⟨A₀, hA₀⟩ := hMkAff (-1) 0 1 1 (-1) 0 0 1 0
    (simpBarycenter n e) (simpBarycenter n dTriSet) (simpBarycenter n (W.getD N ∅))
  have hHeadEq : W.headD ∅ = W[0]'(by omega) := by
    cases W with
    | nil => simp at hW_len
    | cons w₀ ws => rfl
  have hHeadGetD : W.headD ∅ = W.getD 0 ∅ := by
    rw [hHeadEq, List.getD_eq_getElem]
  have hCol0 : ∀ y : R3,
      let lam := zhSegCoord2D m_e c_τ (y 0, y 1)
      let t := z_b * (y 2)
      0 ≤ t → t ≤ lam →
      Φ y = (1 - lam) • simpBarycenter n e +
        (lam - t) • simpBarycenter n dTriSet +
        t • simpBarycenter n (W.getD N ∅) := by
    intro y lam t ht0 htl
    have hlam0 : 0 ≤ lam := le_trans ht0 htl
    let s : ℝ := (N : ℝ) * lam
    have hNt_le_s : (N : ℝ) * t ≤ s :=
      mul_le_mul_of_nonneg_left htl (le_of_lt hN_pos)
    have ht_le_s : t ≤ s := by
      have h1t : 1 * t ≤ (N : ℝ) * t := mul_le_mul_of_nonneg_right hN_ge1 ht0
      linarith
    have hw_e : 1 - max lam t = 1 - lam := by rw [max_eq_left htl]
    have hw_tau : max 0 (lam - t) = lam - t := max_eq_right (by linarith)
    have hw_0 : max 0 (min t (t - s)) = 0 :=
      max_eq_left (le_trans (min_le_right _ _) (by linarith))
    have hMidZero : ((List.range (N - 1)).map (fun r =>
        max 0 (t - |s - ((r + 1 : ℕ) : ℝ) * t|) • simpBarycenter n (W.getD (r + 1) ∅))).sum = 0 := by
      apply List.sum_eq_zero
      intro v hv
      rw [List.mem_map] at hv
      obtain ⟨r, hr_mem, rfl⟩ := hv
      have hr_lt : r < N - 1 := List.mem_range.mp hr_mem
      have hr2_le : ((r + 1 : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by
        have hnat : (r + 1) + 1 ≤ N := by omega
        exact_mod_cast hnat
      have hj_le : (((r + 1 : ℕ) : ℝ) + 1) * t ≤ s :=
        le_trans (mul_le_mul_of_nonneg_right hr2_le ht0) hNt_le_s
      have hdiff_nn : 0 ≤ s - ((r + 1 : ℕ) : ℝ) * t := by linarith
      have habs : |s - ((r + 1 : ℕ) : ℝ) * t| = s - ((r + 1 : ℕ) : ℝ) * t :=
        abs_of_nonneg hdiff_nn
      have hmax0 : max 0 (t - |s - ((r + 1 : ℕ) : ℝ) * t|) = 0 := by
        rw [habs]
        exact max_eq_left (by linarith)
      rw [hmax0, zero_smul]
    have hw_N : max 0 (min t (s - ((N - 1 : ℕ) : ℝ) * t)) = t := by
      have hge_t : t ≤ s - ((N - 1 : ℕ) : ℝ) * t := by
        rw [hN_sub1]
        linarith
      rw [min_eq_left hge_t, max_eq_right ht0]
    dsimp only [Φ]
    unfold zhRectWallFanEval
    change (1 - max lam t) • simpBarycenter n e +
      max 0 (lam - t) • simpBarycenter n dTriSet +
      max 0 (min t (t - s)) • simpBarycenter n (W.headD ∅) +
      ((List.range (N - 1)).map (fun r =>
        max 0 (t - |s - ((r + 1 : ℕ) : ℝ) * t|) • simpBarycenter n (W.getD (r + 1) ∅))).sum +
      max 0 (min t (s - ((N - 1 : ℕ) : ℝ) * t)) • simpBarycenter n (W.getD N ∅) = _
    rw [hw_e, hw_tau, hw_0, zero_smul, hMidZero, hw_N]
    abel
  have hColK : ∀ k : ℕ, ∀ hk : k + 1 < W.length, ∀ y : R3,
      let lam := zhSegCoord2D m_e c_τ (y 0, y 1)
      let t := z_b * (y 2)
      0 ≤ t →
      (k : ℝ) * t ≤ (N : ℝ) * lam →
      (N : ℝ) * lam ≤ ((k + 1 : ℕ) : ℝ) * t →
      Φ y = (1 - t) • simpBarycenter n e +
        (((k + 1 : ℕ) : ℝ) * t - (N : ℝ) * lam) •
          simpBarycenter n (W[k]'(Nat.lt_of_succ_lt hk)) +
        ((N : ℝ) * lam - (k : ℝ) * t) • simpBarycenter n (W[k + 1]'hk) := by
    intro k hk y lam t ht0 hk_lo hk_hi
    let s : ℝ := (N : ℝ) * lam
    have hs_lo : (k : ℝ) * t ≤ s := hk_lo
    have hs_hi : s ≤ ((k + 1 : ℕ) : ℝ) * t := hk_hi
    have hk1_le_N : k + 1 ≤ N := by dsimp only [N]; omega
    have hs0 : 0 ≤ s := le_trans (mul_nonneg (Nat.cast_nonneg k) ht0) hs_lo
    have hs_le_Nt : s ≤ (N : ℝ) * t :=
      le_trans hs_hi (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk1_le_N) ht0)
    have hlam_le_t : lam ≤ t :=
      le_of_mul_le_mul_left hs_le_Nt hN_pos
    have hw_e : 1 - max lam t = 1 - t := by rw [max_eq_right hlam_le_t]
    have hw_tau : max 0 (lam - t) = 0 := max_eq_left (by linarith)
    let τ : ℕ → (Fin n → ℝ) := fun j =>
      max 0 (t - |s - (j : ℝ) * t|) • simpBarycenter n (W.getD j ∅)
    have hTerm0 : max 0 (min t (t - s)) • simpBarycenter n (W.headD ∅) = τ 0 := by
      dsimp only [τ]
      rw [hHeadGetD, Nat.cast_zero, zero_mul, sub_zero, abs_of_nonneg hs0,
        min_eq_right (by linarith)]
    have hTermN : max 0 (min t (s - ((N - 1 : ℕ) : ℝ) * t)) • simpBarycenter n (W.getD N ∅) = τ N := by
      dsimp only [τ]
      have habsN : |s - (N : ℝ) * t| = (N : ℝ) * t - s := by
        rw [abs_of_nonpos (by linarith : s - (N : ℝ) * t ≤ 0)]
        ring
      have hdiffN : t - |s - (N : ℝ) * t| = s - ((N - 1 : ℕ) : ℝ) * t := by
        rw [habsN, hN_sub1]; ring
      have hle_t : s - ((N - 1 : ℕ) : ℝ) * t ≤ t := by
        rw [hN_sub1]; linarith
      rw [hdiffN, min_eq_right hle_t]
    have hN_eq : N = (N - 1) + 1 := by omega
    have hRangeN : List.range N = 0 :: (List.range (N - 1)).map (· + 1) := by
      conv_lhs => rw [hN_eq]
      exact List.range_succ_eq_map
    have hSumUnify :
        τ 0 + ((List.range (N - 1)).map (fun r => τ (r + 1))).sum + τ N =
          ((List.range (N + 1)).map τ).sum := by
      simp only [List.range_succ, List.map_append, List.sum_append,
        hRangeN, List.map_cons, List.sum_cons, List.map_map,
        List.map_nil, List.sum_nil, add_zero]
      rfl
    have hLowZero : ((List.range k).map τ).sum = 0 := by
      apply List.sum_eq_zero
      intro v hv
      rw [List.mem_map] at hv
      obtain ⟨j, hj_mem, rfl⟩ := hv
      have hj_lt : j < k := List.mem_range.mp hj_mem
      have hj1_le : (j : ℝ) + 1 ≤ (k : ℝ) := by
        have hnat : j + 1 ≤ k := by omega
        exact_mod_cast hnat
      have hjt_le : ((j : ℝ) + 1) * t ≤ s :=
        le_trans (mul_le_mul_of_nonneg_right hj1_le ht0) hs_lo
      have hle_abs : t ≤ |s - (j : ℝ) * t| :=
        le_trans (by linarith) (le_abs_self _)
      dsimp only [τ]
      rw [max_eq_left (by linarith), zero_smul]
    have hHighZero : ((List.range (N - 1 - k)).map (τ ∘ ((k + 2) + ·))).sum = 0 := by
      apply List.sum_eq_zero
      intro v hv
      rw [List.mem_map] at hv
      obtain ⟨m, _, rfl⟩ := hv
      let j : ℕ := (k + 2) + m
      have hj_ge : ((k + 1 : ℕ) : ℝ) + 1 ≤ (j : ℝ) := by
        have hnat : (k + 1) + 1 ≤ j := by dsimp only [j]; omega
        exact_mod_cast hnat
      have hjt_ge : s + t ≤ (j : ℝ) * t := by
        have h1 : (((k + 1 : ℕ) : ℝ) + 1) * t ≤ (j : ℝ) * t :=
          mul_le_mul_of_nonneg_right hj_ge ht0
        linarith
      have hle_abs : t ≤ |s - (j : ℝ) * t| :=
        le_trans (by linarith) (neg_le_abs _)
      change τ j = 0
      dsimp only [τ]
      rw [max_eq_left (by linarith), zero_smul]
    have hSumCollapse : ((List.range (N + 1)).map τ).sum = τ k + τ (k + 1) := by
      have hSplitLen : N + 1 = (k + 2) + (N - 1 - k) := by omega
      conv_lhs => rw [hSplitLen]
      rw [List.range_add, show k + 2 = (k + 1) + 1 from rfl, List.range_succ, List.range_succ]
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, List.map_map]
      rw [hLowZero, hHighZero, zero_add, add_zero]
    have hk1_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hTauK : τ k = (((k + 1 : ℕ) : ℝ) * t - s) •
        simpBarycenter n (W[k]'(Nat.lt_of_succ_lt hk)) := by
      dsimp only [τ]
      rw [abs_of_nonneg (by linarith : 0 ≤ s - (k : ℝ) * t),
        show t - (s - (k : ℝ) * t) = ((k + 1 : ℕ) : ℝ) * t - s by rw [hk1_cast]; ring,
        max_eq_right (by linarith),
        List.getD_eq_getElem W ∅ (Nat.lt_of_succ_lt hk)]
    have hTauK1 : τ (k + 1) = (s - (k : ℝ) * t) • simpBarycenter n (W[k + 1]'hk) := by
      dsimp only [τ]
      rw [abs_of_nonpos (by linarith : s - ((k + 1 : ℕ) : ℝ) * t ≤ 0),
        show t - -(s - ((k + 1 : ℕ) : ℝ) * t) = s - (k : ℝ) * t by rw [hk1_cast]; ring,
        max_eq_right (by linarith),
        List.getD_eq_getElem W ∅ hk]
    dsimp only [Φ]
    unfold zhRectWallFanEval
    change (1 - max lam t) • simpBarycenter n e +
      max 0 (lam - t) • simpBarycenter n dTriSet +
      max 0 (min t (t - s)) • simpBarycenter n (W.headD ∅) +
      ((List.range (N - 1)).map (fun r => τ (r + 1))).sum +
      max 0 (min t (s - ((N - 1 : ℕ) : ℝ) * t)) • simpBarycenter n (W.getD N ∅) = _
    rw [hw_e, hw_tau, zero_smul, add_zero, hTerm0, hTermN]
    have hAssoc : (1 - t) • simpBarycenter n e + τ 0 +
        ((List.range (N - 1)).map (fun r => τ (r + 1))).sum + τ N =
        (1 - t) • simpBarycenter n e +
          (τ 0 + ((List.range (N - 1)).map (fun r => τ (r + 1))).sum + τ N) := by abel
    rw [hAssoc, hSumUnify, hSumCollapse, hTauK, hTauK1, ← add_assoc]
  refine ⟨hCover, hContΦ, ?_, hDisjCones, ?_, ?_, ?_, ?_⟩
  · intro F hF
    rw [hTris_eq, List.mem_cons] at hF
    rcases hF with rfl | hF_fan
    · refine ⟨hOrientDetPos F₀_raw hDetF0_ne, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨μ₀, μ₁, μ₂, h0, h1, h2, hsum, hp0, hp1, hp2, hxy, hgauge, _⟩ := hConeF0 x hx
        exact ⟨μ₀, μ₁, μ₂, h0, h1, h2, hsum, hp0, hp1, hp2, hxy, hgauge⟩
      · refine ⟨A₀, ?_⟩
        intro y hy
        rw [hOrientHull] at hy
        obtain ⟨_, ht0, htl, _⟩ := hF0_hull y hy
        have hEqA := hA₀ y
        dsimp only at hEqA
        have hA_simp : A₀ y =
            (1 - zhSegCoord2D m_e c_τ (y 0, y 1)) • simpBarycenter n e +
            (zhSegCoord2D m_e c_τ (y 0, y 1) - z_b * (y 2)) • simpBarycenter n dTriSet +
            (z_b * (y 2)) • simpBarycenter n (W.getD N ∅) := by
          rw [hEqA]
          ext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        exact (hCol0 y ht0 htl).trans hA_simp.symm
      · refine ⟨dTriSet, W.getD N ∅, Or.inl ⟨rfl, rfl⟩, he_sub_d, ?_, ?_⟩
        · dsimp only [N]
          rw [List.getD_eq_getElem W ∅ hlast]
          exact (hW_last hlast).1
        · rintro z ⟨y, hy, rfl⟩
          rw [hOrientHull] at hy
          obtain ⟨_, ht0, htl, hlam1⟩ := hF0_hull y hy
          rw [hCol0 y ht0 htl]
          exact hThreeMemHull
            (simpBarycenter n e) (simpBarycenter n dTriSet) (simpBarycenter n (W.getD N ∅))
            (1 - zhSegCoord2D m_e c_τ (y 0, y 1))
            (zhSegCoord2D m_e c_τ (y 0, y 1) - z_b * (y 2))
            (z_b * (y 2))
            (by linarith) (by linarith) ht0 (by ring)
    · rw [List.mem_map] at hF_fan
      obtain ⟨k, hk_mem, rfl⟩ := hF_fan
      have hk_lt : k < N := List.mem_range.mp hk_mem
      have hk : k + 1 < W.length := by omega
      refine ⟨hOrientDetPos (F_fan_raw k) (hDetFan_ne k), ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨μ₀, μ₁, μ₂, h0, h1, h2, hsum, hp0, hp1, hp2, hxy, hgauge, _, _⟩ :=
          hConeFan k hk_lt x hx
        exact ⟨μ₀, μ₁, μ₂, h0, h1, h2, hsum, hp0, hp1, hp2, hxy, hgauge⟩
      · obtain ⟨A_k, hA_k⟩ := hMkAff 0 (-1) 1 (-(N : ℝ)) ((k + 1 : ℕ) : ℝ) 0 (N : ℝ) (-(k : ℝ)) 0
          (simpBarycenter n e)
          (simpBarycenter n (W[k]'(Nat.lt_of_succ_lt hk)))
          (simpBarycenter n (W[k + 1]'hk))
        refine ⟨A_k, ?_⟩
        intro y hy
        rw [hOrientHull] at hy
        obtain ⟨_, ht0, _, hk_lo, hk_hi⟩ := hFan_hull k hk_lt y hy
        have hEqA := hA_k y
        dsimp only at hEqA
        have hA_simp : A_k y =
            (1 - z_b * (y 2)) • simpBarycenter n e +
            (((k + 1 : ℕ) : ℝ) * (z_b * (y 2)) -
              (N : ℝ) * zhSegCoord2D m_e c_τ (y 0, y 1)) •
              simpBarycenter n (W[k]'(Nat.lt_of_succ_lt hk)) +
            ((N : ℝ) * zhSegCoord2D m_e c_τ (y 0, y 1) -
              (k : ℝ) * (z_b * (y 2))) •
              simpBarycenter n (W[k + 1]'hk) := by
          rw [hEqA]
          ext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        exact (hColK k hk y ht0 hk_lo hk_hi).trans hA_simp.symm
      · have hk1_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rcases hW_adj k hk with ⟨_, _, he_a, ha_b⟩ | ⟨_, _, he_b, hb_a⟩
        · refine ⟨W[k]'(Nat.lt_of_succ_lt hk), W[k + 1]'hk,
            Or.inr ⟨k, hk, Or.inl ⟨rfl, rfl⟩⟩, he_a, ha_b, ?_⟩
          rintro z ⟨y, hy, rfl⟩
          rw [hOrientHull] at hy
          obtain ⟨_, ht0, ht1, hk_lo, hk_hi⟩ := hFan_hull k hk_lt y hy
          rw [hColK k hk y ht0 hk_lo hk_hi]
          exact hThreeMemHull
            (simpBarycenter n e)
            (simpBarycenter n (W[k]'(Nat.lt_of_succ_lt hk)))
            (simpBarycenter n (W[k + 1]'hk))
            (1 - z_b * (y 2))
            (((k + 1 : ℕ) : ℝ) * (z_b * (y 2)) - (N : ℝ) * zhSegCoord2D m_e c_τ (y 0, y 1))
            ((N : ℝ) * zhSegCoord2D m_e c_τ (y 0, y 1) - (k : ℝ) * (z_b * (y 2)))
            (by linarith) (by linarith) (by linarith) (by rw [hk1_cast]; ring)
        · refine ⟨W[k + 1]'hk, W[k]'(Nat.lt_of_succ_lt hk),
            Or.inr ⟨k, hk, Or.inr ⟨rfl, rfl⟩⟩, he_b, hb_a, ?_⟩
          rintro z ⟨y, hy, rfl⟩
          rw [hOrientHull] at hy
          obtain ⟨_, ht0, ht1, hk_lo, hk_hi⟩ := hFan_hull k hk_lt y hy
          rw [hColK k hk y ht0 hk_lo hk_hi]
          have hSwap :
              (1 - z_b * (y 2)) • simpBarycenter n e +
                (((k + 1 : ℕ) : ℝ) * (z_b * (y 2)) -
                  (N : ℝ) * zhSegCoord2D m_e c_τ (y 0, y 1)) •
                  simpBarycenter n (W[k]'(Nat.lt_of_succ_lt hk)) +
                ((N : ℝ) * zhSegCoord2D m_e c_τ (y 0, y 1) -
                  (k : ℝ) * (z_b * (y 2))) •
                  simpBarycenter n (W[k + 1]'hk) =
              (1 - z_b * (y 2)) • simpBarycenter n e +
                ((N : ℝ) * zhSegCoord2D m_e c_τ (y 0, y 1) -
                  (k : ℝ) * (z_b * (y 2))) •
                  simpBarycenter n (W[k + 1]'hk) +
                (((k + 1 : ℕ) : ℝ) * (z_b * (y 2)) -
                  (N : ℝ) * zhSegCoord2D m_e c_τ (y 0, y 1)) •
                  simpBarycenter n (W[k]'(Nat.lt_of_succ_lt hk)) := by abel
          rw [hSwap]
          exact hThreeMemHull
            (simpBarycenter n e)
            (simpBarycenter n (W[k + 1]'hk))
            (simpBarycenter n (W[k]'(Nat.lt_of_succ_lt hk)))
            (1 - z_b * (y 2))
            ((N : ℝ) * zhSegCoord2D m_e c_τ (y 0, y 1) - (k : ℝ) * (z_b * (y 2)))
            (((k + 1 : ℕ) : ℝ) * (z_b * (y 2)) - (N : ℝ) * zhSegCoord2D m_e c_τ (y 0, y 1))
            (by linarith) (by linarith) (by linarith) (by rw [hk1_cast]; ring)
  · intro y hy
    obtain ⟨hlam0, hlam1, ht0, ht1, hy01, hy2, hDich⟩ := hRectDich y hy
    refine ⟨hlam0, hlam1, ht0, ht1, hy01, hy2, ?_⟩
    rcases hDich with htl | ⟨k, hk_lt, hk_lo, hk_hi⟩
    · exact Or.inl ⟨htl, hCol0 y ht0 htl⟩
    · have hk : k + 1 < W.length := by omega
      exact Or.inr ⟨k, hk, hk_lo, hk_hi, hColK k hk y ht0 hk_lo hk_hi⟩
  · intro lam hlam p
    let y : R3 := BraidClosure.mkR3 p.1 p.2 0
    have hy01 : (y 0, y 1) = p := by
      dsimp only [y]
      rw [hmk0, hmk1]
    have hlam_y : zhSegCoord2D m_e c_τ (y 0, y 1) = lam := by
      rw [hy01]
      exact hSegCoord_interp lam
    have ht_y : z_b * (y 2) = 0 := by
      dsimp only [y]
      rw [hmk2, mul_zero]
    have hEval := hCol0 y (by rw [ht_y]) (by rw [ht_y, hlam_y]; exact hlam.1)
    dsimp only at hEval
    rw [hlam_y, ht_y, sub_zero, zero_smul, add_zero] at hEval
    exact hEval
  · intro t ht
    constructor
    · let y : R3 := BraidClosure.mkR3 m_e.1 m_e.2 (t * z_b)
      have hy01 : (y 0, y 1) = (1 - (0 : ℝ)) • m_e + (0 : ℝ) • c_τ := by
        dsimp only [y]
        rw [hmk0, hmk1]
        simp
      have hlam_y : zhSegCoord2D m_e c_τ (y 0, y 1) = 0 := by
        rw [hy01]
        exact hSegCoord_interp 0
      have ht_y : z_b * (y 2) = t := by
        dsimp only [y]
        rw [hmk2]
        calc z_b * (t * z_b) = t * (z_b * z_b) := by ring
          _ = t := by rw [hz_b_sq]; ring
      have hk0 : 0 + 1 < W.length := by omega
      have hEval := hColK 0 hk0 y (by rw [ht_y]; exact ht.1)
        (by rw [ht_y, hlam_y]; norm_num)
        (by rw [ht_y, hlam_y]; norm_num; exact ht.1)
      dsimp only at hEval
      rw [hlam_y, ht_y] at hEval
      simp only [Nat.cast_zero, zero_add, Nat.cast_one, one_mul, mul_zero, zero_mul, sub_zero,
        zero_smul, add_zero, ← hHeadEq] at hEval
      exact hEval
    · let y : R3 := BraidClosure.mkR3 c_τ.1 c_τ.2 (t * z_b)
      have hy01 : (y 0, y 1) = (1 - (1 : ℝ)) • m_e + (1 : ℝ) • c_τ := by
        dsimp only [y]
        rw [hmk0, hmk1]
        simp
      have hlam_y : zhSegCoord2D m_e c_τ (y 0, y 1) = 1 := by
        rw [hy01]
        exact hSegCoord_interp 1
      have ht_y : z_b * (y 2) = t := by
        dsimp only [y]
        rw [hmk2]
        calc z_b * (t * z_b) = t * (z_b * z_b) := by ring
          _ = t := by rw [hz_b_sq]; ring
      have hEval := hCol0 y (by rw [ht_y]; exact ht.1) (by rw [ht_y, hlam_y]; exact ht.2)
      dsimp only at hEval
      rw [hlam_y, ht_y, sub_self, zero_smul, zero_add] at hEval
      exact hEval
  · intro k hk α hα p
    let y : R3 := BraidClosure.mkR3 p.1 p.2 z_b
    let θ : ℝ := ((k : ℝ) + α) / (N : ℝ)
    have hk1_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hp_eq : p = (1 - θ) • m_e + θ • c_τ := by
      dsimp only [p, zhWallFanPt2D, θ]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        rw [hk1_cast] <;> field_simp [hN_ne] <;> ring
    have hy01 : (y 0, y 1) = (1 - θ) • m_e + θ • c_τ := by
      dsimp only [y]
      rw [hmk0, hmk1, ← hp_eq]
    have hlam_y : zhSegCoord2D m_e c_τ (y 0, y 1) = θ := by
      rw [hy01, hSegCoord_interp]
    have hs_y : (N : ℝ) * zhSegCoord2D m_e c_τ (y 0, y 1) = (k : ℝ) + α := by
      rw [hlam_y]
      dsimp only [θ]
      exact mul_div_cancel₀ _ hN_ne
    have ht_y : z_b * (y 2) = 1 := by
      dsimp only [y]
      rw [hmk2, hz_b_sq]
    have hEval := hColK k hk y (by rw [ht_y]; norm_num)
      (by rw [ht_y, hs_y]; linarith [hα.1])
      (by rw [ht_y, hs_y, hk1_cast]; linarith [hα.2])
    dsimp only at hEval
    rw [ht_y, hs_y, sub_self, zero_smul, zero_add,
      show ((k + 1 : ℕ) : ℝ) * 1 - ((k : ℝ) + α) = 1 - α by rw [hk1_cast]; ring,
      show (k : ℝ) + α - (k : ℝ) * 1 = α by ring] at hEval
    exact hEval

