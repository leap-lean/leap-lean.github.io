import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part135

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2epzlb_corner_bdry_psi_bij : ∀ (W₁₁ M₁_ext K₁ : ZHCombMan3)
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
      IsCut2EPZBaseComplexSpec K₁ C_ann tris_ann N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      (let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
       ∀ (u : Fin N₂) (a : Fin C_ann.card),
         (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
         ι_surf (Pi.single u 1) = Pi.single a 1 →
         let v : Fin K'.n := fc1tpzVMap C_ann N₂ u
         let v₀ : Fin K₁.n := (C_ann.equivFin.symm a).1
         let lkK₁ := (K₁.tets.filter (fun t₁ => decide (v₀ ∈ zhTetFinset t₁))).map
           (fun t₁ => zhTetFinset t₁ \ {v₀})
         let lkTris := (K'.tets.filter (fun t' => decide (v ∈ zhTetFinset t'))).map
           (fun t' => zhTetFinset t' \ {v})
         (surf2BdryEdges K'.n lkTris).card = (surf2BdryEdges K₁.n lkK₁).card ∧
         (∀ q₁ : Fin K'.n, (∃ e ∈ surf2BdryEdges K'.n lkTris, q₁ ∈ e) →
           ∀ q₂ : Fin K'.n, (∃ e ∈ surf2BdryEdges K'.n lkTris, q₂ ∈ e) →
             Relation.ReflTransGen
               (fun x y => ∃ e ∈ surf2BdryEdges K'.n lkTris, x ∈ e ∧ y ∈ e) q₁ q₂)) :=
by
  intro W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
    g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
    C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
    N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
    hPrep hRef hPatch hBase
    K' u a hu_bdry hu_eq_a v v₀ lkK₁ lkTris
  let N_out : ℕ := fc1tpzNOut C_ann
  let vMap : Fin N₂ → Fin K'.n := fc1tpzVMap C_ann N₂
  let emb_out : {w : Fin K₁.n // w ∉ C_ann} → Fin K'.n := fc1tpzEmbOut C_ann N₂
  let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
  have hv₀_def : v₀ = vAnn a := rfl
  have hv_def : v = vMap u := rfl
  have hvAnn_mem : ∀ i : Fin C_ann.card, vAnn i ∈ C_ann :=
    fun i => (C_ann.equivFin.symm i).2
  have hv₀_mem : v₀ ∈ C_ann := hvAnn_mem a
  have hvAnn_inj : Function.Injective vAnn := by
    intro i j hij
    exact C_ann.equivFin.symm.injective (Subtype.ext hij)
  have hvAnn_equiv : ∀ (z : Fin K₁.n) (hz : z ∈ C_ann),
      vAnn (C_ann.equivFin ⟨z, hz⟩) = z := by
    intro z hz
    dsimp only [vAnn]
    rw [Equiv.symm_apply_apply]
  have hequiv_vAnn : ∀ b : Fin C_ann.card,
      C_ann.equivFin ⟨vAnn b, hvAnn_mem b⟩ = b := by
    intro b
    change C_ann.equivFin (C_ann.equivFin.symm b) = b
    exact C_ann.equivFin.apply_symm_apply b
  have hemb_lt : ∀ x : {w : Fin K₁.n // w ∉ C_ann}, (emb_out x).val < N_out := by
    intro x
    change (Fin.castAdd N₂ ((fc1tpzOutFinset C_ann).equivFin _)).val < N_out
    rw [Fin.val_castAdd]
    exact ((fc1tpzOutFinset C_ann).equivFin _).isLt
  have hvMap_ge : ∀ u' : Fin N₂, N_out ≤ (vMap u').val := by
    intro u'
    change N_out ≤ (Fin.natAdd N_out u').val
    rw [Fin.val_natAdd]
    exact Nat.le_add_right N_out u'.val
  have hemb_ne_vMap : ∀ (x : {w : Fin K₁.n // w ∉ C_ann}) (u' : Fin N₂),
      emb_out x ≠ vMap u' := by
    intro x u' hEq
    have h1 := hemb_lt x
    have h2 := hvMap_ge u'
    rw [hEq] at h1
    omega
  have hemb_inj : Function.Injective emb_out := by
    intro x₁ x₂ hEq
    have h1 : (fc1tpzOutFinset C_ann).equivFin
        ⟨x₁.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x₁.1, x₁.2⟩⟩ =
        (fc1tpzOutFinset C_ann).equivFin
        ⟨x₂.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x₂.1, x₂.2⟩⟩ :=
      Fin.castAdd_injective N_out N₂ hEq
    have h2 := (fc1tpzOutFinset C_ann).equivFin.injective h1
    exact Subtype.ext (congrArg (fun q : ↥(fc1tpzOutFinset C_ann) => q.1) h2)
  have hvMap_inj : Function.Injective vMap :=
    Fin.natAdd_injective N₂ N_out
  have hSingle_inj : ∀ {m : ℕ} {i j : Fin m},
      (Pi.single i (1 : ℝ) : Fin m → ℝ) = Pi.single j (1 : ℝ) → i = j := by
    intro m i j hEq
    by_contra hij
    have h1 : (Pi.single i (1 : ℝ) : Fin m → ℝ) i = (Pi.single j (1 : ℝ) : Fin m → ℝ) i :=
      congrFun hEq i
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hij] at h1
    exact one_ne_zero h1
  have hSingle_mem_of_carrier : ∀ {s : Finset (Fin C_ann.card)} {x : Fin C_ann.card},
      Pi.single x (1 : ℝ) ∈ zhSimplexCarrier C_ann.card s → x ∈ s := by
    intro s x hx
    by_contra hx_not
    have h0 := hx.2.2 x hx_not
    rw [Pi.single_eq_same] at h0
    exact one_ne_zero h0
  have hget_congr : ∀ {l₁ l₂ : List (Fin N₂)} (_ : l₁ = l₂) (i : ℕ)
      (h₁ : i < l₁.length) (h₂ : i < l₂.length), l₁[i]'h₁ = l₂[i]'h₂ := by
    rintro l₁ _ rfl i _ _; rfl
  have hget_idx : ∀ (l : List (Fin N₂)) {i j : ℕ} (_ : i = j)
      (hi : i < l.length) (hj : j < l.length), l[i]'hi = l[j]'hj := by
    rintro l i _ rfl _ _; rfl

  
  have hZhLinkBdryIff : ∀ (M : ZHCombMan3) (w : Fin M.n) (e : Finset (Fin M.n)),
      let lkM := (M.tets.filter (fun t => decide (w ∈ zhTetFinset t))).map
        (fun t => zhTetFinset t \ {w})
      e ∈ surf2BdryEdges M.n lkM ↔ (e.card = 2 ∧ w ∉ e ∧ M.isBdryFace (insert w e)) := by
    intro M w e lkM
    have hLenEq : w ∉ e →
        (lkM.filter (fun g => decide (e ⊆ g))).length =
          (M.tets.filter (fun t => decide (insert w e ⊆ zhTetFinset t))).length := by
      intro hw_not
      dsimp only [lkM]
      rw [List.filter_map, List.length_map, List.filter_filter]
      refine congrArg List.length (List.filter_congr fun t _ => Bool.eq_iff_iff.mpr ?_)
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨he_sub, hw_t⟩
        exact Finset.insert_subset_iff.mpr ⟨hw_t, he_sub.trans Finset.sdiff_subset⟩
      · intro h_ins
        obtain ⟨hw_t, he_t⟩ := Finset.insert_subset_iff.mp h_ins
        refine ⟨fun x hx => Finset.mem_sdiff.mpr ⟨he_t hx, ?_⟩, hw_t⟩
        rw [Finset.mem_singleton]
        rintro rfl
        exact hw_not hx
    constructor
    · intro he_bdry
      obtain ⟨he_edge, hLen1⟩ := Finset.mem_filter.mp he_bdry
      obtain ⟨_, he2, g, hg_lk, heg⟩ := Finset.mem_filter.mp he_edge
      have hw_not : w ∉ e := by
        intro hw_e
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg_lk
        exact (Finset.mem_sdiff.mp (heg hw_e)).2 (Finset.mem_singleton_self w)
      refine ⟨he2, hw_not, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hw_not, he2]
      · rw [← hLenEq hw_not]
        exact hLen1
    · rintro ⟨he2, hw_not, hCard3, hLen1⟩
      have hLen_lk : (lkM.filter (fun g => decide (e ⊆ g))).length = 1 := by
        rw [hLenEq hw_not]
        exact hLen1
      have hPos : 0 < (lkM.filter (fun g => decide (e ⊆ g))).length := by omega
      obtain ⟨g, hg_filt⟩ := List.exists_mem_of_length_pos hPos
      obtain ⟨hg_lk, heg⟩ := List.mem_filter.mp hg_filt
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e, he2,
        g, hg_lk, of_decide_eq_true heg⟩, hLen_lk⟩

  
  rcases hPrep with ⟨hSlice, _, _, hCann_sub, _, hF_ann_iff,
    _, _, _, _, _, _, _, _, _, hSurfTwoSided, _, hTetInterCann, _⟩
  rcases hSlice with ⟨_, _, _, _, _, hCombK₁,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hEdgeFullX₀, _⟩
  have hNoBdryCann : ∀ f₁ : Finset (Fin K₁.n), K₁.isBdryFace f₁ → ¬ (f₁ ⊆ C_ann) := by
    intro f₁ hf₁ hsub
    have hPos : 0 < (K₁.tets.filter (fun t => decide (f₁ ⊆ zhTetFinset t))).length := by
      have hL := hf₁.2
      omega
    obtain ⟨t₁, ht₁_filt⟩ := List.exists_mem_of_length_pos hPos
    obtain ⟨ht₁, hf₁_t₁⟩ := List.mem_filter.mp ht₁_filt
    have hf₁_mem : f₁ ∈ fc1SurfTris K₁ X₀_1 := by
      unfold fc1SurfTris
      refine List.mem_filter.mpr ⟨Finset.mem_toList.mpr
        (Finset.mem_powersetCard.mpr ⟨hsub.trans hCann_sub, hf₁.1⟩), ?_⟩
      exact decide_eq_true ⟨t₁, ht₁, of_decide_eq_true hf₁_t₁⟩
    exact (hSurfTwoSided f₁ hf₁_mem).1 hf₁
  have hEdge : ∀ a' b' : Fin C_ann.card, a' ≠ b' →
      (∃ t₁ ∈ K₁.tets, ({vAnn a', vAnn b'} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁) →
      ((a', b') ∈ combDirEdges tris_ann ∨ (b', a') ∈ combDirEdges tris_ann) := by
    intro a' b' hab' hTetEx
    let e : Finset (Fin K₁.n) := {vAnn a', vAnn b'}
    have he_card : e.card = 2 := Finset.card_pair (fun hEq => hab' (hvAnn_inj hEq))
    have he_Cann : e ⊆ C_ann := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hvAnn_mem a'
      · rw [Finset.mem_singleton.mp hx']
        exact hvAnn_mem b'
    have he_surf : e ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀_1) :=
      hEdgeFullX₀ e he_card (he_Cann.trans hCann_sub) hTetEx
    obtain ⟨_, _, f, hf_tris, hef⟩ := Finset.mem_filter.mp he_surf
    have hf_filt := hf_tris
    unfold fc1SurfTris at hf_filt
    obtain ⟨hf_pow, hf_tet_dec⟩ := List.mem_filter.mp hf_filt
    have hf_X₀ : f ⊆ X₀_1 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf_pow)).1
    obtain ⟨t_f, ht_f, hf_tf⟩ := of_decide_eq_true hf_tet_dec
    have hva_e : vAnn a' ∈ e := Finset.mem_insert_self _ _
    have hvb_e : vAnn b' ∈ e := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hne_inter : (zhTetFinset t_f ∩ C_ann).Nonempty :=
      ⟨vAnn a', Finset.mem_inter.mpr ⟨hf_tf (hef hva_e), hvAnn_mem a'⟩⟩
    have hInterEq := hTetInterCann t_f ht_f hne_inter
    have hf_Cann : f ⊆ C_ann := by
      intro x hx
      have hx_in : x ∈ zhTetFinset t_f ∩ X₀_1 :=
        Finset.mem_inter.mpr ⟨hf_tf hx, hf_X₀ hx⟩
      rw [hInterEq] at hx_in
      exact (Finset.mem_inter.mp hx_in).2
    have hf_Fann : f ∈ (fc1SurfTris K₁ X₀_1).filter (fun g => decide (g ⊆ C_ann)) :=
      List.mem_filter.mpr ⟨hf_tris, decide_eq_true hf_Cann⟩
    obtain ⟨σ, hσ_mem, hf_eq⟩ := (hF_ann_iff f).mp hf_Fann
    have ha'_mem : vAnn a' ∈ ({vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} : Finset (Fin K₁.n)) := by
      rw [← hf_eq]; exact hef hva_e
    have hb'_mem : vAnn b' ∈ ({vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} : Finset (Fin K₁.n)) := by
      rw [← hf_eq]; exact hef hvb_e
    have ha'_cases : a' = σ.1 ∨ a' = σ.2.1 ∨ a' = σ.2.2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha'_mem
      rcases ha'_mem with h | h | h
      · exact Or.inl (hvAnn_inj h)
      · exact Or.inr (Or.inl (hvAnn_inj h))
      · exact Or.inr (Or.inr (hvAnn_inj h))
    have hb'_cases : b' = σ.1 ∨ b' = σ.2.1 ∨ b' = σ.2.2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb'_mem
      rcases hb'_mem with h | h | h
      · exact Or.inl (hvAnn_inj h)
      · exact Or.inr (Or.inl (hvAnn_inj h))
      · exact Or.inr (Or.inr (hvAnn_inj h))
    have hσ12 : (σ.1, σ.2.1) ∈ combDirEdges tris_ann :=
      List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩
    have hσ23 : (σ.2.1, σ.2.2) ∈ combDirEdges tris_ann :=
      List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩
    have hσ31 : (σ.2.2, σ.1) ∈ combDirEdges tris_ann :=
      List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩
    rcases ha'_cases with rfl | rfl | rfl <;> rcases hb'_cases with h | h | h
    · exact absurd h.symm hab'
    · rw [h]; exact Or.inl hσ12
    · rw [h]; exact Or.inr hσ31
    · rw [h]; exact Or.inr hσ12
    · exact absurd h.symm hab'
    · rw [h]; exact Or.inl hσ23
    · rw [h]; exact Or.inl hσ31
    · rw [h]; exact Or.inr hσ23
    · exact absurd h.symm hab'

  
  have hChMem : ∀ (a' b' : Fin C_ann.card) (u' : Fin N₂),
      u' ∈ cut2epzChCan tris_ann tris₂ ι_surf a' b' →
      ι_surf (Pi.single u' 1) ∈ zhSimplexCarrier C_ann.card {a', b'} := by
    intro a' b' u' hu'
    unfold cut2epzChCan at hu'
    dsimp only at hu'
    split_ifs at hu' with h
    · have hSpec := (Classical.choose_spec h).2.2.2.2.2.1 u'
      have hMem := hSpec.mpr hu'
      convert hMem
    · nomatch hu'
  have hChUnfold : ∀ (a' b' : Fin C_ann.card),
      ((a', b') ∈ combDirEdges tris_ann ∨ (b', a') ∈ combDirEdges tris_ann) →
      let ch := cut2epzChCan tris_ann tris₂ ι_surf a' b'
      2 ≤ ch.length ∧
      ch.Nodup ∧
      (∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) 1) = Pi.single a' 1) ∧
      (∀ hL : ch.length - 1 < ch.length,
        ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single b' 1) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
        ι_surf (Pi.single (ch[k]'(Nat.lt_of_succ_lt hk)) 1) b' <
          ι_surf (Pi.single (ch[k + 1]'hk) 1) b' ∧
        ((a', b') ∈ combDirEdges tris_ann →
          (ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk) ∈ combDirEdges tris₂)) ∧
      (∀ u' : Fin N₂, ι_surf (Pi.single u' 1) ∈ zhSimplexCarrier C_ann.card {a', b'} ↔ u' ∈ ch) := by
    intro a' b' h_dir
    dsimp only
    unfold cut2epzChCan
    dsimp only
    split_ifs with h
    · obtain ⟨h2, hNodup, h0, hL, hStep, hIff, _⟩ := Classical.choose_spec h
      refine ⟨h2, hNodup, ?_, ?_, ?_, ?_⟩
      · convert h0
      · convert hL
      · convert hStep
      · convert hIff
    · exfalso
      apply h
      convert hRef.2.2.2.2.2.1 a' b' h_dir
  have hChRev : ∀ (a' b' : Fin C_ann.card),
      ((a', b') ∈ combDirEdges tris_ann ∨ (b', a') ∈ combDirEdges tris_ann) →
      cut2epzChCan tris_ann tris₂ ι_surf b' a' =
        (cut2epzChCan tris_ann tris₂ ι_surf a' b').reverse := by
    intro a' b' h_dir
    obtain ⟨h2, hNodup, _, _, hStep, hIff⟩ := hChUnfold a' b' h_dir
    obtain ⟨h2_r, hNodup_r, _, _, hStep_r, hIff_r⟩ := hChUnfold b' a' h_dir.symm
    exact (hPatch.2.2.1 a' b' h_dir _ h2 hNodup hStep hIff).1 _ h2_r hNodup_r
      (fun k hk => (hStep_r k hk).1) hIff_r

  
  have hBdryIff : ∀ f' : Finset (Fin K'.n),
      K'.isBdryFace f' ↔
        (∃ (f₁ : Finset (Fin K₁.n)) (hf_disj : ∀ x ∈ f₁, x ∉ C_ann),
          K₁.isBdryFace f₁ ∧
          f' = f₁.attach.image (fun x => emb_out ⟨x.1, hf_disj x.1 x.2⟩)) ∨
        (∃ (w₀ w₁ : Fin K₁.n) (hw₀ : w₀ ∉ C_ann) (hw₁ : w₁ ∉ C_ann)
           (a' : Fin C_ann.card) (u' : Fin N₂),
          w₀ ≠ w₁ ∧
          K₁.isBdryFace {w₀, w₁, vAnn a'} ∧
          ι_surf (Pi.single u' 1) = Pi.single a' 1 ∧
          f' = {emb_out ⟨w₀, hw₀⟩, emb_out ⟨w₁, hw₁⟩, vMap u'}) ∨
        (∃ (w : Fin K₁.n) (hw : w ∉ C_ann) (a' b' : Fin C_ann.card)
           (k : ℕ) (hk : k + 1 < (cut2epzChCan tris_ann tris₂ ι_surf a' b').length),
          a' < b' ∧
          K₁.isBdryFace {w, vAnn a', vAnn b'} ∧
          let ch := cut2epzChCan tris_ann tris₂ ι_surf a' b'
          f' = {emb_out ⟨w, hw⟩, vMap (ch[k]'(Nat.lt_of_succ_lt hk)), vMap (ch[k + 1]'hk)}) :=
    hBase.2.2.2.2.2.2.1
  have hBdry_vMap : ∀ u' : Fin N₂,
      (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ vMap u' ∈ f') ↔
        (u' ∈ cyc₂_m ∨ u' ∈ cyc₂_p) :=
    hBase.2.2.2.2.2.2.2.2.2
  have hBdry_v₀ : ∃ f₁ : Finset (Fin K₁.n), K₁.isBdryFace f₁ ∧ v₀ ∈ f₁ := by
    obtain ⟨f'₀, hf'₀, hv_f'₀⟩ := (hBdry_vMap u).mpr hu_bdry
    rcases (hBdryIff f'₀).mp hf'₀ with
      ⟨f₁, hf_disj, _, rfl⟩ |
      ⟨w₀, w₁, hw₀, hw₁, a', u', _, hf₁, hu'_eq, rfl⟩ |
      ⟨w, hw, a', b', k, hk, _, hf₁, hf'_eq⟩
    · obtain ⟨y, _, hy_eq⟩ := Finset.mem_image.mp hv_f'₀
      exact absurd hy_eq (hemb_ne_vMap ⟨y.1, hf_disj y.1 y.2⟩ u)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv_f'₀
      rcases hv_f'₀ with h | h | h
      · exact absurd h.symm (hemb_ne_vMap ⟨w₀, hw₀⟩ u)
      · exact absurd h.symm (hemb_ne_vMap ⟨w₁, hw₁⟩ u)
      · have hu_eq : u = u' := hvMap_inj h
        subst hu_eq
        have ha_eq : a = a' := hSingle_inj (hu_eq_a.symm.trans hu'_eq)
        subst ha_eq
        exact ⟨{w₀, w₁, vAnn a}, hf₁,
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    · rw [hf'_eq] at hv_f'₀
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv_f'₀
      let ch' := cut2epzChCan tris_ann tris₂ ι_surf a' b'
      have hu_in_ch' : u ∈ ch' := by
        rcases hv_f'₀ with h | h | h
        · exact absurd h.symm (hemb_ne_vMap ⟨w, hw⟩ u)
        · rw [hvMap_inj h]; exact List.getElem_mem _
        · rw [hvMap_inj h]; exact List.getElem_mem _
      have hCarr := hChMem a' b' u hu_in_ch'
      rw [hu_eq_a] at hCarr
      have ha_mem := hSingle_mem_of_carrier hCarr
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
      rcases ha_mem with rfl | rfl
      · exact ⟨{w, vAnn a, vAnn b'}, hf₁,
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      · exact ⟨{w, vAnn a', vAnn a}, hf₁,
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  have hDisk₀ : IsCombDisk2 K₁.n lkK₁ :=
    ((hCombK₁.2.2.2.2.2.2 v₀).2 hBdry_v₀).1

  
  let ψ : Fin K₁.n → Fin K'.n := fun z =>
    if hz : z ∈ C_ann then
      let ch := cut2epzChCan tris_ann tris₂ ι_surf a (C_ann.equivFin ⟨z, hz⟩)
      if h1 : 1 < ch.length then vMap (ch[1]'h1) else v
    else emb_out ⟨z, hz⟩
  have hψ_out : ∀ (z : Fin K₁.n) (hz : z ∉ C_ann), ψ z = emb_out ⟨z, hz⟩ := by
    intro z hz
    simp only [ψ, hz, ↓reduceDIte]
  have hψ_in : ∀ (z : Fin K₁.n) (hz : z ∈ C_ann)
      (h1 : 1 < (cut2epzChCan tris_ann tris₂ ι_surf a (C_ann.equivFin ⟨z, hz⟩)).length),
      ψ z = vMap ((cut2epzChCan tris_ann tris₂ ι_surf a (C_ann.equivFin ⟨z, hz⟩))[1]'h1) := by
    intro z hz h1
    simp only [ψ, hz, h1, ↓reduceDIte]
  have hψ_in_val : ∀ z ∈ C_ann, N_out ≤ (ψ z).val := by
    intro z hz
    simp only [ψ, hz, ↓reduceDIte]
    split_ifs
    · exact hvMap_ge _
    · exact hvMap_ge u
  have hInLinkCann : ∀ (z : Fin K₁.n), z ∈ surf2Verts K₁.n lkK₁ → ∀ (hz : z ∈ C_ann),
      let b := C_ann.equivFin ⟨z, hz⟩
      let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
      a ≠ b ∧
      ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) ∧
      2 ≤ ch.length ∧
      (∀ h0 : 0 < ch.length, ch[0]'h0 = u) ∧
      (∀ h1 : 1 < ch.length,
        ch[1]'h1 ≠ u ∧
        ι_surf (Pi.single (ch[1]'h1) 1) ∈ zhSimplexCarrier C_ann.card {a, b} ∧
        ι_surf (Pi.single (ch[1]'h1) 1) ≠ Pi.single a 1 ∧
        ψ z = vMap (ch[1]'h1)) := by
    intro z hz_lk hz
    dsimp only
    let b := C_ann.equivFin ⟨z, hz⟩
    let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
    obtain ⟨_, g, hg_lk, hzg⟩ := Finset.mem_filter.mp hz_lk
    obtain ⟨t₁, ht₁_filt, rfl⟩ := List.mem_map.mp hg_lk
    obtain ⟨ht₁, hv₀_dec⟩ := List.mem_filter.mp ht₁_filt
    have hv₀_t₁ : v₀ ∈ zhTetFinset t₁ := of_decide_eq_true hv₀_dec
    obtain ⟨hz_t₁, hz_ne_s⟩ := Finset.mem_sdiff.mp hzg
    have hz_ne : z ≠ v₀ := fun h => hz_ne_s (Finset.mem_singleton.mpr h)
    have hvb : vAnn b = z := hvAnn_equiv z hz
    have hab : a ≠ b := by
      intro hEq
      apply hz_ne
      rw [← hvb, ← hEq, hv₀_def]
    have hPairSub : ({vAnn a, vAnn b} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hv₀_t₁
      · rw [Finset.mem_singleton.mp hx', hvb]
        exact hz_t₁
    have h_dir := hEdge a b hab ⟨t₁, ht₁, hPairSub⟩
    obtain ⟨h2, hNodup, h0_eq, _, _, hIff⟩ := hChUnfold a b h_dir
    have h0_u : ∀ h0 : 0 < ch.length, ch[0]'h0 = u := fun h0 =>
      (hRef.2.2.2.1 a).unique (h0_eq h0) hu_eq_a
    refine ⟨hab, h_dir, h2, h0_u, ?_⟩
    intro h1
    have h0 : 0 < ch.length := Nat.lt_of_lt_of_le (by decide : 0 < 2) h2
    have hch1_ne0 : ch[1]'h1 ≠ ch[0]'h0 := by
      intro hEq
      have hIdx : (1 : ℕ) = 0 := (List.Nodup.getElem_inj_iff hNodup).mp hEq
      omega
    have hch1_ne_u : ch[1]'h1 ≠ u := by
      rw [← h0_u h0]
      exact hch1_ne0
    have hch1_carr : ι_surf (Pi.single (ch[1]'h1) 1) ∈ zhSimplexCarrier C_ann.card {a, b} :=
      (hIff (ch[1]'h1)).mpr (List.getElem_mem h1)
    have hch1_not_a : ι_surf (Pi.single (ch[1]'h1) 1) ≠ Pi.single a 1 := by
      intro hEq
      exact hch1_ne_u ((hRef.2.2.2.1 a).unique hEq hu_eq_a)
    exact ⟨hch1_ne_u, hch1_carr, hch1_not_a, hψ_in z hz h1⟩
  have hInjOn_ψ : Set.InjOn ψ (surf2Verts K₁.n lkK₁) := by
    intro z₁ hz₁_lk z₂ hz₂_lk hEq
    by_cases hz₁ : z₁ ∈ C_ann <;> by_cases hz₂ : z₂ ∈ C_ann
    · obtain ⟨_, _, h2_1, _, h1_spec₁⟩ := hInLinkCann z₁ hz₁_lk hz₁
      obtain ⟨_, _, h2_2, _, h1_spec₂⟩ := hInLinkCann z₂ hz₂_lk hz₂
      have h1_1 : 1 < (cut2epzChCan tris_ann tris₂ ι_surf a (C_ann.equivFin ⟨z₁, hz₁⟩)).length := by
        omega
      have h1_2 : 1 < (cut2epzChCan tris_ann tris₂ ι_surf a (C_ann.equivFin ⟨z₂, hz₂⟩)).length := by
        omega
      obtain ⟨_, hCarr₁, hNotA₁, hψ₁⟩ := h1_spec₁ h1_1
      obtain ⟨_, hCarr₂, _, hψ₂⟩ := h1_spec₂ h1_2
      rw [hψ₁, hψ₂] at hEq
      have hu₁₂ : (cut2epzChCan tris_ann tris₂ ι_surf a (C_ann.equivFin ⟨z₁, hz₁⟩))[1]'h1_1 =
          (cut2epzChCan tris_ann tris₂ ι_surf a (C_ann.equivFin ⟨z₂, hz₂⟩))[1]'h1_2 :=
        hvMap_inj hEq
      let b₁ := C_ann.equivFin ⟨z₁, hz₁⟩
      let b₂ := C_ann.equivFin ⟨z₂, hz₂⟩
      have hb₁₂ : b₁ = b₂ := by
        by_contra hb_ne
        let u₁ := (cut2epzChCan tris_ann tris₂ ι_surf a b₁)[1]'h1_1
        let p := ι_surf (Pi.single u₁ 1)
        have hp₁ : p ∈ zhSimplexCarrier C_ann.card {a, b₁} := hCarr₁
        have hp₂ : p ∈ zhSimplexCarrier C_ann.card {a, b₂} := by
          dsimp only [p, u₁]
          rw [hu₁₂]
          exact hCarr₂
        have hp_zero : ∀ j : Fin C_ann.card, j ≠ a → p j = 0 := by
          intro j hja
          by_cases hjb₁ : j = b₁
          · apply hp₂.2.2 j
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hja, fun hjb₂ => hb_ne (hjb₁.symm.trans hjb₂)⟩
          · apply hp₁.2.2 j
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hja, hjb₁⟩
        have hp_a : p a = 1 := by
          have hsum := hp₁.2.1
          rw [Finset.sum_eq_single a (fun j _ hja => hp_zero j hja)
            (fun ha_univ => absurd (Finset.mem_univ a) ha_univ)] at hsum
          exact hsum
        have hp_eq : p = Pi.single a 1 := by
          ext j
          by_cases hja : j = a
          · rw [hja, hp_a, Pi.single_eq_same]
          · rw [hp_zero j hja, Pi.single_eq_of_ne hja]
        exact hNotA₁ hp_eq
      calc z₁ = vAnn b₁ := (hvAnn_equiv z₁ hz₁).symm
        _ = vAnn b₂ := congrArg vAnn hb₁₂
        _ = z₂ := hvAnn_equiv z₂ hz₂
    · have h1 := hψ_in_val z₁ hz₁
      have h2 : (ψ z₂).val < N_out := by rw [hψ_out z₂ hz₂]; exact hemb_lt _
      rw [hEq] at h1
      omega
    · have h1 : (ψ z₁).val < N_out := by rw [hψ_out z₁ hz₁]; exact hemb_lt _
      have h2 := hψ_in_val z₂ hz₂
      rw [hEq] at h1
      omega
    · rw [hψ_out z₁ hz₁, hψ_out z₂ hz₂] at hEq
      exact congrArg Subtype.val (hemb_inj hEq)

  
  have hBdryEdgeSubVerts : ∀ e₁ ∈ surf2BdryEdges K₁.n lkK₁,
      ∀ z ∈ e₁, z ∈ surf2Verts K₁.n lkK₁ := by
    intro e₁ he₁ z hz
    obtain ⟨he_edge, _⟩ := Finset.mem_filter.mp he₁
    obtain ⟨_, _, g, hg_lk, heg⟩ := Finset.mem_filter.mp he_edge
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, g, hg_lk, heg hz⟩

  
  have hSub_fwd :
      (surf2BdryEdges K₁.n lkK₁).image (fun e₁ => e₁.image ψ) ⊆ surf2BdryEdges K'.n lkTris := by
    intro e' he'_img
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp he'_img
    obtain ⟨he₁_card, hv₀_not, hf₁⟩ := (hZhLinkBdryIff K₁ v₀ e₁).mp he₁
    have hMixed : ∀ (w z_c : Fin K₁.n),
        ({w, z_c} : Finset (Fin K₁.n)) = e₁ →
        w ∉ C_ann → z_c ∈ C_ann →
        e₁.image ψ ∈ surf2BdryEdges K'.n lkTris := by
      intro w z_c he₁_pair hw hz_c
      have hzc_e₁ : z_c ∈ e₁ := by
        rw [← he₁_pair]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self z_c)
      have hzc_lk : z_c ∈ surf2Verts K₁.n lkK₁ := hBdryEdgeSubVerts e₁ he₁ z_c hzc_e₁
      obtain ⟨hab, h_dir, h2, h0_u, h1_spec⟩ := hInLinkCann z_c hzc_lk hz_c
      let b := C_ann.equivFin ⟨z_c, hz_c⟩
      let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
      have h0 : 0 < ch.length := Nat.lt_of_lt_of_le (by decide : 0 < 2) h2
      have h1 : 1 < ch.length := Nat.lt_of_lt_of_le (by decide : 1 < 2) h2
      obtain ⟨hch1_ne_u, _, _, hψ_zc⟩ := h1_spec h1
      have hch0_eq : ch[0]'h0 = u := h0_u h0
      have hvb : vAnn b = z_c := hvAnn_equiv z_c hz_c
      have hImg : e₁.image ψ = {emb_out ⟨w, hw⟩, vMap (ch[1]'h1)} := by
        rw [← he₁_pair, Finset.image_insert, Finset.image_singleton, hψ_out w hw, hψ_zc]
      have hCard2 : (e₁.image ψ).card = 2 := by
        rw [hImg]
        exact Finset.card_pair (hemb_ne_vMap ⟨w, hw⟩ _)
      have hv_not : v ∉ e₁.image ψ := by
        rw [hImg]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hemb_ne_vMap ⟨w, hw⟩ u h.symm,
          fun h => hch1_ne_u (hvMap_inj h.symm)⟩
      refine (hZhLinkBdryIff K' v (e₁.image ψ)).mpr ⟨hCard2, hv_not, ?_⟩
      rw [hBdryIff]
      right; right
      rcases lt_or_gt_of_ne hab with hab_lt | hba_lt
      · refine ⟨w, hw, a, b, 0, h1, hab_lt, ?_, ?_⟩
        · have hSetEq : ({w, vAnn a, vAnn b} : Finset (Fin K₁.n)) = insert v₀ e₁ := by
            rw [← he₁_pair, hv₀_def, hvb]
            ext q
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> rintro (rfl | rfl | rfl) <;> simp
          rwa [hSetEq]
        · rw [hImg]
          dsimp only
          change insert v {emb_out ⟨w, hw⟩, vMap (ch[1]'h1)} =
            {emb_out ⟨w, hw⟩, vMap (ch[0]'(Nat.lt_of_succ_lt h1)), vMap (ch[0 + 1]'h1)}
          rw [hget_idx ch rfl (Nat.lt_of_succ_lt h1) h0,
            hget_idx ch (Nat.zero_add 1) h1 h1, hch0_eq, ← hv_def]
          ext q
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> rintro (rfl | rfl | rfl) <;> simp
      · let ch_rev := cut2epzChCan tris_ann tris₂ ι_surf b a
        have hrev_eq : ch_rev = ch.reverse := hChRev a b h_dir
        have hlen_rev : ch_rev.length = ch.length := by
          rw [hrev_eq, List.length_reverse]
        let k : ℕ := ch_rev.length - 2
        have hk : k + 1 < ch_rev.length := by
          dsimp only [k]; omega
        have hrev_k : ch_rev[k]'(Nat.lt_of_succ_lt hk) = ch[1]'h1 := by
          have hk_lt_rev : k < ch.reverse.length := by
            rw [List.length_reverse]; exact hlen_rev ▸ Nat.lt_of_succ_lt hk
          rw [hget_congr hrev_eq k (Nat.lt_of_succ_lt hk) hk_lt_rev, List.getElem_reverse]
          exact hget_idx ch (by dsimp only [k]; omega) _ h1
        have hrev_k1 : ch_rev[k + 1]'hk = u := by
          have hk1_lt_rev : k + 1 < ch.reverse.length := by
            rw [List.length_reverse]; exact hlen_rev ▸ hk
          rw [hget_congr hrev_eq (k + 1) hk hk1_lt_rev, List.getElem_reverse]
          rw [hget_idx ch (by dsimp only [k]; omega) _ h0]
          exact hch0_eq
        refine ⟨w, hw, b, a, k, hk, hba_lt, ?_, ?_⟩
        · have hSetEq : ({w, vAnn b, vAnn a} : Finset (Fin K₁.n)) = insert v₀ e₁ := by
            rw [← he₁_pair, hv₀_def, hvb]
            ext q
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> rintro (rfl | rfl | rfl) <;> simp
          rwa [hSetEq]
        · rw [hImg]
          dsimp only
          change insert v {emb_out ⟨w, hw⟩, vMap (ch[1]'h1)} =
            {emb_out ⟨w, hw⟩, vMap (ch_rev[k]'(Nat.lt_of_succ_lt hk)), vMap (ch_rev[k + 1]'hk)}
          rw [hrev_k, hrev_k1, ← hv_def]
          ext q
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> rintro (rfl | rfl | rfl) <;> simp
    obtain ⟨z₁, z₂, hz₁₂, he₁_eq⟩ := Finset.card_eq_two.mp he₁_card
    by_cases hz₁ : z₁ ∈ C_ann <;> by_cases hz₂ : z₂ ∈ C_ann
    · exfalso
      apply hNoBdryCann (insert v₀ e₁) hf₁
      intro x hx
      rw [he₁_eq] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hv₀_mem
      · exact hz₁
      · exact hz₂
    · exact hMixed z₂ z₁ (by rw [Finset.pair_comm, he₁_eq]) hz₂ hz₁
    · exact hMixed z₁ z₂ he₁_eq.symm hz₁ hz₂
    · have hImg : e₁.image ψ = {emb_out ⟨z₁, hz₁⟩, emb_out ⟨z₂, hz₂⟩} := by
        rw [he₁_eq, Finset.image_insert, Finset.image_singleton,
          hψ_out z₁ hz₁, hψ_out z₂ hz₂]
      have hCard2 : (e₁.image ψ).card = 2 := by
        rw [hImg]
        exact Finset.card_pair (fun hEq => hz₁₂ (congrArg Subtype.val (hemb_inj hEq)))
      have hv_not : v ∉ e₁.image ψ := by
        rw [hImg]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hemb_ne_vMap ⟨z₁, hz₁⟩ u h.symm,
          fun h => hemb_ne_vMap ⟨z₂, hz₂⟩ u h.symm⟩
      refine (hZhLinkBdryIff K' v (e₁.image ψ)).mpr ⟨hCard2, hv_not, ?_⟩
      rw [hBdryIff]
      right; left
      refine ⟨z₁, z₂, hz₁, hz₂, a, u, hz₁₂, ?_, hu_eq_a, ?_⟩
      · have hSetEq : ({z₁, z₂, vAnn a} : Finset (Fin K₁.n)) = insert v₀ e₁ := by
          rw [he₁_eq, hv₀_def]
          ext q
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> rintro (rfl | rfl | rfl) <;> simp
        rwa [hSetEq]
      · rw [hImg, hv_def]
        ext q
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> rintro (rfl | rfl | rfl) <;> simp

  
  have hSub_bwd :
      surf2BdryEdges K'.n lkTris ⊆ (surf2BdryEdges K₁.n lkK₁).image (fun e₁ => e₁.image ψ) := by
    intro e' he'
    obtain ⟨he'_card, hv_not, hf'⟩ := (hZhLinkBdryIff K' v e').mp he'
    have hStrip_v : ∀ {s : Finset (Fin K'.n)}, v ∉ s → insert v e' = insert v s → e' = s := by
      intro s hvs h_ins
      have h1 := congrArg (fun q => q.erase v) h_ins
      rwa [Finset.erase_insert hv_not, Finset.erase_insert hvs] at h1
    have hv_mem_ins : v ∈ insert v e' := Finset.mem_insert_self v e'
    rcases (hBdryIff (insert v e')).mp hf' with
      ⟨f₁, hf_disj, _, h_eq⟩ |
      ⟨w₀, w₁, hw₀, hw₁, a', u', hw₀₁, hf₁, hu'_eq, h_eq⟩ |
      ⟨w, hw, a', b', k, hk, hab'_lt, hf₁, h_eq⟩
    · rw [h_eq] at hv_mem_ins
      obtain ⟨y, _, hy_eq⟩ := Finset.mem_image.mp hv_mem_ins
      exact absurd hy_eq (hemb_ne_vMap ⟨y.1, hf_disj y.1 y.2⟩ u)
    · have hv_in := hv_mem_ins
      rw [h_eq] at hv_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
      have hu_eq : u = u' := by
        rcases hv_in with h | h | h
        · exact absurd h.symm (hemb_ne_vMap ⟨w₀, hw₀⟩ u)
        · exact absurd h.symm (hemb_ne_vMap ⟨w₁, hw₁⟩ u)
        · exact hvMap_inj h
      subst hu_eq
      have ha_eq : a = a' := hSingle_inj (hu_eq_a.symm.trans hu'_eq)
      subst ha_eq
      have hv_not_s : v ∉ ({emb_out ⟨w₀, hw₀⟩, emb_out ⟨w₁, hw₁⟩} : Finset (Fin K'.n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hemb_ne_vMap ⟨w₀, hw₀⟩ u h.symm,
          fun h => hemb_ne_vMap ⟨w₁, hw₁⟩ u h.symm⟩
      have he'_eq : e' = {emb_out ⟨w₀, hw₀⟩, emb_out ⟨w₁, hw₁⟩} := by
        apply hStrip_v hv_not_s
        rw [h_eq, ← hv_def]
        ext q
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> rintro (rfl | rfl | rfl) <;> simp
      let e₁ : Finset (Fin K₁.n) := {w₀, w₁}
      have he₁_bdry : e₁ ∈ surf2BdryEdges K₁.n lkK₁ := by
        refine (hZhLinkBdryIff K₁ v₀ e₁).mpr ⟨Finset.card_pair hw₀₁, ?_, ?_⟩
        · simp only [e₁, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hw₀ (h ▸ hv₀_mem), fun h => hw₁ (h ▸ hv₀_mem)⟩
        · have hSetEq : insert v₀ e₁ = {w₀, w₁, vAnn a} := by
            dsimp only [e₁]
            rw [hv₀_def]
            ext q
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> rintro (rfl | rfl | rfl) <;> simp
          rwa [hSetEq]
      refine Finset.mem_image.mpr ⟨e₁, he₁_bdry, ?_⟩
      rw [he'_eq]
      dsimp only [e₁]
      rw [Finset.image_insert, Finset.image_singleton, hψ_out w₀ hw₀, hψ_out w₁ hw₁]
    · let ch' := cut2epzChCan tris_ann tris₂ ι_surf a' b'
      have hPos : 0 < (K₁.tets.filter
          (fun t => decide (({w, vAnn a', vAnn b'} : Finset (Fin K₁.n)) ⊆ zhTetFinset t))).length := by
        have hL := hf₁.2
        omega
      obtain ⟨t₁, ht₁_filt⟩ := List.exists_mem_of_length_pos hPos
      obtain ⟨ht₁, hf₁_t₁_dec⟩ := List.mem_filter.mp ht₁_filt
      have hf₁_t₁ := of_decide_eq_true hf₁_t₁_dec
      have hPair_t₁ : ({vAnn a', vAnn b'} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ := by
        intro x hx
        exact hf₁_t₁ (Finset.mem_insert_of_mem hx)
      have h_dir' := hEdge a' b' (ne_of_lt hab'_lt) ⟨t₁, ht₁, hPair_t₁⟩
      obtain ⟨h2', hNodup', h0'_eq, hL'_eq, _, _⟩ := hChUnfold a' b' h_dir'
      have hv_in := hv_mem_ins
      rw [h_eq] at hv_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
      have hu_k : u = ch'[k]'(Nat.lt_of_succ_lt hk) ∨ u = ch'[k + 1]'hk := by
        rcases hv_in with h | h | h
        · exact absurd h.symm (hemb_ne_vMap ⟨w, hw⟩ u)
        · exact Or.inl (hvMap_inj h)
        · exact Or.inr (hvMap_inj h)
      have hu_mem : u ∈ ch' := by
        rcases hu_k with h | h <;> rw [h] <;> exact List.getElem_mem _
      have hCarr := hChMem a' b' u hu_mem
      rw [hu_eq_a] at hCarr
      have ha_mem := hSingle_mem_of_carrier hCarr
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
      rcases ha_mem with ha_eq | hb_eq
      · subst ha_eq
        have h0' : 0 < ch'.length := Nat.lt_of_lt_of_le (by decide : 0 < 2) h2'
        have h1' : 1 < ch'.length := Nat.lt_of_lt_of_le (by decide : 1 < 2) h2'
        have hch'0 : ch'[0]'h0' = u := (hRef.2.2.2.1 a).unique (h0'_eq h0') hu_eq_a
        have hk_zero : k = 0 := by
          rcases hu_k with h | h
          · exact ((List.Nodup.getElem_inj_iff hNodup').mp (hch'0.trans h)).symm
          · exfalso
            have h0k1 : 0 = k + 1 := (List.Nodup.getElem_inj_iff hNodup').mp (hch'0.trans h)
            omega
        have hch'1_ne : ch'[1]'h1' ≠ u := by
          intro hEq
          have h10 : (1 : ℕ) = 0 := (List.Nodup.getElem_inj_iff hNodup').mp (hEq.trans hch'0.symm)
          omega
        have hv_not_s : v ∉ ({emb_out ⟨w, hw⟩, vMap (ch'[1]'h1')} : Finset (Fin K'.n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hemb_ne_vMap ⟨w, hw⟩ u h.symm,
            fun h => hch'1_ne (hvMap_inj h.symm)⟩
        have he'_eq : e' = {emb_out ⟨w, hw⟩, vMap (ch'[1]'h1')} := by
          apply hStrip_v hv_not_s
          rw [h_eq]
          change ({emb_out ⟨w, hw⟩, vMap (ch'[k]'(Nat.lt_of_succ_lt hk)),
              vMap (ch'[k + 1]'hk)} : Finset (Fin K'.n)) =
            insert v {emb_out ⟨w, hw⟩, vMap (ch'[1]'h1')}
          rw [hget_idx ch' hk_zero (Nat.lt_of_succ_lt hk) h0',
            hget_idx ch' (by omega : k + 1 = 1) hk h1', hch'0, ← hv_def]
          ext q
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> rintro (rfl | rfl | rfl) <;> simp
        let e₁ : Finset (Fin K₁.n) := {w, vAnn b'}
        have he₁_bdry : e₁ ∈ surf2BdryEdges K₁.n lkK₁ := by
          refine (hZhLinkBdryIff K₁ v₀ e₁).mpr ⟨Finset.card_pair
            (fun hEq => hw (hEq ▸ hvAnn_mem b')), ?_, ?_⟩
          · simp only [e₁, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hw (h ▸ hv₀_mem),
              fun h => (ne_of_lt hab'_lt) (hvAnn_inj (hv₀_def ▸ h))⟩
          · have hSetEq : insert v₀ e₁ = {w, vAnn a, vAnn b'} := by
              dsimp only [e₁]
              rw [hv₀_def]
              ext q
              simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor <;> rintro (rfl | rfl | rfl) <;> simp
            rwa [hSetEq]
        refine Finset.mem_image.mpr ⟨e₁, he₁_bdry, ?_⟩
        rw [he'_eq]
        dsimp only [e₁]
        have h1_b' : 1 < (cut2epzChCan tris_ann tris₂ ι_surf a
            (C_ann.equivFin ⟨vAnn b', hvAnn_mem b'⟩)).length := by
          rw [hequiv_vAnn b']
          exact h1'
        rw [Finset.image_insert, Finset.image_singleton,
          hψ_out w hw, hψ_in (vAnn b') (hvAnn_mem b') h1_b']
        have hEqGet : (cut2epzChCan tris_ann tris₂ ι_surf a
            (C_ann.equivFin ⟨vAnn b', hvAnn_mem b'⟩))[1]'h1_b' = ch'[1]'h1' :=
          hget_congr (by rw [hequiv_vAnn b']) 1 h1_b' h1'
        rw [hEqGet]
      · subst hb_eq
        have hk' : k + 1 < ch'.length := hk
        have hL' : ch'.length - 1 < ch'.length :=
          Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) h2') Nat.zero_lt_one
        have hch'L : ch'[ch'.length - 1]'hL' = u := (hRef.2.2.2.1 a).unique (hL'_eq hL') hu_eq_a
        have hk1_eq : k + 1 = ch'.length - 1 := by
          rcases hu_k with h | h
          · exfalso
            have hkL : k = ch'.length - 1 :=
              (List.Nodup.getElem_inj_iff hNodup').mp (h.symm.trans hch'L.symm)
            omega
          · exact (List.Nodup.getElem_inj_iff hNodup').mp (h.symm.trans hch'L.symm)
        have hch'k_ne : ch'[k]'(Nat.lt_of_succ_lt hk) ≠ u := by
          intro hEq
          have hkL : k = ch'.length - 1 :=
            (List.Nodup.getElem_inj_iff hNodup').mp (hEq.trans hch'L.symm)
          omega
        let ch_fwd := cut2epzChCan tris_ann tris₂ ι_surf a a'
        obtain ⟨h2_fwd, _, _, _, _, _⟩ := hChUnfold a a' h_dir'.symm
        have h1_fwd : 1 < ch_fwd.length := Nat.lt_of_lt_of_le (by decide : 1 < 2) h2_fwd
        have hch'_rev : ch' = ch_fwd.reverse := hChRev a a' h_dir'.symm
        have hlen_eq : ch'.length = ch_fwd.length := by
          rw [hch'_rev, List.length_reverse]
        have hch'k_eq : ch'[k]'(Nat.lt_of_succ_lt hk) = ch_fwd[1]'h1_fwd := by
          have hk_lt_rev : k < ch_fwd.reverse.length := by
            rw [List.length_reverse]; exact hlen_eq ▸ Nat.lt_of_succ_lt hk
          rw [hget_congr hch'_rev k (Nat.lt_of_succ_lt hk) hk_lt_rev, List.getElem_reverse]
          exact hget_idx ch_fwd (by omega) _ h1_fwd
        have hfwd1_ne : ch_fwd[1]'h1_fwd ≠ u := by
          rw [← hch'k_eq]; exact hch'k_ne
        have hv_not_s : v ∉ ({emb_out ⟨w, hw⟩, vMap (ch_fwd[1]'h1_fwd)} : Finset (Fin K'.n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hemb_ne_vMap ⟨w, hw⟩ u h.symm,
            fun h => hfwd1_ne (hvMap_inj h.symm)⟩
        have he'_eq : e' = {emb_out ⟨w, hw⟩, vMap (ch_fwd[1]'h1_fwd)} := by
          apply hStrip_v hv_not_s
          rw [h_eq]
          change ({emb_out ⟨w, hw⟩, vMap (ch'[k]'(Nat.lt_of_succ_lt hk)),
              vMap (ch'[k + 1]'hk)} : Finset (Fin K'.n)) =
            insert v {emb_out ⟨w, hw⟩, vMap (ch_fwd[1]'h1_fwd)}
          rw [hch'k_eq, hget_idx ch' hk1_eq hk hL', hch'L, ← hv_def]
          ext q
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> rintro (rfl | rfl | rfl) <;> simp
        let e₁ : Finset (Fin K₁.n) := {w, vAnn a'}
        have he₁_bdry : e₁ ∈ surf2BdryEdges K₁.n lkK₁ := by
          refine (hZhLinkBdryIff K₁ v₀ e₁).mpr ⟨Finset.card_pair
            (fun hEq => hw (hEq ▸ hvAnn_mem a')), ?_, ?_⟩
          · simp only [e₁, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hw (h ▸ hv₀_mem),
              fun h => (ne_of_gt hab'_lt) (hvAnn_inj (hv₀_def ▸ h))⟩
          · have hSetEq : insert v₀ e₁ = {w, vAnn a', vAnn a} := by
              dsimp only [e₁]
              rw [hv₀_def]
              ext q
              simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor <;> rintro (rfl | rfl | rfl) <;> simp
            rwa [hSetEq]
        refine Finset.mem_image.mpr ⟨e₁, he₁_bdry, ?_⟩
        rw [he'_eq]
        dsimp only [e₁]
        have h1_a' : 1 < (cut2epzChCan tris_ann tris₂ ι_surf a
            (C_ann.equivFin ⟨vAnn a', hvAnn_mem a'⟩)).length := by
          rw [hequiv_vAnn a']
          exact h1_fwd
        rw [Finset.image_insert, Finset.image_singleton,
          hψ_out w hw, hψ_in (vAnn a') (hvAnn_mem a') h1_a']
        have hEqGet : (cut2epzChCan tris_ann tris₂ ι_surf a
            (C_ann.equivFin ⟨vAnn a', hvAnn_mem a'⟩))[1]'h1_a' = ch_fwd[1]'h1_fwd :=
          hget_congr (by rw [hequiv_vAnn a']) 1 h1_a' h1_fwd
        rw [hEqGet]

  
  have hImg_eq :
      (surf2BdryEdges K₁.n lkK₁).image (fun e₁ => e₁.image ψ) = surf2BdryEdges K'.n lkTris :=
    Finset.Subset.antisymm hSub_fwd hSub_bwd
  constructor
  · have hInjOn_edge :
        Set.InjOn (fun e₁ : Finset (Fin K₁.n) => e₁.image ψ) (surf2BdryEdges K₁.n lkK₁) := by
      intro e₁ he₁ e₂ he₂ hEqImg
      have hEqImg' : e₁.image ψ = e₂.image ψ := hEqImg
      ext x
      constructor
      · intro hx
        have hψx : ψ x ∈ e₂.image ψ := by
          rw [← hEqImg']
          exact Finset.mem_image_of_mem ψ hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hψx
        have hx_eq_y : y = x :=
          hInjOn_ψ (hBdryEdgeSubVerts e₂ he₂ y hy) (hBdryEdgeSubVerts e₁ he₁ x hx) hyx
        rwa [← hx_eq_y]
      · intro hx
        have hψx : ψ x ∈ e₁.image ψ := by
          rw [hEqImg']
          exact Finset.mem_image_of_mem ψ hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hψx
        have hx_eq_y : y = x :=
          hInjOn_ψ (hBdryEdgeSubVerts e₁ he₁ y hy) (hBdryEdgeSubVerts e₂ he₂ x hx) hyx
        rwa [← hx_eq_y]
    rw [← hImg_eq, Finset.card_image_of_injOn hInjOn_edge]
  · rintro q₁ ⟨e'₁, he'₁, hq₁⟩ q₂ ⟨e'₂, he'₂, hq₂⟩
    rw [← hImg_eq] at he'₁ he'₂
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp he'₁
    obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp he'₂
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hq₁
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hq₂
    have hWalk₀ : Relation.ReflTransGen
        (fun x y => ∃ e ∈ surf2BdryEdges K₁.n lkK₁, x ∈ e ∧ y ∈ e) x₁ x₂ :=
      hDisk₀.2.2.2.2.2.2.2.1 x₁ ⟨e₁, he₁, hx₁⟩ x₂ ⟨e₂, he₂, hx₂⟩
    refine Relation.ReflTransGen.lift ψ (fun x y hxy => ?_) x₁ x₂ hWalk₀
    obtain ⟨e₀, he₀, hx, hy⟩ := hxy
    refine ⟨e₀.image ψ, ?_, Finset.mem_image_of_mem ψ hx, Finset.mem_image_of_mem ψ hy⟩
    rw [← hImg_eq]
    exact Finset.mem_image_of_mem _ he₀


theorem cut2epzl_ann_bdry_vert_links : ∀ (W₁₁ M₁_ext K₁ : ZHCombMan3)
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
       ∀ u : Fin N₂, (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
         let v : Fin K'.n := fc1tpzVMap C_ann N₂ u
         let lkTris := (K'.tets.filter (fun t' => decide (v ∈ zhTetFinset t'))).map
           (fun t' => zhTetFinset t' \ {v})
         IsSimpleGraphConn (surf2Verts K'.n lkTris) lkTris ∧
         (∀ q₁ : Fin K'.n, (∃ e ∈ surf2BdryEdges K'.n lkTris, q₁ ∈ e) →
           ∀ q₂ : Fin K'.n, (∃ e ∈ surf2BdryEdges K'.n lkTris, q₂ ∈ e) →
             Relation.ReflTransGen
               (fun a b => ∃ e ∈ surf2BdryEdges K'.n lkTris, a ∈ e ∧ b ∈ e) q₁ q₂) ∧
         lkTris.length + (surf2BdryEdges K'.n lkTris).card + 2 =
           2 * (surf2Verts K'.n lkTris).card) :=
by
  have hDiskId : ∀ (N : ℕ) (tris : List (Finset (Fin N))),
      IsCombDisk2 N tris →
      tris.length + (surf2BdryEdges N tris).card + 2 = 2 * (surf2Verts N tris).card := by
    rintro N tris ⟨_, hNodup, hCard3, hMult, _, _, _, _, hEuler⟩
    let S_inc : ℕ :=
      ∑ g ∈ tris.toFinset, ∑ e ∈ surf2Edges N tris, (if e ⊆ g then (1 : ℕ) else 0)
    have hRow : S_inc = 3 * tris.length := by
      dsimp only [S_inc]
      have hEach : ∀ g ∈ tris.toFinset,
          (∑ e ∈ surf2Edges N tris, (if e ⊆ g then (1 : ℕ) else 0)) = 3 := by
        intro g hg_tf
        have hg_mem : g ∈ tris := List.mem_toFinset.mp hg_tf
        rw [Finset.sum_boole]
        norm_cast
        have hFiltEq : (surf2Edges N tris).filter (fun e => e ⊆ g) = g.powersetCard 2 := by
          ext e
          simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨he2, _⟩, heg⟩
            exact ⟨heg, he2⟩
          · rintro ⟨heg, he2⟩
            exact ⟨⟨he2, g, hg_mem, heg⟩, heg⟩
        rw [hFiltEq, Finset.card_powersetCard, hCard3 g hg_mem]
        rfl
      rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul,
        List.toFinset_card_of_nodup hNodup, mul_comm]
    have hCol : S_inc + (surf2BdryEdges N tris).card = 2 * (surf2Edges N tris).card := by
      have hSwap : S_inc = ∑ e ∈ surf2Edges N tris,
          (tris.filter (fun g => decide (e ⊆ g))).length := by
        dsimp only [S_inc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_boole]
        norm_cast
        have hFiltEq : tris.toFinset.filter (fun g => e ⊆ g) =
            (tris.filter (fun g => decide (e ⊆ g))).toFinset := by
          ext g
          simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        rw [hFiltEq, List.toFinset_card_of_nodup (hNodup.filter _)]
      have hBdrySum : (surf2BdryEdges N tris).card =
          ∑ e ∈ surf2Edges N tris,
            (if (tris.filter (fun g => decide (e ⊆ g))).length = 1 then (1 : ℕ) else 0) := by
        rw [Finset.sum_boole]
        rfl
      rw [hSwap, hBdrySum, ← Finset.sum_add_distrib]
      have hTwo : ∀ e ∈ surf2Edges N tris,
          (tris.filter (fun g => decide (e ⊆ g))).length +
            (if (tris.filter (fun g => decide (e ⊆ g))).length = 1 then 1 else 0) = 2 := by
        intro e he
        rcases hMult e he with h1 | h2
        · simp [h1]
        · simp [h2]
      rw [Finset.sum_congr rfl hTwo, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hBipConn : ∀ (n : ℕ) (lkTris : List (Finset (Fin n))) (C : Finset (Fin n)),
      1 ≤ (surf2Verts n lkTris ∩ C).card →
      (∀ q₁ ∈ surf2Verts n lkTris ∩ C, ∀ q₂ ∈ surf2Verts n lkTris ∩ C,
        Relation.ReflTransGen (fun x y => ∃ g ∈ lkTris, x ∈ g ∧ y ∈ g) q₁ q₂) →
      (∀ q ∈ surf2Verts n lkTris \ C, ∃ q' ∈ surf2Verts n lkTris ∩ C,
        Relation.ReflTransGen (fun x y => ∃ g ∈ lkTris, x ∈ g ∧ y ∈ g) q q') →
      IsSimpleGraphConn (surf2Verts n lkTris) lkTris ∧
      (surf2Verts n lkTris).card =
        (surf2Verts n lkTris \ C).card + (surf2Verts n lkTris ∩ C).card := by
    intro n lkTris C hPos hCore hCap
    let V := surf2Verts n lkTris
    let R : Fin n → Fin n → Prop := fun x y => ∃ g ∈ lkTris, x ∈ g ∧ y ∈ g
    have hCard : V.card = (V \ C).card + (V ∩ C).card :=
      (Finset.card_sdiff_add_card_inter V C).symm
    have hPos' : 0 < (V ∩ C).card := by
      dsimp only [V]
      omega
    have hNe : V.Nonempty := by
      obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp hPos'
      exact ⟨q₀, (Finset.mem_inter.mp hq₀).1⟩
    have hSymm : ∀ {a b : Fin n}, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
      intro a b hab
      induction hab using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | @head x y hxy _ ih =>
        rcases hxy with ⟨g, hg, hx, hy⟩
        exact Relation.ReflTransGen.tail ih ⟨g, hg, hy, hx⟩
    have hAnchor : ∀ q ∈ V, ∃ q' ∈ V ∩ C, Relation.ReflTransGen R q q' := by
      intro q hq
      by_cases hqC : q ∈ C
      · exact ⟨q, Finset.mem_inter.mpr ⟨hq, hqC⟩, Relation.ReflTransGen.refl⟩
      · exact hCap q (Finset.mem_sdiff.mpr ⟨hq, hqC⟩)
    refine ⟨⟨hNe, ?_⟩, hCard⟩
    intro q₁ hq₁ q₂ hq₂
    obtain ⟨q'₁, hq'₁, hp₁⟩ := hAnchor q₁ hq₁
    obtain ⟨q'₂, hq'₂, hp₂⟩ := hAnchor q₂ hq₂
    exact Relation.ReflTransGen.trans hp₁
      (Relation.ReflTransGen.trans (hCore q'₁ hq'₁ q'₂ hq'₂) (hSymm hp₂))
  intro W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
    g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
    C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
    N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
    hPrep hRef hPatch hCarr hBase
    K' u hu v lkTris
  let C'₂ : Finset (Fin K'.n) := Finset.univ.image (fc1tpzVMap C_ann N₂)
  let F₁_std := tris_ann.map dTriFinset
  let F₂_std := tris₂.map dTriFinset
  let d₂ := (F₂_std.filter (fun f => decide (u ∈ f))).length
  obtain ⟨⟨hd₂, hEqCard, hEqConn⟩, hDich⟩ :=
    cut2epzlb_equator_and_supp_dichotomy
      W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
      g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
      C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
      N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
      hPrep hRef hPatch hCarr u hu
  have hEqCard' : (surf2Verts K'.n lkTris ∩ C'₂).card = d₂ + 1 := hEqCard
  have hEqPos : 1 ≤ (surf2Verts K'.n lkTris ∩ C'₂).card := by omega
  rcases hDich with ⟨a, ha_bdry, hu_eq_a⟩ |
    ⟨a, b, hab_lt, hab_bdry, hab_dir, ha_pos, hb_pos, hu_carr⟩
  · obtain ⟨hDisk₀, hd₁_le, h2d₁_le, hOutCard, hReach, hLen⟩ :=
      cut2epzlb_corner_vol_and_reach
        W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
        g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
        C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
        N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
        hPrep hRef hPatch hCarr hBase u a hu ha_bdry hu_eq_a
    obtain ⟨hBdryCard, hBdryWalk⟩ :=
      cut2epzlb_corner_bdry_psi_bij
        W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
        g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
        C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
        N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
        hPrep hRef hPatch hBase u a hu hu_eq_a
    let v₀ : Fin K₁.n := (C_ann.equivFin.symm a).1
    let d₁ := (F₁_std.filter (fun f => decide (a ∈ f))).length
    let lkK₁ := (K₁.tets.filter (fun t₁ => decide (v₀ ∈ zhTetFinset t₁))).map
      (fun t₁ => zhTetFinset t₁ \ {v₀})
    have hDisk₀' : IsCombDisk2 K₁.n lkK₁ := hDisk₀
    have hd₁_le' : d₁ + 1 ≤ (surf2Verts K₁.n lkK₁).card := hd₁_le
    have h2d₁_le' : 2 * d₁ ≤ lkK₁.length := h2d₁_le
    have hOutCard' : (surf2Verts K'.n lkTris \ C'₂).card =
        (surf2Verts K₁.n lkK₁).card - (d₁ + 1) := hOutCard
    have hLen' : lkTris.length = (lkK₁.length - 2 * d₁) + 2 * d₂ := hLen
    have hBdryCard' : (surf2BdryEdges K'.n lkTris).card =
        (surf2BdryEdges K₁.n lkK₁).card := hBdryCard
    have hEuler₀ : lkK₁.length + (surf2BdryEdges K₁.n lkK₁).card + 2 =
        2 * (surf2Verts K₁.n lkK₁).card :=
      hDiskId K₁.n lkK₁ hDisk₀'
    obtain ⟨hConn, hVCard⟩ := hBipConn K'.n lkTris C'₂ hEqPos hEqConn hReach
    refine ⟨hConn, hBdryWalk, ?_⟩
    omega
  · obtain ⟨hmE_ge2, hOutCard, hReach, hLen, hBdryCard, hBdryWalk⟩ :=
      cut2epzlb_chain_int_stratum
        W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
        g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
        C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
        N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
        hPrep hRef hPatch hCarr hBase u a b hab_lt hab_bdry hab_dir ha_pos hb_pos hu_carr
    let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
    let m_E := (K₁.tets.filter (fun t₁ =>
      decide (({vAnn a, vAnn b} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁))).length
    have hmE_ge2' : 2 ≤ m_E := hmE_ge2
    have hOutCard' : (surf2Verts K'.n lkTris \ C'₂).card = m_E := hOutCard
    have hLen' : lkTris.length = 2 * d₂ + 2 * (m_E - 2) := hLen
    have hBdryCard' : (surf2BdryEdges K'.n lkTris).card = 4 := hBdryCard
    obtain ⟨hConn, hVCard⟩ := hBipConn K'.n lkTris C'₂ hEqPos hEqConn hReach
    refine ⟨hConn, hBdryWalk, ?_⟩
    omega


theorem cut2epz_interior_and_bdry_links_comb_man3 : (∀ (K : ZHCombMan3),
      IsFC1CombMan3 K →
      ∀ t ∈ K.tets, ∀ s : Finset (Fin K.n), s ⊆ zhTetFinset t → s.Nonempty →
        (∀ v ∈ s, ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f) →
        s.card ≤ 3 ∧ ∃ f_b : Finset (Fin K.n), K.isBdryFace f_b ∧ s ⊆ f_b) →
    ∀ (W₁₁ M₁_ext K₁ : ZHCombMan3)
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
      IsFC1CombMan3 (cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf) :=
by
  intro hFull W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
    g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
    C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
    N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
    hPrep hRef hPatch hCarr hBase
  let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
  have ⟨hTets_ne, hNodup_tets, hCard4, hVert_tet, hFace_mult, hOri_faces,
      _, _, _, hBdry_vMap⟩ := hBase
  have hEdgeConn := cut2epzl_all_edge_links_conn
    W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
    g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
    C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
    N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund hPrep hRef hPatch hCarr hBase
  have hFullBdry := cut2epzl_bdry_closed_star_fullness hFull
    W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
    g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
    C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
    N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund hPrep hRef hCarr hBase
  have hTets_raw_nodup : K'.tets.Nodup := List.Nodup.of_map zhTetFinset hNodup_tets
  have hTets_inj : ∀ t₁ ∈ K'.tets, ∀ t₂ ∈ K'.tets, zhTetFinset t₁ = zhTetFinset t₂ → t₁ = t₂ :=
    (List.nodup_map_iff_inj_on hTets_raw_nodup).mp hNodup_tets
  have hRed : ∀ v : Fin K'.n,
      let lkTris := (K'.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
        (fun t => zhTetFinset t \ {v})
      ((IsSimpleGraphConn (surf2Verts K'.n lkTris) lkTris ∧
        lkTris.length + 4 = 2 * (surf2Verts K'.n lkTris).card) →
        (∀ f : Finset (Fin K'.n), K'.isBdryFace f → v ∉ f) →
        IsClosedCombSurf2 K'.n lkTris ∧
        IsSimpleGraphConn (surf2Verts K'.n lkTris) lkTris ∧
        ((surf2Verts K'.n lkTris).card : ℤ) - ((surf2Edges K'.n lkTris).card : ℤ) +
          (lkTris.length : ℤ) = 2) ∧
      ((IsSimpleGraphConn (surf2Verts K'.n lkTris) lkTris ∧
        (∀ q₁ : Fin K'.n, (∃ e ∈ surf2BdryEdges K'.n lkTris, q₁ ∈ e) →
          ∀ q₂ : Fin K'.n, (∃ e ∈ surf2BdryEdges K'.n lkTris, q₂ ∈ e) →
            Relation.ReflTransGen
              (fun a b => ∃ e ∈ surf2BdryEdges K'.n lkTris, a ∈ e ∧ b ∈ e) q₁ q₂) ∧
        lkTris.length + (surf2BdryEdges K'.n lkTris).card + 2 =
          2 * (surf2Verts K'.n lkTris).card) →
        (∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ v ∈ f) →
        IsCombDisk2 K'.n lkTris ∧
        (∀ e : Finset (Fin K'.n),
          e ∈ surf2BdryEdges K'.n lkTris ↔ (e.card = 2 ∧ v ∉ e ∧ K'.isBdryFace (insert v e))) ∧
        K'.closedStar v ∩ K'.bdryCarrier =
          {w : Fin K'.n → ℝ | ∃ f : Finset (Fin K'.n),
            K'.isBdryFace f ∧ v ∈ f ∧ w ∈ zhSimplexCarrier K'.n f}) := by
    intro v lkTris
    have hlk_ne : lkTris ≠ [] := by
      obtain ⟨t₀', ht₀', hv₀'⟩ := hVert_tet v
      refine List.ne_nil_of_mem (a := zhTetFinset t₀' \ {v}) ?_
      exact List.mem_map.mpr ⟨t₀', List.mem_filter.mpr ⟨ht₀', decide_eq_true hv₀'⟩, rfl⟩
    have hlk_nodup : lkTris.Nodup := by
      refine List.Nodup.map_on ?_ (hTets_raw_nodup.filter _)
      intro t₁ ht₁ t₂ ht₂ hEq
      rcases List.mem_filter.mp ht₁ with ⟨ht₁_mem, hv₁_b⟩
      rcases List.mem_filter.mp ht₂ with ⟨ht₂_mem, hv₂_b⟩
      have hv₁ : ({v} : Finset (Fin K'.n)) ⊆ zhTetFinset t₁ :=
        Finset.singleton_subset_iff.mpr (of_decide_eq_true hv₁_b)
      have hv₂ : ({v} : Finset (Fin K'.n)) ⊆ zhTetFinset t₂ :=
        Finset.singleton_subset_iff.mpr (of_decide_eq_true hv₂_b)
      have hSetEq : zhTetFinset t₁ = zhTetFinset t₂ := by
        calc zhTetFinset t₁ = zhTetFinset t₁ \ {v} ∪ {v} := (Finset.sdiff_union_of_subset hv₁).symm
          _ = zhTetFinset t₂ \ {v} ∪ {v} := by rw [hEq]
          _ = zhTetFinset t₂ := Finset.sdiff_union_of_subset hv₂
      exact hTets_inj t₁ ht₁_mem t₂ ht₂_mem hSetEq
    have hlk_mem_props : ∀ g ∈ lkTris,
        g.card = 3 ∧ v ∉ g ∧ ∃ t ∈ K'.tets, v ∈ zhTetFinset t ∧ g = zhTetFinset t \ {v} := by
      intro g hg
      rcases List.mem_map.mp hg with ⟨t, ht_filt, rfl⟩
      rcases List.mem_filter.mp ht_filt with ⟨ht_mem, hv_b⟩
      have hv : v ∈ zhTetFinset t := of_decide_eq_true hv_b
      have hcard : (zhTetFinset t \ {v}).card = 3 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hv),
          hCard4 t ht_mem, Finset.card_singleton]
      have hnot : v ∉ zhTetFinset t \ {v} := by
        simp only [Finset.mem_sdiff, Finset.mem_singleton, not_true_eq_false, and_false,
          not_false_eq_true]
      exact ⟨hcard, hnot, t, ht_mem, hv, rfl⟩
    have hlk_card3 : ∀ g ∈ lkTris, g.card = 3 := fun g hg => (hlk_mem_props g hg).1
    have hMult_eq : ∀ e : Finset (Fin K'.n), v ∉ e →
        (lkTris.filter (fun g => decide (e ⊆ g))).length =
          (K'.tets.filter (fun t => decide (insert v e ⊆ zhTetFinset t))).length := by
      intro e hv_not
      dsimp only [lkTris]
      rw [List.filter_map, List.length_map, List.filter_filter]
      congr 1
      refine List.filter_congr fun t _ => ?_
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨he_sub, hv_in⟩
        exact Finset.insert_subset_iff.mpr ⟨hv_in, fun x hx => (Finset.mem_sdiff.mp (he_sub hx)).1⟩
      · intro hins
        rcases Finset.insert_subset_iff.mp hins with ⟨hv_in, he_sub⟩
        refine ⟨fun x hx => Finset.mem_sdiff.mpr ⟨he_sub hx, ?_⟩, hv_in⟩
        rw [Finset.mem_singleton]
        rintro rfl
        exact hv_not hx
    have hEdge_mult : ∀ e ∈ surf2Edges K'.n lkTris,
        (lkTris.filter (fun g => decide (e ⊆ g))).length = 1 ∨
        (lkTris.filter (fun g => decide (e ⊆ g))).length = 2 := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨_, he_card, g, hg_mem, he_sub⟩
      obtain ⟨_, hv_not_g, t, ht_mem, hv_t, rfl⟩ := hlk_mem_props g hg_mem
      have hv_not_e : v ∉ e := fun hve => hv_not_g (he_sub hve)
      rw [hMult_eq e hv_not_e]
      have hcard_ins : (insert v e).card = 3 := by
        rw [Finset.card_insert_of_notMem hv_not_e, he_card]
      have hsub_t : insert v e ⊆ zhTetFinset t :=
        Finset.insert_subset_iff.mpr ⟨hv_t, fun x hx => (Finset.mem_sdiff.mp (he_sub hx)).1⟩
      exact hFace_mult (insert v e) hcard_ins ⟨t, ht_mem, hsub_t⟩
    have hBdryEdges_iff : ∀ e : Finset (Fin K'.n),
        e ∈ surf2BdryEdges K'.n lkTris ↔ (e.card = 2 ∧ v ∉ e ∧ K'.isBdryFace (insert v e)) := by
      intro e
      constructor
      · intro he
        rcases Finset.mem_filter.mp he with ⟨he_edge, hlen1⟩
        rcases Finset.mem_filter.mp he_edge with ⟨_, he_card, g, hg_mem, he_sub⟩
        have hv_not_e : v ∉ e := fun hve => (hlk_mem_props g hg_mem).2.1 (he_sub hve)
        have hcard_ins : (insert v e).card = 3 := by
          rw [Finset.card_insert_of_notMem hv_not_e, he_card]
        rw [hMult_eq e hv_not_e] at hlen1
        exact ⟨he_card, hv_not_e, hcard_ins, hlen1⟩
      · rintro ⟨he_card, hv_not_e, _, hlen1⟩
        have hlen1' : (lkTris.filter (fun g => decide (e ⊆ g))).length = 1 := by
          rw [hMult_eq e hv_not_e]
          exact hlen1
        have hpos : 0 < (lkTris.filter (fun g => decide (e ⊆ g))).length := by omega
        obtain ⟨g, hg_filt⟩ := List.exists_mem_of_length_pos hpos
        rcases List.mem_filter.mp hg_filt with ⟨hg_mem, he_sub_b⟩
        have he_edge : e ∈ surf2Edges K'.n lkTris :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_card, g, hg_mem, of_decide_eq_true he_sub_b⟩
        exact Finset.mem_filter.mpr ⟨he_edge, hlen1'⟩
    have hDoubleCount :
        3 * lkTris.length + (surf2BdryEdges K'.n lkTris).card =
          2 * (surf2Edges K'.n lkTris).card := by
      let S_inc : ℕ :=
        ∑ g ∈ lkTris.toFinset, ∑ e ∈ surf2Edges K'.n lkTris, (if e ⊆ g then (1 : ℕ) else 0)
      have hRow : S_inc = 3 * lkTris.length := by
        dsimp only [S_inc]
        have hEach : ∀ g ∈ lkTris.toFinset,
            (∑ e ∈ surf2Edges K'.n lkTris, (if e ⊆ g then (1 : ℕ) else 0)) = 3 := by
          intro g hg_tf
          have hg_mem : g ∈ lkTris := List.mem_toFinset.mp hg_tf
          rw [Finset.sum_boole]
          norm_cast
          have hFiltEq : (surf2Edges K'.n lkTris).filter (fun e => e ⊆ g) = g.powersetCard 2 := by
            ext e
            simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_powersetCard]
            constructor
            · rintro ⟨⟨he2, _⟩, heg⟩
              exact ⟨heg, he2⟩
            · rintro ⟨heg, he2⟩
              exact ⟨⟨he2, g, hg_mem, heg⟩, heg⟩
          rw [hFiltEq, Finset.card_powersetCard, hlk_card3 g hg_mem]
          rfl
        rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul,
          List.toFinset_card_of_nodup hlk_nodup, mul_comm]
      have hCol : S_inc + (surf2BdryEdges K'.n lkTris).card = 2 * (surf2Edges K'.n lkTris).card := by
        have hSwap : S_inc = ∑ e ∈ surf2Edges K'.n lkTris,
            (lkTris.filter (fun g => decide (e ⊆ g))).length := by
          dsimp only [S_inc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_boole]
          norm_cast
          have hFiltEq : lkTris.toFinset.filter (fun g => e ⊆ g) =
              (lkTris.filter (fun g => decide (e ⊆ g))).toFinset := by
            ext g
            simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
          rw [hFiltEq, List.toFinset_card_of_nodup (hlk_nodup.filter _)]
        have hBdrySum : (surf2BdryEdges K'.n lkTris).card =
            ∑ e ∈ surf2Edges K'.n lkTris,
              (if (lkTris.filter (fun g => decide (e ⊆ g))).length = 1 then (1 : ℕ) else 0) := by
          rw [Finset.sum_boole]
          rfl
        rw [hSwap, hBdrySum, ← Finset.sum_add_distrib]
        have hTwo : ∀ e ∈ surf2Edges K'.n lkTris,
            (lkTris.filter (fun g => decide (e ⊆ g))).length +
              (if (lkTris.filter (fun g => decide (e ⊆ g))).length = 1 then 1 else 0) = 2 := by
          intro e he
          rcases hEdge_mult e he with h1 | h2
          · simp [h1]
          · simp [h2]
        rw [Finset.sum_congr rfl hTwo, Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    have hSubLinks : ∀ u ∈ surf2Verts K'.n lkTris,
        let lkEdges := (lkTris.filter (fun f => decide (u ∈ f))).map (fun f => f \ {u})
        let lkVerts := Finset.univ.filter (fun z : Fin K'.n => ∃ s ∈ lkEdges, z ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges K'.n lkTris, u ∈ e) →
          (lkVerts.filter (fun z => (lkEdges.filter (fun s => decide (z ∈ s))).length = 1)).card = 2 ∧
          ∀ z ∈ lkVerts,
            (lkEdges.filter (fun s => decide (z ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (z ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges K'.n lkTris, u ∈ e) →
          ∀ z ∈ lkVerts, (lkEdges.filter (fun s => decide (z ∈ s))).length = 2) := by
      intro u hu_vert lkEdges lkVerts
      rcases Finset.mem_filter.mp hu_vert with ⟨_, g₀, hg₀_mem, hu_g₀⟩
      obtain ⟨_, hv_not_g₀, t₀', ht₀'_mem, hv_t₀', rfl⟩ := hlk_mem_props g₀ hg₀_mem
      have hvu_ne : v ≠ u := fun hEq => hv_not_g₀ (hEq ▸ hu_g₀)
      have hvu_sub_t₀' : ({v, u} : Finset (Fin K'.n)) ⊆ zhTetFinset t₀' := by
        intro x hx
        rcases Finset.mem_insert.mp hx with hxv | hxu
        · rw [hxv]; exact hv_t₀'
        · rw [Finset.mem_singleton.mp hxu]
          exact (Finset.mem_sdiff.mp hu_g₀).1
      let lkE := (K'.tets.filter (fun t' =>
        decide (({v, u} : Finset (Fin K'.n)) ⊆ zhTetFinset t'))).map
        (fun t' => zhTetFinset t' \ {v, u})
      have hlkE_eq : lkEdges = lkE := by
        dsimp only [lkEdges, lkTris, lkE]
        rw [List.filter_map, List.map_map, List.filter_filter]
        have hFilt : K'.tets.filter
            (fun a => ((fun f => decide (u ∈ f)) ∘ fun t => zhTetFinset t \ {v}) a &&
              decide (v ∈ zhTetFinset a)) =
            K'.tets.filter (fun t' => decide (({v, u} : Finset (Fin K'.n)) ⊆ zhTetFinset t')) := by
          refine List.filter_congr fun t _ => ?_
          rw [Bool.eq_iff_iff]
          simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨hu_sd, hv_in⟩ x hx
            rcases Finset.mem_insert.mp hx with hxv | hxu
            · rw [hxv]; exact hv_in
            · rw [Finset.mem_singleton.mp hxu]
              exact (Finset.mem_sdiff.mp hu_sd).1
          · intro hsub
            have hv_in : v ∈ zhTetFinset t := hsub (Finset.mem_insert_self v {u})
            have hu_in : u ∈ zhTetFinset t :=
              hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
            refine ⟨Finset.mem_sdiff.mpr ⟨hu_in, ?_⟩, hv_in⟩
            rw [Finset.mem_singleton]
            exact hvu_ne.symm
        rw [hFilt]
        refine List.map_congr_left fun t _ => ?_
        ext x
        simp only [Function.comp_apply, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro ⟨⟨hx1, hxv⟩, hxu⟩
          exact ⟨hx1, fun h => h.elim hxv hxu⟩
        · rintro ⟨hx1, hnot⟩
          exact ⟨⟨hx1, fun hxv => hnot (Or.inl hxv)⟩, fun hxu => hnot (Or.inr hxu)⟩
      have hConn_sub : IsSimpleGraphConn lkVerts lkEdges := by
        dsimp only [lkVerts]
        rw [hlkE_eq]
        exact hEdgeConn v u hvu_ne ⟨t₀', ht₀'_mem, hvu_sub_t₀'⟩
      have hlkE_nodup : lkEdges.Nodup := by
        rw [hlkE_eq]
        refine List.Nodup.map_on ?_ (hTets_raw_nodup.filter _)
        intro t₁ ht₁ t₂ ht₂ hEq
        rcases List.mem_filter.mp ht₁ with ⟨ht₁_mem, hsub₁_b⟩
        rcases List.mem_filter.mp ht₂ with ⟨ht₂_mem, hsub₂_b⟩
        have hsub₁ : ({v, u} : Finset (Fin K'.n)) ⊆ zhTetFinset t₁ := of_decide_eq_true hsub₁_b
        have hsub₂ : ({v, u} : Finset (Fin K'.n)) ⊆ zhTetFinset t₂ := of_decide_eq_true hsub₂_b
        have hSetEq : zhTetFinset t₁ = zhTetFinset t₂ := by
          calc zhTetFinset t₁
              = zhTetFinset t₁ \ {v, u} ∪ {v, u} := (Finset.sdiff_union_of_subset hsub₁).symm
            _ = zhTetFinset t₂ \ {v, u} ∪ {v, u} := by rw [hEq]
            _ = zhTetFinset t₂ := Finset.sdiff_union_of_subset hsub₂
        exact hTets_inj t₁ ht₁_mem t₂ ht₂_mem hSetEq
      have hlkE_props : ∀ s ∈ lkEdges,
          s.card = 2 ∧ v ∉ s ∧ u ∉ s ∧ s ⊆ lkVerts ∧
          ∃ t ∈ K'.tets, ({v, u} : Finset (Fin K'.n)) ⊆ zhTetFinset t ∧
            s = zhTetFinset t \ {v, u} := by
        intro s hs
        have hs' : s ∈ lkE := hlkE_eq ▸ hs
        rcases List.mem_map.mp hs' with ⟨t, ht_filt, rfl⟩
        rcases List.mem_filter.mp ht_filt with ⟨ht_mem, hsub_b⟩
        have hsub : ({v, u} : Finset (Fin K'.n)) ⊆ zhTetFinset t := of_decide_eq_true hsub_b
        have hcard : (zhTetFinset t \ {v, u}).card = 2 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hCard4 t ht_mem,
            Finset.card_pair hvu_ne]
        have hv_not : v ∉ zhTetFinset t \ {v, u} := by
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, true_or,
            not_true_eq_false, and_false, not_false_eq_true]
        have hu_not : u ∉ zhTetFinset t \ {v, u} := by
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, or_true,
            not_true_eq_false, and_false, not_false_eq_true]
        have hsub_V : zhTetFinset t \ {v, u} ⊆ lkVerts :=
          fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ z, zhTetFinset t \ {v, u}, hs, hz⟩
        exact ⟨hcard, hv_not, hu_not, hsub_V, t, ht_mem, hsub, rfl⟩
      have hDeg_eq : ∀ z ∈ lkVerts,
          (z ≠ v ∧ z ≠ u) ∧
          (lkEdges.filter (fun s => decide (z ∈ s))).length =
            (K'.tets.filter (fun t =>
              decide (({v, u, z} : Finset (Fin K'.n)) ⊆ zhTetFinset t))).length := by
        intro z hz
        rcases Finset.mem_filter.mp hz with ⟨_, s₀, hs₀, hz_s₀⟩
        obtain ⟨_, hv_not_s₀, hu_not_s₀, _, _⟩ := hlkE_props s₀ hs₀
        have hzv : z ≠ v := fun h => hv_not_s₀ (h ▸ hz_s₀)
        have hzu : z ≠ u := fun h => hu_not_s₀ (h ▸ hz_s₀)
        refine ⟨⟨hzv, hzu⟩, ?_⟩
        rw [hlkE_eq]
        dsimp only [lkE]
        rw [List.filter_map, List.length_map, List.filter_filter]
        congr 1
        refine List.filter_congr fun t _ => ?_
        rw [Bool.eq_iff_iff]
        simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨hz_sd, hvu_sub⟩ x hx
          rcases Finset.mem_insert.mp hx with hxv | hx'
          · rw [hxv]; exact hvu_sub (Finset.mem_insert_self v {u})
          · rcases Finset.mem_insert.mp hx' with hxu | hxz
            · rw [hxu]; exact hvu_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
            · rw [Finset.mem_singleton.mp hxz]
              exact (Finset.mem_sdiff.mp hz_sd).1
        · intro hsub3
          have hz_in : z ∈ zhTetFinset t :=
            hsub3 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self z)))
          have hvu_sub : ({v, u} : Finset (Fin K'.n)) ⊆ zhTetFinset t := by
            intro x hx
            rcases Finset.mem_insert.mp hx with hxv | hxu
            · rw [hxv]; exact hsub3 (Finset.mem_insert_self v {u, z})
            · rw [Finset.mem_singleton.mp hxu]
              exact hsub3 (Finset.mem_insert_of_mem (Finset.mem_insert_self u {z}))
          refine ⟨Finset.mem_sdiff.mpr ⟨hz_in, ?_⟩, hvu_sub⟩
          intro hz_vu
          rcases Finset.mem_insert.mp hz_vu with h1 | h2
          · exact hzv h1
          · exact hzu (Finset.mem_singleton.mp h2)
      have hDeg_12_and_iff : ∀ z ∈ lkVerts,
          ((lkEdges.filter (fun s => decide (z ∈ s))).length = 1 ∨
           (lkEdges.filter (fun s => decide (z ∈ s))).length = 2) ∧
          ((lkEdges.filter (fun s => decide (z ∈ s))).length = 1 ↔
            ({u, z} : Finset (Fin K'.n)) ∈ surf2BdryEdges K'.n lkTris) := by
        intro z hz
        obtain ⟨⟨hzv, hzu⟩, hlen_eq⟩ := hDeg_eq z hz
        rcases Finset.mem_filter.mp hz with ⟨_, s₀, hs₀, hz_s₀⟩
        obtain ⟨_, _, _, _, t₁, ht₁_mem, hvu_t₁, rfl⟩ := hlkE_props s₀ hs₀
        have hv_not_uz : v ∉ ({u, z} : Finset (Fin K'.n)) := by
          intro h
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact hvu_ne h1
          · exact hzv (Finset.mem_singleton.mp h2).symm
        have huz_card : ({u, z} : Finset (Fin K'.n)).card = 2 := Finset.card_pair hzu.symm
        have hvuz_card : ({v, u, z} : Finset (Fin K'.n)).card = 3 := by
          rw [Finset.card_insert_of_notMem hv_not_uz, huz_card]
        have hvuz_t₁ : ({v, u, z} : Finset (Fin K'.n)) ⊆ zhTetFinset t₁ := by
          intro x hx
          rcases Finset.mem_insert.mp hx with hxv | hx'
          · rw [hxv]; exact hvu_t₁ (Finset.mem_insert_self v {u})
          · rcases Finset.mem_insert.mp hx' with hxu | hxz
            · rw [hxu]; exact hvu_t₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
            · rw [Finset.mem_singleton.mp hxz]
              exact (Finset.mem_sdiff.mp hz_s₀).1
        have h12 : (lkEdges.filter (fun s => decide (z ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (z ∈ s))).length = 2 := by
          rw [hlen_eq]
          exact hFace_mult {v, u, z} hvuz_card ⟨t₁, ht₁_mem, hvuz_t₁⟩
        refine ⟨h12, ?_⟩
        rw [hBdryEdges_iff {u, z}, hlen_eq]
        constructor
        · intro h1
          exact ⟨huz_card, hv_not_uz, hvuz_card, h1⟩
        · rintro ⟨_, _, _, h1⟩
          exact h1
      refine ⟨hConn_sub, ?_, ?_⟩
      · rintro ⟨e₀, he₀_bdry, hu_e₀⟩
        refine ⟨?_, fun z hz => (hDeg_12_and_iff z hz).1⟩
        rcases (hBdryEdges_iff e₀).mp he₀_bdry with ⟨he₀_card, hv_not_e₀, hf₀_bdry⟩
        have he₀_sdiff_pos : 0 < (e₀ \ {u}).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hu_e₀),
            he₀_card, Finset.card_singleton]
          omega
        obtain ⟨z₀, hz₀_sd⟩ := Finset.card_pos.mp he₀_sdiff_pos
        rcases Finset.mem_sdiff.mp hz₀_sd with ⟨hz₀_e₀, hz₀_ne_u⟩
        have hz₀_ne_u' : z₀ ≠ u := Finset.mem_singleton.not.mp hz₀_ne_u
        have he₀_eq : e₀ = {u, z₀} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxz
            · exact hu_e₀
            · rw [Finset.mem_singleton.mp hxz]
              exact hz₀_e₀
          · rw [he₀_card, Finset.card_pair hz₀_ne_u'.symm]
        have hlen_f₀ : 0 < (K'.tets.filter (fun t =>
            decide (({v, u, z₀} : Finset (Fin K'.n)) ⊆ zhTetFinset t))).length := by
          have hlen1 := hf₀_bdry.2
          rw [he₀_eq] at hlen1
          omega
        obtain ⟨t_z₀, htz₀_filt⟩ := List.exists_mem_of_length_pos hlen_f₀
        rcases List.mem_filter.mp htz₀_filt with ⟨htz₀_mem, hsub_z₀_b⟩
        have hsub_z₀ : ({v, u, z₀} : Finset (Fin K'.n)) ⊆ zhTetFinset t_z₀ :=
          of_decide_eq_true hsub_z₀_b
        have hz₀_in_lkE : zhTetFinset t_z₀ \ {v, u} ∈ lkEdges := by
          rw [hlkE_eq]
          refine List.mem_map.mpr ⟨t_z₀, List.mem_filter.mpr ⟨htz₀_mem, decide_eq_true ?_⟩, rfl⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with hxv | hxu
          · rw [hxv]; exact hsub_z₀ (Finset.mem_insert_self v {u, z₀})
          · rw [Finset.mem_singleton.mp hxu]
            exact hsub_z₀ (Finset.mem_insert_of_mem (Finset.mem_insert_self u {z₀}))
        have hz₀_not_vu : z₀ ∉ ({v, u} : Finset (Fin K'.n)) := by
          intro h
          rcases Finset.mem_insert.mp h with hzv0 | h2
          · exact hv_not_e₀ (hzv0 ▸ hz₀_e₀)
          · exact hz₀_ne_u' (Finset.mem_singleton.mp h2)
        have hz₀_vert : z₀ ∈ lkVerts :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ z₀, zhTetFinset t_z₀ \ {v, u}, hz₀_in_lkE,
            Finset.mem_sdiff.mpr ⟨hsub_z₀ (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self z₀))), hz₀_not_vu⟩⟩
        let k := (lkVerts.filter (fun z =>
          (lkEdges.filter (fun s => decide (z ∈ s))).length = 1)).card
        have hk_ge1 : 1 ≤ k := by
          refine Finset.card_pos.mpr ⟨z₀, Finset.mem_filter.mpr ⟨hz₀_vert, ?_⟩⟩
          exact (hDeg_12_and_iff z₀ hz₀_vert).2.mpr (he₀_eq ▸ he₀_bdry)
        have hHand1D : 2 * lkEdges.length + k = 2 * lkVerts.card := by
          let T_inc : ℕ := ∑ s ∈ lkEdges.toFinset, ∑ z ∈ lkVerts, (if z ∈ s then (1 : ℕ) else 0)
          have hT_row : T_inc = 2 * lkEdges.length := by
            dsimp only [T_inc]
            have hEach : ∀ s ∈ lkEdges.toFinset,
                (∑ z ∈ lkVerts, (if z ∈ s then (1 : ℕ) else 0)) = 2 := by
              intro s hs_tf
              have hs_mem : s ∈ lkEdges := List.mem_toFinset.mp hs_tf
              obtain ⟨hs_card, _, _, hs_sub, _⟩ := hlkE_props s hs_mem
              rw [Finset.sum_boole]
              norm_cast
              have hFiltEq : lkVerts.filter (fun z => z ∈ s) = s := by
                ext z
                simp only [Finset.mem_filter]
                exact ⟨fun h => h.2, fun hz => ⟨hs_sub hz, hz⟩⟩
              rw [hFiltEq, hs_card]
            rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul,
              List.toFinset_card_of_nodup hlkE_nodup, mul_comm]
          have hT_col : T_inc + k = 2 * lkVerts.card := by
            have hSwap : T_inc = ∑ z ∈ lkVerts,
                (lkEdges.filter (fun s => decide (z ∈ s))).length := by
              dsimp only [T_inc]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.sum_boole]
              norm_cast
              have hFiltEq : lkEdges.toFinset.filter (fun s => z ∈ s) =
                  (lkEdges.filter (fun s => decide (z ∈ s))).toFinset := by
                ext s
                simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
              rw [hFiltEq, List.toFinset_card_of_nodup (hlkE_nodup.filter _)]
            have hk_sum : k = ∑ z ∈ lkVerts,
                (if (lkEdges.filter (fun s => decide (z ∈ s))).length = 1 then (1 : ℕ) else 0) := by
              rw [Finset.sum_boole]
              rfl
            rw [hSwap, hk_sum, ← Finset.sum_add_distrib]
            have hTwo : ∀ z ∈ lkVerts,
                (lkEdges.filter (fun s => decide (z ∈ s))).length +
                  (if (lkEdges.filter (fun s => decide (z ∈ s))).length = 1 then 1 else 0) = 2 := by
              intro z hz
              rcases (hDeg_12_and_iff z hz).1 with h1 | h2
              · simp [h1]
              · simp [h2]
            rw [Finset.sum_congr rfl hTwo, Finset.sum_const, smul_eq_mul, mul_comm]
          omega
        let R_step : Fin K'.n → Fin K'.n → Prop := fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s
        have hCross : ∀ (S : Finset (Fin K'.n)) (x y : Fin K'.n),
            Relation.ReflTransGen R_step x y → x ∈ S → y ∉ S →
            ∃ a b : Fin K'.n, a ∈ S ∧ b ∉ S ∧ R_step a b := by
          intro S x y hxy
          induction hxy using Relation.ReflTransGen.head_induction_on with
          | refl =>
            intro hxS hyS
            exact absurd hxS hyS
          | @head a c hstep _ ih =>
            intro haS hyS
            by_cases hcS : c ∈ S
            · exact ih hcS hyS
            · exact ⟨a, c, haS, hcS, hstep⟩
        have hSpanAux : ∀ n : ℕ, ∀ (S : Finset (Fin K'.n)) (U : Finset (Finset (Fin K'.n))),
            (lkVerts \ S).card = n →
            z₀ ∈ S → S ⊆ lkVerts → U ⊆ lkEdges.toFinset →
            (∀ s ∈ U, s ⊆ S) → S.card = U.card + 1 →
            lkVerts.card ≤ lkEdges.length + 1 := by
          intro n
          induction n with
          | zero =>
            intro S U hrem _ hS_sub hU_sub _ hcard_SU
            have hsub_V : lkVerts ⊆ S :=
              Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hrem)
            have hEq_V : lkVerts = S := Finset.Subset.antisymm hsub_V hS_sub
            have hU_le : U.card ≤ lkEdges.length := by
              calc U.card ≤ lkEdges.toFinset.card := Finset.card_le_card hU_sub
                _ = lkEdges.length := List.toFinset_card_of_nodup hlkE_nodup
            rw [hEq_V, hcard_SU]
            omega
          | succ m ih =>
            intro S U hrem hz₀_S hS_sub hU_sub hU_in_S hcard_SU
            have hpos_rem : 0 < (lkVerts \ S).card := by omega
            obtain ⟨y, hy_rem⟩ := Finset.card_pos.mp hpos_rem
            rcases Finset.mem_sdiff.mp hy_rem with ⟨hy_V, hy_not_S⟩
            have hPath : Relation.ReflTransGen R_step z₀ y :=
              hConn_sub.2 z₀ hz₀_vert y hy_V
            obtain ⟨a, b, ha_S, hb_not_S, s, hs_mem, ha_s, hb_s⟩ :=
              hCross S z₀ y hPath hz₀_S hy_not_S
            obtain ⟨hs_card, _, _, hs_sub_V, _⟩ := hlkE_props s hs_mem
            have hb_V : b ∈ lkVerts := hs_sub_V hb_s
            have hab_ne : a ≠ b := fun hEq => hb_not_S (hEq ▸ ha_S)
            have hs_eq_ab : s = {a, b} := by
              refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
              · intro q hq
                rcases Finset.mem_insert.mp hq with rfl | hqb
                · exact ha_s
                · rw [Finset.mem_singleton.mp hqb]
                  exact hb_s
              · rw [hs_card, Finset.card_pair hab_ne]
            have hs_not_U : s ∉ U := fun hsU => hb_not_S (hU_in_S s hsU hb_s)
            have hrem_eq : lkVerts \ insert b S = (lkVerts \ S).erase b := by
              ext q
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro ⟨hqV, hq_not⟩
                exact ⟨fun hqb => hq_not (Or.inl hqb), hqV, fun hqS => hq_not (Or.inr hqS)⟩
              · rintro ⟨hqb, hqV, hqS⟩
                exact ⟨hqV, fun h => h.elim hqb hqS⟩
            have hb_rem : b ∈ lkVerts \ S := Finset.mem_sdiff.mpr ⟨hb_V, hb_not_S⟩
            have hrem_next : (lkVerts \ insert b S).card = m := by
              rw [hrem_eq]
              have h1 := Finset.card_erase_add_one hb_rem
              omega
            refine ih (insert b S) (insert s U) hrem_next
              (Finset.mem_insert_of_mem hz₀_S)
              (Finset.insert_subset_iff.mpr ⟨hb_V, hS_sub⟩)
              (Finset.insert_subset_iff.mpr ⟨List.mem_toFinset.mpr hs_mem, hU_sub⟩)
              ?_ ?_
            · intro s' hs'
              rcases Finset.mem_insert.mp hs' with rfl | hs'U
              · rw [hs_eq_ab]
                intro q hq
                rcases Finset.mem_insert.mp hq with rfl | hqb
                · exact Finset.mem_insert_of_mem ha_S
                · rw [Finset.mem_singleton.mp hqb]
                  exact Finset.mem_insert_self b S
              · exact fun q hq => Finset.mem_insert_of_mem (hU_in_S s' hs'U hq)
            · rw [Finset.card_insert_of_notMem hb_not_S, Finset.card_insert_of_notMem hs_not_U,
                hcard_SU]
        have hSpan : lkVerts.card ≤ lkEdges.length + 1 :=
          hSpanAux (lkVerts \ {z₀}).card {z₀} ∅ rfl
            (Finset.mem_singleton_self z₀)
            (Finset.singleton_subset_iff.mpr hz₀_vert)
            (Finset.empty_subset _)
            (fun _ h => absurd h (Finset.notMem_empty _))
            (by simp)
        change k = 2
        omega
      · intro hNoBdry z hz
        rcases (hDeg_12_and_iff z hz).1 with h1 | h2
        · exfalso
          exact hNoBdry ⟨{u, z}, (hDeg_12_and_iff z hz).2.mp h1, Finset.mem_insert_self u {z}⟩
        · exact h2
    constructor
    · rintro ⟨hConn, hEulerInt⟩ hInt
      have hBdryEmpty : surf2BdryEdges K'.n lkTris = ∅ := by
        ext e
        simp only [Finset.notMem_empty, iff_false]
        intro he
        rcases (hBdryEdges_iff e).mp he with ⟨_, _, hf_bdry⟩
        exact hInt (insert v e) hf_bdry (Finset.mem_insert_self v e)
      have hB_zero : (surf2BdryEdges K'.n lkTris).card = 0 := by rw [hBdryEmpty]; rfl
      have hAll2 : ∀ e ∈ surf2Edges K'.n lkTris,
          (lkTris.filter (fun f => decide (e ⊆ f))).length = 2 := by
        intro e he
        rcases hEdge_mult e he with h1 | h2
        · exfalso
          have he_b : e ∈ surf2BdryEdges K'.n lkTris := Finset.mem_filter.mpr ⟨he, h1⟩
          rw [hBdryEmpty] at he_b
          exact Finset.notMem_empty e he_b
        · exact h2
      have hClosed : IsClosedCombSurf2 K'.n lkTris := by
        refine ⟨hlk_ne, hlk_nodup, hlk_card3, hAll2, ?_⟩
        intro u hu
        obtain ⟨hC_u, _, hInt_u⟩ := hSubLinks u hu
        refine ⟨hC_u, hInt_u ?_⟩
        rw [hBdryEmpty]
        rintro ⟨_, hmem, _⟩
        exact Finset.notMem_empty _ hmem
      refine ⟨hClosed, hConn, ?_⟩
      omega
    · rintro ⟨hConn, hBdryWalk, hEulerBdry⟩ hBdry
      have hBdryNe : (surf2BdryEdges K'.n lkTris).Nonempty := by
        obtain ⟨f₀, hf₀_bdry, hv_f₀⟩ := hBdry
        let e₀ := f₀ \ {v}
        have he₀_card : e₀.card = 2 := by
          dsimp only [e₀]
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hv_f₀),
            hf₀_bdry.1, Finset.card_singleton]
        have hv_not_e₀ : v ∉ e₀ := by
          dsimp only [e₀]
          simp only [Finset.mem_sdiff, Finset.mem_singleton, not_true_eq_false, and_false,
            not_false_eq_true]
        have hins_e₀ : insert v e₀ = f₀ := by
          dsimp only [e₀]
          rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hv_f₀]
        refine ⟨e₀, (hBdryEdges_iff e₀).mpr ⟨he₀_card, hv_not_e₀, ?_⟩⟩
        rw [hins_e₀]
        exact hf₀_bdry
      have hDisk : IsCombDisk2 K'.n lkTris := by
        refine ⟨hlk_ne, hlk_nodup, hlk_card3, hEdge_mult, hSubLinks, hConn, hBdryNe, hBdryWalk, ?_⟩
        omega
      exact ⟨hDisk, hBdryEdges_iff, hFullBdry v hBdry⟩
  refine ⟨hTets_ne, hNodup_tets, hCard4, hVert_tet, hFace_mult, hOri_faces, ?_⟩
  refine @Fin.addCases (fc1tpzNOut C_ann) N₂
    (fun v : Fin K'.n =>
      let lkTris := (K'.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
        (fun t => zhTetFinset t \ {v})
      ((∀ f : Finset (Fin K'.n), K'.isBdryFace f → v ∉ f) →
        IsClosedCombSurf2 K'.n lkTris ∧
        IsSimpleGraphConn (surf2Verts K'.n lkTris) lkTris ∧
        ((surf2Verts K'.n lkTris).card : ℤ) - ((surf2Edges K'.n lkTris).card : ℤ) +
          (lkTris.length : ℤ) = 2) ∧
      ((∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ v ∈ f) →
        IsCombDisk2 K'.n lkTris ∧
        (∀ e : Finset (Fin K'.n),
          e ∈ surf2BdryEdges K'.n lkTris ↔ (e.card = 2 ∧ v ∉ e ∧ K'.isBdryFace (insert v e))) ∧
        K'.closedStar v ∩ K'.bdryCarrier =
          {w : Fin K'.n → ℝ | ∃ f : Finset (Fin K'.n),
            K'.isBdryFace f ∧ v ∈ f ∧ w ∈ zhSimplexCarrier K'.n f}))
    ?_ ?_
  · intro j
    let y := (fc1tpzOutFinset C_ann).equivFin.symm j
    let x : {w : Fin K₁.n // w ∉ C_ann} := ⟨y.1, (Finset.mem_sdiff.mp y.2).2⟩
    have hv_eq : (Fin.castAdd N₂ j : Fin K'.n) = fc1tpzEmbOut C_ann N₂ x := by
      dsimp only [fc1tpzEmbOut, x]
      congr 1
      have hy_eq : (⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y.1, (Finset.mem_sdiff.mp y.2).2⟩⟩ :
          ↥(fc1tpzOutFinset C_ann)) = y := Subtype.ext rfl
      rw [hy_eq]
      exact ((fc1tpzOutFinset C_ann).equivFin.apply_symm_apply j).symm
    rw [hv_eq]
    obtain ⟨hConn_x, hInt_x, hBdry_x⟩ := cut2epzl_outside_vert_links
      W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
      g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
      C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
      N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund hPrep hRef hPatch hCarr hBase x
    obtain ⟨hRed_int, hRed_bdry⟩ := hRed (fc1tpzEmbOut C_ann N₂ x)
    exact ⟨fun hInt => hRed_int ⟨hConn_x, hInt_x hInt⟩ hInt,
      fun hBdry => hRed_bdry ⟨hConn_x, (hBdry_x hBdry).1, (hBdry_x hBdry).2⟩ hBdry⟩
  · intro u
    have hv_eq : (Fin.natAdd (fc1tpzNOut C_ann) u : Fin K'.n) = fc1tpzVMap C_ann N₂ u := rfl
    rw [hv_eq]
    obtain ⟨hRed_int, hRed_bdry⟩ := hRed (fc1tpzVMap C_ann N₂ u)
    constructor
    · intro hInt
      have hu_not_m : u ∉ cyc₂_m := fun hm => by
        obtain ⟨f', hf', hv_f'⟩ := (hBdry_vMap u).mpr (Or.inl hm)
        exact hInt f' hf' hv_f'
      have hu_not_p : u ∉ cyc₂_p := fun hp => by
        obtain ⟨f', hf', hv_f'⟩ := (hBdry_vMap u).mpr (Or.inr hp)
        exact hInt f' hf' hv_f'
      obtain ⟨hConn_u, hEuler_u⟩ := cut2epzl_ann_int_vert_links
        W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
        g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
        C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
        N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund hPrep hRef hPatch hCarr hBase u hu_not_m hu_not_p
      exact hRed_int ⟨hConn_u, hEuler_u⟩ hInt
    · intro hBdry
      have hu_bdry : u ∈ cyc₂_m ∨ u ∈ cyc₂_p := (hBdry_vMap u).mp hBdry
      obtain ⟨hConn_u, hWalk_u, hEuler_u⟩ := cut2epzl_ann_bdry_vert_links
        W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
        g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
        C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
        N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund hPrep hRef hPatch hCarr hBase u hu_bdry
      exact hRed_bdry ⟨hConn_u, hWalk_u, hEuler_u⟩ hBdry


theorem cut2epz_bdry_handshake_flanking_and_vmap_cycles : ∀ (W₁₁ M₁_ext K₁ : ZHCombMan3)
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
       let π := fc1tpzPi C_ann N₂ ι_surf
       let vMap := fc1tpzVMap C_ann N₂
       let h' := cut2epzH C_ann h_1 c₁ N₂
       let y₂' := y₂_1 ∘ π
       let T_K'_m := K'.carrier ∩ π ⁻¹' T_K1_m
       let T_K'_p := K'.carrier ∩ π ⁻¹' T_K1_p
       let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
       (∀ d ∈ cut2eCycleDirEdges cyc₂_m,
         ∃ f_neg f_pos : Finset (Fin K'.n),
           K'.isBdryFace f_neg ∧ K'.isBdryFace f_pos ∧
           zhSimplexCarrier K'.n f_neg ⊆ T_K'_m ∧ zhSimplexCarrier K'.n f_pos ⊆ T_K'_m ∧
           ({vMap d.1, vMap d.2} : Finset (Fin K'.n)) ⊆ f_neg ∧
           ({vMap d.1, vMap d.2} : Finset (Fin K'.n)) ⊆ f_pos ∧
           (∀ b ∈ f_neg \ C'₂, h' b < c₁) ∧ (∀ b ∈ f_pos \ C'₂, c₁ < h' b)) ∧
       (∀ d ∈ cut2eCycleDirEdges cyc₂_p,
         ∃ f_neg f_pos : Finset (Fin K'.n),
           K'.isBdryFace f_neg ∧ K'.isBdryFace f_pos ∧
           zhSimplexCarrier K'.n f_neg ⊆ T_K'_p ∧ zhSimplexCarrier K'.n f_pos ⊆ T_K'_p ∧
           ({vMap d.1, vMap d.2} : Finset (Fin K'.n)) ⊆ f_neg ∧
           ({vMap d.1, vMap d.2} : Finset (Fin K'.n)) ⊆ f_pos ∧
           (∀ b ∈ f_neg \ C'₂, h' b < c₁) ∧ (∀ b ∈ f_pos \ C'₂, c₁ < h' b)) ∧
       (∀ u : Fin N₂,
         (u ∈ cyc₂_m ↔ Pi.single (vMap u) (1 : ℝ) ∈ T_K'_m) ∧
         (u ∈ cyc₂_p ↔ Pi.single (vMap u) (1 : ℝ) ∈ T_K'_p) ∧
         (u ∉ cyc₂_m → u ∉ cyc₂_p → ∀ f_b : Finset (Fin K'.n), K'.isBdryFace f_b → vMap u ∉ f_b) ∧
         ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
           y₂' (Pi.single (vMap u) (1 : ℝ)) = QuotientAddGroup.mk (s₂ * (pFund u).2)))) :=
by
  intro W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
    g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
    C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
    N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
    hPrep hRef hPatch hCarr hBase
  dsimp only
  rcases hPrep with ⟨hProper, hs₂, _, hC_sub_X0, hAnn₁, hF_ann,
    hCyc_m_in, hCyc_p_in, _, _, _, hSeg_m_full, hSeg_p_full,
    hh1_zero, hh1_star_full, hh1_two, _, hStarIso, _⟩
  rcases hProper with ⟨_, _, _, _, _, hFC1_K1, _, _, _,
    hCl_Tm, hCl_Tp, hCl_Smid, hDisj_mp, hDisj_mS, hDisj_pS, hBdry_K1, _⟩
  rcases hAnn₁ with ⟨_, _, _, hTriDist₁, _, _, _, _, _, _, _, _, hBdryDir₁, _, hBdryEdges₁, _⟩
  rcases hRef with ⟨hAnn₂, _, _, _, _, hChRef, hRef_m, hRef_p⟩
  rcases hAnn₂ with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hBdryEdges₂, _⟩
  rcases hPatch with ⟨_, _, _, hPatch_m, hPatch_p⟩
  rcases hBase with ⟨_, _, _, hVert_K', _, _, hBdryIff_K', hBdryImg, _, hvMapBdry⟩
  let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
  let π := fc1tpzPi C_ann N₂ ι_surf
  let vMap := fc1tpzVMap C_ann N₂
  let emb_out := fc1tpzEmbOut C_ann N₂
  let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
  let h' := cut2epzH C_ann h_1 c₁ N₂
  let y₂' := y₂_1 ∘ π
  let T_K'_m := K'.carrier ∩ π ⁻¹' T_K1_m
  let T_K'_p := K'.carrier ∩ π ⁻¹' T_K1_p
  let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap

  
  have hParentFlank : ∀ a b : Fin C_ann.card,
      ({a, b} : Finset (Fin C_ann.card)) ∈ surf2BdryEdges C_ann.card (tris_ann.map dTriFinset) →
      ∃ b_neg b_pos : Fin K₁.n,
        b_neg ∉ C_ann ∧ b_pos ∉ C_ann ∧
        K₁.isBdryFace {b_neg, vAnn a, vAnn b} ∧
        K₁.isBdryFace {b_pos, vAnn a, vAnn b} ∧
        h_1 b_neg < c₁ ∧ c₁ < h_1 b_pos := by
    have hvAnn_mem : ∀ i : Fin C_ann.card, vAnn i ∈ C_ann := fun i => (C_ann.equivFin.symm i).2
    have hvAnn_X0 : ∀ i : Fin C_ann.card, vAnn i ∈ X₀_1 := fun i => hC_sub_X0 (hvAnn_mem i)
    have hvAnn_inj : Function.Injective vAnn :=
      fun i j hij => C_ann.equivFin.symm.injective (Subtype.ext hij)
    let L_tet : List (Finset (Fin K₁.n)) := K₁.tets.map zhTetFinset
    let T_fin : Finset (Finset (Fin K₁.n)) := L_tet.toFinset
    have hNodup_K1 : L_tet.Nodup := hFC1_K1.2.1
    have hCard4_T : ∀ tet ∈ T_fin, tet.card = 4 := by
      intro tet htet
      rcases List.mem_map.mp (List.mem_toFinset.mp htet) with ⟨t, ht, rfl⟩
      exact hFC1_K1.2.2.1 t ht
    have hFilterCard : ∀ f : Finset (Fin K₁.n),
        (K₁.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length =
          (T_fin.filter (fun tet => f ⊆ tet)).card := by
      intro f
      have h1 : (K₁.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length =
          (L_tet.filter (fun tet => decide (f ⊆ tet))).length := by
        dsimp only [L_tet]
        rw [List.filter_map]
        exact (List.length_map _).symm
      rw [h1, ← List.toFinset_card_of_nodup (hNodup_K1.filter _), List.toFinset_filter]
      simp only [decide_eq_true_eq]
      rfl
    have hFaceCardLe2 : ∀ f : Finset (Fin K₁.n), f.card = 3 →
        (T_fin.filter (fun tet => f ⊆ tet)).card ≤ 2 := by
      intro f hf3
      by_cases hne : (T_fin.filter (fun tet => f ⊆ tet)).Nonempty
      · rcases hne with ⟨tet, htet_f⟩
        rcases Finset.mem_filter.mp htet_f with ⟨htet_T, hf_sub⟩
        rcases List.mem_map.mp (List.mem_toFinset.mp htet_T) with ⟨t, ht, rfl⟩
        have h12 := hFC1_K1.2.2.2.2.1 f hf3 ⟨t, ht, hf_sub⟩
        rw [hFilterCard f] at h12
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp
    have hBdryIffT : ∀ f : Finset (Fin K₁.n), f.card = 3 →
        (K₁.isBdryFace f ↔ (T_fin.filter (fun tet => f ⊆ tet)).card = 1) := by
      intro f hf3
      unfold ZHCombMan3.isBdryFace
      rw [hFilterCard f]
      exact ⟨fun h => h.2, fun h => ⟨hf3, h⟩⟩
    intro a b hab_bdry
    let F₁_std := tris_ann.map dTriFinset
    rcases Finset.mem_filter.mp hab_bdry with ⟨hab_edge, hlen1⟩
    rcases Finset.mem_filter.mp hab_edge with ⟨_, hab_card2, _⟩
    have hab_ne : a ≠ b := by
      intro h; subst h; simp at hab_card2
    let e₁ : Finset (Fin K₁.n) := {vAnn a, vAnn b}
    have he1_card : e₁.card = 2 := Finset.card_pair (fun h => hab_ne (hvAnn_inj h))
    obtain ⟨g₀, hg₀_eq⟩ := List.length_eq_one_iff.mp hlen1
    have hg₀_mem_filt : g₀ ∈ F₁_std.filter (fun g => decide (({a, b} : Finset (Fin C_ann.card)) ⊆ g)) := by
      rw [hg₀_eq]; simp
    have hg₀_F1 : g₀ ∈ F₁_std := (List.mem_filter.mp hg₀_mem_filt).1
    have hab_sub_g₀ : ({a, b} : Finset (Fin C_ann.card)) ⊆ g₀ :=
      of_decide_eq_true (List.mem_filter.mp hg₀_mem_filt).2
    have hg₀_uniq : ∀ g' ∈ F₁_std, ({a, b} : Finset (Fin C_ann.card)) ⊆ g' → g' = g₀ := by
      intro g' hg' hsub
      have hm : g' ∈ F₁_std.filter (fun g => decide (({a, b} : Finset (Fin C_ann.card)) ⊆ g)) :=
        List.mem_filter.mpr ⟨hg', decide_eq_true hsub⟩
      rw [hg₀_eq] at hm
      exact List.mem_singleton.mp hm
    rcases List.mem_map.mp hg₀_F1 with ⟨σ₀, hσ₀_mem, hg₀_def⟩
    rcases hTriDist₁ σ₀ hσ₀_mem with ⟨hσ12, hσ23, hσ31⟩
    have hg₀_card3 : g₀.card = 3 := by
      rw [← hg₀_def]
      dsimp only [dTriFinset]
      rw [Finset.card_insert_of_notMem, Finset.card_pair hσ23]
      simp [hσ12, Ne.symm hσ31]
    have hsdiff1 : (g₀ \ {a, b}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hab_sub_g₀, hg₀_card3, hab_card2]
    obtain ⟨c₀, hc₀_eq⟩ := Finset.card_eq_one.mp hsdiff1
    have hc₀_sdiff : c₀ ∈ g₀ \ {a, b} := by rw [hc₀_eq]; simp
    have hc₀_not_ab : c₀ ∉ ({a, b} : Finset (Fin C_ann.card)) := (Finset.mem_sdiff.mp hc₀_sdiff).2
    have hg₀_ins : g₀ = insert c₀ {a, b} :=
      calc g₀ = (g₀ \ {a, b}) ∪ {a, b} := (Finset.sdiff_union_of_subset hab_sub_g₀).symm
        _ = {c₀} ∪ {a, b} := by rw [hc₀_eq]
        _ = insert c₀ {a, b} := Finset.singleton_union c₀ {a, b}
    let c_star : Fin K₁.n := vAnn c₀
    let f_ann : Finset (Fin K₁.n) := insert c_star e₁
    have hc_not_e1 : c_star ∉ e₁ := by
      intro h
      dsimp only [c_star, e₁] at h
      simp only [Finset.mem_insert, Finset.mem_singleton, hvAnn_inj.eq_iff] at h hc₀_not_ab
      exact hc₀_not_ab h
    have hf_ann_card : f_ann.card = 3 := by
      dsimp only [f_ann]
      rw [Finset.card_insert_of_notMem hc_not_e1, he1_card]
    have hf_ann_img : g₀.image vAnn = f_ann := by
      rw [hg₀_ins]
      simp [f_ann, c_star, e₁]
    have hf_ann_Fann : f_ann ∈ (fc1SurfTris K₁ X₀_1).filter (fun f => decide (f ⊆ C_ann)) := by
      rw [hF_ann]
      refine ⟨σ₀, hσ₀_mem, ?_⟩
      rw [← hf_ann_img, ← hg₀_def]
      simp only [dTriFinset, Finset.image_insert, Finset.image_singleton]
      rfl
    have hf_ann_surf : f_ann ∈ fc1SurfTris K₁ X₀_1 := (List.mem_filter.mp hf_ann_Fann).1
    have hc_uniq : ∀ z ∈ X₀_1, z ∉ e₁ → ∀ tet ∈ T_fin, insert z e₁ ⊆ tet → z = c_star := by
      intro z hz_X0 hz_not_e1 tet htet_T hsub
      rcases List.mem_map.mp (List.mem_toFinset.mp htet_T) with ⟨t₁, ht₁, htet_eq⟩
      have hva_tet : vAnn a ∈ zhTetFinset t₁ :=
        htet_eq ▸ hsub (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hIso := hStarIso t₁ ht₁ ⟨vAnn a, Finset.mem_inter.mpr ⟨hva_tet, hvAnn_mem a⟩⟩
      have hz_tet : z ∈ zhTetFinset t₁ := htet_eq ▸ hsub (Finset.mem_insert_self _ _)
      have hz_Cann : z ∈ C_ann := by
        have hm : z ∈ zhTetFinset t₁ ∩ X₀_1 := Finset.mem_inter.mpr ⟨hz_tet, hz_X0⟩
        rw [hIso] at hm
        exact (Finset.mem_inter.mp hm).2
      let f' : Finset (Fin K₁.n) := insert z e₁
      have hf'_card : f'.card = 3 := by
        dsimp only [f']
        rw [Finset.card_insert_of_notMem hz_not_e1, he1_card]
      have hf'_Cann : f' ⊆ C_ann := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy_e1
        · exact hz_Cann
        · rcases Finset.mem_insert.mp hy_e1 with rfl | hy_b
          · exact hvAnn_mem a
          · rw [Finset.mem_singleton.mp hy_b]; exact hvAnn_mem b
      have hf'_surf : f' ∈ fc1SurfTris K₁ X₀_1 := by
        unfold fc1SurfTris
        rw [List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard]
        exact ⟨⟨hf'_Cann.trans hC_sub_X0, hf'_card⟩, decide_eq_true ⟨t₁, ht₁, htet_eq ▸ hsub⟩⟩
      have hf'_Fann : f' ∈ (fc1SurfTris K₁ X₀_1).filter (fun f => decide (f ⊆ C_ann)) :=
        List.mem_filter.mpr ⟨hf'_surf, decide_eq_true hf'_Cann⟩
      obtain ⟨τ, hτ_mem, hf'_eq⟩ := (hF_ann f').mp hf'_Fann
      have hf'_img : f' = (dTriFinset τ).image vAnn := by
        rw [hf'_eq]
        simp only [dTriFinset, Finset.image_insert, Finset.image_singleton]
        rfl
      have hab_sub_τ : ({a, b} : Finset (Fin C_ann.card)) ⊆ dTriFinset τ := by
        intro x hx
        have hvx : vAnn x ∈ f' := by
          dsimp only [f', e₁]
          rcases Finset.mem_insert.mp hx with rfl | hxb
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · rw [Finset.mem_singleton.mp hxb]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rw [hf'_img] at hvx
        rcases Finset.mem_image.mp hvx with ⟨x', hx', hEq⟩
        exact hvAnn_inj hEq ▸ hx'
      have hτ_g₀ : dTriFinset τ = g₀ :=
        hg₀_uniq (dTriFinset τ) (List.mem_map_of_mem hτ_mem) hab_sub_τ
      have hf'_fann : insert z e₁ = insert c_star e₁ := by
        change f' = f_ann
        rw [hf'_img, hτ_g₀, hf_ann_img]
      have hz_mem_fann : z ∈ insert c_star e₁ := hf'_fann ▸ Finset.mem_insert_self z e₁
      rcases Finset.mem_insert.mp hz_mem_fann with rfl | hz_e1
      · rfl
      · exact False.elim (hz_not_e1 hz_e1)
    let S_e1 : Finset (Finset (Fin K₁.n)) := T_fin.filter (fun tet => e₁ ⊆ tet)
    let φ : Finset (Fin K₁.n) → Finset (Fin K₁.n) := fun tet => tet \ e₁
    let E_lk : Finset (Finset (Fin K₁.n)) := S_e1.image φ
    have hφ_inj : Set.InjOn φ (S_e1 : Set (Finset (Fin K₁.n))) := by
      intro tet₁ h1 tet₂ h2 heq
      have hs1 := (Finset.mem_filter.mp h1).2
      have hs2 := (Finset.mem_filter.mp h2).2
      dsimp only [φ] at heq
      rw [← Finset.sdiff_union_of_subset hs1, ← Finset.sdiff_union_of_subset hs2, heq]
    have hElk_card2 : ∀ s ∈ E_lk, s.card = 2 ∧ ∀ y ∈ s, y ∉ e₁ := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨tet, htet, rfl⟩
      rcases Finset.mem_filter.mp htet with ⟨htet_T, he1_tet⟩
      refine ⟨?_, fun y hy => (Finset.mem_sdiff.mp hy).2⟩
      dsimp only [φ]
      rw [Finset.card_sdiff_of_subset he1_tet, hCard4_T tet htet_T, he1_card]
    have hElk_deg : ∀ z : Fin K₁.n, z ∉ e₁ →
        (E_lk.filter (fun s => z ∈ s)).card =
          (T_fin.filter (fun tet => insert z e₁ ⊆ tet)).card := by
      intro z hz_not_e1
      have hEqSet : E_lk.filter (fun s => z ∈ s) =
          (T_fin.filter (fun tet => insert z e₁ ⊆ tet)).image φ := by
        ext s
        simp only [E_lk, S_e1, φ, Finset.mem_filter, Finset.mem_image, Finset.insert_subset_iff]
        constructor
        · rintro ⟨⟨tet, ⟨htet_T, he1_tet⟩, rfl⟩, hz_sdiff⟩
          exact ⟨tet, ⟨htet_T, (Finset.mem_sdiff.mp hz_sdiff).1, he1_tet⟩, rfl⟩
        · rintro ⟨tet, ⟨htet_T, hz_tet, he1_tet⟩, rfl⟩
          exact ⟨⟨tet, ⟨htet_T, he1_tet⟩, rfl⟩, Finset.mem_sdiff.mpr ⟨hz_tet, hz_not_e1⟩⟩
      rw [hEqSet]
      refine Finset.card_image_of_injOn (hφ_inj.mono ?_)
      intro tet htet
      rcases Finset.mem_filter.mp htet with ⟨htet_T, hsub⟩
      exact Finset.mem_filter.mpr ⟨htet_T, (Finset.insert_subset_iff.mp hsub).2⟩
    have hElk_bdry : ∀ z : Fin K₁.n, z ∉ e₁ →
        (E_lk.filter (fun s => z ∈ s)).card ≤ 2 ∧
          ((E_lk.filter (fun s => z ∈ s)).card = 1 ↔ K₁.isBdryFace (insert z e₁)) := by
      intro z hz_not_e1
      have hcard3 : (insert z e₁).card = 3 := by
        rw [Finset.card_insert_of_notMem hz_not_e1, he1_card]
      rw [hElk_deg z hz_not_e1]
      exact ⟨hFaceCardLe2 (insert z e₁) hcard3, (hBdryIffT (insert z e₁) hcard3).symm⟩
    have hSignFlank : ∀ g : Fin K₁.n → ℝ,
        (∀ v ∈ X₀_1, g v = 0) →
        (∀ t ∈ K₁.tets, (zhTetFinset t ∩ X₀_1).Nonempty →
          (∀ v ∈ zhTetFinset t \ X₀_1, 0 < g v) ∨ (∀ v ∈ zhTetFinset t \ X₀_1, g v < 0)) →
        (∃ t_p ∈ K₁.tets, f_ann ⊆ zhTetFinset t_p ∧ ∀ v ∈ zhTetFinset t_p \ f_ann, 0 < g v) →
        (∃ t_n ∈ K₁.tets, f_ann ⊆ zhTetFinset t_n ∧ ∀ v ∈ zhTetFinset t_n \ f_ann, g v < 0) →
        ∃ w : Fin K₁.n, w ∉ C_ann ∧ 0 < g w ∧ K₁.isBdryFace {w, vAnn a, vAnn b} := by
      intro g hg0 hg_tet ⟨t_p, ht_p_mem, hf_sub_p, hgp⟩ ⟨t_n, ht_n_mem, hf_sub_n, hgn⟩
      let tet_p := zhTetFinset t_p
      let tet_n := zhTetFinset t_n
      have htet_p_T : tet_p ∈ T_fin := List.mem_toFinset.mpr (List.mem_map_of_mem ht_p_mem)
      have htet_n_T : tet_n ∈ T_fin := List.mem_toFinset.mpr (List.mem_map_of_mem ht_n_mem)
      have hsdiff_p : (tet_p \ f_ann).card = 1 := by
        rw [Finset.card_sdiff_of_subset hf_sub_p, hCard4_T tet_p htet_p_T, hf_ann_card]
      have hsdiff_n : (tet_n \ f_ann).card = 1 := by
        rw [Finset.card_sdiff_of_subset hf_sub_n, hCard4_T tet_n htet_n_T, hf_ann_card]
      obtain ⟨x_p, hxp_eq⟩ := Finset.card_eq_one.mp hsdiff_p
      obtain ⟨x_n, hxn_eq⟩ := Finset.card_eq_one.mp hsdiff_n
      have hxp_sdiff : x_p ∈ tet_p \ f_ann := by rw [hxp_eq]; simp
      have hxn_sdiff : x_n ∈ tet_n \ f_ann := by rw [hxn_eq]; simp
      have hxp_not_fann : x_p ∉ f_ann := (Finset.mem_sdiff.mp hxp_sdiff).2
      have hxn_not_fann : x_n ∉ f_ann := (Finset.mem_sdiff.mp hxn_sdiff).2
      have hg_xp : 0 < g x_p := hgp x_p hxp_sdiff
      have hg_xn : g x_n < 0 := hgn x_n hxn_sdiff
      have htet_p_ins : tet_p = insert x_p f_ann :=
        calc tet_p = (tet_p \ f_ann) ∪ f_ann := (Finset.sdiff_union_of_subset hf_sub_p).symm
          _ = {x_p} ∪ f_ann := by rw [hxp_eq]
          _ = insert x_p f_ann := Finset.singleton_union x_p f_ann
      have htet_n_ins : tet_n = insert x_n f_ann :=
        calc tet_n = (tet_n \ f_ann) ∪ f_ann := (Finset.sdiff_union_of_subset hf_sub_n).symm
          _ = {x_n} ∪ f_ann := by rw [hxn_eq]
          _ = insert x_n f_ann := Finset.singleton_union x_n f_ann
      have htet_pn_ne : tet_p ≠ tet_n := by
        intro heq
        have hmem : x_p ∈ insert x_n f_ann := htet_n_ins ▸ heq ▸ (Finset.mem_sdiff.mp hxp_sdiff).1
        rcases Finset.mem_insert.mp hmem with rfl | h_in
        · linarith
        · exact hxp_not_fann h_in
      have hT_fann : T_fin.filter (fun tet => f_ann ⊆ tet) = {tet_p, tet_n} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro tet htet
          rcases Finset.mem_insert.mp htet with rfl | htet'
          · exact Finset.mem_filter.mpr ⟨htet_p_T, hf_sub_p⟩
          · rw [Finset.mem_singleton.mp htet']
            exact Finset.mem_filter.mpr ⟨htet_n_T, hf_sub_n⟩
        · rw [Finset.card_pair htet_pn_ne]
          exact hFaceCardLe2 f_ann hf_ann_card
      have he1_sub_fann : e₁ ⊆ f_ann := Finset.subset_insert c_star e₁
      have htet_p_Se1 : tet_p ∈ S_e1 := Finset.mem_filter.mpr ⟨htet_p_T, he1_sub_fann.trans hf_sub_p⟩
      have htet_n_Se1 : tet_n ∈ S_e1 := Finset.mem_filter.mpr ⟨htet_n_T, he1_sub_fann.trans hf_sub_n⟩
      let s_p := φ tet_p
      let s_n := φ tet_n
      have hsp_Elk : s_p ∈ E_lk := Finset.mem_image_of_mem φ htet_p_Se1
      have hxp_not_e1 : x_p ∉ e₁ := fun h => hxp_not_fann (he1_sub_fann h)
      have hxp_in_sp : x_p ∈ s_p :=
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hxp_sdiff).1, hxp_not_e1⟩
      have hc_in_sp : c_star ∈ s_p :=
        Finset.mem_sdiff.mpr ⟨hf_sub_p (Finset.mem_insert_self c_star e₁), hc_not_e1⟩
      have hsp_mem : ∀ y ∈ s_p, y = x_p ∨ y = c_star := by
        intro y hy
        rcases Finset.mem_sdiff.mp hy with ⟨hy_tet, hy_not_e1⟩
        rw [htet_p_ins] at hy_tet
        rcases Finset.mem_insert.mp hy_tet with rfl | hy_f
        · exact Or.inl rfl
        · rcases Finset.mem_insert.mp hy_f with rfl | hy_e1
          · exact Or.inr rfl
          · exact False.elim (hy_not_e1 hy_e1)
      have hsn_mem : ∀ y ∈ s_n, y = x_n ∨ y = c_star := by
        intro y hy
        rcases Finset.mem_sdiff.mp hy with ⟨hy_tet, hy_not_e1⟩
        rw [htet_n_ins] at hy_tet
        rcases Finset.mem_insert.mp hy_tet with rfl | hy_f
        · exact Or.inl rfl
        · rcases Finset.mem_insert.mp hy_f with rfl | hy_e1
          · exact Or.inr rfl
          · exact False.elim (hy_not_e1 hy_e1)
      have hOtherPure : ∀ s ∈ E_lk, s ≠ s_p → s ≠ s_n →
          (∀ y ∈ s, 0 < g y) ∨ (∀ y ∈ s, g y < 0) := by
        intro s hs hne_p hne_n
        rcases Finset.mem_image.mp hs with ⟨tet, htet_Se1, rfl⟩
        rcases Finset.mem_filter.mp htet_Se1 with ⟨htet_T, he1_tet⟩
        have hnot_fann : ¬ (f_ann ⊆ tet) := by
          intro hf_tet
          have hm : tet ∈ ({tet_p, tet_n} : Finset _) :=
            hT_fann ▸ Finset.mem_filter.mpr ⟨htet_T, hf_tet⟩
          rcases Finset.mem_insert.mp hm with rfl | hm'
          · exact hne_p rfl
          · exact hne_n (congrArg φ (Finset.mem_singleton.mp hm'))
        rcases List.mem_map.mp (List.mem_toFinset.mp htet_T) with ⟨t₁, ht₁, htet_eq⟩
        have hdisj_X0 : ∀ y ∈ φ tet, y ∉ X₀_1 := by
          intro y hy hy_X0
          rcases Finset.mem_sdiff.mp hy with ⟨hy_tet, hy_not_e1⟩
          have hy_c : y = c_star :=
            hc_uniq y hy_X0 hy_not_e1 tet htet_T (Finset.insert_subset_iff.mpr ⟨hy_tet, he1_tet⟩)
          exact hnot_fann (Finset.insert_subset_iff.mpr ⟨hy_c ▸ hy_tet, he1_tet⟩)
        have hva_X0 : (zhTetFinset t₁ ∩ X₀_1).Nonempty :=
          ⟨vAnn a, Finset.mem_inter.mpr ⟨htet_eq ▸ he1_tet (Finset.mem_insert_self _ _), hvAnn_X0 a⟩⟩
        rcases hg_tet t₁ ht₁ hva_X0 with hpos | hneg
        · exact Or.inl (fun y hy => hpos y (Finset.mem_sdiff.mpr
            ⟨htet_eq ▸ (Finset.mem_sdiff.mp hy).1, hdisj_X0 y hy⟩))
        · exact Or.inr (fun y hy => hneg y (Finset.mem_sdiff.mpr
            ⟨htet_eq ▸ (Finset.mem_sdiff.mp hy).1, hdisj_X0 y hy⟩))
      let V_pos : Finset (Fin K₁.n) := Finset.univ.filter (fun z => z ∉ e₁ ∧ 0 < g z)
      let E_pos : Finset (Finset (Fin K₁.n)) := E_lk.filter (fun s => ∀ y ∈ s, 0 < g y)
      have hHandshake : ∑ z ∈ V_pos, (E_pos.filter (fun s => z ∈ s)).card = 2 * E_pos.card := by
        have h1 : ∑ z ∈ V_pos, (E_pos.filter (fun s => z ∈ s)).card =
            ∑ z ∈ V_pos, ∑ s ∈ E_pos, (if z ∈ s then (1 : ℕ) else 0) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.card_filter]
        rw [h1, Finset.sum_comm]
        have h2 : ∀ s ∈ E_pos,
            (∑ z ∈ V_pos, if z ∈ s then (1 : ℕ) else 0) = 2 := by
          intro s hs
          rcases Finset.mem_filter.mp hs with ⟨hs_Elk, hs_pos⟩
          rcases hElk_card2 s hs_Elk with ⟨hs_card2, hs_not_e1⟩
          rw [← Finset.card_filter]
          have hEqS : V_pos.filter (fun z => z ∈ s) = s := by
            ext z
            simp only [V_pos, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.2, fun h => ⟨⟨hs_not_e1 z h, hs_pos z h⟩, h⟩⟩
          rw [hEqS, hs_card2]
        rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
      have hg_cstar : g c_star = 0 := hg0 c_star (hvAnn_X0 c₀)
      have hsp_not_Epos : s_p ∉ E_pos := by
        intro h
        have hpos := (Finset.mem_filter.mp h).2 c_star hc_in_sp
        linarith
      have hz_not_sn : ∀ z ∈ V_pos, z ∉ s_n := by
        intro z hz h_in
        have hgz : 0 < g z := (Finset.mem_filter.mp hz).2.2
        rcases hsn_mem z h_in with rfl | rfl <;> linarith
      have hxp_Vpos : x_p ∈ V_pos :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x_p, hxp_not_e1, hg_xp⟩
      have hDeg_xp : E_lk.filter (fun s => x_p ∈ s) =
          insert s_p (E_pos.filter (fun s => x_p ∈ s)) := by
        ext s
        simp only [E_pos, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hs_Elk, hxp_s⟩
          by_cases h_eq : s = s_p
          · exact Or.inl h_eq
          · refine Or.inr ⟨⟨hs_Elk, ?_⟩, hxp_s⟩
            have hne_n : s ≠ s_n := fun hn => hz_not_sn x_p hxp_Vpos (hn ▸ hxp_s)
            rcases hOtherPure s hs_Elk h_eq hne_n with hpos | hneg
            · exact hpos
            · linarith [hneg x_p hxp_s]
        · rintro (rfl | ⟨⟨hs_Elk, _⟩, hxp_s⟩)
          · exact ⟨hsp_Elk, hxp_in_sp⟩
          · exact ⟨hs_Elk, hxp_s⟩
      have hDeg_other : ∀ z ∈ V_pos.erase x_p,
          E_lk.filter (fun s => z ∈ s) = E_pos.filter (fun s => z ∈ s) := by
        intro z hz
        rcases Finset.mem_erase.mp hz with ⟨hz_ne_xp, hz_Vpos⟩
        have hgz : 0 < g z := (Finset.mem_filter.mp hz_Vpos).2.2
        have hz_not_sp : z ∉ s_p := by
          intro h_in
          rcases hsp_mem z h_in with rfl | rfl
          · exact hz_ne_xp rfl
          · linarith
        ext s
        simp only [E_pos, Finset.mem_filter]
        constructor
        · rintro ⟨hs_Elk, hz_s⟩
          have hne_p : s ≠ s_p := fun hp => hz_not_sp (hp ▸ hz_s)
          have hne_n : s ≠ s_n := fun hn => hz_not_sn z hz_Vpos (hn ▸ hz_s)
          rcases hOtherPure s hs_Elk hne_p hne_n with hpos | hneg
          · exact ⟨⟨hs_Elk, hpos⟩, hz_s⟩
          · linarith [hneg z hz_s]
        · rintro ⟨⟨hs_Elk, _⟩, hz_s⟩
          exact ⟨hs_Elk, hz_s⟩
      have hEx1 : ∃ w ∈ V_pos, (E_lk.filter (fun s => w ∈ s)).card = 1 := by
        by_contra hAllEx
        have hAllNe1 : ∀ w ∈ V_pos, (E_lk.filter (fun s => w ∈ s)).card ≠ 1 :=
          fun w hw heq => hAllEx ⟨w, hw, heq⟩
        have hxp_le2 := (hElk_bdry x_p hxp_not_e1).1
        have hxp_ge1 : 1 ≤ (E_lk.filter (fun s => x_p ∈ s)).card :=
          Finset.card_pos.mpr ⟨s_p, Finset.mem_filter.mpr ⟨hsp_Elk, hxp_in_sp⟩⟩
        have hxp_ne1 := hAllNe1 x_p hxp_Vpos
        have hxp_eq2 : (E_lk.filter (fun s => x_p ∈ s)).card = 2 := by omega
        have hsp_not_filt : s_p ∉ E_pos.filter (fun s => x_p ∈ s) :=
          fun h => hsp_not_Epos (Finset.mem_filter.mp h).1
        have hxp_Epos1 : (E_pos.filter (fun s => x_p ∈ s)).card = 1 := by
          rw [hDeg_xp, Finset.card_insert_of_notMem hsp_not_filt] at hxp_eq2
          omega
        have hOtherEven : ∀ z ∈ V_pos.erase x_p,
            (E_pos.filter (fun s => z ∈ s)).card =
              2 * ((E_pos.filter (fun s => z ∈ s)).card / 2) := by
          intro z hz
          have hz_Vpos := Finset.mem_of_mem_erase hz
          have hz_not_e1 := (Finset.mem_filter.mp hz_Vpos).2.1
          have hle2 := (hElk_bdry z hz_not_e1).1
          have hne1 := hAllNe1 z hz_Vpos
          rw [← hDeg_other z hz]
          omega
        have hSplit := (Finset.add_sum_erase V_pos
          (fun z => (E_pos.filter (fun s => z ∈ s)).card) hxp_Vpos).symm
        rw [hHandshake, hxp_Epos1, Finset.sum_congr rfl hOtherEven, ← Finset.mul_sum] at hSplit
        omega
      obtain ⟨w, hw_Vpos, hw_deg1⟩ := hEx1
      rcases (Finset.mem_filter.mp hw_Vpos).2 with ⟨hw_not_e1, hgw⟩
      have hw_not_Cann : w ∉ C_ann := by
        intro hw_C
        have h0 := hg0 w (hC_sub_X0 hw_C)
        linarith
      have hw_bdry : K₁.isBdryFace (insert w e₁) :=
        (hElk_bdry w hw_not_e1).2.mp hw_deg1
      exact ⟨w, hw_not_Cann, hgw, hw_bdry⟩
    rcases hh1_two f_ann hf_ann_surf with ⟨_, ⟨t_neg, ht_neg, hf_neg, hh_neg⟩, ⟨t_pos, ht_pos, hf_pos, hh_pos⟩⟩
    obtain ⟨b_neg, hb_neg_C, h_c1_sub, hb_neg_bdry⟩ := hSignFlank (fun v => c₁ - h_1 v)
      (fun v hv => sub_eq_zero.mpr (hh1_zero v hv).symm)
      (fun t ht hne => by
        rcases (hh1_star_full t ht hne).2.2 with hlt | hgt
        · exact Or.inl (fun v hv => sub_pos.mpr (hlt v hv))
        · exact Or.inr (fun v hv => sub_neg.mpr (hgt v hv)))
      ⟨t_neg, ht_neg, hf_neg, fun v hv => sub_pos.mpr (hh_neg v hv)⟩
      ⟨t_pos, ht_pos, hf_pos, fun v hv => sub_neg.mpr (hh_pos v hv)⟩
    obtain ⟨b_pos, hb_pos_C, h_sub_c1, hb_pos_bdry⟩ := hSignFlank (fun v => h_1 v - c₁)
      (fun v hv => sub_eq_zero.mpr (hh1_zero v hv))
      (fun t ht hne => by
        rcases (hh1_star_full t ht hne).2.2 with hlt | hgt
        · exact Or.inr (fun v hv => sub_neg.mpr (hlt v hv))
        · exact Or.inl (fun v hv => sub_pos.mpr (hgt v hv)))
      ⟨t_pos, ht_pos, hf_pos, fun v hv => sub_pos.mpr (hh_pos v hv)⟩
      ⟨t_neg, ht_neg, hf_neg, fun v hv => sub_neg.mpr (hh_neg v hv)⟩
    exact ⟨b_neg, b_pos, hb_neg_C, hb_pos_C, hb_neg_bdry, hb_pos_bdry,
      sub_pos.mp h_c1_sub, sub_pos.mp h_sub_c1⟩

  
  have hh'_out : ∀ (w : Fin K₁.n) (hw : w ∉ C_ann), h' (emb_out ⟨w, hw⟩) = h_1 w := by
    intro w hw
    dsimp only [h', emb_out]
    unfold cut2epzH fc1tpzEmbOut fc1tpzNOut
    rw [Fin.addCases_left, Equiv.symm_apply_apply]
  have hSideFlank : ∀ (cyc₁ : List (Fin C_ann.card)) (T₁_side T₁_other : Set (Fin K₁.n → ℝ)),
      IsClosed T₁_side → IsClosed T₁_other →
      Disjoint T₁_side T₁_other → Disjoint T₁_side S_mid_1 →
      K₁.bdryCarrier = T₁_side ∪ T₁_other ∪ S_mid_1 →
      (∀ u ∈ cyc₁, Pi.single (vAnn u) (1 : ℝ) ∈ T₁_side) →
      (∀ e₀ ∈ cut2eCycleDirEdges cyc₁,
        ((e₀.1, e₀.2) ∈ combDirEdges tris_ann ∨ (e₀.2, e₀.1) ∈ combDirEdges tris_ann) ∧
        ({e₀.1, e₀.2} : Finset (Fin C_ann.card)) ∈ surf2BdryEdges C_ann.card (tris_ann.map dTriFinset)) →
      ∀ d : Fin N₂ × Fin N₂,
        ({d.1, d.2} : Finset (Fin N₂)) ∈ surf2Edges N₂ (tris₂.map dTriFinset) →
        (∃ e₀ ∈ cut2eCycleDirEdges cyc₁,
          ι_surf (Pi.single d.1 1) ∈ zhSimplexCarrier C_ann.card {e₀.1, e₀.2} ∧
          ι_surf (Pi.single d.2 1) ∈ zhSimplexCarrier C_ann.card {e₀.1, e₀.2}) →
        ∃ f_neg f_pos : Finset (Fin K'.n),
          K'.isBdryFace f_neg ∧ K'.isBdryFace f_pos ∧
          zhSimplexCarrier K'.n f_neg ⊆ K'.carrier ∩ π ⁻¹' T₁_side ∧
          zhSimplexCarrier K'.n f_pos ⊆ K'.carrier ∩ π ⁻¹' T₁_side ∧
          ({vMap d.1, vMap d.2} : Finset (Fin K'.n)) ⊆ f_neg ∧
          ({vMap d.1, vMap d.2} : Finset (Fin K'.n)) ⊆ f_pos ∧
          (∀ b ∈ f_neg \ C'₂, h' b < c₁) ∧ (∀ b ∈ f_pos \ C'₂, c₁ < h' b) := by
    intro cyc₁ T₁_side T₁_other hCl_1 hCl_2 hDisj_12 hDisj_1S hBdry_eq
      hCyc1_in hCyc1_edges d hd_edge ⟨e₀, he₀_cyc, hd1_e0, hd2_e0⟩
    rcases hCyc1_edges e₀ he₀_cyc with ⟨he₀_dir, he₀_bdry⟩
    have he₀_mem : e₀.1 ∈ cyc₁ ∧ e₀.2 ∈ cyc₁ := by
      unfold cut2eCycleDirEdges at he₀_cyc
      rcases List.mem_map.mp he₀_cyc with ⟨i, _, rfl⟩
      exact ⟨List.getElem_mem _, List.getElem_mem _⟩
    have he₀_card2 : ({e₀.1, e₀.2} : Finset (Fin C_ann.card)).card = 2 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp he₀_bdry).1).2.1
    have he₀_ne : e₀.1 ≠ e₀.2 := by
      intro h; rw [h] at he₀_card2; simp at he₀_card2
    let a : Fin C_ann.card := min e₀.1 e₀.2
    let b : Fin C_ann.card := max e₀.1 e₀.2
    have hab_props : a < b ∧
        ({a, b} : Finset (Fin C_ann.card)) = {e₀.1, e₀.2} ∧
        a ∈ cyc₁ ∧
        ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) := by
      rcases lt_trichotomy e₀.1 e₀.2 with hlt | heq | hgt
      · have ha : a = e₀.1 := min_eq_left (le_of_lt hlt)
        have hb : b = e₀.2 := max_eq_right (le_of_lt hlt)
        rw [ha, hb]
        exact ⟨hlt, rfl, he₀_mem.1, he₀_dir⟩
      · exact False.elim (he₀_ne heq)
      · have ha : a = e₀.2 := min_eq_right (le_of_lt hgt)
        have hb : b = e₀.1 := max_eq_left (le_of_lt hgt)
        rw [ha, hb]
        exact ⟨hgt, Finset.pair_comm e₀.2 e₀.1, he₀_mem.2, he₀_dir.symm⟩
    rcases hab_props with ⟨hab_lt, hab_pair_eq, ha_cyc₁, hab_dir⟩
    have hab_bdry : ({a, b} : Finset (Fin C_ann.card)) ∈
        surf2BdryEdges C_ann.card (tris_ann.map dTriFinset) := hab_pair_eq.symm ▸ he₀_bdry
    have hDec1 : (fun x y : Fin C_ann.card => Classical.propDecidable (x = y)) =
        instDecidableEqFin C_ann.card := Subsingleton.elim _ _
    have hDec2 : (fun x y : Fin N₂ => Classical.propDecidable (x = y)) =
        instDecidableEqFin N₂ := Subsingleton.elim _ _
    have hex_ch := hChRef a b hab_dir
    let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
    have hch_eq : ch = Classical.choose hex_ch := by
      dsimp only [ch]
      unfold cut2epzChCan
      dsimp only
      rw [hDec1, hDec2]
      simp only [hex_ch, ↓reduceDIte]
    have hch_spec := Classical.choose_spec hex_ch
    have hch_mem_iff : ∀ u : Fin N₂,
        ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {a, b} ↔ u ∈ ch := by
      rw [hch_eq]; exact hch_spec.2.2.2.2.2.1
    have hch_exhaust : ∀ e ∈ surf2Edges N₂ (tris₂.map dTriFinset),
        (∀ u ∈ e, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {a, b}) →
        ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
          e = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk} := by
      rw [hch_eq]; exact hch_spec.2.2.2.2.2.2
    obtain ⟨k, hk, hd_pair⟩ := hch_exhaust {d.1, d.2} hd_edge (by
      intro u hu
      rw [hab_pair_eq]
      rcases Finset.mem_insert.mp hu with rfl | hu2
      · exact hd1_e0
      · rw [Finset.mem_singleton.mp hu2]; exact hd2_e0)
    let u₀ : Fin N₂ := ch[k]'(Nat.lt_of_succ_lt hk)
    let u₁ : Fin N₂ := ch[k + 1]'hk
    have hu₀_ab : ι_surf (Pi.single u₀ 1) ∈ zhSimplexCarrier C_ann.card {a, b} :=
      (hch_mem_iff u₀).mpr (List.getElem_mem _)
    have hu₁_ab : ι_surf (Pi.single u₁ 1) ∈ zhSimplexCarrier C_ann.card {a, b} :=
      (hch_mem_iff u₁).mpr (List.getElem_mem _)
    have hLiftApex : ∀ (w : Fin K₁.n) (hw : w ∉ C_ann),
        K₁.isBdryFace {w, vAnn a, vAnn b} →
        let f' : Finset (Fin K'.n) := {emb_out ⟨w, hw⟩, vMap u₀, vMap u₁}
        K'.isBdryFace f' ∧
        zhSimplexCarrier K'.n f' ⊆ K'.carrier ∩ π ⁻¹' T₁_side ∧
        ({vMap d.1, vMap d.2} : Finset (Fin K'.n)) ⊆ f' ∧
        (∀ q ∈ f' \ C'₂, h' q = h_1 w) := by
      intro w hw hf₁
      let f' : Finset (Fin K'.n) := {emb_out ⟨w, hw⟩, vMap u₀, vMap u₁}
      have hf'_bdry : K'.isBdryFace f' :=
        (hBdryIff_K' f').mpr (Or.inr (Or.inr ⟨w, hw, a, b, k, hk, hab_lt, hf₁, rfl⟩))
      have hd_sub_f' : ({vMap d.1, vMap d.2} : Finset (Fin K'.n)) ⊆ f' := by
        have hv_in : ∀ u : Fin N₂, u ∈ ({d.1, d.2} : Finset (Fin N₂)) → (vMap u : Fin K'.n) ∈ f' := by
          intro u hu
          rw [hd_pair] at hu
          rcases Finset.mem_insert.mp hu with rfl | hu1
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact (Finset.mem_singleton.mp hu1) ▸
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq2
        · exact hv_in d.1 (Finset.mem_insert_self _ _)
        · exact (Finset.mem_singleton.mp hq2) ▸
            hv_in d.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hh'_sdiff : ∀ q ∈ f' \ C'₂, h' q = h_1 w := by
        intro q hq
        rcases Finset.mem_sdiff.mp hq with ⟨hq_f', hq_not_C2⟩
        have hq_eq : q = emb_out ⟨w, hw⟩ := by
          rcases Finset.mem_insert.mp hq_f' with rfl | hq_rest
          · rfl
          · rcases Finset.mem_insert.mp hq_rest with rfl | hq_u1
            · exact False.elim (hq_not_C2 (Finset.mem_image_of_mem vMap (Finset.mem_univ u₀)))
            · rw [Finset.mem_singleton.mp hq_u1] at hq_not_C2
              exact False.elim (hq_not_C2 (Finset.mem_image_of_mem vMap (Finset.mem_univ u₁)))
        rw [hq_eq]
        exact hh'_out w hw
      have hf'_carr : zhSimplexCarrier K'.n f' ⊆ K'.carrier := by
        intro z hz
        rcases hfilt : K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t')) with _ | ⟨t', _⟩
        · have hlen := hf'_bdry.2
          rw [hfilt] at hlen
          simp at hlen
        · have ht'_filt : t' ∈ K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t')) := by
            rw [hfilt]; simp
          rcases List.mem_filter.mp ht'_filt with ⟨ht'_mem, hf'_sub_b⟩
          have hf'_sub : f' ⊆ zhTetFinset t' := of_decide_eq_true hf'_sub_b
          exact ⟨t', ht'_mem, hz.1, hz.2.1, fun i hi => hz.2.2 i (fun h => hi (hf'_sub h))⟩
      let f₁ : Finset (Fin K₁.n) := {w, vAnn a, vAnn b}
      let V := fc1tpzVertVec C_ann N₂ ι_surf
      have hSingle_in_Δ1 : ∀ x ∈ f₁,
          (Pi.single x (1 : ℝ) : Fin K₁.n → ℝ) ∈ zhSimplexCarrier K₁.n f₁ := by
        intro x hx
        refine ⟨fun i => by simp [Pi.single_apply]; split_ifs <;> norm_num, ?_,
          fun i hi => by simp [show i ≠ x from fun h => hi (h ▸ hx)]⟩
        rw [Finset.sum_eq_single x]
        · simp
        · intro i _ hix; simp [hix]
        · intro hx_abs; exact False.elim (hx_abs (Finset.mem_univ x))
      have hSub_Δ1 : ∀ ξ ∈ zhSimplexCarrier C_ann.card {a, b},
          fc1tEmbedSub C_ann ξ ∈ zhSimplexCarrier K₁.n f₁ := by
        intro ξ hξ
        refine ⟨?_, ?_, ?_⟩
        · intro i
          simp only [fc1tEmbedSub, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_nonneg fun j _ => mul_nonneg (hξ.1 j) ?_
          simp only [Pi.single_apply]
          split_ifs <;> norm_num
        · have hsum1 : ∑ i : Fin K₁.n, (fc1tEmbedSub C_ann ξ) i =
              ∑ i : Fin K₁.n, ∑ j : Fin C_ann.card,
                ξ j * (Pi.single (vAnn j) (1 : ℝ) : Fin K₁.n → ℝ) i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [fc1tEmbedSub, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul]
            rfl
          rw [hsum1, Finset.sum_comm]
          have hsum2 : ∀ j : Fin C_ann.card,
              (∑ i : Fin K₁.n, ξ j * (Pi.single (vAnn j) (1 : ℝ) : Fin K₁.n → ℝ) i) = ξ j := by
            intro j
            rw [Finset.sum_eq_single (vAnn j)]
            · simp
            · intro i _ hij; simp [hij]
            · intro hj_abs
              exact False.elim (hj_abs (Finset.mem_univ _))
          simp_rw [hsum2]
          exact hξ.2.1
        · intro i hi_not_f1
          simp only [fc1tEmbedSub, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hj : j ∈ ({a, b} : Finset (Fin C_ann.card))
          · have hvj_f1 : vAnn j ∈ f₁ := by
              dsimp only [f₁]
              rcases Finset.mem_insert.mp hj with rfl | hjb
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
              · rw [Finset.mem_singleton.mp hjb]
                exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            have hij : i ≠ (C_ann.equivFin.symm j).1 := fun h => hi_not_f1 (h ▸ hvj_f1)
            simp [hij]
          · rw [hξ.2.2 j hj, zero_mul]
      have hVq : ∀ q ∈ f', V q ∈ zhSimplexCarrier K₁.n f₁ := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq_rest
        · have hVw : V (emb_out ⟨w, hw⟩) = Pi.single w (1 : ℝ) := by
            dsimp only [V, emb_out]
            unfold fc1tpzVertVec fc1tpzEmbOut fc1tpzNOut
            rw [Fin.addCases_left, Equiv.symm_apply_apply]
          rw [hVw]
          exact hSingle_in_Δ1 w (Finset.mem_insert_self w _)
        · rcases Finset.mem_insert.mp hq_rest with rfl | hq_u1
          · have hVu0 : V (vMap u₀) = fc1tEmbedSub C_ann (ι_surf (Pi.single u₀ 1)) := by
              dsimp only [V, vMap]; unfold fc1tpzVertVec fc1tpzVMap; rw [Fin.addCases_right]
            rw [hVu0]; exact hSub_Δ1 _ hu₀_ab
          · rw [Finset.mem_singleton.mp hq_u1]
            have hVu1 : V (vMap u₁) = fc1tEmbedSub C_ann (ι_surf (Pi.single u₁ 1)) := by
              dsimp only [V, vMap]; unfold fc1tpzVertVec fc1tpzVMap; rw [Fin.addCases_right]
            rw [hVu1]; exact hSub_Δ1 _ hu₁_ab
      have hPi_Δ1 : ∀ z ∈ zhSimplexCarrier K'.n f', π z ∈ zhSimplexCarrier K₁.n f₁ := by
        intro z hz
        have hPi_apply_aux : ∀ (z' : Fin (fc1tpzNOut C_ann + N₂) → ℝ) (i : Fin K₁.n),
            (π z') i = ∑ q : Fin (fc1tpzNOut C_ann + N₂), z' q * V q i := by
          intro z' i
          dsimp only [π, V]
          unfold fc1tpzPi
          rw [Fintype.linearCombination_apply]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hPi_apply : ∀ i : Fin K₁.n, (π z) i = ∑ q : Fin K'.n, z q * V q i :=
          hPi_apply_aux z
        refine ⟨?_, ?_, ?_⟩
        · intro i
          rw [hPi_apply i]
          refine Finset.sum_nonneg fun q _ => ?_
          by_cases hq : q ∈ f'
          · exact mul_nonneg (hz.1 q) ((hVq q hq).1 i)
          · rw [hz.2.2 q hq, zero_mul]
        · simp_rw [hPi_apply]
          rw [Finset.sum_comm]
          have hq_sum : ∀ q : Fin K'.n, (∑ i : Fin K₁.n, z q * V q i) = z q := by
            intro q
            rw [← Finset.mul_sum]
            by_cases hq : q ∈ f'
            · rw [(hVq q hq).2.1, mul_one]
            · rw [hz.2.2 q hq, zero_mul]
          simp_rw [hq_sum]
          exact hz.2.1
        · intro i hi_not_f1
          rw [hPi_apply i]
          refine Finset.sum_eq_zero fun q _ => ?_
          by_cases hq : q ∈ f'
          · rw [(hVq q hq).2.2 i hi_not_f1, mul_zero]
          · rw [hz.2.2 q hq, zero_mul]
      have hConv_Δ1 : Convex ℝ (zhSimplexCarrier K₁.n f₁) := by
        intro x hx y hy α β hα hβ hαβ
        refine ⟨fun i => add_nonneg (mul_nonneg hα (hx.1 i)) (mul_nonneg hβ (hy.1 i)), ?_, ?_⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum]
          rw [hx.2.1, hy.2.1, mul_one, mul_one, hαβ]
        · intro i hi
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2.2 i hi, hy.2.2 i hi,
            mul_zero, add_zero]
      have hΔ1_bdry : zhSimplexCarrier K₁.n f₁ ⊆ T₁_side ∪ (T₁_other ∪ S_mid_1) := by
        intro y hy
        have hy_b : y ∈ K₁.bdryCarrier := ⟨f₁, hf₁, hy⟩
        rw [hBdry_eq, Set.union_assoc] at hy_b
        exact hy_b
      have hDisj_tot : Disjoint T₁_side (T₁_other ∪ S_mid_1) := hDisj_12.union_right hDisj_1S
      have hInter_empty : zhSimplexCarrier K₁.n f₁ ∩ (T₁_side ∩ (T₁_other ∪ S_mid_1)) = ∅ := by
        rw [hDisj_tot.inter_eq, Set.inter_empty]
      have hva_Δ1 : (Pi.single (vAnn a) (1 : ℝ) : Fin K₁.n → ℝ) ∈ zhSimplexCarrier K₁.n f₁ :=
        hSingle_in_Δ1 (vAnn a) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hva_T1 : Pi.single (vAnn a) (1 : ℝ) ∈ T₁_side := hCyc1_in a ha_cyc₁
      have hΔ1_T1 : zhSimplexCarrier K₁.n f₁ ⊆ T₁_side := by
        rcases isPreconnected_iff_subset_of_disjoint_closed.mp hConv_Δ1.isPreconnected
            T₁_side (T₁_other ∪ S_mid_1) hCl_1 (hCl_2.union hCl_Smid) hΔ1_bdry hInter_empty with
          hSub1 | hSub2
        · exact hSub1
        · exact False.elim (Set.disjoint_left.mp hDisj_tot hva_T1 (hSub2 hva_Δ1))
      refine ⟨hf'_bdry, ?_, hd_sub_f', hh'_sdiff⟩
      intro z hz
      exact ⟨hf'_carr hz, hΔ1_T1 (hPi_Δ1 z hz)⟩
    obtain ⟨b_neg, b_pos, hb_neg_C, hb_pos_C, hb_neg_bdry, hb_pos_bdry, hh_neg, hh_pos⟩ :=
      hParentFlank a b hab_bdry
    obtain ⟨hf_neg_b, hf_neg_T, hd_neg, hh'_neg_eq⟩ := hLiftApex b_neg hb_neg_C hb_neg_bdry
    obtain ⟨hf_pos_b, hf_pos_T, hd_pos, hh'_pos_eq⟩ := hLiftApex b_pos hb_pos_C hb_pos_bdry
    exact ⟨{emb_out ⟨b_neg, hb_neg_C⟩, vMap u₀, vMap u₁},
      {emb_out ⟨b_pos, hb_pos_C⟩, vMap u₀, vMap u₁},
      hf_neg_b, hf_pos_b, hf_neg_T, hf_pos_T, hd_neg, hd_pos,
      fun q hq => by rw [hh'_neg_eq q hq]; exact hh_neg,
      fun q hq => by rw [hh'_pos_eq q hq]; exact hh_pos⟩

  
  have hvMapCycles : ∀ u : Fin N₂,
      (u ∈ cyc₂_m ↔ Pi.single (vMap u) (1 : ℝ) ∈ T_K'_m) ∧
      (u ∈ cyc₂_p ↔ Pi.single (vMap u) (1 : ℝ) ∈ T_K'_p) ∧
      (u ∉ cyc₂_m → u ∉ cyc₂_p → ∀ f_b : Finset (Fin K'.n), K'.isBdryFace f_b → vMap u ∉ f_b) ∧
      ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
        y₂' (Pi.single (vMap u) (1 : ℝ)) = QuotientAddGroup.mk (s₂ * (pFund u).2)) := by
    have hSingle_carr : ∀ u : Fin N₂, Pi.single (vMap u) (1 : ℝ) ∈ K'.carrier := by
      intro u
      obtain ⟨t', ht'_mem, hv_in⟩ := hVert_K' (vMap u)
      have hv_in' : vMap u ∈ (zhTetFinset t' : Finset (Fin (fc1tpzNOut C_ann + N₂))) := hv_in
      let w_u : Fin (fc1tpzNOut C_ann + N₂) → ℝ := Pi.single (vMap u) (1 : ℝ)
      have h_nonneg : ∀ i : Fin (fc1tpzNOut C_ann + N₂), 0 ≤ w_u i := by
        intro i; simp [w_u, Pi.single_apply]; split_ifs <;> norm_num
      have h_sum : ∑ i : Fin (fc1tpzNOut C_ann + N₂), w_u i = 1 := by
        rw [Finset.sum_eq_single (vMap u)]
        · simp [w_u]
        · intro i _ hiu; simp [w_u, hiu]
        · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
      have h_supp : ∀ i : Fin (fc1tpzNOut C_ann + N₂),
          i ∉ (zhTetFinset t' : Finset (Fin (fc1tpzNOut C_ann + N₂))) → w_u i = 0 := by
        intro i hi
        simp [w_u, show i ≠ vMap u from fun h => hi (h ▸ hv_in')]
      exact ⟨t', ht'_mem, h_nonneg, h_sum, h_supp⟩
    have hEmbed_single : ∀ j : Fin C_ann.card,
        fc1tEmbedSub C_ann (Pi.single j (1 : ℝ)) = Pi.single (vAnn j) (1 : ℝ) := by
      intro j
      change ∑ k : Fin C_ann.card,
          ((Pi.single j (1 : ℝ) : Fin C_ann.card → ℝ) k) •
            (Pi.single (vAnn k) (1 : ℝ) : Fin K₁.n → ℝ) =
        (Pi.single (vAnn j) (1 : ℝ) : Fin K₁.n → ℝ)
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ j))
    have hPi_vMap : ∀ u : Fin N₂,
        π (Pi.single (vMap u) (1 : ℝ)) = fc1tEmbedSub C_ann (ι_surf (Pi.single u 1)) := by
      intro u
      dsimp only [π, vMap, K', cut2epzMan]
      unfold fc1tpzPi fc1tpzVertVec fc1tpzVMap
      rw [Fintype.linearCombination_apply_single, one_smul, Fin.addCases_right]
    have hSignCongr : ∀ x y : ℝ,
        (QuotientAddGroup.mk x : AddCircle (1 : ℝ)) = QuotientAddGroup.mk y →
        (QuotientAddGroup.mk (s₂ * x) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (s₂ * y) := by
      intro x y hxy
      rcases hs₂ with rfl | rfl
      · simpa only [one_mul] using hxy
      · rw [neg_one_mul, neg_one_mul, QuotientAddGroup.mk_neg, QuotientAddGroup.mk_neg, hxy]
    have hFwd_m : ∀ u ∈ cyc₂_m,
        Pi.single (vMap u) (1 : ℝ) ∈ T_K'_m ∧
        y₂' (Pi.single (vMap u) (1 : ℝ)) = QuotientAddGroup.mk (s₂ * (pFund u).2) := by
      intro u hu
      obtain ⟨i, α, hα, hι_eq, hz_eq⟩ := hRef_m u hu
      have hπ_eq : π (Pi.single (vMap u) (1 : ℝ)) =
          (1 - α) • Pi.single (vAnn (cyc_m[i.val]'i.isLt)) (1 : ℝ) +
          α • Pi.single (vAnn (cyc_m[(i.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) (1 : ℝ) := by
        rw [hPi_vMap u, hι_eq, map_add, map_smul, map_smul, hEmbed_single, hEmbed_single]
      rcases (hSeg_m_full i).2.2 α hα with ⟨hw_Tm, hy2_w⟩
      refine ⟨⟨hSingle_carr u, ?_⟩, ?_⟩
      · change π (Pi.single (vMap u) (1 : ℝ)) ∈ T_K1_m
        rw [hπ_eq]; exact hw_Tm
      · change y₂_1 (π (Pi.single (vMap u) (1 : ℝ))) = _
        rw [hπ_eq, hy2_w, (hSignCongr _ _ hz_eq).symm]
    have hFwd_p : ∀ u ∈ cyc₂_p,
        Pi.single (vMap u) (1 : ℝ) ∈ T_K'_p ∧
        y₂' (Pi.single (vMap u) (1 : ℝ)) = QuotientAddGroup.mk (s₂ * (pFund u).2) := by
      intro u hu
      obtain ⟨i, α, hα, hι_eq, hz_eq⟩ := hRef_p u hu
      have hπ_eq : π (Pi.single (vMap u) (1 : ℝ)) =
          (1 - α) • Pi.single (vAnn (cyc_p[i.val]'i.isLt)) (1 : ℝ) +
          α • Pi.single (vAnn (cyc_p[(i.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) (1 : ℝ) := by
        rw [hPi_vMap u, hι_eq, map_add, map_smul, map_smul, hEmbed_single, hEmbed_single]
      rcases (hSeg_p_full i).2.2 α hα with ⟨hw_Tp, hy2_w⟩
      refine ⟨⟨hSingle_carr u, ?_⟩, ?_⟩
      · change π (Pi.single (vMap u) (1 : ℝ)) ∈ T_K1_p
        rw [hπ_eq]; exact hw_Tp
      · change y₂_1 (π (Pi.single (vMap u) (1 : ℝ))) = _
        rw [hπ_eq, hy2_w, (hSignCongr _ _ hz_eq).symm]
    have hBdrySubCarr : K'.bdryCarrier ⊆ K'.carrier := by
      rintro w' ⟨f', hf', hw'_f'⟩
      rcases hfilt : K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t')) with _ | ⟨t', _⟩
      · have hlen := hf'.2
        rw [hfilt] at hlen; simp at hlen
      · have ht'_filt : t' ∈ K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t')) := by
          rw [hfilt]; simp
        rcases List.mem_filter.mp ht'_filt with ⟨ht'_mem, hf'_sub_b⟩
        have hf'_sub : f' ⊆ zhTetFinset t' := of_decide_eq_true hf'_sub_b
        exact ⟨t', ht'_mem, hw'_f'.1, hw'_f'.2.1,
          fun i hi => hw'_f'.2.2 i (fun h => hi (hf'_sub h))⟩
    have hPullBdry : ∀ u : Fin N₂,
        π (Pi.single (vMap u) (1 : ℝ)) ∈ K₁.bdryCarrier → u ∈ cyc₂_m ∨ u ∈ cyc₂_p := by
      intro u hπ_bdry
      rw [← hBdryImg] at hπ_bdry
      rcases hπ_bdry with ⟨w', hw'_bdry, hw'_eq⟩
      have hw'_same : w' = Pi.single (vMap u) (1 : ℝ) :=
        hCarr.1 (hBdrySubCarr hw'_bdry) (hSingle_carr u) hw'_eq
      rw [hw'_same] at hw'_bdry
      rcases hw'_bdry with ⟨f', hf'_bdry, hsingle_f'⟩
      have hv_in_f' : vMap u ∈ f' := by
        by_contra hnot
        have h0 := hsingle_f'.2.2 (vMap u) hnot
        simp at h0
      exact (hvMapBdry u).mp ⟨f', hf'_bdry, hv_in_f'⟩
    intro u
    refine ⟨?_, ?_, ?_, ?_⟩
    · constructor
      · exact fun hu => (hFwd_m u hu).1
      · intro hu_Tm
        have hπ_Tm : π (Pi.single (vMap u) (1 : ℝ)) ∈ T_K1_m := hu_Tm.2
        have hπ_bdry : π (Pi.single (vMap u) (1 : ℝ)) ∈ K₁.bdryCarrier := by
          rw [hBdry_K1]; exact Or.inl (Or.inl hπ_Tm)
        rcases hPullBdry u hπ_bdry with hu_m | hu_p
        · exact hu_m
        · have hπ_Tp : π (Pi.single (vMap u) (1 : ℝ)) ∈ T_K1_p := (hFwd_p u hu_p).1.2
          exact False.elim (Set.disjoint_left.mp hDisj_mp hπ_Tm hπ_Tp)
    · constructor
      · exact fun hu => (hFwd_p u hu).1
      · intro hu_Tp
        have hπ_Tp : π (Pi.single (vMap u) (1 : ℝ)) ∈ T_K1_p := hu_Tp.2
        have hπ_bdry : π (Pi.single (vMap u) (1 : ℝ)) ∈ K₁.bdryCarrier := by
          rw [hBdry_K1]; exact Or.inl (Or.inr hπ_Tp)
        rcases hPullBdry u hπ_bdry with hu_m | hu_p
        · have hπ_Tm : π (Pi.single (vMap u) (1 : ℝ)) ∈ T_K1_m := (hFwd_m u hu_m).1.2
          exact False.elim (Set.disjoint_left.mp hDisj_mp hπ_Tm hπ_Tp)
        · exact hu_p
    · intro hnot_m hnot_p f_b hf_b hv_fb
      rcases (hvMapBdry u).mp ⟨f_b, hf_b, hv_fb⟩ with hm | hp
      · exact hnot_m hm
      · exact hnot_p hp
    · rintro (hu_m | hu_p)
      · exact (hFwd_m u hu_m).2
      · exact (hFwd_p u hu_p).2

  
  refine ⟨?_, ?_, hvMapCycles⟩
  · intro d hd
    have hd_swap : d.swap ∈ cut2eCycleDirEdges cyc₂_p ++ (cut2eCycleDirEdges cyc₂_m).map Prod.swap :=
      List.mem_append_right _ (List.mem_map_of_mem hd)
    have hd_bdry : ({d.1, d.2} : Finset (Fin N₂)) ∈ surf2BdryEdges N₂ (tris₂.map dTriFinset) :=
      (hBdryEdges₂ {d.1, d.2}).mpr ⟨d.swap, hd_swap, Finset.pair_comm d.1 d.2⟩
    refine hSideFlank cyc_m T_K1_m T_K1_p hCl_Tm hCl_Tp hDisj_mp hDisj_mS hBdry_K1 hCyc_m_in
      (fun e₀ he₀ => ?_) d (Finset.mem_filter.mp hd_bdry).1 (hPatch_m d hd)
    have he₀_swap : e₀.swap ∈ cut2eCycleDirEdges cyc_p ++ (cut2eCycleDirEdges cyc_m).map Prod.swap :=
      List.mem_append_right _ (List.mem_map_of_mem he₀)
    exact ⟨Or.inr (hBdryDir₁ e₀.swap he₀_swap).1,
      (hBdryEdges₁ {e₀.1, e₀.2}).mpr ⟨e₀.swap, he₀_swap, Finset.pair_comm e₀.1 e₀.2⟩⟩
  · intro d hd
    have hd_in : d ∈ cut2eCycleDirEdges cyc₂_p ++ (cut2eCycleDirEdges cyc₂_m).map Prod.swap :=
      List.mem_append_left _ hd
    have hd_bdry : ({d.1, d.2} : Finset (Fin N₂)) ∈ surf2BdryEdges N₂ (tris₂.map dTriFinset) :=
      (hBdryEdges₂ {d.1, d.2}).mpr ⟨d, hd_in, rfl⟩
    have hBdry_K1_swap : K₁.bdryCarrier = T_K1_p ∪ T_K1_m ∪ S_mid_1 := by
      rw [Set.union_comm T_K1_p T_K1_m]; exact hBdry_K1
    refine hSideFlank cyc_p T_K1_p T_K1_m hCl_Tp hCl_Tm hDisj_mp.symm hDisj_pS hBdry_K1_swap hCyc_p_in
      (fun e₀ he₀ => ?_) d (Finset.mem_filter.mp hd_bdry).1 (hPatch_p d hd)
    have he₀_in : e₀ ∈ cut2eCycleDirEdges cyc_p ++ (cut2eCycleDirEdges cyc_m).map Prod.swap :=
      List.mem_append_left _ he₀
    exact ⟨Or.inl (hBdryDir₁ e₀ he₀_in).1,
      (hBdryEdges₁ {e₀.1, e₀.2}).mpr ⟨e₀, he₀_in, rfl⟩⟩


theorem cut2epz_c2_fullness_twosided_and_star_linearity : ∀ (W₁₁ M₁_ext K₁ : ZHCombMan3)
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
       let π := fc1tpzPi C_ann N₂ ι_surf
       let ι_K' := ι_K₁.comp π
       let vMap := fc1tpzVMap C_ann N₂
       let h' := cut2epzH C_ann h_1 c₁ N₂
       let ψ' := ψ_1 ∘ π
       let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
       (∀ t ∈ K'.tets, ¬ (zhTetFinset t ⊆ C'₂)) ∧
       (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ C'₂ →
         (∃ t ∈ K'.tets, e ⊆ zhTetFinset t) →
         ∃ τ ∈ tris₂, e ⊆ {vMap τ.1, vMap τ.2.1, vMap τ.2.2}) ∧
       (∀ f : Finset (Fin K'.n), f.card = 3 → f ⊆ C'₂ →
         (∃ t ∈ K'.tets, f ⊆ zhTetFinset t) →
         ∃ τ ∈ tris₂, f = {vMap τ.1, vMap τ.2.1, vMap τ.2.2}) ∧
       (∀ τ ∈ tris₂,
         let f := ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n))
         (∃ t_neg ∈ K'.tets, f ⊆ zhTetFinset t_neg ∧ ∀ b ∈ zhTetFinset t_neg \ f, h' b < c₁) ∧
         (∃ t_pos ∈ K'.tets, f ⊆ zhTetFinset t_pos ∧ ∀ b ∈ zhTetFinset t_pos \ f, c₁ < h' b)) ∧
       (∀ u ∈ C'₂, h' u = c₁) ∧
       (∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty →
         Disjoint (ι_K' '' zhSimplexCarrier K'.n (zhTetFinset t))
           (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) ∧
         (∀ v ∈ zhTetFinset t, |h' v - c₁| < 1 / 8 ∧ (h' v = c₁ ↔ v ∈ C'₂)) ∧
         (∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset t),
           ψ' w = QuotientAddGroup.mk (∑ i : Fin K'.n, w i * h' i)) ∧
         ((∀ b ∈ zhTetFinset t \ C'₂, h' b < c₁) ∨
          (∀ b ∈ zhTetFinset t \ C'₂, c₁ < h' b)))) :=
by
  intro W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
    g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1 C_ann tris_ann
    cyc_m cyc_p z_m z_p m_sph S_sph ι_sph N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
    hPrep hRef hPatch hCarr hBase
  rcases hPrep with
    ⟨hProper, _, _, hC_sub, hOri₁, hF_ann, _, _, _, _, _, _, _,
     hSliceH₁, hStarH₁, hTwoSided₁, _, hStarIso, _⟩
  rcases hProper with
    ⟨hr₂_lo, hr₂_r₃, _, _, _, hFC1_K₁, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     ⟨α_safe, hr₃_α, hα_hi, _, hDisj₁⟩, _, _, _, _, _, _, _, _, _, _, _,
     hNoSubX₀, hFullE₁, _⟩
  have hr₃_pos : 0 < r₃ := by linarith
  have hK₁_card : ∀ t₁ ∈ K₁.tets, (zhTetFinset t₁).card = 4 := hFC1_K₁.2.2.1
  have hK'_card : ∀ t' ∈ (cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf).tets,
      (zhTetFinset t').card = 4 := hBase.2.2.1
  dsimp only
  let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
  let emb_out := fc1tpzEmbOut C_ann N₂
  let vMap := fc1tpzVMap C_ann N₂
  let C'₂ : Finset (Fin (fc1tpzNOut C_ann + N₂)) := Finset.univ.image vMap
  let h' := cut2epzH C_ann h_1 c₁ N₂
  let π := fc1tpzPi C_ann N₂ ι_surf
  let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
  have hCarr4 : ∀ (t' : Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
                        Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂)),
      t' ∈ K₁.tets.flatMap (cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf) →
      ∃ t₁ ∈ K₁.tets,
        t' ∈ cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ ∧
        ((zhTetFinset t' ∩ C'₂).Nonempty ↔ (zhTetFinset t₁ ∩ C_ann).Nonempty) ∧
        zhTetFinset t' \ C'₂ =
          (zhTetFinset t₁ \ C_ann).attach.image
            (fun x => emb_out ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩) ∧
        π '' zhSimplexCarrier (fc1tpzNOut C_ann + N₂) (zhTetFinset t') ⊆
          zhSimplexCarrier K₁.n (zhTetFinset t₁) := hCarr.2.2.2

  have hListLen3 : ∀ {α : Type} (L : List α), L.length = 3 → ∃ a b d, L = [a, b, d] := by
    intro α L hlen
    rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | _⟩⟩⟩ <;> simp at hlen
    exact ⟨a, b, d, rfl⟩

  have hInj_emb : Function.Injective emb_out := by
    intro x y hxy
    have h1 : (fc1tpzOutFinset C_ann).equivFin ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩ =
        (fc1tpzOutFinset C_ann).equivFin ⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y.1, y.2⟩⟩ :=
      (Fin.castAdd_injective _ _) hxy
    have h2 := (fc1tpzOutFinset C_ann).equivFin.injective h1
    replace h2 := Subtype.ext_iff.mp h2
    exact Subtype.ext h2

  have hEmb_not_C2 : ∀ x : {w : Fin K₁.n // w ∉ C_ann}, emb_out x ∉ C'₂ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, _, hu_eq⟩
    have hv1 : (vMap u).val = fc1tpzNOut C_ann + u.val := Fin.val_natAdd (fc1tpzNOut C_ann) u
    have hv2 : (emb_out x).val < fc1tpzNOut C_ann := by
      dsimp only [emb_out, fc1tpzEmbOut, fc1tpzNOut]
      rw [Fin.val_castAdd]
      exact ((fc1tpzOutFinset C_ann).equivFin _).isLt
    rw [hu_eq] at hv1
    omega

  have hH_emb : ∀ x : {w : Fin K₁.n // w ∉ C_ann}, h' (emb_out x) = h_1 x.1 := by
    intro x
    dsimp only [h', cut2epzH, emb_out, fc1tpzEmbOut, fc1tpzNOut]
    rw [Fin.addCases_left, Equiv.symm_apply_apply]

  have hH_C2 : ∀ u ∈ C'₂, h' u = c₁ := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨u₀, _, rfl⟩
    dsimp only [h', cut2epzH, vMap, fc1tpzVMap]
    exact Fin.addCases_right u₀

  have hInj_vAnn : Function.Injective vAnn :=
    Subtype.val_injective.comp C_ann.equivFin.symm.injective

  have hvAnn_mem : ∀ i : Fin C_ann.card, vAnn i ∈ C_ann :=
    fun i => (C_ann.equivFin.symm i).2

  have hSingleN₂ :
      @Pi.single (Fin N₂) (fun _ => ℝ) (fun _ => Real.instZero)
        (fun x y => Classical.propDecidable (x = y)) =
      @Pi.single (Fin N₂) (fun _ => ℝ) (fun _ => Real.instZero)
        (instDecidableEqFin N₂) := by
    congr 1; exact Subsingleton.elim _ _
  have hSingleC :
      @Pi.single (Fin C_ann.card) (fun _ => ℝ) (fun _ => Real.instZero)
        (fun x y => Classical.propDecidable (x = y)) =
      @Pi.single (Fin C_ann.card) (fun _ => ℝ) (fun _ => Real.instZero)
        (instDecidableEqFin C_ann.card) := by
    congr 1; exact Subsingleton.elim _ _
  have hInsN₂ :
      @Insert.insert (Fin N₂) (Finset (Fin N₂))
        (@Finset.instInsert (Fin N₂) (fun x y => Classical.propDecidable (x = y))) =
      @Insert.insert (Fin N₂) (Finset (Fin N₂))
        (@Finset.instInsert (Fin N₂) (instDecidableEqFin N₂)) := by
    congr 2; exact Subsingleton.elim _ _
  have hInsC :
      @Insert.insert (Fin C_ann.card) (Finset (Fin C_ann.card))
        (@Finset.instInsert (Fin C_ann.card) (fun x y => Classical.propDecidable (x = y))) =
      @Insert.insert (Fin C_ann.card) (Finset (Fin C_ann.card))
        (@Finset.instInsert (Fin C_ann.card) (instDecidableEqFin C_ann.card)) := by
    congr 2; exact Subsingleton.elim _ _

  
  have hChCanSpec : ∀ a b : Fin C_ann.card,
      ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) →
      let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
      2 ≤ ch.length ∧
      ch.Nodup ∧
      (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
        ι_surf (Pi.single (ch[k]'(Nat.lt_of_succ_lt hk)) 1) b <
          ι_surf (Pi.single (ch[k + 1]'hk) 1) b ∧
        ((a, b) ∈ combDirEdges tris_ann →
          (ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk) ∈ combDirEdges tris₂)) ∧
      (∀ u : Fin N₂, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {a, b} ↔ u ∈ ch) := by
    intro a b hab_or
    have hex_std := hRef.2.2.2.2.2.1 a b hab_or
    dsimp only
    generalize hch_def : cut2epzChCan tris_ann tris₂ ι_surf a b = ch
    unfold cut2epzChCan at hch_def
    dsimp only at hch_def
    split_ifs at hch_def with hex_cls
    · have hspec := Classical.choose_spec hex_cls
      rw [hch_def] at hspec
      simp_rw [hSingleN₂, hSingleC, hInsN₂, hInsC] at hspec
      exact ⟨hspec.1, hspec.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.1⟩
    · exfalso
      simp_rw [hSingleN₂, hSingleC, hInsN₂, hInsC] at hex_cls
      exact hex_cls hex_std

  have hK'_card4 : ∀ (t' : Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
                           Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂)),
      t' ∈ K₁.tets.flatMap (cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf) →
      (zhTetFinset t').card = 4 := hK'_card

  
  have hTetInterCard : ∀ (t : Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
                              Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂)),
      t ∈ K₁.tets.flatMap (cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf) →
      ∀ t₁ ∈ K₁.tets,
      zhTetFinset t \ C'₂ =
        (zhTetFinset t₁ \ C_ann).attach.image
          (fun x => emb_out ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩) →
      (zhTetFinset t \ C'₂).card = (zhTetFinset t₁ \ C_ann).card ∧
      (zhTetFinset t ∩ C'₂).card =
        ((List.finRange C_ann.card).filter (fun i =>
          @decide (vAnn i ∈ zhTetFinset t₁) (Classical.propDecidable _))).length := by
    intro t ht t₁ ht₁ hsdiff
    have hInj_att : Function.Injective
        (fun x : {x // x ∈ zhTetFinset t₁ \ C_ann} =>
          emb_out ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩) := by
      intro x y hxy
      have hsub := hInj_emb hxy
      replace hsub := Subtype.ext_iff.mp hsub
      exact Subtype.ext hsub
    have hcard_sdiff : (zhTetFinset t \ C'₂).card = (zhTetFinset t₁ \ C_ann).card := by
      rw [hsdiff, Finset.card_image_of_injective _ hInj_att, Finset.card_attach]
    refine ⟨hcard_sdiff, ?_⟩
    have hsum_t := Finset.card_sdiff_add_card_inter (zhTetFinset t) C'₂
    have hsum_t₁ := Finset.card_sdiff_add_card_inter (zhTetFinset t₁) C_ann
    have hc_t := hK'_card4 t ht
    have hc_t₁ := hK₁_card t₁ ht₁
    have hcard_inter : (zhTetFinset t ∩ C'₂).card = (zhTetFinset t₁ ∩ C_ann).card := by
      omega
    let P_in : Fin C_ann.card → Bool :=
      fun i => @decide (vAnn i ∈ zhTetFinset t₁) (Classical.propDecidable _)
    let inC := (List.finRange C_ann.card).filter P_in
    have hinC_nodup : inC.Nodup := List.Nodup.filter P_in (List.nodup_finRange C_ann.card)
    have hinC_len : inC.toFinset.card = inC.length := List.toFinset_card_of_nodup hinC_nodup
    have hImg_eq : inC.toFinset.image vAnn = zhTetFinset t₁ ∩ C_ann := by
      ext v
      simp only [Finset.mem_image, List.mem_toFinset, inC, List.mem_filter,
        List.mem_finRange, true_and, P_in, Finset.mem_inter]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hdec : vAnn i ∈ zhTetFinset t₁ :=
          @of_decide_eq_true _ (Classical.propDecidable _) hi
        exact ⟨hdec, hvAnn_mem i⟩
      · rintro ⟨hv_tet, hv_C⟩
        let i : Fin C_ann.card := C_ann.equivFin ⟨v, hv_C⟩
        have hv_eq : vAnn i = v := by
          dsimp only [vAnn, i]
          rw [Equiv.symm_apply_apply]
        refine ⟨i, ?_, hv_eq⟩
        rw [hv_eq]
        exact @decide_eq_true _ (Classical.propDecidable _) hv_tet
    rw [hcard_inter, ← hImg_eq, Finset.card_image_of_injective _ hInj_vAnn, hinC_len]

  
  have hNotSub : ∀ (t : Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
                        Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂)),
      t ∈ K₁.tets.flatMap (cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf) →
      ¬ (zhTetFinset t ⊆ C'₂) := by
    intro t ht hsub
    obtain ⟨t₁, ht₁, _, _, hsdiff, _⟩ := hCarr4 t ht
    have hcard_eq := (hTetInterCard t ht t₁ ht₁ hsdiff).1
    have h0 : zhTetFinset t \ C'₂ = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hsub
    rw [h0, Finset.card_empty] at hcard_eq
    have h0_t₁ : zhTetFinset t₁ \ C_ann = ∅ := Finset.card_eq_zero.mp hcard_eq.symm
    have hsub_t₁ : zhTetFinset t₁ ⊆ C_ann := Finset.sdiff_eq_empty_iff_subset.mp h0_t₁
    exact hNoSubX₀ t₁ ht₁ (Finset.Subset.trans hsub_t₁ hC_sub)

  
  have hFullSimp : ∀ (s : Finset (Fin (fc1tpzNOut C_ann + N₂))),
      2 ≤ s.card → s ⊆ C'₂ →
      (∃ (t : Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
              Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂)),
        t ∈ K₁.tets.flatMap (cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf) ∧
        s ⊆ zhTetFinset t) →
      ∃ τ ∈ tris₂, s ⊆ {vMap τ.1, vMap τ.2.1, vMap τ.2.2} := by
    rintro s hs_card hs_C2 ⟨t, ht, hs_tet⟩
    obtain ⟨t₁, ht₁, ht_emit, _, hsdiff, _⟩ := hCarr4 t ht
    have hlen_inter := (hTetInterCard t ht t₁ ht₁ hsdiff).2
    have hs_inter : s ⊆ zhTetFinset t ∩ C'₂ := Finset.subset_inter hs_tet hs_C2
    have hs_le_inter : s.card ≤ (zhTetFinset t ∩ C'₂).card := Finset.card_le_card hs_inter
    let P_in : Fin C_ann.card → Bool :=
      fun i => @decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁) (Classical.propDecidable _)
    let inC : List (Fin C_ann.card) := (List.finRange C_ann.card).filter P_in
    let outC : List {w : Fin K₁.n // w ∉ C_ann} :=
      (List.finRange K₁.n).filterMap (fun w =>
        @dite _ (w ∈ zhTetFinset t₁ ∧ w ∉ C_ann) (Classical.propDecidable _)
          (fun hw => some ⟨w, hw.2⟩) (fun _ => none))
    have h2_inC : 2 ≤ inC.length := by
      dsimp only [inC, P_in, vAnn] at hlen_inter ⊢
      omega
    unfold cut2epzEmitTet at ht_emit
    dsimp only at ht_emit
    rw [show ((List.finRange C_ann.card).filter (fun i =>
          @decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁) (Classical.propDecidable _))) = inC from rfl,
        show ((List.finRange K₁.n).filterMap (fun w =>
          @dite _ (w ∈ zhTetFinset t₁ ∧ w ∉ C_ann) (Classical.propDecidable _)
            (fun hw => some ⟨w, hw.2⟩) (fun _ => none))) = outC from rfl] at ht_emit
    rcases hinC_cases : inC with _ | ⟨a, _ | ⟨b, _ | ⟨i₂, _ | ⟨i₃, tl_in⟩⟩⟩⟩
    · simp [hinC_cases] at h2_inC
    · simp [hinC_cases] at h2_inC
    · rw [hinC_cases] at ht_emit
      rcases houtC_cases : outC with _ | ⟨x_a, _ | ⟨x_b, _ | ⟨x_c, tl_out⟩⟩⟩
      · simp [houtC_cases] at ht_emit
      · simp [houtC_cases] at ht_emit
      · rw [houtC_cases] at ht_emit
        dsimp only at ht_emit
        rcases List.mem_map.mp ht_emit with ⟨k, _, hk_eq⟩
        let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
        let u₀ := ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
        let u₁ := ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
        have hs_pair : s ⊆ {vMap u₀, vMap u₁} := by
          intro v hv
          have hv_tet : v ∈ zhTetFinset t := hs_tet hv
          have hv_C2 : v ∈ C'₂ := hs_C2 hv
          rw [← hk_eq] at hv_tet
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_tet
          rcases hv_tet with rfl | rfl | rfl | rfl
          · exact absurd hv_C2 (hEmb_not_C2 _)
          · exact absurd hv_C2 (hEmb_not_C2 _)
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hpw : List.Pairwise (· < ·) inC :=
          List.Pairwise.filter P_in (List.pairwise_lt_finRange C_ann.card)
        rw [hinC_cases] at hpw
        have hab_lt : a < b := (List.pairwise_cons.mp hpw).1 b (List.mem_singleton.mpr rfl)
        have hab_ne : a ≠ b := ne_of_lt hab_lt
        have ha_mem : a ∈ inC := by rw [hinC_cases]; exact List.mem_cons_self
        have hb_mem : b ∈ inC := by
          rw [hinC_cases]; exact List.mem_cons_of_mem a List.mem_cons_self
        have hva_tet : vAnn a ∈ zhTetFinset t₁ :=
          @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp ha_mem).2
        have hvb_tet : vAnn b ∈ zhTetFinset t₁ :=
          @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hb_mem).2
        have hvab_ne : vAnn a ≠ vAnn b := fun heq => hab_ne (hInj_vAnn heq)
        let e₁ : Finset (Fin K₁.n) := {vAnn a, vAnn b}
        have he₁_card : e₁.card = 2 := Finset.card_pair hvab_ne
        have he₁_X₀ : e₁ ⊆ X₀_1 := by
          intro z hz
          simp only [e₁, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hC_sub (hvAnn_mem a)
          · exact hC_sub (hvAnn_mem b)
        have he₁_tet : e₁ ⊆ zhTetFinset t₁ := by
          intro z hz
          simp only [e₁, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hva_tet
          · exact hvb_tet
        have he₁_surf : e₁ ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀_1) :=
          hFullE₁ e₁ he₁_card he₁_X₀ ⟨t₁, ht₁, he₁_tet⟩
        rcases (Finset.mem_filter.mp he₁_surf).2.2 with ⟨f₁, hf₁_mem, he₁_sub_f₁⟩
        have hf₁_filt := List.mem_filter.mp hf₁_mem
        have hf₁_X₀ : f₁ ⊆ X₀_1 :=
          (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf₁_filt.1)).1
        rcases of_decide_eq_true hf₁_filt.2 with ⟨t_f, ht_f, hf₁_tet⟩
        have hva_f₁ : vAnn a ∈ f₁ := he₁_sub_f₁ (Finset.mem_insert_self _ _)
        have hne_tf : (zhTetFinset t_f ∩ C_ann).Nonempty :=
          ⟨vAnn a, Finset.mem_inter.mpr ⟨hf₁_tet hva_f₁, hvAnn_mem a⟩⟩
        have hiso_tf := hStarIso t_f ht_f hne_tf
        have hf₁_C : f₁ ⊆ C_ann := by
          intro z hz
          have hz_in : z ∈ zhTetFinset t_f ∩ X₀_1 :=
            Finset.mem_inter.mpr ⟨hf₁_tet hz, hf₁_X₀ hz⟩
          rw [hiso_tf] at hz_in
          exact (Finset.mem_inter.mp hz_in).2
        have hf₁_Fann : f₁ ∈ (fc1SurfTris K₁ X₀_1).filter (fun f => decide (f ⊆ C_ann)) :=
          List.mem_filter.mpr ⟨hf₁_mem, decide_eq_true hf₁_C⟩
        obtain ⟨σ, hσ_mem, hf₁_eq⟩ := (hF_ann f₁).mp hf₁_Fann
        have ha_σ : a = σ.1 ∨ a = σ.2.1 ∨ a = σ.2.2 := by
          have hva : vAnn a ∈ ({vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} : Finset (Fin K₁.n)) :=
            hf₁_eq ▸ hva_f₁
          simp only [Finset.mem_insert, Finset.mem_singleton] at hva
          rcases hva with h1 | h2 | h3
          · exact Or.inl (hInj_vAnn h1)
          · exact Or.inr (Or.inl (hInj_vAnn h2))
          · exact Or.inr (Or.inr (hInj_vAnn h3))
        have hb_σ : b = σ.1 ∨ b = σ.2.1 ∨ b = σ.2.2 := by
          have hvb_f₁ : vAnn b ∈ f₁ :=
            he₁_sub_f₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          have hvb : vAnn b ∈ ({vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} : Finset (Fin K₁.n)) :=
            hf₁_eq ▸ hvb_f₁
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvb
          rcases hvb with h1 | h2 | h3
          · exact Or.inl (hInj_vAnn h1)
          · exact Or.inr (Or.inl (hInj_vAnn h2))
          · exact Or.inr (Or.inr (hInj_vAnn h3))
        have hab_dir : (a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann := by
          rcases ha_σ with rfl | rfl | rfl <;> rcases hb_σ with rfl | rfl | rfl
          · exact absurd rfl hab_ne
          · exact Or.inl (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
          · exact Or.inr (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
          · exact Or.inr (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
          · exact absurd rfl hab_ne
          · exact Or.inl (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
          · exact Or.inl (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
          · exact Or.inr (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
          · exact absurd rfl hab_ne
        obtain ⟨hch_len, hch_nodup, hch_step, hch_iff⟩ := hChCanSpec a b hab_dir
        have hk1 : k.val + 1 < ch.length := Nat.add_lt_of_lt_sub k.isLt
        have hu_dir : (u₀, u₁) ∈ combDirEdges tris₂ ∨ (u₁, u₀) ∈ combDirEdges tris₂ := by
          rcases hab_dir with hab_in | hba_in
          · exact Or.inl ((hch_step k.val hk1).2 hab_in)
          · let ch_rev := cut2epzChCan tris_ann tris₂ ι_surf b a
            obtain ⟨hrev_len, hrev_nodup, hrev_step, hrev_iff⟩ :=
              hChCanSpec b a (Or.inl hba_in)
            have hrev_eq : ch_rev = ch.reverse :=
              (hPatch.2.2.1 a b (Or.inr hba_in) ch hch_len hch_nodup hch_step hch_iff).1
                ch_rev hrev_len hrev_nodup
                (fun r hr => (hrev_step r hr).1)
                hrev_iff
            let r : ℕ := ch.length - 2 - k.val
            have hlen_rev : ch_rev.length = ch.length := by
              rw [hrev_eq, List.length_reverse]
            have hr1 : r + 1 < ch_rev.length := by
              have hk_lt : k.val < ch.length - 1 := k.isLt
              omega
            have hr_lt_rev : r < ch.reverse.length := by
              rw [List.length_reverse]
              have hk_lt : k.val < ch.length - 1 := k.isLt
              omega
            have hr1_lt_rev : r + 1 < ch.reverse.length := by
              rw [List.length_reverse]
              have hk_lt : k.val < ch.length - 1 := k.isLt
              omega
            have h_edge_rev : (ch_rev[r]'(Nat.lt_of_succ_lt hr1), ch_rev[r + 1]'hr1) ∈
                combDirEdges tris₂ :=
              (hrev_step r hr1).2 hba_in
            have hr_eq0 : ch_rev[r]'(Nat.lt_of_succ_lt hr1) = u₁ := by
              have hidx : ch.length - 1 - r = k.val + 1 := by
                have hk_lt : k.val < ch.length - 1 := k.isLt
                omega
              calc ch_rev[r]'(Nat.lt_of_succ_lt hr1)
                  = ch.reverse[r]'hr_lt_rev := by simp only [hrev_eq]
                _ = ch[ch.length - 1 - r]'(by omega) := List.getElem_reverse hr_lt_rev
                _ = u₁ := by dsimp only [u₁]; congr 1
            have hr_eq1 : ch_rev[r + 1]'hr1 = u₀ := by
              have hidx : ch.length - 1 - (r + 1) = k.val := by
                have hk_lt : k.val < ch.length - 1 := k.isLt
                omega
              calc ch_rev[r + 1]'hr1
                  = ch.reverse[r + 1]'hr1_lt_rev := by simp only [hrev_eq]
                _ = ch[ch.length - 1 - (r + 1)]'(by omega) := List.getElem_reverse hr1_lt_rev
                _ = u₀ := by dsimp only [u₀]; congr 1
            rw [hr_eq0, hr_eq1] at h_edge_rev
            exact Or.inr h_edge_rev
        rcases hu_dir with h_fwd | h_bwd
        · rcases List.mem_flatMap.mp h_fwd with ⟨τ, hτ, hmem_τ⟩
          refine ⟨τ, hτ, Finset.Subset.trans hs_pair ?_⟩
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem_τ
          rcases hz with rfl | rfl <;>
            rcases hmem_τ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            simp [h1, h2]
        · rcases List.mem_flatMap.mp h_bwd with ⟨τ, hτ, hmem_τ⟩
          refine ⟨τ, hτ, Finset.Subset.trans hs_pair ?_⟩
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem_τ
          rcases hz with rfl | rfl <;>
            rcases hmem_τ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            simp [h1, h2]
      · simp [houtC_cases] at ht_emit
    · rw [hinC_cases] at ht_emit
      rcases houtC_cases : outC with _ | ⟨w, _ | ⟨w₂, tl_out⟩⟩
      · simp [houtC_cases] at ht_emit
      · rw [houtC_cases] at ht_emit
        dsimp only at ht_emit
        split at ht_emit
        · rcases List.mem_map.mp ht_emit with ⟨τ, hτ_patch, hτ_eq⟩
          have hτ_mem : τ ∈ tris₂ := (List.mem_filter.mp hτ_patch).1
          refine ⟨τ, hτ_mem, ?_⟩
          intro v hv
          have hv_tet : v ∈ zhTetFinset t := hs_tet hv
          have hv_C2 : v ∈ C'₂ := hs_C2 hv
          rw [← hτ_eq] at hv_tet
          split_ifs at hv_tet
          · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_tet ⊢
            rcases hv_tet with rfl | rfl | rfl | rfl
            · exact absurd hv_C2 (hEmb_not_C2 w)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_tet ⊢
            rcases hv_tet with rfl | rfl | rfl | rfl
            · exact absurd hv_C2 (hEmb_not_C2 w)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr rfl)
            · exact Or.inr (Or.inl rfl)
        · simp at ht_emit
      · simp [houtC_cases] at ht_emit
    · rw [hinC_cases] at ht_emit
      simp at ht_emit

  have hFullEdge : ∀ e : Finset (Fin (fc1tpzNOut C_ann + N₂)),
      e.card = 2 → e ⊆ C'₂ →
      (∃ t ∈ (cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf).tets, e ⊆ zhTetFinset t) →
      ∃ τ ∈ tris₂, e ⊆ {vMap τ.1, vMap τ.2.1, vMap τ.2.2} :=
    fun e he_card he_C2 hex => hFullSimp e (by omega) he_C2 hex

  have hFullTri : ∀ f : Finset (Fin (fc1tpzNOut C_ann + N₂)),
      f.card = 3 → f ⊆ C'₂ →
      (∃ t ∈ (cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf).tets, f ⊆ zhTetFinset t) →
      ∃ τ ∈ tris₂, f = {vMap τ.1, vMap τ.2.1, vMap τ.2.2} := by
    intro f hf_card hf_C2 hex
    obtain ⟨τ, hτ, hf_sub⟩ := hFullSimp f (by omega) hf_C2 hex
    have hcard_le : ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset _).card ≤ 3 := by
      have h1 := Finset.card_insert_le (vMap τ.1) ({vMap τ.2.1, vMap τ.2.2} : Finset _)
      have h2 := Finset.card_insert_le (vMap τ.2.1) ({vMap τ.2.2} : Finset _)
      simp only [Finset.card_singleton] at h2
      omega
    exact ⟨τ, hτ, Finset.eq_of_subset_of_card_le hf_sub (by omega)⟩

  
  have hdTriInj : ∀ σ₁ ∈ tris_ann, ∀ σ₂ ∈ tris_ann,
      dTriFinset σ₁ = dTriFinset σ₂ → σ₁ = σ₂ :=
    (List.nodup_map_iff_inj_on (List.Nodup.of_map dTriFinset hOri₁.2.2.1)).mp hOri₁.2.2.1

  have hTwoSided : ∀ τ ∈ tris₂,
      let f := ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin (fc1tpzNOut C_ann + N₂)))
      (∃ t_neg ∈ (cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf).tets,
        f ⊆ zhTetFinset t_neg ∧ ∀ b ∈ zhTetFinset t_neg \ f, h' b < c₁) ∧
      (∃ t_pos ∈ (cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf).tets,
        f ⊆ zhTetFinset t_pos ∧ ∀ b ∈ zhTetFinset t_pos \ f, c₁ < h' b) := by
    intro τ hτ
    dsimp only
    let f : Finset (Fin (fc1tpzNOut C_ann + N₂)) := {vMap τ.1, vMap τ.2.1, vMap τ.2.2}
    obtain ⟨σ, ⟨hσ_mem, hτ_patch⟩, _⟩ := hPatch.1 τ hτ
    let f₁ : Finset (Fin K₁.n) := {vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2}
    obtain ⟨hσ12, hσ23, hσ31⟩ := hOri₁.2.2.2.1 σ hσ_mem
    have hdTri_card : (dTriFinset σ).card = 3 := by
      dsimp only [dTriFinset]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · exact Finset.notMem_singleton.mpr hσ23
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hσ12, hσ31.symm⟩
    have hf₁_card : f₁.card = 3 := by
      dsimp only [f₁]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · exact Finset.notMem_singleton.mpr (fun h => hσ23 (hInj_vAnn h))
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hσ12 (hInj_vAnn h), fun h => hσ31.symm (hInj_vAnn h)⟩
    have hf₁_Fann : f₁ ∈ (fc1SurfTris K₁ X₀_1).filter (fun g => decide (g ⊆ C_ann)) :=
      (hF_ann f₁).mpr ⟨σ, hσ_mem, rfl⟩
    have hf₁_surf : f₁ ∈ fc1SurfTris K₁ X₀_1 := (List.mem_filter.mp hf₁_Fann).1
    obtain ⟨_, ⟨t₁_neg, ht₁_neg, hf₁_sub_neg, hneg_off⟩,
              ⟨t₁_pos, ht₁_pos, hf₁_sub_pos, hpos_off⟩⟩ := hTwoSided₁ f₁ hf₁_surf
    have hFlankSide : ∀ (t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (P : ℝ → Prop),
        t₁ ∈ K₁.tets →
        (∀ r : ℝ, P r → r ≠ c₁) →
        f₁ ⊆ zhTetFinset t₁ →
        (∀ v ∈ zhTetFinset t₁ \ f₁, P (h_1 v)) →
        ∃ t' ∈ (cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf).tets,
          f ⊆ zhTetFinset t' ∧ ∀ b ∈ zhTetFinset t' \ f, P (h' b) := by
      intro t₁ P ht₁ hP_ne hf₁_sub hP_off
      have hinter_f₁ : zhTetFinset t₁ ∩ f₁ = f₁ := Finset.inter_eq_right.mpr hf₁_sub
      have hsum_card := Finset.card_sdiff_add_card_inter (zhTetFinset t₁) f₁
      rw [hinter_f₁, hf₁_card, hK₁_card t₁ ht₁] at hsum_card
      have hsdiff_card1 : (zhTetFinset t₁ \ f₁).card = 1 := by omega
      obtain ⟨w_apex, hw_sdiff_eq⟩ := Finset.card_eq_one.mp hsdiff_card1
      have hw_mem_sdiff : w_apex ∈ zhTetFinset t₁ \ f₁ := by
        rw [hw_sdiff_eq]; exact Finset.mem_singleton_self w_apex
      have hw_tet : w_apex ∈ zhTetFinset t₁ := (Finset.mem_sdiff.mp hw_mem_sdiff).1
      have hw_not_f₁ : w_apex ∉ f₁ := (Finset.mem_sdiff.mp hw_mem_sdiff).2
      have hP_w : P (h_1 w_apex) := hP_off w_apex hw_mem_sdiff
      have hw_not_C : w_apex ∉ C_ann := by
        intro hw_C
        exact hP_ne (h_1 w_apex) hP_w (hSliceH₁ w_apex (hC_sub hw_C))
      have htet_decomp : ∀ v : Fin K₁.n, v ∈ zhTetFinset t₁ ↔ v = w_apex ∨ v ∈ f₁ := by
        intro v
        constructor
        · intro hv
          by_cases hvf : v ∈ f₁
          · exact Or.inr hvf
          · have hvs : v ∈ zhTetFinset t₁ \ f₁ := Finset.mem_sdiff.mpr ⟨hv, hvf⟩
            rw [hw_sdiff_eq] at hvs
            exact Or.inl (Finset.mem_singleton.mp hvs)
        · rintro (rfl | hvf)
          · exact hw_tet
          · exact hf₁_sub hvf
      let P_in : Fin C_ann.card → Bool :=
        fun i => @decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁) (Classical.propDecidable _)
      let inC : List (Fin C_ann.card) := (List.finRange C_ann.card).filter P_in
      have hinC_nodup : inC.Nodup := List.Nodup.filter P_in (List.nodup_finRange C_ann.card)
      have hinC_toFinset : inC.toFinset = dTriFinset σ := by
        ext i
        simp only [List.mem_toFinset, inC, List.mem_filter, List.mem_finRange, true_and, P_in]
        constructor
        · intro hi
          have hv : vAnn i ∈ zhTetFinset t₁ :=
            @of_decide_eq_true _ (Classical.propDecidable _) hi
          rcases (htet_decomp (vAnn i)).mp hv with heq | hvf
          · exact absurd (heq ▸ hvAnn_mem i) hw_not_C
          · simp only [f₁, dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hvf ⊢
            rcases hvf with h1 | h2 | h3
            · exact Or.inl (hInj_vAnn h1)
            · exact Or.inr (Or.inl (hInj_vAnn h2))
            · exact Or.inr (Or.inr (hInj_vAnn h3))
        · intro hi
          have hvf : vAnn i ∈ f₁ := by
            simp only [f₁, dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
            rcases hi with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          exact @decide_eq_true _ (Classical.propDecidable _) (hf₁_sub hvf)
      have hinC_len : inC.length = 3 := by
        rw [← List.toFinset_card_of_nodup hinC_nodup, hinC_toFinset, hdTri_card]
      obtain ⟨i₀, i₁, i₂, hinC_eq⟩ := hListLen3 inC hinC_len
      have hdTri_eq : dTriFinset σ = {i₀, i₁, i₂} := by
        rw [← hinC_toFinset, hinC_eq]
        ext x
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
          Finset.mem_insert, Finset.mem_singleton]
      let f_out : Fin K₁.n → Option {w : Fin K₁.n // w ∉ C_ann} :=
        fun w => @dite _ (w ∈ zhTetFinset t₁ ∧ w ∉ C_ann) (Classical.propDecidable _)
          (fun hw => some ⟨w, hw.2⟩) (fun _ => none)
      let outC : List {w : Fin K₁.n // w ∉ C_ann} := (List.finRange K₁.n).filterMap f_out
      have houtC_nodup : outC.Nodup := by
        refine List.Nodup.filterMap ?_ (List.nodup_finRange K₁.n)
        intro a a' b hb1 hb2
        dsimp only [f_out] at hb1 hb2
        split_ifs at hb1 with ha <;> simp at hb1
        split_ifs at hb2 with ha' <;> simp at hb2
        exact (congrArg Subtype.val hb1).trans (congrArg Subtype.val hb2).symm
      let x₀ : {w : Fin K₁.n // w ∉ C_ann} := ⟨w_apex, hw_not_C⟩
      have hx₀_mem : x₀ ∈ outC := by
        refine List.mem_filterMap.mpr ⟨w_apex, List.mem_finRange w_apex, ?_⟩
        dsimp only [f_out, x₀]
        split_ifs with hw
        · rfl
        · exact absurd ⟨hw_tet, hw_not_C⟩ hw
      have houtC_all : ∀ x ∈ outC, x = x₀ := by
        intro x hx
        rcases List.mem_filterMap.mp hx with ⟨w, _, hw_eq⟩
        dsimp only [f_out] at hw_eq
        (split_ifs at hw_eq with hw; simp at hw_eq)
        rcases (htet_decomp w).mp hw.1 with rfl | hwf
        · exact Subtype.ext (congrArg Subtype.val hw_eq.symm)
        · exfalso
          apply hw.2
          simp only [f₁, Finset.mem_insert, Finset.mem_singleton] at hwf
          rcases hwf with rfl | rfl | rfl <;> exact hvAnn_mem _
      have houtC_eq : outC = [x₀] := by
        rcases houtC_cases : outC with _ | ⟨y₀, _ | ⟨y₁, tl_out⟩⟩
        · rw [houtC_cases] at hx₀_mem
          simp at hx₀_mem
        · have hy₀ : y₀ = x₀ := houtC_all y₀ (houtC_cases ▸ List.mem_cons_self)
          rw [hy₀]
        · rw [houtC_cases] at houtC_nodup
          have hy₀ : y₀ = x₀ := houtC_all y₀ (houtC_cases ▸ List.mem_cons_self)
          have hy₁ : y₁ = x₀ :=
            houtC_all y₁ (houtC_cases ▸ List.mem_cons_of_mem y₀ List.mem_cons_self)
          have hne : y₀ ≠ y₁ :=
            fun heq => (List.nodup_cons.mp houtC_nodup).1 (heq ▸ List.mem_cons_self)
          exact absurd (hy₀.trans hy₁.symm) hne
      let posOri := zhTetHasOrientedFace t₁ (vAnn σ.1) (vAnn σ.2.1) (vAnn σ.2.2)
      let t' : Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
               Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) :=
        if posOri then
          (emb_out x₀, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
        else
          (emb_out x₀, vMap τ.1, vMap τ.2.2, vMap τ.2.1)
      have ht'_emit : t' ∈ cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ := by
        unfold cut2epzEmitTet
        dsimp only
        rw [show ((List.finRange C_ann.card).filter (fun i =>
              @decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁) (Classical.propDecidable _))) = inC from rfl,
            show ((List.finRange K₁.n).filterMap (fun w =>
              @dite _ (w ∈ zhTetFinset t₁ ∧ w ∉ C_ann) (Classical.propDecidable _)
                (fun hw => some ⟨w, hw.2⟩) (fun _ => none))) = outC from rfl,
            hinC_eq, houtC_eq]
        dsimp only
        simp_rw [hInsC]
        split
        · rename_i σ' hfind'
          have hσ'_mem : σ' ∈ tris_ann := List.mem_of_find?_eq_some hfind'
          have hp_σ' := List.find?_some hfind'
          have hd_σ' : dTriFinset σ' = {i₀, i₁, i₂} := @of_decide_eq_true _ _ hp_σ'
          have hσ'_eq : σ' = σ := hdTriInj σ' hσ'_mem σ hσ_mem (hd_σ'.trans hdTri_eq.symm)
          rw [hσ'_eq]
          refine List.mem_map.mpr ⟨τ, hτ_patch, ?_⟩
          dsimp only [t', posOri, vAnn, emb_out, vMap]
          split_ifs <;> rfl
        · rename_i hfind'
          exfalso
          have hnot := List.find?_eq_none.mp hfind' σ hσ_mem
          exact hnot (decide_eq_true hdTri_eq)
      have ht'_mem : t' ∈ (cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf).tets :=
        List.mem_flatMap.mpr ⟨t₁, ht₁, ht'_emit⟩
      have htet_t' : ∀ z : Fin (fc1tpzNOut C_ann + N₂),
          z ∈ zhTetFinset t' ↔ z = emb_out x₀ ∨ z ∈ f := by
        intro z
        dsimp only [t', f]
        split_ifs
        · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
        · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr rfl))
            · exact Or.inr (Or.inr (Or.inl rfl))
          · rintro (rfl | rfl | rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr rfl))
            · exact Or.inr (Or.inr (Or.inl rfl))
      refine ⟨t', ht'_mem, fun z hz => (htet_t' z).mpr (Or.inr hz), ?_⟩
      intro b hb
      have hb_tet := (Finset.mem_sdiff.mp hb).1
      have hb_not_f := (Finset.mem_sdiff.mp hb).2
      rcases (htet_t' b).mp hb_tet with rfl | hbf
      · rw [hH_emb x₀]
        exact hP_w
      · exact absurd hbf hb_not_f
    exact ⟨hFlankSide t₁_neg (fun r => r < c₁) ht₁_neg (fun _ hr => ne_of_lt hr) hf₁_sub_neg hneg_off,
           hFlankSide t₁_pos (fun r => c₁ < r) ht₁_pos (fun _ hr => ne_of_gt hr) hf₁_sub_pos hpos_off⟩

  
  have hSurfSum : ∀ u : Fin N₂, ∑ a : Fin C_ann.card, ι_surf (Pi.single u 1) a = 1 := by
    intro u
    have hu_verts : u ∈ surf2Verts N₂ (tris₂.map dTriFinset) := by
      rw [hRef.1.2.2.2.2.1]
      exact Finset.mem_univ u
    rcases (Finset.mem_filter.mp hu_verts).2 with ⟨f_u, hf_u_mem, hu_in_f⟩
    rcases List.mem_map.mp hf_u_mem with ⟨τ, hτ, rfl⟩
    obtain ⟨σ, _, hcarr_τ, _⟩ := hRef.2.2.2.2.1 τ hτ
    exact (hcarr_τ u hu_in_f).2.1

  have hBasisSum : ∀ i : Fin (fc1tpzNOut C_ann + N₂),
      ∑ k : Fin K₁.n, fc1tpzVertVec C_ann N₂ ι_surf i k * h_1 k = h' i := by
    refine Fin.addCases ?_ ?_
    · intro j
      let x₀ : Fin K₁.n := ((fc1tpzOutFinset C_ann).equivFin.symm j).1
      dsimp only [fc1tpzVertVec, h', cut2epzH]
      rw [Fin.addCases_left, Fin.addCases_left]
      rw [Finset.sum_eq_single x₀]
      · simp [x₀]
      · intro k _ hk
        rw [Pi.single_eq_of_ne hk, zero_mul]
      · intro h_abs
        exact absurd (Finset.mem_univ x₀) h_abs
    · intro u
      dsimp only [fc1tpzVertVec, h', cut2epzH]
      rw [Fin.addCases_right, Fin.addCases_right]
      have h1 : ∀ k : Fin K₁.n,
          fc1tEmbedSub C_ann (ι_surf (Pi.single u 1)) k * h_1 k =
            ∑ a : Fin C_ann.card,
              (ι_surf (Pi.single u 1) a *
                (Pi.single (vAnn a) (1 : ℝ) : Fin K₁.n → ℝ) k) * h_1 k := by
        intro k
        simp only [fc1tEmbedSub, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        rfl
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h2 : ∀ a : Fin C_ann.card,
          (∑ k : Fin K₁.n,
            (ι_surf (Pi.single u 1) a *
              (Pi.single (vAnn a) (1 : ℝ) : Fin K₁.n → ℝ) k) * h_1 k) =
          ι_surf (Pi.single u 1) a * c₁ := by
        intro a
        rw [Finset.sum_eq_single (vAnn a)]
        · rw [Pi.single_eq_same, mul_one, hSliceH₁ (vAnn a) (hC_sub (hvAnn_mem a))]
        · intro k _ hk
          rw [Pi.single_eq_of_ne hk, mul_zero, zero_mul]
        · intro h_abs
          exact absurd (Finset.mem_univ _) h_abs
      simp_rw [h2, ← Finset.sum_mul, hSurfSum u, one_mul]

  have hLinSum : ∀ w : Fin (fc1tpzNOut C_ann + N₂) → ℝ,
      ∑ k : Fin K₁.n, (π w) k * h_1 k = ∑ i : Fin (fc1tpzNOut C_ann + N₂), w i * h' i := by
    intro w
    have hw_apply : ∀ k : Fin K₁.n,
        (π w) k * h_1 k =
          ∑ i : Fin (fc1tpzNOut C_ann + N₂), (w i * fc1tpzVertVec C_ann N₂ ι_surf i k) * h_1 k := by
      intro k
      dsimp only [π, fc1tpzPi]
      rw [Fintype.linearCombination_apply]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    simp_rw [hw_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum, hBasisSum i]

  have hα_pos : 0 < α_safe := lt_trans hr₃_pos hr₃_α
  have hHomMono : wtClosedHomTet r₃ ⊆ wtClosedHomTet α_safe := by
    rintro u ⟨v, ⟨hv0, hv1, hv2, hvsum⟩, rfl⟩
    let lam : ℝ := r₃ / α_safe
    have hlam_pos : 0 < lam := div_pos hr₃_pos hα_pos
    have hlam_lt1 : lam < 1 := (div_lt_one hα_pos).mpr hr₃_α
    have h1lam_nonneg : 0 ≤ 1 - lam := by linarith
    have hα_lam : α_safe * lam = r₃ := mul_div_cancel₀ r₃ (ne_of_gt hα_pos)
    let v' : R3 := (1 - lam) • wtBary3 + lam • v
    have hbary : ∀ j : Fin 3, wtBary3 j = 1 / 4 := by
      intro j; fin_cases j <;> simp [wtBary3, BraidClosure.mkR3]
    have hv'_coord : ∀ j : Fin 3, v' j = (1 - lam) * (1 / 4) + lam * v j := by
      intro j
      simp [v', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hbary j]
    have hv'_std : v' ∈ stdTetSet3 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hv'_coord 0]; nlinarith
      · rw [hv'_coord 1]; nlinarith
      · rw [hv'_coord 2]; nlinarith
      · rw [hv'_coord 0, hv'_coord 1, hv'_coord 2]; nlinarith
    refine ⟨v', hv'_std, ?_⟩
    dsimp only [v']
    rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, hα_lam]
    have hcoef : (1 - α_safe) + α_safe * (1 - lam) = 1 - r₃ := by
      calc (1 - α_safe) + α_safe * (1 - lam)
          = 1 - α_safe * lam := by ring
        _ = 1 - r₃ := by rw [hα_lam]
    rw [hcoef]

  have hStarGeom : ∀ (t : Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
                          Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂)),
      t ∈ K₁.tets.flatMap (cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf) →
      (zhTetFinset t ∩ C'₂).Nonempty →
      Disjoint ((ι_K₁.comp π) '' zhSimplexCarrier (fc1tpzNOut C_ann + N₂) (zhTetFinset t))
        (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) ∧
      (∀ v ∈ zhTetFinset t, |h' v - c₁| < 1 / 8 ∧ (h' v = c₁ ↔ v ∈ C'₂)) ∧
      (∀ w ∈ zhSimplexCarrier (fc1tpzNOut C_ann + N₂) (zhTetFinset t),
        (ψ_1 ∘ π) w = QuotientAddGroup.mk (∑ i : Fin (fc1tpzNOut C_ann + N₂), w i * h' i)) ∧
      ((∀ b ∈ zhTetFinset t \ C'₂, h' b < c₁) ∨
       (∀ b ∈ zhTetFinset t \ C'₂, c₁ < h' b)) := by
    intro t ht hne
    obtain ⟨t₁, ht₁, _, ht_ne_iff, hsdiff, hcarr⟩ := hCarr4 t ht
    have hne₁_C : (zhTetFinset t₁ ∩ C_ann).Nonempty := ht_ne_iff.mp hne
    rcases hne₁_C with ⟨z₀, hz₀⟩
    have hne₁_X : (zhTetFinset t₁ ∩ X₀_1).Nonempty :=
      ⟨z₀, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz₀).1, hC_sub (Finset.mem_inter.mp hz₀).2⟩⟩
    have hiso_t₁ := hStarIso t₁ ht₁ ⟨z₀, hz₀⟩
    have hx_not_X_of_not_C : ∀ x ∈ zhTetFinset t₁, x ∉ C_ann → x ∉ X₀_1 := by
      intro x hx_tet hx_not_C hx_X
      have hx_in : x ∈ zhTetFinset t₁ ∩ X₀_1 := Finset.mem_inter.mpr ⟨hx_tet, hx_X⟩
      rw [hiso_t₁] at hx_in
      exact hx_not_C (Finset.mem_inter.mp hx_in).2
    obtain ⟨hBound₁, hPsi₁, hPure₁⟩ := hStarH₁ t₁ ht₁ hne₁_X
    refine ⟨?_, ?_, ?_, ?_⟩
    · have himg1 : (ι_K₁.comp π) '' zhSimplexCarrier (fc1tpzNOut C_ann + N₂) (zhTetFinset t) ⊆
          ι_K₁ '' zhSimplexCarrier K₁.n (zhTetFinset t₁) := by
        rw [LinearMap.coe_comp, Set.image_comp]
        exact Set.image_mono hcarr
      have himg2 : zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃ ⊆
          zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_safe :=
        Set.image_mono hHomMono
      exact Disjoint.mono himg1 himg2 (hDisj₁ t₁ ht₁ hne₁_X)
    · intro v hv
      by_cases hvC : v ∈ C'₂
      · have hh_eq : h' v = c₁ := hH_C2 v hvC
        refine ⟨?_, ⟨fun _ => hvC, fun _ => hh_eq⟩⟩
        rw [hh_eq, sub_self, abs_zero]
        norm_num
      · have hv_sdiff : v ∈ zhTetFinset t \ C'₂ := Finset.mem_sdiff.mpr ⟨hv, hvC⟩
        rw [hsdiff] at hv_sdiff
        rcases Finset.mem_image.mp hv_sdiff with ⟨⟨x, hx_sdiff⟩, _, rfl⟩
        have hx_tet : x ∈ zhTetFinset t₁ := (Finset.mem_sdiff.mp hx_sdiff).1
        have hx_not_C : x ∉ C_ann := (Finset.mem_sdiff.mp hx_sdiff).2
        have hx_not_X : x ∉ X₀_1 := hx_not_X_of_not_C x hx_tet hx_not_C
        have hh_eq : h' (emb_out ⟨x, hx_not_C⟩) = h_1 x := hH_emb ⟨x, hx_not_C⟩
        obtain ⟨habs_x, hiff_x⟩ := hBound₁ x hx_tet
        rw [hh_eq]
        refine ⟨habs_x, ⟨fun hh1 => absurd (hiff_x.mp hh1) hx_not_X, fun hc => absurd hc hvC⟩⟩
    · intro w hw
      have hπw : π w ∈ zhSimplexCarrier K₁.n (zhTetFinset t₁) :=
        hcarr (Set.mem_image_of_mem π hw)
      simp only [Function.comp_apply]
      rw [hPsi₁ (π w) hπw, hLinSum w]
    · rcases hPure₁ with hlt | hgt
      · left
        intro b hb
        rw [hsdiff] at hb
        rcases Finset.mem_image.mp hb with ⟨⟨x, hx_sdiff⟩, _, rfl⟩
        have hx_tet : x ∈ zhTetFinset t₁ := (Finset.mem_sdiff.mp hx_sdiff).1
        have hx_not_C : x ∉ C_ann := (Finset.mem_sdiff.mp hx_sdiff).2
        rw [hH_emb ⟨x, hx_not_C⟩]
        exact hlt x (Finset.mem_sdiff.mpr ⟨hx_tet, hx_not_X_of_not_C x hx_tet hx_not_C⟩)
      · right
        intro b hb
        rw [hsdiff] at hb
        rcases Finset.mem_image.mp hb with ⟨⟨x, hx_sdiff⟩, _, rfl⟩
        have hx_tet : x ∈ zhTetFinset t₁ := (Finset.mem_sdiff.mp hx_sdiff).1
        have hx_not_C : x ∉ C_ann := (Finset.mem_sdiff.mp hx_sdiff).2
        rw [hH_emb ⟨x, hx_not_C⟩]
        exact hgt x (Finset.mem_sdiff.mpr ⟨hx_tet, hx_not_X_of_not_C x hx_tet hx_not_C⟩)

  exact ⟨hNotSub, hFullEdge, hFullTri, hTwoSided, hH_C2, hStarGeom⟩


theorem cut2epz_sd_rel_flag_int_and_bdry_witnesses : ∀ (W₁₁ M₁_ext K₁ : ZHCombMan3)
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
       let π := fc1tpzPi C_ann N₂ ι_surf
       let vMap := fc1tpzVMap C_ann N₂
       let T_K'_m := K'.carrier ∩ π ⁻¹' T_K1_m
       let T_K'_p := K'.carrier ∩ π ⁻¹' T_K1_p
       let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
       ∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty →
         (∃ b_int ∈ zhTetFinset t \ C'₂, ∀ f_b : Finset (Fin K'.n), K'.isBdryFace f_b → b_int ∉ f_b) ∧
         (∀ b ∈ zhTetFinset t \ C'₂, (∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧ b ∈ f_b) →
           ∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧
             ((f_b : Set (Fin K'.n)) ⊆ {v : Fin K'.n | Pi.single v (1 : ℝ) ∈ T_K'_m} ∨
              (f_b : Set (Fin K'.n)) ⊆ {v : Fin K'.n | Pi.single v (1 : ℝ) ∈ T_K'_p}) ∧
             (zhTetFinset t ∩ C'₂) ∪ {b} ⊆ f_b)) :=
by
  intro W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
    g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
    C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
    N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
    hPrep hRef _hPatch hCarr hBase
    K' π vMap T_K'_m T_K'_p C'₂ t ht hne
  rcases hPrep with ⟨hProper, _, _, hC_sub_X₀, _, _, _, _, _, _, _,
    hzm_spec, hzp_spec, _, _, _,
    ⟨_N₀, K₀, V_fix, τ_of, X₀_0, _, hFC1_K₀, hInj_τ, hv_τ, _,
      hFlag_fwd, hFlag_bwd, hBdry_K₁_iff, _⟩,
    hStarDisj, _⟩
  rcases hProper with ⟨_, _, _, _, _, hFC1_K₁, _, _, _,
    hCl_Tm, hCl_Tp, hCl_Sm, hDisj_mp, hDisj_mS, hDisj_pS, hBdry_eq,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hTet₁_notSub, _⟩
  rcases hRef with ⟨_, _, _, _, _, _, hRef_cyc_m, hRef_cyc_p⟩
  have hTet₁_card : ∀ t₁ ∈ K₁.tets, (zhTetFinset t₁).card = 4 := hFC1_K₁.2.2.1
  have hTet₀_card : ∀ t₀_k ∈ K₀.tets, (zhTetFinset t₀_k).card = 4 := hFC1_K₀.2.2.1
  let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
  let emb_out := fc1tpzEmbOut C_ann N₂
  obtain ⟨t₁, ht₁, ht_emit, hne_iff, hOff_eq, _⟩ := hCarr.2.2.2 t ht
  have hne₁ : (zhTetFinset t₁ ∩ C_ann).Nonempty := hne_iff.mp hne
  
  have hS1 : (∃ v_int ∈ zhTetFinset t₁ \ C_ann,
        ∀ f₁ : Finset (Fin K₁.n), K₁.isBdryFace f₁ → v_int ∉ f₁) ∧
      (∀ w ∈ zhTetFinset t₁ \ C_ann, (∃ f₁ : Finset (Fin K₁.n), K₁.isBdryFace f₁ ∧ w ∈ f₁) →
        (∃ (a₀ : Fin C_ann.card) (w' : Fin K₁.n),
          w' ∉ C_ann ∧ w ≠ w' ∧ zhTetFinset t₁ ∩ C_ann = {vAnn a₀} ∧
          K₁.isBdryFace {w, w', vAnn a₀}) ∨
        (∃ a b : Fin C_ann.card,
          a < b ∧ zhTetFinset t₁ ∩ C_ann = {vAnn a, vAnn b} ∧
          K₁.isBdryFace {w, vAnn a, vAnn b})) := by
    have hXC : ∀ v ∈ zhTetFinset t₁, v ∈ C_ann ↔ v ∈ X₀_1 := by
      intro v hv
      have hEq := hStarDisj t₁ ht₁ hne₁
      constructor
      · exact fun hvC => hC_sub_X₀ hvC
      · intro hvX
        have hm : v ∈ zhTetFinset t₁ ∩ X₀_1 := Finset.mem_inter.mpr ⟨hv, hvX⟩
        rw [hEq] at hm
        exact (Finset.mem_inter.mp hm).2
    obtain ⟨v_in, hv_in⟩ := hne₁
    obtain ⟨hv_in_t₁, hv_in_C⟩ := Finset.mem_inter.mp hv_in
    have hv_in_sub : τ_of v_in ⊆ X₀_0 := (hv_τ v_in).2.mp (hC_sub_X₀ hv_in_C)
    have hv_in_ne : (τ_of v_in ∩ X₀_0).Nonempty := by
      rw [Finset.inter_eq_left.mpr hv_in_sub]
      exact (hv_τ v_in).1
    obtain ⟨t₀_k, _ht₀_k, _, p₀, p₁, p₂, p₃, hNodup, _ht₀_eq, hImg⟩ :=
      hFlag_fwd t₁ ht₁ ⟨v_in, hv_in_t₁, hv_in_ne⟩
    simp at hNodup
    rcases hNodup with ⟨⟨hp01, hp02, hp03⟩, ⟨hp12, hp13⟩, hp23⟩
    let S₀ : Finset (Fin K₀.n) := {p₀}
    let S₁ : Finset (Fin K₀.n) := {p₀, p₁}
    let S₂ : Finset (Fin K₀.n) := {p₀, p₁, p₂}
    let S₃ : Finset (Fin K₀.n) := {p₀, p₁, p₂, p₃}
    have hS01 : S₀ ⊆ S₁ := by
      intro x hx; rw [Finset.mem_singleton.mp hx]; exact Finset.mem_insert_self p₀ _
    have hS12 : S₁ ⊆ S₂ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_insert_self x _
      · rw [Finset.mem_singleton.mp hx]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self p₁ _)
    have hS23 : S₂ ⊆ S₃ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_insert_self x _
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self x _)
        · rw [Finset.mem_singleton.mp hx]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self p₂ _))
    have hS02 : S₀ ⊆ S₂ := hS01.trans hS12
    have hS0_card : S₀.card = 1 := Finset.card_singleton p₀
    have hS1_card : S₁.card = 2 := Finset.card_pair hp01
    have hS2_card : S₂.card = 3 := by
      dsimp only [S₂]
      rw [Finset.card_insert_of_notMem (by simp [hp01, hp02]), Finset.card_pair hp12]
    have hS3_card : S₃.card = 4 := by
      dsimp only [S₃]
      rw [Finset.card_insert_of_notMem (by simp [hp01, hp02, hp03]),
        Finset.card_insert_of_notMem (by simp [hp12, hp13]),
        Finset.card_pair hp23]
    have hMemImg : ∀ S ∈ ({S₀, S₁, S₂, S₃} : Finset (Finset (Fin K₀.n))),
        ∃ v ∈ zhTetFinset t₁, τ_of v = S :=
      fun S hS => Finset.mem_image.mp (hImg ▸ hS)
    obtain ⟨v₀, hv₀_t₁, hv₀_τ⟩ := hMemImg S₀ (by simp)
    obtain ⟨v₁, hv₁_t₁, hv₁_τ⟩ := hMemImg S₁ (by simp)
    obtain ⟨v₂, hv₂_t₁, hv₂_τ⟩ := hMemImg S₂ (by simp)
    obtain ⟨v₃, hv₃_t₁, hv₃_τ⟩ := hMemImg S₃ (by simp)
    have hne_card : ∀ {u w : Fin K₁.n}, (τ_of u).card ≠ (τ_of w).card → u ≠ w :=
      fun h heq => h (heq ▸ rfl)
    have hv01 : v₀ ≠ v₁ := hne_card (by rw [hv₀_τ, hv₁_τ, hS0_card, hS1_card]; decide)
    have hv02 : v₀ ≠ v₂ := hne_card (by rw [hv₀_τ, hv₂_τ, hS0_card, hS2_card]; decide)
    have hv03 : v₀ ≠ v₃ := hne_card (by rw [hv₀_τ, hv₃_τ, hS0_card, hS3_card]; decide)
    have hv12 : v₁ ≠ v₂ := hne_card (by rw [hv₁_τ, hv₂_τ, hS1_card, hS2_card]; decide)
    have hv13 : v₁ ≠ v₃ := hne_card (by rw [hv₁_τ, hv₃_τ, hS1_card, hS3_card]; decide)
    have hv23 : v₂ ≠ v₃ := hne_card (by rw [hv₂_τ, hv₃_τ, hS2_card, hS3_card]; decide)
    have hcard4 : ({v₀, v₁, v₂, v₃} : Finset (Fin K₁.n)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hv01, hv02, hv03]),
        Finset.card_insert_of_notMem (by simp [hv12, hv13]),
        Finset.card_pair hv23]
    have hsub4 : ({v₀, v₁, v₂, v₃} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hv₀_t₁
      · rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hv₁_t₁
        · rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hv₂_t₁
          · rw [Finset.mem_singleton.mp hu]; exact hv₃_t₁
    have ht₁_eq : zhTetFinset t₁ = {v₀, v₁, v₂, v₃} :=
      (Finset.eq_of_subset_of_card_le hsub4 (by rw [hTet₁_card t₁ ht₁, hcard4])).symm
    have hp₀_X₀ : p₀ ∈ X₀_0 := by
      have hv_in_4 : v_in = v₀ ∨ v_in = v₁ ∨ v_in = v₂ ∨ v_in = v₃ := by
        simpa [ht₁_eq] using hv_in_t₁
      have hp₀_in : p₀ ∈ τ_of v_in := by
        rcases hv_in_4 with rfl | rfl | rfl | rfl <;>
          simp [hv₀_τ, hv₁_τ, hv₂_τ, hv₃_τ, S₀, S₁, S₂, S₃]
      exact hv_in_sub hp₀_in
    have hv₀_C : v₀ ∈ C_ann := by
      refine (hXC v₀ hv₀_t₁).mpr ((hv_τ v₀).2.mpr ?_)
      rw [hv₀_τ]
      intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact hp₀_X₀
    have hv₃_notC : v₃ ∉ C_ann := by
      intro hv₃_C
      have hS₃_sub : S₃ ⊆ X₀_0 := hv₃_τ ▸ (hv_τ v₃).2.mp (hC_sub_X₀ hv₃_C)
      refine hTet₁_notSub t₁ ht₁ (fun u hu => (hv_τ u).2.mpr ?_)
      have h4 : u = v₀ ∨ u = v₁ ∨ u = v₂ ∨ u = v₃ := by simpa [ht₁_eq] using hu
      rcases h4 with rfl | rfl | rfl | rfl
      · rw [hv₀_τ]; exact hS02.trans (hS23.trans hS₃_sub)
      · rw [hv₁_τ]; exact hS12.trans (hS23.trans hS₃_sub)
      · rw [hv₂_τ]; exact hS23.trans hS₃_sub
      · rw [hv₃_τ]; exact hS₃_sub
    have hv₃_int : ∀ f₁ : Finset (Fin K₁.n), K₁.isBdryFace f₁ → v₃ ∉ f₁ := by
      intro f₁ hf₁ hv₃_f₁
      obtain ⟨_, _, g_b, hg_b, hsub_g⟩ := (hBdry_K₁_iff f₁).mp hf₁
      have hle : S₃.card ≤ g_b.card := hv₃_τ ▸ Finset.card_le_card (hsub_g v₃ hv₃_f₁)
      have hg_card : g_b.card = 3 := hg_b.1
      omega
    refine ⟨⟨v₃, Finset.mem_sdiff.mpr ⟨hv₃_t₁, hv₃_notC⟩, hv₃_int⟩, ?_⟩
    intro w hw_sdiff ⟨f₁, hf₁_bdry, hw_f₁⟩
    obtain ⟨hw_t₁, hw_notC⟩ := Finset.mem_sdiff.mp hw_sdiff
    have hw_ne0 : w ≠ v₀ := fun h => hw_notC (h ▸ hv₀_C)
    have hw_ne3 : w ≠ v₃ := fun h => hv₃_int f₁ hf₁_bdry (h ▸ hw_f₁)
    have hw_12 : w = v₁ ∨ w = v₂ := by
      have hw4 : w = v₀ ∨ w = v₁ ∨ w = v₂ ∨ w = v₃ := by simpa [ht₁_eq] using hw_t₁
      rcases hw4 with rfl | rfl | rfl | rfl
      · exact absurd rfl hw_ne0
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hw_ne3
    obtain ⟨_, _, g_b, hg_bdry, hsub_gb⟩ := (hBdry_K₁_iff f₁).mp hf₁_bdry
    have hg_card : g_b.card = 3 := hg_bdry.1
    have hw_gb : τ_of w ⊆ g_b := hsub_gb w hw_f₁
    by_cases hv₁_C : v₁ ∈ C_ann
    · have hw_eq2 : w = v₂ := by
        rcases hw_12 with hw1 | hw2
        · exact absurd (hw1 ▸ hv₁_C) hw_notC
        · exact hw2
      have hv₂_notC : v₂ ∉ C_ann := hw_eq2 ▸ hw_notC
      have hInter2 : zhTetFinset t₁ ∩ C_ann = {v₀, v₁} := by
        ext u
        simp only [ht₁_eq, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, huC⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd huC hv₂_notC
          · exact absurd huC hv₃_notC
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hv₀_C⟩
          · exact ⟨Or.inr (Or.inl rfl), hv₁_C⟩
      have hS₂_eq_gb : S₂ = g_b :=
        Finset.eq_of_subset_of_card_le (hv₂_τ ▸ hw_eq2 ▸ hw_gb) (by rw [hg_card, hS2_card])
      let a_raw : Fin C_ann.card := C_ann.equivFin ⟨v₀, hv₀_C⟩
      let b_raw : Fin C_ann.card := C_ann.equivFin ⟨v₁, hv₁_C⟩
      have hvAnn_a : vAnn a_raw = v₀ := by
        dsimp only [vAnn, a_raw]
        rw [Equiv.symm_apply_apply]
      have hvAnn_b : vAnn b_raw = v₁ := by
        dsimp only [vAnn, b_raw]
        rw [Equiv.symm_apply_apply]
      have hab_ne : a_raw ≠ b_raw := fun h => hv01 (by rw [← hvAnn_a, ← hvAnn_b, h])
      let a : Fin C_ann.card := min a_raw b_raw
      let b : Fin C_ann.card := max a_raw b_raw
      have hab_lt : a < b := min_lt_max.mpr hab_ne
      have hPair_ab : ({vAnn a, vAnn b} : Finset (Fin K₁.n)) = {v₀, v₁} := by
        dsimp only [a, b]
        rcases lt_or_gt_of_ne hab_ne with hlt | hgt
        · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt), hvAnn_a, hvAnn_b]
        · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt), hvAnn_b, hvAnn_a,
            Finset.pair_comm]
      have hFace_eq : ({v₂, vAnn a, vAnn b} : Finset (Fin K₁.n)) = {v₂, v₀, v₁} := by
        rw [hPair_ab]
      refine Or.inr ⟨a, b, hab_lt, hInter2.trans hPair_ab.symm, ?_⟩
      rw [hw_eq2, hFace_eq, hBdry_K₁_iff]
      refine ⟨?_, ⟨t₁, ht₁, ?_⟩, g_b, hg_bdry, ?_⟩
      · rw [Finset.card_insert_of_notMem (by simp [hv02.symm, hv12.symm]), Finset.card_pair hv01]
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hv₂_t₁
        · rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hv₀_t₁
          · rw [Finset.mem_singleton.mp hu]; exact hv₁_t₁
      · intro u hu
        rw [← hS₂_eq_gb]
        rcases Finset.mem_insert.mp hu with rfl | hu
        · rw [hv₂_τ]
        · rcases Finset.mem_insert.mp hu with rfl | hu
          · rw [hv₀_τ]; exact hS02
          · rw [Finset.mem_singleton.mp hu, hv₁_τ]; exact hS12
    · have hp₁_notX₀ : p₁ ∉ X₀_0 := by
        intro hp₁_X₀
        refine hv₁_C ((hXC v₁ hv₁_t₁).mpr ((hv_τ v₁).2.mpr ?_))
        rw [hv₁_τ]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hp₀_X₀
        · rw [Finset.mem_singleton.mp hx]; exact hp₁_X₀
      have hv₂_notC : v₂ ∉ C_ann := by
        intro hv₂_C
        have hS₂_sub : S₂ ⊆ X₀_0 := hv₂_τ ▸ (hv_τ v₂).2.mp (hC_sub_X₀ hv₂_C)
        exact hp₁_notX₀ (hS₂_sub (by simp [S₂]))
      let a₀ : Fin C_ann.card := C_ann.equivFin ⟨v₀, hv₀_C⟩
      have hvAnn_a0 : vAnn a₀ = v₀ := by
        dsimp only [vAnn, a₀]
        rw [Equiv.symm_apply_apply]
      have hInter1 : zhTetFinset t₁ ∩ C_ann = {vAnn a₀} := by
        rw [hvAnn_a0]
        ext u
        simp only [ht₁_eq, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, huC⟩
          · rfl
          · exact absurd huC hv₁_C
          · exact absurd huC hv₂_notC
          · exact absurd huC hv₃_notC
        · rintro rfl
          exact ⟨Or.inl rfl, hv₀_C⟩
      rcases hw_12 with hw_eq1 | hw_eq2
      · have hS₁_sub_gb : S₁ ⊆ g_b := hv₁_τ ▸ hw_eq1 ▸ hw_gb
        have hdiff1 : (g_b \ S₁).card = 1 := by
          rw [Finset.card_sdiff_of_subset hS₁_sub_gb, hg_card, hS1_card]
        obtain ⟨q₂, hq₂_eq⟩ := Finset.card_eq_one.mp hdiff1
        have hq₂_mem : q₂ ∈ g_b \ S₁ := hq₂_eq ▸ Finset.mem_singleton_self q₂
        obtain ⟨hq₂_gb, hq₂_notS₁⟩ := Finset.mem_sdiff.mp hq₂_mem
        have hq₂_ne0 : q₂ ≠ p₀ := fun h => hq₂_notS₁ (by simp [S₁, h])
        have hq₂_ne1 : q₂ ≠ p₁ := fun h => hq₂_notS₁ (by simp [S₁, h])
        have hgb_eq : ({p₀, p₁, q₂} : Finset (Fin K₀.n)) = g_b := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hS₁_sub_gb (by simp [S₁])
            · rcases Finset.mem_insert.mp hx with rfl | hx
              · exact hS₁_sub_gb (by simp [S₁])
              · rw [Finset.mem_singleton.mp hx]; exact hq₂_gb
          · rw [hg_card, Finset.card_insert_of_notMem (by simp [hp01, hq₂_ne0.symm]),
              Finset.card_pair hq₂_ne1.symm]
        have hfilt_pos : 0 < (K₀.tets.filter (fun t₀' => decide (g_b ⊆ zhTetFinset t₀'))).length := by
          rw [hg_bdry.2]; decide
        obtain ⟨t₀_adj, ht₀_filt⟩ := List.length_pos_iff_exists_mem.mp hfilt_pos
        obtain ⟨ht₀_adj, hgb_sub_adj_dec⟩ := List.mem_filter.mp ht₀_filt
        have hgb_sub_adj : g_b ⊆ zhTetFinset t₀_adj := of_decide_eq_true hgb_sub_adj_dec
        have hdiff_adj : (zhTetFinset t₀_adj \ g_b).card = 1 := by
          rw [Finset.card_sdiff_of_subset hgb_sub_adj, hTet₀_card t₀_adj ht₀_adj, hg_card]
        obtain ⟨q₃, hq₃_eq⟩ := Finset.card_eq_one.mp hdiff_adj
        have hq₃_mem : q₃ ∈ zhTetFinset t₀_adj \ g_b := hq₃_eq ▸ Finset.mem_singleton_self q₃
        obtain ⟨hq₃_adj, hq₃_notgb⟩ := Finset.mem_sdiff.mp hq₃_mem
        have hq₃_not3 : q₃ ∉ ({p₀, p₁, q₂} : Finset (Fin K₀.n)) := hgb_eq.symm ▸ hq₃_notgb
        have hq₃_ne0 : q₃ ≠ p₀ := fun h => hq₃_not3 (by simp [h])
        have hq₃_ne1 : q₃ ≠ p₁ := fun h => hq₃_not3 (by simp [h])
        have hq₃_ne2 : q₃ ≠ q₂ := fun h => hq₃_not3 (by simp [h])
        have hNodup_adj : [p₀, p₁, q₂, q₃].Nodup := by
          simp [hp01, hq₂_ne0.symm, hq₃_ne0.symm, hq₂_ne1.symm, hq₃_ne1.symm, hq₃_ne2.symm]
        have hadj_eq : ({p₀, p₁, q₂, q₃} : Finset (Fin K₀.n)) = zhTetFinset t₀_adj := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hgb_sub_adj (hgb_eq ▸ by simp)
            · rcases Finset.mem_insert.mp hx with rfl | hx
              · exact hgb_sub_adj (hgb_eq ▸ by simp)
              · rcases Finset.mem_insert.mp hx with rfl | hx
                · exact hgb_sub_adj hq₂_gb
                · rw [Finset.mem_singleton.mp hx]; exact hq₃_adj
          · rw [hTet₀_card t₀_adj ht₀_adj,
              Finset.card_insert_of_notMem (by simp [hp01, hq₂_ne0.symm, hq₃_ne0.symm]),
              Finset.card_insert_of_notMem (by simp [hq₂_ne1.symm, hq₃_ne1.symm]),
              Finset.card_pair hq₃_ne2.symm]
        have hne_adj : (zhTetFinset t₀_adj ∩ X₀_0).Nonempty :=
          ⟨p₀, Finset.mem_inter.mpr ⟨hgb_sub_adj (hgb_eq ▸ by simp), hp₀_X₀⟩⟩
        obtain ⟨t₁_adj, ht₁_adj, hImg_adj⟩ :=
          (hFlag_bwd t₀_adj ht₀_adj hne_adj).2 p₀ p₁ q₂ q₃ hNodup_adj hadj_eq
        have hMemAdj : ∀ S ∈ ({({p₀} : Finset (Fin K₀.n)), {p₀, p₁}, {p₀, p₁, q₂}, {p₀, p₁, q₂, q₃}} :
            Finset (Finset (Fin K₀.n))), ∃ v ∈ zhTetFinset t₁_adj, τ_of v = S :=
          fun S hS => Finset.mem_image.mp (hImg_adj ▸ hS)
        obtain ⟨u₀, hu₀_adj, hu₀_τ⟩ := hMemAdj {p₀} (by simp)
        obtain ⟨u₁, hu₁_adj, hu₁_τ⟩ := hMemAdj {p₀, p₁} (by simp)
        obtain ⟨w₂, hw₂_adj, hw₂_τ⟩ := hMemAdj {p₀, p₁, q₂} (by simp)
        have hu₀_eq : u₀ = v₀ := hInj_τ (hu₀_τ.trans hv₀_τ.symm)
        have hu₁_eq : u₁ = v₁ := hInj_τ (hu₁_τ.trans hv₁_τ.symm)
        have hv₀_adj : v₀ ∈ zhTetFinset t₁_adj := hu₀_eq ▸ hu₀_adj
        have hv₁_adj : v₁ ∈ zhTetFinset t₁_adj := hu₁_eq ▸ hu₁_adj
        have hw₂_gb : τ_of w₂ = g_b := hw₂_τ.trans hgb_eq
        have hw₂_notC : w₂ ∉ C_ann := by
          intro hw₂_C
          have hsub : g_b ⊆ X₀_0 := hw₂_gb ▸ (hv_τ w₂).2.mp (hC_sub_X₀ hw₂_C)
          exact hp₁_notX₀ (hsub (hgb_eq ▸ by simp))
        have hv1_ne_w2 : v₁ ≠ w₂ := hne_card (by rw [hv₁_τ, hw₂_gb, hS1_card, hg_card]; decide)
        have hw2_ne_v0 : w₂ ≠ v₀ := hne_card (by rw [hw₂_gb, hv₀_τ, hg_card, hS0_card]; decide)
        rw [hw_eq1]
        refine Or.inl ⟨a₀, w₂, hw₂_notC, hv1_ne_w2, hInter1, ?_⟩
        rw [hvAnn_a0, hBdry_K₁_iff]
        refine ⟨?_, ⟨t₁_adj, ht₁_adj, ?_⟩, g_b, hg_bdry, ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [hv1_ne_w2, hv01.symm]),
            Finset.card_pair hw2_ne_v0]
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hv₁_adj
          · rcases Finset.mem_insert.mp hu with rfl | hu
            · exact hw₂_adj
            · rw [Finset.mem_singleton.mp hu]; exact hv₀_adj
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu
          · rw [hv₁_τ]; exact hS₁_sub_gb
          · rcases Finset.mem_insert.mp hu with rfl | hu
            · rw [hw₂_gb]
            · rw [Finset.mem_singleton.mp hu, hv₀_τ]; exact hS01.trans hS₁_sub_gb
      · have hS₂_eq_gb : S₂ = g_b :=
          Finset.eq_of_subset_of_card_le (hv₂_τ ▸ hw_eq2 ▸ hw_gb) (by rw [hg_card, hS2_card])
        rw [hw_eq2]
        refine Or.inl ⟨a₀, v₁, hv₁_C, hv12.symm, hInter1, ?_⟩
        rw [hvAnn_a0, hBdry_K₁_iff]
        refine ⟨?_, ⟨t₁, ht₁, ?_⟩, g_b, hg_bdry, ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [hv12.symm, hv02.symm]),
            Finset.card_pair hv01.symm]
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hv₂_t₁
          · rcases Finset.mem_insert.mp hu with rfl | hu
            · exact hv₁_t₁
            · rw [Finset.mem_singleton.mp hu]; exact hv₀_t₁
        · intro u hu
          rw [← hS₂_eq_gb]
          rcases Finset.mem_insert.mp hu with rfl | hu
          · rw [hv₂_τ]
          · rcases Finset.mem_insert.mp hu with rfl | hu
            · rw [hv₁_τ]; exact hS12
            · rw [Finset.mem_singleton.mp hu, hv₀_τ]; exact hS02
  
  have hS2 : ∀ (w : Fin K₁.n) (hw : w ∉ C_ann),
      ((∃ (a₀ : Fin C_ann.card) (w' : Fin K₁.n),
        w' ∉ C_ann ∧ w ≠ w' ∧ zhTetFinset t₁ ∩ C_ann = {vAnn a₀} ∧
        K₁.isBdryFace {w, w', vAnn a₀}) ∨
      (∃ a b : Fin C_ann.card,
        a < b ∧ zhTetFinset t₁ ∩ C_ann = {vAnn a, vAnn b} ∧
        K₁.isBdryFace {w, vAnn a, vAnn b})) →
      ∃ (f_b : Finset (Fin K'.n)) (f₁_b : Finset (Fin K₁.n)) (u : Fin N₂),
        K'.isBdryFace f_b ∧
        K₁.isBdryFace f₁_b ∧
        vMap u ∈ f_b ∧
        (∀ v ∈ f_b, π (Pi.single v (1 : ℝ)) ∈ zhSimplexCarrier K₁.n f₁_b) ∧
        (zhTetFinset t ∩ C'₂) ∪ {emb_out ⟨w, hw⟩} ⊆ f_b := by
    intro w hw hDich
    have ht_emit' := ht_emit
    have hPiSingle_propDec : ∀ {m : ℕ} (u : Fin m) (c : ℝ),
        @Pi.single (Fin m) (fun _ => ℝ) _ (fun x y => Classical.propDecidable (x = y)) u c =
          Pi.single u c := by
      intro m u c
      ext j
      by_cases hj : j = u <;> simp [hj]
    have hPair_propDec : ∀ {m : ℕ} (a b : Fin m),
        @insert (Fin m) (Finset (Fin m))
          (@Finset.instInsert (Fin m) (fun x y => Classical.propDecidable (x = y))) a {b} =
          ({a, b} : Finset (Fin m)) := by
      intro m a b
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
    have hemb_notC2 : ∀ x : {z : Fin K₁.n // z ∉ C_ann}, emb_out x ∉ C'₂ := by
      intro x hx
      obtain ⟨u, _, hu_eq⟩ := Finset.mem_image.mp hx
      have hlt : (emb_out x).val < fc1tpzNOut C_ann := Fin.castAdd_lt N₂ _
      have hge : fc1tpzNOut C_ann ≤ (vMap u).val := by
        change fc1tpzNOut C_ann ≤ fc1tpzNOut C_ann + u.val
        omega
      rw [← hu_eq] at hlt
      omega
    have hvAnn_inj : Function.Injective vAnn := by
      intro i j hij
      exact C_ann.equivFin.symm.injective (Subtype.ext hij)
    have hSingle_mem : ∀ {n : ℕ} {s : Finset (Fin n)} {v : Fin n},
        v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier n s := by
      intro n s v hv
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · by_cases hi : i = v <;> simp [hi]
      · rw [Finset.sum_eq_single v (fun b _ hb => by simp [hb])
          (fun h => absurd (Finset.mem_univ v) h)]
        simp
      · have hne_iv : i ≠ v := fun h => hi (h ▸ hv)
        simp [hne_iv]
    have hPi_emb : ∀ x : {z : Fin K₁.n // z ∉ C_ann},
        π (Pi.single (emb_out x) (1 : ℝ)) = Pi.single x.1 (1 : ℝ) := by
      intro x
      change Fintype.linearCombination ℝ (fc1tpzVertVec C_ann N₂ ι_surf)
        (Pi.single (emb_out x) (1 : ℝ)) = Pi.single x.1 (1 : ℝ)
      rw [Fintype.linearCombination_apply_single, one_smul]
      dsimp only [emb_out, fc1tpzEmbOut, fc1tpzVertVec, fc1tpzNOut]
      rw [Fin.addCases_left, Equiv.symm_apply_apply]
    have hPi_vMap : ∀ u : Fin N₂,
        π (Pi.single (vMap u) (1 : ℝ)) = fc1tEmbedSub C_ann (ι_surf (Pi.single u 1)) := by
      intro u
      change Fintype.linearCombination ℝ (fc1tpzVertVec C_ann N₂ ι_surf)
        (Pi.single (vMap u) (1 : ℝ)) = fc1tEmbedSub C_ann (ι_surf (Pi.single u 1))
      rw [Fintype.linearCombination_apply_single, one_smul]
      dsimp only [vMap, fc1tpzVMap, fc1tpzVertVec, fc1tpzNOut]
      rw [Fin.addCases_right]
    have hEmbed_single : ∀ c : Fin C_ann.card,
        fc1tEmbedSub C_ann (Pi.single c (1 : ℝ)) = Pi.single (vAnn c) (1 : ℝ) := by
      intro c
      change ∑ i : Fin C_ann.card,
          ((Pi.single c (1 : ℝ) : Fin C_ann.card → ℝ) i) •
            (Pi.single (vAnn i) (1 : ℝ) : Fin K₁.n → ℝ) =
        (Pi.single (vAnn c) (1 : ℝ) : Fin K₁.n → ℝ)
      rw [Finset.sum_eq_single c
        (fun i _ hi => by simp [hi])
        (fun h => absurd (Finset.mem_univ c) h)]
      simp
    have hEmbed_carrier : ∀ {s_sub : Finset (Fin C_ann.card)} {s₁ : Finset (Fin K₁.n)}
        {p : Fin C_ann.card → ℝ},
        p ∈ zhSimplexCarrier C_ann.card s_sub →
        (∀ i ∈ s_sub, vAnn i ∈ s₁) →
        fc1tEmbedSub C_ann p ∈ zhSimplexCarrier K₁.n s₁ := by
      intro s_sub s₁ p hp hs_sub
      refine ⟨fun k => ?_, ?_, fun k hk => ?_⟩
      · change 0 ≤ (∑ i : Fin C_ann.card, p i • (Pi.single (vAnn i) (1 : ℝ) : Fin K₁.n → ℝ)) k
        rw [Finset.sum_apply]
        refine Finset.sum_nonneg (fun i _ => ?_)
        simp only [Pi.smul_apply, smul_eq_mul]
        refine mul_nonneg (hp.1 i) ?_
        by_cases hi : k = vAnn i <;> simp [hi]
      · change ∑ k : Fin K₁.n,
          (∑ i : Fin C_ann.card, p i • (Pi.single (vAnn i) (1 : ℝ) : Fin K₁.n → ℝ)) k = 1
        simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        have h_inner : ∀ i : Fin C_ann.card,
            ∑ k : Fin K₁.n, p i * (Pi.single (vAnn i) (1 : ℝ) : Fin K₁.n → ℝ) k = p i := by
          intro i
          rw [← Finset.mul_sum, Finset.sum_eq_single (vAnn i)
            (fun k _ hk => by simp [hk])
            (fun h => absurd (Finset.mem_univ _) h)]
          simp
        simp_rw [h_inner]
        exact hp.2.1
      · change (∑ i : Fin C_ann.card, p i • (Pi.single (vAnn i) (1 : ℝ) : Fin K₁.n → ℝ)) k = 0
        rw [Finset.sum_apply]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        simp only [Pi.smul_apply, smul_eq_mul]
        by_cases hi : i ∈ s_sub
        · have hk_ne : k ≠ vAnn i := fun h => hk (h ▸ hs_sub i hi)
          simp [hk_ne]
        · rw [hp.2.2 i hi, zero_mul]
    let P_in : Fin C_ann.card → Bool := fun i =>
      @decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁) (Classical.propDecidable _)
    let inC : List (Fin C_ann.card) := (List.finRange C_ann.card).filter P_in
    have hinC_pw : inC.Pairwise (· < ·) :=
      List.Pairwise.filter P_in (List.pairwise_lt_finRange C_ann.card)
    have hinC_mem : ∀ i : Fin C_ann.card, i ∈ inC ↔ vAnn i ∈ zhTetFinset t₁ ∩ C_ann := by
      intro i
      simp only [inC, P_in, List.mem_filter, List.mem_finRange, true_and,
        @decide_eq_true_eq _ (Classical.propDecidable _)]
      exact ⟨fun h => Finset.mem_inter.mpr ⟨h, (C_ann.equivFin.symm i).2⟩,
        fun h => (Finset.mem_inter.mp h).1⟩
    have hBdryIff := hBase.2.2.2.2.2.2.1
    rcases hDich with ⟨a₀, w', hw', hww', hInter1, hBdry1⟩ | ⟨a, b, hab, hInter2, hBdry2⟩
    · have hinC_iff1 : ∀ i : Fin C_ann.card, i ∈ inC ↔ i = a₀ := by
        intro i
        rw [hinC_mem, hInter1, Finset.mem_singleton]
        exact ⟨fun h => hvAnn_inj h, fun h => h ▸ rfl⟩
      have hinC_eq1 : inC = [a₀] := by
        rcases hL : inC with _ | ⟨x, _ | ⟨y, rest⟩⟩
        · exfalso
          have hm := (hinC_iff1 a₀).mpr rfl
          rw [hL] at hm; nomatch hm
        · have hx : x = a₀ := (hinC_iff1 x).mp (hL ▸ List.mem_cons_self)
          rw [hx]
        · exfalso
          rw [hL] at hinC_pw
          have hxy : x < y := (List.pairwise_cons.mp hinC_pw).1 y (by simp)
          have hx : x = a₀ := (hinC_iff1 x).mp (hL ▸ by simp)
          have hy : y = a₀ := (hinC_iff1 y).mp (hL ▸ by simp)
          rw [hx, hy] at hxy
          exact lt_irrefl a₀ hxy
      unfold cut2epzEmitTet at ht_emit'
      dsimp only at ht_emit'
      rw [show (List.finRange C_ann.card).filter (fun i =>
        @decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁) (Classical.propDecidable _)) = [a₀]
        from hinC_eq1] at ht_emit'
      generalize List.filterMap _ (List.finRange K₁.n) = outC at ht_emit'
      rcases outC with _ | ⟨o₀, _ | ⟨o₁, _ | ⟨o₂, _ | ⟨o₃, _⟩⟩⟩⟩
      · nomatch ht_emit'
      · nomatch ht_emit'
      · nomatch ht_emit'
      · dsimp only at ht_emit'
        rcases hq0 : fc1tpzMapVOpt C_ann N₂ ι_surf t₁.1 with _ | q₀
        · rw [hq0] at ht_emit'; nomatch ht_emit'
        rcases hq1 : fc1tpzMapVOpt C_ann N₂ ι_surf t₁.2.1 with _ | q₁
        · rw [hq0, hq1] at ht_emit'; nomatch ht_emit'
        rcases hq2 : fc1tpzMapVOpt C_ann N₂ ι_surf t₁.2.2.1 with _ | q₂
        · rw [hq0, hq1, hq2] at ht_emit'; nomatch ht_emit'
        rcases hq3 : fc1tpzMapVOpt C_ann N₂ ι_surf t₁.2.2.2 with _ | q₃
        · rw [hq0, hq1, hq2, hq3] at ht_emit'; nomatch ht_emit'
        rw [hq0, hq1, hq2, hq3] at ht_emit'
        have ht_eq : t = (q₀, q₁, q₂, q₃) := List.mem_singleton.mp ht_emit'
        have hvAnn_t₁ : vAnn a₀ ∈ zhTetFinset t₁ := by
          have hm : vAnn a₀ ∈ zhTetFinset t₁ ∩ C_ann := hInter1 ▸ Finset.mem_singleton_self _
          exact (Finset.mem_inter.mp hm).1
        have hOpt_some : ∃ q : Fin K'.n,
            fc1tpzMapVOpt C_ann N₂ ι_surf (vAnn a₀) = some q := by
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hvAnn_t₁
          rcases hvAnn_t₁ with h | h | h | h <;> rw [h]
          · exact ⟨q₀, hq0⟩
          · exact ⟨q₁, hq1⟩
          · exact ⟨q₂, hq2⟩
          · exact ⟨q₃, hq3⟩
        obtain ⟨q_a, hq_a⟩ := hOpt_some
        have hvAnn_C : vAnn a₀ ∈ C_ann := (C_ann.equivFin.symm a₀).2
        unfold fc1tpzMapVOpt at hq_a
        simp only [hvAnn_C, ↓reduceDIte] at hq_a
        obtain ⟨u₀, hfind_u₀, _⟩ := Option.map_eq_some_iff.mp hq_a
        have hu₀_dec := List.find?_some hfind_u₀
        have hEquiv_a₀ : C_ann.equivFin ⟨vAnn a₀, hvAnn_C⟩ = a₀ := by
          have hsub : (⟨vAnn a₀, hvAnn_C⟩ : ↥C_ann) = C_ann.equivFin.symm a₀ := Subtype.ext rfl
          rw [hsub, Equiv.apply_symm_apply]
        have hu₀_surf : ι_surf (Pi.single u₀ 1) = Pi.single a₀ 1 := by
          have hraw := @of_decide_eq_true _ (Classical.propDecidable _) hu₀_dec
          rwa [hPiSingle_propDec, hPiSingle_propDec, hEquiv_a₀] at hraw
        have hOpt_a₀ : fc1tpzMapVOpt C_ann N₂ ι_surf (vAnn a₀) = some (vMap u₀) := by
          unfold fc1tpzMapVOpt
          simp only [hvAnn_C, ↓reduceDIte, hfind_u₀]
          rfl
        let f_b : Finset (Fin K'.n) := {emb_out ⟨w, hw⟩, emb_out ⟨w', hw'⟩, vMap u₀}
        let f₁_b : Finset (Fin K₁.n) := {w, w', vAnn a₀}
        have hf_b_bdry : K'.isBdryFace f_b :=
          (hBdryIff f_b).mpr (Or.inr (Or.inl ⟨w, w', hw, hw', a₀, u₀, hww', hBdry1, hu₀_surf, rfl⟩))
        refine ⟨f_b, f₁_b, u₀, hf_b_bdry, hBdry1,
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), ?_, ?_⟩
        · intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · rw [hPi_emb]; exact hSingle_mem (by simp [f₁_b])
          · rcases Finset.mem_insert.mp hv with rfl | hv
            · rw [hPi_emb]; exact hSingle_mem (by simp [f₁_b])
            · rw [Finset.mem_singleton.mp hv, hPi_vMap, hu₀_surf, hEmbed_single]
              exact hSingle_mem (by simp [f₁_b])
        · intro z hz
          rcases Finset.mem_union.mp hz with hz_inter | hz_w
          · obtain ⟨hz_tet, hz_C2⟩ := Finset.mem_inter.mp hz_inter
            rw [ht_eq] at hz_tet
            have hex_slot : ∃ s ∈ zhTetFinset t₁,
                fc1tpzMapVOpt C_ann N₂ ι_surf s = some z := by
              unfold zhTetFinset at hz_tet
              rcases Finset.mem_insert.mp hz_tet with rfl | hz_tet
              · exact ⟨t₁.1, Finset.mem_insert_self _ _, hq0⟩
              rcases Finset.mem_insert.mp hz_tet with rfl | hz_tet
              · exact ⟨t₁.2.1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hq1⟩
              rcases Finset.mem_insert.mp hz_tet with rfl | hz_tet
              · exact ⟨t₁.2.2.1,
                  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
                  hq2⟩
              rw [Finset.mem_singleton.mp hz_tet]
              exact ⟨t₁.2.2.2,
                Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
                hq3⟩
            obtain ⟨s, hs_t₁, hs_opt⟩ := hex_slot
            by_cases hs_C : s ∈ C_ann
            · have hs_eq : s = vAnn a₀ := by
                have hm : s ∈ zhTetFinset t₁ ∩ C_ann := Finset.mem_inter.mpr ⟨hs_t₁, hs_C⟩
                rw [hInter1] at hm
                exact Finset.mem_singleton.mp hm
              rw [hs_eq, hOpt_a₀] at hs_opt
              injection hs_opt with hz_eq
              rw [← hz_eq]
              exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            · unfold fc1tpzMapVOpt at hs_opt
              simp only [hs_C, ↓reduceDIte] at hs_opt
              injection hs_opt with hz_eq
              rw [← hz_eq] at hz_C2
              exact absurd hz_C2 (hemb_notC2 ⟨s, hs_C⟩)
          · rw [Finset.mem_singleton.mp hz_w]
            exact Finset.mem_insert_self _ _
      · nomatch ht_emit'
    · have hinC_iff2 : ∀ i : Fin C_ann.card, i ∈ inC ↔ i = a ∨ i = b := by
        intro i
        rw [hinC_mem, hInter2, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h1 | h2)
          · exact Or.inl (hvAnn_inj h1)
          · exact Or.inr (hvAnn_inj h2)
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr rfl
      have hinC_eq2 : inC = [a, b] := by
        rcases hL : inC with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
        · exfalso
          have hm := (hinC_iff2 a).mpr (Or.inl rfl)
          rw [hL] at hm; nomatch hm
        · exfalso
          have ha : a = x := List.mem_singleton.mp (hL ▸ (hinC_iff2 a).mpr (Or.inl rfl))
          have hb : b = x := List.mem_singleton.mp (hL ▸ (hinC_iff2 b).mpr (Or.inr rfl))
          rw [ha, hb] at hab
          exact lt_irrefl x hab
        · rw [hL] at hinC_pw
          have hxy : x < y := (List.pairwise_cons.mp hinC_pw).1 y (by simp)
          have hx : x = a ∨ x = b := (hinC_iff2 x).mp (hL ▸ by simp)
          have hy : y = a ∨ y = b := (hinC_iff2 y).mp (hL ▸ by simp)
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact absurd hxy (lt_irrefl _)
          · rfl
          · exact absurd hxy (lt_asymm hab)
          · exact absurd hxy (lt_irrefl _)
        · exfalso
          rw [hL] at hinC_pw
          obtain ⟨hxy_all, hyz_pw⟩ := List.pairwise_cons.mp hinC_pw
          have hxy : x < y := hxy_all y (by simp)
          have hyz : y < z := (List.pairwise_cons.mp hyz_pw).1 z (by simp)
          have hx : x = a ∨ x = b := (hinC_iff2 x).mp (hL ▸ by simp)
          have hy : y = a ∨ y = b := (hinC_iff2 y).mp (hL ▸ by simp)
          have hz : z = a ∨ z = b := (hinC_iff2 z).mp (hL ▸ by simp)
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
            omega
      unfold cut2epzEmitTet at ht_emit'
      dsimp only at ht_emit'
      rw [show (List.finRange C_ann.card).filter (fun i =>
        @decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁) (Classical.propDecidable _)) = [a, b]
        from hinC_eq2] at ht_emit'
      generalize List.filterMap _ (List.finRange K₁.n) = outC at ht_emit'
      rcases outC with _ | ⟨x_a, _ | ⟨x_b, _ | ⟨x_c, _⟩⟩⟩
      · nomatch ht_emit'
      · nomatch ht_emit'
      · dsimp only at ht_emit'
        obtain ⟨k_fin, _, ht_eq⟩ := List.mem_map.mp ht_emit'
        let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
        have hk : k_fin.val + 1 < ch.length := Nat.add_lt_of_lt_sub k_fin.isLt
        let u₀ := ch[k_fin.val]'(Nat.lt_of_succ_lt hk)
        let u₁ := ch[k_fin.val + 1]'hk
        let f_b : Finset (Fin K'.n) := {emb_out ⟨w, hw⟩, vMap u₀, vMap u₁}
        let f₁_b : Finset (Fin K₁.n) := {w, vAnn a, vAnn b}
        have hf_b_bdry : K'.isBdryFace f_b :=
          (hBdryIff f_b).mpr (Or.inr (Or.inr ⟨w, hw, a, b, k_fin.val, hk, hab, hBdry2, rfl⟩))
        have hch_mem : ∀ u ∈ ch,
            ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {a, b} := by
          intro u hu
          have hch_def : cut2epzChCan tris_ann tris₂ ι_surf a b = ch := rfl
          unfold cut2epzChCan at hch_def
          dsimp only at hch_def
          split_ifs at hch_def with hex
          · rw [← hch_def] at hu
            have hraw := ((Classical.choose_spec hex).2.2.2.2.2.1 u).mpr hu
            rwa [hPiSingle_propDec, hPair_propDec] at hraw
          · exfalso
            rw [← hch_def] at hk
            simp at hk
        refine ⟨f_b, f₁_b, u₀, hf_b_bdry, hBdry2,
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_, ?_⟩
        · intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · rw [hPi_emb]; exact hSingle_mem (by simp [f₁_b])
          · rcases Finset.mem_insert.mp hv with rfl | hv
            · rw [hPi_vMap]
              refine hEmbed_carrier (hch_mem u₀ (List.getElem_mem _)) (fun i hi => ?_)
              rcases Finset.mem_insert.mp hi with rfl | hi
              · simp [f₁_b]
              · rw [Finset.mem_singleton.mp hi]; simp [f₁_b]
            · rw [Finset.mem_singleton.mp hv, hPi_vMap]
              refine hEmbed_carrier (hch_mem u₁ (List.getElem_mem _)) (fun i hi => ?_)
              rcases Finset.mem_insert.mp hi with rfl | hi
              · simp [f₁_b]
              · rw [Finset.mem_singleton.mp hi]; simp [f₁_b]
        · intro z hz
          rcases Finset.mem_union.mp hz with hz_inter | hz_w
          · obtain ⟨hz_tet, hz_C2⟩ := Finset.mem_inter.mp hz_inter
            rw [← ht_eq] at hz_tet
            unfold zhTetFinset at hz_tet
            rcases Finset.mem_insert.mp hz_tet with rfl | hz_tet
            · exact absurd hz_C2 (hemb_notC2 _)
            rcases Finset.mem_insert.mp hz_tet with rfl | hz_tet
            · exact absurd hz_C2 (hemb_notC2 _)
            rcases Finset.mem_insert.mp hz_tet with rfl | hz_tet
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            rw [Finset.mem_singleton.mp hz_tet]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          · rw [Finset.mem_singleton.mp hz_w]
            exact Finset.mem_insert_self _ _
      · nomatch ht_emit'
  
  have hS3 : ∀ (f_b : Finset (Fin K'.n)) (f₁_b : Finset (Fin K₁.n)) (u : Fin N₂),
      K'.isBdryFace f_b →
      K₁.isBdryFace f₁_b →
      vMap u ∈ f_b →
      (∀ v ∈ f_b, π (Pi.single v (1 : ℝ)) ∈ zhSimplexCarrier K₁.n f₁_b) →
      ((f_b : Set (Fin K'.n)) ⊆ {v : Fin K'.n | Pi.single v (1 : ℝ) ∈ T_K'_m} ∨
       (f_b : Set (Fin K'.n)) ⊆ {v : Fin K'.n | Pi.single v (1 : ℝ) ∈ T_K'_p}) := by
    intro f_b f₁_b u hf_b hf₁_b hu_fb hv_pi
    have hVert_carr : ∀ v : Fin K'.n, Pi.single v (1 : ℝ) ∈ K'.carrier := by
      intro v
      obtain ⟨t', ht', hv_t'⟩ := hBase.2.2.2.1 v
      refine ⟨t', ht', fun i => ?_, ?_, fun i hi => ?_⟩
      · by_cases hi : i = v <;> simp [hi]
      · rw [Finset.sum_eq_single v (fun b _ hb => by simp [hb])
          (fun h => absurd (Finset.mem_univ v) h)]
        simp
      · have hne_iv : i ≠ v := fun h => hi (h ▸ hv_t')
        simp [hne_iv]
    let Δ₁ : Set (Fin K₁.n → ℝ) := zhSimplexCarrier K₁.n f₁_b
    have hConv : Convex ℝ Δ₁ := by
      intro x hx y hy a b ha hb hab
      refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hx.2.1, hy.2.1, mul_one]
        exact hab
      · intro i hi
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2.2 i hi, hy.2.2 i hi,
          mul_zero, add_zero]
    have hPre : IsPreconnected Δ₁ := hConv.isPreconnected
    have hSub_bdry : Δ₁ ⊆ T_K1_m ∪ T_K1_p ∪ S_mid_1 := by
      intro y hy
      rw [← hBdry_eq]
      exact ⟨f₁_b, hf₁_b, hy⟩
    have hPi_vMap : π (Pi.single (vMap u) (1 : ℝ)) = fc1tEmbedSub C_ann (ι_surf (Pi.single u 1)) := by
      change Fintype.linearCombination ℝ (fc1tpzVertVec C_ann N₂ ι_surf)
        (Pi.single (vMap u) (1 : ℝ)) = fc1tEmbedSub C_ann (ι_surf (Pi.single u 1))
      rw [Fintype.linearCombination_apply_single, one_smul]
      dsimp only [vMap, fc1tpzVMap, fc1tpzVertVec, fc1tpzNOut]
      rw [Fin.addCases_right]
    have hEmbed_single : ∀ c : Fin C_ann.card,
        fc1tEmbedSub C_ann (Pi.single c (1 : ℝ)) = Pi.single (vAnn c) (1 : ℝ) := by
      intro c
      change ∑ i : Fin C_ann.card,
          ((Pi.single c (1 : ℝ) : Fin C_ann.card → ℝ) i) •
            (Pi.single (vAnn i) (1 : ℝ) : Fin K₁.n → ℝ) =
        (Pi.single (vAnn c) (1 : ℝ) : Fin K₁.n → ℝ)
      rw [Finset.sum_eq_single c
        (fun i _ hi => by simp [hi])
        (fun h => absurd (Finset.mem_univ c) h)]
      simp
    have hu_cyc : u ∈ cyc₂_m ∨ u ∈ cyc₂_p :=
      (hBase.2.2.2.2.2.2.2.2.2 u).mp ⟨f_b, hf_b, hu_fb⟩
    have hw_u_Δ : π (Pi.single (vMap u) (1 : ℝ)) ∈ Δ₁ := hv_pi (vMap u) hu_fb
    rcases hu_cyc with hu_m | hu_p
    · obtain ⟨i, α, hα, hι_u, _⟩ := hRef_cyc_m u hu_m
      have hw_u_Tm : π (Pi.single (vMap u) (1 : ℝ)) ∈ T_K1_m := by
        rw [hPi_vMap, hι_u, map_add, map_smul, map_smul, hEmbed_single, hEmbed_single]
        exact ((hzm_spec i).2.2 α hα).1
      have hDisj_m_rest : Disjoint T_K1_m (T_K1_p ∪ S_mid_1) := hDisj_mp.union_right hDisj_mS
      have hSub_assoc : Δ₁ ⊆ T_K1_m ∪ (T_K1_p ∪ S_mid_1) := by
        simpa only [Set.union_assoc] using hSub_bdry
      have hInter_emp : Δ₁ ∩ (T_K1_m ∩ (T_K1_p ∪ S_mid_1)) = ∅ := by
        rw [hDisj_m_rest.inter_eq, Set.inter_empty]
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp hPre
        T_K1_m (T_K1_p ∪ S_mid_1) hCl_Tm (hCl_Tp.union hCl_Sm) hSub_assoc hInter_emp with
        hΔ_m | hΔ_rest
      · exact Or.inl (fun v hv => ⟨hVert_carr v, hΔ_m (hv_pi v hv)⟩)
      · exact absurd (hΔ_rest hw_u_Δ) (Set.disjoint_left.mp hDisj_m_rest hw_u_Tm)
    · obtain ⟨i, α, hα, hι_u, _⟩ := hRef_cyc_p u hu_p
      have hw_u_Tp : π (Pi.single (vMap u) (1 : ℝ)) ∈ T_K1_p := by
        rw [hPi_vMap, hι_u, map_add, map_smul, map_smul, hEmbed_single, hEmbed_single]
        exact ((hzp_spec i).2.2 α hα).1
      have hDisj_p_rest : Disjoint T_K1_p (T_K1_m ∪ S_mid_1) := hDisj_mp.symm.union_right hDisj_pS
      have hSub_assoc : Δ₁ ⊆ T_K1_p ∪ (T_K1_m ∪ S_mid_1) := by
        intro y hy
        rcases hSub_bdry hy with (hym | hyp) | hys
        · exact Or.inr (Or.inl hym)
        · exact Or.inl hyp
        · exact Or.inr (Or.inr hys)
      have hInter_emp : Δ₁ ∩ (T_K1_p ∩ (T_K1_m ∪ S_mid_1)) = ∅ := by
        rw [hDisj_p_rest.inter_eq, Set.inter_empty]
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp hPre
        T_K1_p (T_K1_m ∪ S_mid_1) hCl_Tp (hCl_Tm.union hCl_Sm) hSub_assoc hInter_emp with
        hΔ_p | hΔ_rest
      · exact Or.inr (fun v hv => ⟨hVert_carr v, hΔ_p (hv_pi v hv)⟩)
      · exact absurd (hΔ_rest hw_u_Δ) (Set.disjoint_left.mp hDisj_p_rest hw_u_Tp)
  
  obtain ⟨⟨v_int, hv_int_sdiff, hv_int_int⟩, hDich⟩ := hS1
  constructor
  · have hv_int_notC : v_int ∉ C_ann := (Finset.mem_sdiff.mp hv_int_sdiff).2
    refine ⟨emb_out ⟨v_int, hv_int_notC⟩, ?_, ?_⟩
    · rw [hOff_eq]
      exact Finset.mem_image.mpr ⟨⟨v_int, hv_int_sdiff⟩, Finset.mem_attach _ _, rfl⟩
    · intro f_b hf_b hb_fb
      obtain ⟨f₁, hf₁, hv_f₁⟩ :=
        (hBase.2.2.2.2.2.2.2.2.1 ⟨v_int, hv_int_notC⟩).mp ⟨f_b, hf_b, hb_fb⟩
      exact hv_int_int f₁ hf₁ hv_f₁
  · intro b hb_off hb_bdry
    rw [hOff_eq] at hb_off
    obtain ⟨⟨w, hw_sdiff⟩, _, hb_eq⟩ := Finset.mem_image.mp hb_off
    dsimp only at hb_eq
    have hw : w ∉ C_ann := (Finset.mem_sdiff.mp hw_sdiff).2
    rw [← hb_eq] at hb_bdry ⊢
    have hw_bdry₁ : ∃ f₁ : Finset (Fin K₁.n), K₁.isBdryFace f₁ ∧ w ∈ f₁ :=
      (hBase.2.2.2.2.2.2.2.2.1 ⟨w, hw⟩).mp hb_bdry
    obtain ⟨f_b, f₁_b, u, hf_b, hf₁_b, hu_fb, hv_pi, hSub⟩ :=
      hS2 w hw (hDich w hw_sdiff hw_bdry₁)
    have hPin := hS3 f_b f₁_b u hf_b hf₁_b hu_fb hv_pi
    exact ⟨f_b, hf_b, hPin, hSub⟩


theorem cut2epz_sphere_disjoint_and_star_preservation : ∀ (W₁₁ M₁_ext K₁ : ZHCombMan3)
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
       let π := fc1tpzPi C_ann N₂ ι_surf
       let ι_K' := ι_K₁.comp π
       let vMap := fc1tpzVMap C_ann N₂
       let emb_out := fc1tpzEmbOut C_ann N₂
       let h' := cut2epzH C_ann h_1 c₁ N₂
       let ψ' := ψ_1 ∘ π
       let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
       ∃ ι_sph' : (j : Fin m_sph) → Fin (S_sph j).n → Fin K'.n,
         (∀ (j : Fin m_sph) (s : Fin (S_sph j).n),
           ∃ hs : ι_sph j s ∉ C_ann, ι_sph' j s = emb_out ⟨ι_sph j s, hs⟩) ∧
         (let V_sph_all := Finset.univ.biUnion (fun j : Fin m_sph => Finset.univ.image (ι_sph' j))
          ∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty →
            Disjoint (zhTetFinset t) V_sph_all) ∧
         (∀ j : Fin m_sph,
           let V_j := Finset.univ.image (ι_sph' j)
           IsPBTCComb2Sphere (S_sph j) ∧
           Function.Injective (ι_sph' j) ∧
           Disjoint V_j C'₂ ∧
           (∀ i : Fin (S_sph j).n, ∀ f_b : Finset (Fin K'.n), K'.isBdryFace f_b → ι_sph' j i ∉ f_b) ∧
           (∀ v ∈ V_j, h' v = c₁) ∧
           (∀ t ∈ K'.tets, ¬ (zhTetFinset t ⊆ V_j)) ∧
           (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ V_j →
             (∃ t ∈ K'.tets, e ⊆ zhTetFinset t) →
             ∃ f ∈ (S_sph j).tris, e ⊆ (pbtcTriFinset f).image (ι_sph' j)) ∧
           (∀ g : Finset (Fin K'.n), g.card = 3 → g ⊆ V_j →
             (∃ t ∈ K'.tets, g ⊆ zhTetFinset t) →
             ∃ f ∈ (S_sph j).tris, g = (pbtcTriFinset f).image (ι_sph' j)) ∧
           (∀ f ∈ (S_sph j).tris,
             let g := (pbtcTriFinset f).image (ι_sph' j)
             (∃ t_neg ∈ K'.tets, g ⊆ zhTetFinset t_neg ∧ ∀ w ∈ zhTetFinset t_neg \ g, h' w < c₁) ∧
             (∃ t_pos ∈ K'.tets, g ⊆ zhTetFinset t_pos ∧ ∀ w ∈ zhTetFinset t_pos \ g, c₁ < h' w)) ∧
           (∀ t ∈ K'.tets, (zhTetFinset t ∩ V_j).Nonempty →
             Disjoint (ι_K' '' zhSimplexCarrier K'.n (zhTetFinset t))
               (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) ∧
             ((∀ w ∈ zhTetFinset t \ V_j, h' w < c₁) ∨ (∀ w ∈ zhTetFinset t \ V_j, c₁ < h' w)) ∧
             (∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t),
               ψ' z = QuotientAddGroup.mk (∑ k : Fin K'.n, z k * h' k)))) ∧
         (∀ j₁ j₂ : Fin m_sph, j₁ ≠ j₂ →
           Disjoint (Finset.univ.image (ι_sph' j₁)) (Finset.univ.image (ι_sph' j₂)) ∧
           ∀ t ∈ K'.tets, ¬ ((zhTetFinset t ∩ Finset.univ.image (ι_sph' j₁)).Nonempty ∧
                             (zhTetFinset t ∩ Finset.univ.image (ι_sph' j₂)).Nonempty))) :=
by
  intro W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
    g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
    C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
    N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
    hPrep _hRef _hPatch hCarr hBase
  dsimp only
  let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
  let π := fc1tpzPi C_ann N₂ ι_surf
  let ι_K' := ι_K₁.comp π
  let vMap := fc1tpzVMap C_ann N₂
  let emb_out := fc1tpzEmbOut C_ann N₂
  let h' := cut2epzH C_ann h_1 c₁ N₂
  let ψ' := ψ_1 ∘ π
  let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap

  rcases hPrep with ⟨hProper, _, hCann_comp, hCann_sub, _, _, _, _, _, _, _, _, _,
    hh1_X0, hStar_X0, hTwoSided_X0, _, hIso_C, hSph_1, hSph_disj_1, _⟩
  rcases hProper with ⟨hr2_lo, hr2_r3, _, _, _, hFC1_K1,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨α_safe, hr3_α, _, _, hDisj_α⟩,
    _, _, _, _, _, _, _, _, _, _, _, hNo4_1, hEdgeFull_1, _⟩
  rcases hBase with ⟨_, _, _, _, _, _, _, _, hEmbBdry, _⟩
  have hCarrTet := hCarr.2.2.2
  have hCard4_1 : ∀ t ∈ K₁.tets, (zhTetFinset t).card = 4 := hFC1_K1.2.2.1
  have hr₃_pos : 0 < r₃ := by linarith

  
  have hCompDisj : ∀ A ∈ fc1SurfComps K₁ X₀_1, ∀ B ∈ fc1SurfComps K₁ X₀_1, A ≠ B →
      A ⊆ X₀_1 ∧ Disjoint A B := by
    intro A hA B hB hAB
    let R := fc1SurfAdj (fc1SurfTris K₁ X₀_1)
    have hR_symm : ∀ {u v : Fin K₁.n}, R u v → R v u := by
      rintro u v ⟨f, hf, hu, hv⟩
      exact ⟨f, hf, hv, hu⟩
    have hRT_symm : ∀ {x y : Fin K₁.n}, Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := by
      intro x y h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact Relation.ReflTransGen.head (hR_symm hstep) ih
    rcases Finset.mem_image.mp hA with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨b, _, rfl⟩
    constructor
    · intro w hw
      exact ((@Finset.mem_filter _ _ (Classical.decPred _) X₀_1 w).mp hw).1
    · rw [Finset.disjoint_left]
      intro z hzA hzB
      have haz : Relation.ReflTransGen R a z :=
        ((@Finset.mem_filter _ _ (Classical.decPred _) X₀_1 z).mp hzA).2
      have hbz : Relation.ReflTransGen R b z :=
        ((@Finset.mem_filter _ _ (Classical.decPred _) X₀_1 z).mp hzB).2
      apply hAB
      ext w
      simp only [fc1CompVerts, @Finset.mem_filter _ _ (Classical.decPred _) X₀_1 w]
      constructor
      · rintro ⟨hw, haw⟩
        exact ⟨hw, hbz.trans ((hRT_symm haz).trans haw)⟩
      · rintro ⟨hw, hbw⟩
        exact ⟨hw, haz.trans ((hRT_symm hbz).trans hbw)⟩

  have hBaryIff : ∀ (S : PBTCCombSurf2) (ι : Fin S.n → Fin K₁.n),
      let V₁ := Finset.univ.image ι
      let F₁ := (fc1SurfTris K₁ X₀_1).filter (fun f => decide (f ⊆ V₁))
      Function.Injective ι →
      (∀ f ∈ S.tris, (pbtcTriFinset f).card = 3) →
      pbtcPushLinear ι '' S.carrier = surf2Carrier K₁.n F₁ →
      ∀ g₁ : Finset (Fin K₁.n), g₁ ∈ F₁ ↔ ∃ f ∈ S.tris, g₁ = (pbtcTriFinset f).image ι := by
    intro S ι V₁ F₁ hInj hf3 hCarrEq g₁
    have hF1_card3 : ∀ g ∈ F₁, g.card = 3 := by
      intro g hg
      have hg_tris : g ∈ fc1SurfTris K₁ X₀_1 := (List.mem_filter.mp hg).1
      have hg_pow : g ∈ (X₀_1.powersetCard 3).toList := (List.mem_filter.mp hg_tris).1
      exact (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hg_pow)).2
    constructor
    · intro hg₁
      have hg₁_card : g₁.card = 3 := hF1_card3 g₁ hg₁
      let y : Fin K₁.n → ℝ := fun k => if k ∈ g₁ then (1 / 3 : ℝ) else 0
      have hy_simp : y ∈ simplexCarrier K₁.n g₁ := by
        refine ⟨?_, ?_, ?_⟩
        · intro k; dsimp only [y]; split_ifs <;> norm_num
        · dsimp only [y]
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hg₁_card]
          norm_num
        · intro k hk; dsimp only [y]; exact ite_eq_right_iff.mpr fun h => absurd h hk
      have hy_carr : y ∈ surf2Carrier K₁.n F₁ := ⟨g₁, hg₁, hy_simp⟩
      rw [← hCarrEq] at hy_carr
      rcases hy_carr with ⟨u, ⟨f, hf, hu_simp⟩, huy⟩
      refine ⟨f, hf, ?_⟩
      have hsub : g₁ ⊆ (pbtcTriFinset f).image ι := by
        intro k hk
        have hyk : y k ≠ 0 := by
          dsimp only [y]
          rw [ite_cond_eq_true _ _ (eq_true hk)]
          norm_num
        rw [← huy] at hyk
        have hsum_ne : (∑ i : Fin S.n, u i * (Pi.single (ι i) (1 : ℝ) : Fin K₁.n → ℝ) k) ≠ 0 := by
          simpa [pbtcPushLinear, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hyk
        obtain ⟨i, _, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
        have hui_ne : u i ≠ 0 := left_ne_zero_of_mul hi_ne
        have hpi_ne : (Pi.single (ι i) (1 : ℝ) : Fin K₁.n → ℝ) k ≠ 0 := right_ne_zero_of_mul hi_ne
        have hi_f : i ∈ pbtcTriFinset f := by
          by_contra hni
          exact hui_ne (hu_simp.2.2 i hni)
        have hik : k = ι i := by
          by_contra hne
          rw [Pi.single_eq_of_ne hne] at hpi_ne
          exact hpi_ne rfl
        exact Finset.mem_image.mpr ⟨i, hi_f, hik.symm⟩
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Finset.card_image_of_injective _ hInj, hf3 f hf, hg₁_card]
    · rintro ⟨f, hf, rfl⟩
      have hf_card : (pbtcTriFinset f).card = 3 := hf3 f hf
      let u : Fin S.n → ℝ := fun i => if i ∈ pbtcTriFinset f then (1 / 3 : ℝ) else 0
      have hu_simp : u ∈ zhSimplexCarrier S.n (pbtcTriFinset f) := by
        refine ⟨?_, ?_, ?_⟩
        · intro i; dsimp only [u]; split_ifs <;> norm_num
        · dsimp only [u]
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hf_card]
          norm_num
        · intro i hi; dsimp only [u]; exact ite_eq_right_iff.mpr fun h => absurd h hi
      have hpu_mem : pbtcPushLinear ι u ∈ pbtcPushLinear ι '' S.carrier :=
        ⟨u, ⟨f, hf, hu_simp⟩, rfl⟩
      rw [hCarrEq] at hpu_mem
      rcases hpu_mem with ⟨g₂, hg₂, hg₂_simp⟩
      have hsub : (pbtcTriFinset f).image ι ⊆ g₂ := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨i₀, hi₀, rfl⟩
        have hval : pbtcPushLinear ι u (ι i₀) = 1 / 3 := by
          simp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single i₀]
          · simp only [u, hi₀, ↓reduceIte, Pi.single_eq_same, mul_one]
          · intro i _ hne
            have hne_ι : ι i₀ ≠ ι i := hInj.ne hne.symm
            rw [Pi.single_eq_of_ne hne_ι, mul_zero]
          · intro h_abs
            exact absurd (Finset.mem_univ i₀) h_abs
        by_contra hni
        have hzero : pbtcPushLinear ι u (ι i₀) = 0 := hg₂_simp.2.2 (ι i₀) hni
        linarith
      have hEqSet : (pbtcTriFinset f).image ι = g₂ := by
        refine Finset.eq_of_subset_of_card_le hsub ?_
        rw [hF1_card3 g₂ hg₂, Finset.card_image_of_injective _ hInj, hf_card]
      rwa [hEqSet]

  
  have hInj_emb : Function.Injective emb_out := by
    intro x y hxy
    have h1 : (fc1tpzOutFinset C_ann).equivFin ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩ =
        (fc1tpzOutFinset C_ann).equivFin ⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y.1, y.2⟩⟩ :=
      Fin.castAdd_injective (fc1tpzNOut C_ann) N₂ hxy
    have h2 := (fc1tpzOutFinset C_ann).equivFin.injective h1
    have hval : x.1 = y.1 := congrArg (fun z => z.1) h2
    exact Subtype.ext hval

  have hEmbProps : ∀ x : {w : Fin K₁.n // w ∉ C_ann},
      emb_out x ∉ C'₂ ∧ cut2epzH C_ann h_1 c₁ N₂ (emb_out x) = h_1 x.1 := by
    intro x
    constructor
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨u, _, hu_eq⟩
      have hv1 : (vMap u).val = fc1tpzNOut C_ann + u.val := Fin.val_natAdd (fc1tpzNOut C_ann) u
      have hv2 : (emb_out x).val < fc1tpzNOut C_ann := by
        dsimp only [emb_out, fc1tpzEmbOut, fc1tpzNOut]
        rw [Fin.val_castAdd]
        exact ((fc1tpzOutFinset C_ann).equivFin _).isLt
      rw [hu_eq] at hv1
      omega
    · dsimp only [cut2epzH, emb_out, fc1tpzEmbOut, fc1tpzNOut]
      rw [Fin.addCases_left, Equiv.symm_apply_apply]

  have hPi_emb : ∀ x : {w : Fin K₁.n // w ∉ C_ann},
      π (Pi.single (emb_out x) (1 : ℝ)) = Pi.single x.1 (1 : ℝ) := by
    intro x
    dsimp only [π, fc1tpzPi, emb_out, fc1tpzEmbOut]
    rw [Fintype.linearCombination_apply_single, one_smul]
    dsimp only [fc1tpzVertVec, fc1tpzNOut]
    rw [Fin.addCases_left, Equiv.symm_apply_apply]

  have hMapVOpt : ∀ (v : Fin K₁.n) (hv : v ∉ C_ann),
      fc1tpzMapVOpt C_ann N₂ ι_surf v = some (emb_out ⟨v, hv⟩) := by
    intro v hv
    unfold fc1tpzMapVOpt
    exact dif_neg hv

  have hLen4_list : ∀ {α : Type} (L : List α), L.length = 4 →
      ∃ a₀ a₁ a₂ a₃, L = [a₀, a₁, a₂, a₃] := by
    intro α L hL
    rcases L with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | _⟩⟩⟩⟩ <;>
      try (dsimp only [List.length_cons, List.length_nil] at hL; omega)
    exact ⟨a₀, a₁, a₂, a₃, rfl⟩

  have hFwdLift : ∀ t₁ ∈ K₁.tets, ∀ hDisj : Disjoint (zhTetFinset t₁) C_ann,
      ∃ t' ∈ K'.tets,
        zhTetFinset t' = (zhTetFinset t₁).attach.image
          (fun x => emb_out ⟨x.1, Finset.disjoint_left.mp hDisj x.2⟩) := by
    intro t₁ ht₁ hDisj
    have hCard4 : (zhTetFinset t₁).card = 4 := hCard4_1 t₁ ht₁
    have hNot : ∀ w ∈ zhTetFinset t₁, w ∉ C_ann :=
      fun w hw => Finset.disjoint_left.mp hDisj hw
    have ht0 : t₁.1 ∉ C_ann := hNot t₁.1 (by simp [zhTetFinset])
    have ht1 : t₁.2.1 ∉ C_ann := hNot t₁.2.1 (by simp [zhTetFinset])
    have ht2 : t₁.2.2.1 ∉ C_ann := hNot t₁.2.2.1 (by simp [zhTetFinset])
    have ht3 : t₁.2.2.2 ∉ C_ann := hNot t₁.2.2.2 (by simp [zhTetFinset])
    let t' := (emb_out ⟨t₁.1, ht0⟩, emb_out ⟨t₁.2.1, ht1⟩,
               emb_out ⟨t₁.2.2.1, ht2⟩, emb_out ⟨t₁.2.2.2, ht3⟩)
    refine ⟨t', ?_, ?_⟩
    · have hEmit : cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ = [t'] := by
        letI := Classical.propDecidable
        let f_in : Fin C_ann.card → Bool := fun i =>
          decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁)
        let f_opt : Fin K₁.n → Option {w : Fin K₁.n // w ∉ C_ann} := fun w =>
          if hw : w ∈ zhTetFinset t₁ ∧ w ∉ C_ann then some ⟨w, hw.2⟩ else none
        have hinC_nil : (List.finRange C_ann.card).filter f_in = [] := by
          rw [List.filter_eq_nil_iff]
          intro i _
          dsimp only [f_in]
          rw [decide_eq_true_eq]
          intro hmem
          exact hNot _ hmem (C_ann.equivFin.symm i).2
        have houtC_nodup : ((List.finRange K₁.n).filterMap f_opt).Nodup := by
          refine List.Nodup.filterMap ?_ (List.nodup_finRange K₁.n)
          intro w₁ w₂ b hb₁ hb₂
          dsimp only [f_opt] at hb₁ hb₂
          by_cases h₁ : w₁ ∈ zhTetFinset t₁ ∧ w₁ ∉ C_ann
          · rw [dif_pos h₁] at hb₁
            by_cases h₂ : w₂ ∈ zhTetFinset t₁ ∧ w₂ ∉ C_ann
            · rw [dif_pos h₂] at hb₂
              rw [Option.mem_def, Option.some.injEq] at hb₁ hb₂
              exact (congrArg (fun z => z.1) hb₁).trans (congrArg (fun z => z.1) hb₂).symm
            · rw [dif_neg h₂] at hb₂
              cases hb₂
          · rw [dif_neg h₁] at hb₁
            cases hb₁
        have hmap_nodup : (((List.finRange K₁.n).filterMap f_opt).map Subtype.val).Nodup :=
          houtC_nodup.map Subtype.val_injective
        have hmap_toFinset : (((List.finRange K₁.n).filterMap f_opt).map Subtype.val).toFinset =
            zhTetFinset t₁ := by
          ext w
          simp only [List.mem_toFinset, List.mem_map, List.mem_filterMap, List.mem_finRange, true_and]
          constructor
          · rintro ⟨x, ⟨w', hw'⟩, rfl⟩
            dsimp only [f_opt] at hw'
            by_cases h : w' ∈ zhTetFinset t₁ ∧ w' ∉ C_ann
            · rw [dif_pos h, Option.some.injEq] at hw'
              exact hw' ▸ h.1
            · rw [dif_neg h] at hw'
              cases hw'
          · intro hw
            refine ⟨⟨w, hNot w hw⟩, ⟨w, ?_⟩, rfl⟩
            dsimp only [f_opt]
            exact dif_pos ⟨hw, hNot w hw⟩
        have houtC_len : ((List.finRange K₁.n).filterMap f_opt).length = 4 := by
          have h1 : (((List.finRange K₁.n).filterMap f_opt).map Subtype.val).length =
              ((List.finRange K₁.n).filterMap f_opt).length := List.length_map _
          have h2 : (((List.finRange K₁.n).filterMap f_opt).map Subtype.val).toFinset.card =
              (((List.finRange K₁.n).filterMap f_opt).map Subtype.val).length :=
            List.toFinset_card_of_nodup hmap_nodup
          rw [← h1, ← h2, hmap_toFinset, hCard4]
        obtain ⟨a₀, a₁, a₂, a₃, hout_eq⟩ := hLen4_list _ houtC_len
        unfold cut2epzEmitTet
        dsimp only
        rw [hinC_nil, hout_eq,
          hMapVOpt t₁.1 ht0,
          hMapVOpt t₁.2.1 ht1,
          hMapVOpt t₁.2.2.1 ht2,
          hMapVOpt t₁.2.2.2 ht3]
      dsimp only [K', cut2epzMan]
      refine List.mem_flatMap.mpr ⟨t₁, ht₁, ?_⟩
      rw [hEmit]
      exact List.mem_singleton.mpr rfl
    · dsimp only [K', cut2epzMan]
      ext v
      simp only [t', zhTetFinset, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨t₁.1, Or.inl rfl, rfl⟩
        · exact ⟨t₁.2.1, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨t₁.2.2.1, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
        · exact ⟨t₁.2.2.2, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
      · rintro ⟨w, hw, rfl⟩
        rcases hw with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))

  have hLinSum : ∀ (s₁ : Finset (Fin K₁.n)) (hDisj : Disjoint s₁ C_ann),
      let s' : Finset (Fin (fc1tpzNOut C_ann + N₂)) :=
        s₁.attach.image (fun x => emb_out ⟨x.1, Finset.disjoint_left.mp hDisj x.2⟩)
      ∀ z ∈ zhSimplexCarrier (fc1tpzNOut C_ann + N₂) s',
        (∑ i : Fin K₁.n, (π z) i * h_1 i) =
          (∑ k : Fin (fc1tpzNOut C_ann + N₂), z k * cut2epzH C_ann h_1 c₁ N₂ k) := by
    intro s₁ hDisj s' z hz
    let g : {x // x ∈ s₁} → Fin (fc1tpzNOut C_ann + N₂) :=
      fun x => emb_out ⟨x.1, Finset.disjoint_left.mp hDisj x.2⟩
    have hg_inj : Function.Injective g := by
      intro x y hxy
      have h1 := hInj_emb hxy
      have hval : x.1 = y.1 := congrArg (fun q => q.1) h1
      exact Subtype.ext hval
    have hz_eq : z = ∑ x ∈ s₁.attach, z (g x) • Pi.single (g x) (1 : ℝ) := by
      have hz_s' : z = ∑ k ∈ s', z k • Pi.single k (1 : ℝ) := by
        ext m
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hm : m ∈ s'
        · rw [Finset.sum_eq_single m]
          · simp
          · intro k _ hkm
            rw [Pi.single_eq_of_ne (Ne.symm hkm), mul_zero]
          · intro h_abs
            exact absurd hm h_abs
        · rw [hz.2.2 m hm]
          symm
          refine Finset.sum_eq_zero fun k hk => ?_
          have hkm : m ≠ k := fun heq => hm (heq ▸ hk)
          rw [Pi.single_eq_of_ne hkm, mul_zero]
      conv_lhs => rw [hz_s']
      exact Finset.sum_image (fun x _ y _ hxy => hg_inj hxy)
    have hπz : π z = ∑ x ∈ s₁.attach, z (g x) • Pi.single x.1 (1 : ℝ) := by
      conv_lhs => rw [hz_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_smul, hPi_emb]
    have hlhs : (∑ i : Fin K₁.n, (π z) i * h_1 i) =
        ∑ x ∈ s₁.attach, z (g x) * h_1 x.1 := by
      rw [hπz]
      have h1 : (∑ i : Fin K₁.n, (∑ x ∈ s₁.attach, z (g x) • Pi.single x.1 (1 : ℝ) : Fin K₁.n → ℝ) i * h_1 i) =
          ∑ i : Fin K₁.n, ∑ x ∈ s₁.attach, z (g x) * ((Pi.single x.1 (1 : ℝ) : Fin K₁.n → ℝ) i * h_1 i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum]
      have h2 : (∑ i : Fin K₁.n, (Pi.single x.1 (1 : ℝ) : Fin K₁.n → ℝ) i * h_1 i) = h_1 x.1 := by
        rw [Finset.sum_eq_single x.1]
        · simp
        · intro i _ hne
          rw [Pi.single_eq_of_ne hne, zero_mul]
        · intro h_abs
          exact absurd (Finset.mem_univ x.1) h_abs
      rw [h2]
    have hrhs : (∑ k : Fin (fc1tpzNOut C_ann + N₂), z k * cut2epzH C_ann h_1 c₁ N₂ k) =
        ∑ x ∈ s₁.attach, z (g x) * h_1 x.1 := by
      have hsub : s' ⊆ Finset.univ := Finset.subset_univ s'
      rw [← Finset.sum_subset hsub (fun k _ hk => by rw [hz.2.2 k hk, zero_mul])]
      dsimp only [s']
      rw [Finset.sum_image (fun x _ y _ hxy => hg_inj hxy)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [(hEmbProps ⟨x.1, Finset.disjoint_left.mp hDisj x.2⟩).2]
    rw [hlhs, hrhs]

  
  have hHomSub : wtClosedHomTet r₃ ⊆ wtClosedHomTet α_safe := by
    have hα_pos : 0 < α_safe := lt_trans hr₃_pos hr3_α
    rintro u ⟨v, ⟨hv0, hv1, hv2, hvsum⟩, rfl⟩
    let θ : ℝ := r₃ / α_safe
    have hθ_nonneg : 0 ≤ θ := div_nonneg (le_of_lt hr₃_pos) (le_of_lt hα_pos)
    have hθ_le : θ ≤ 1 := div_le_one_of_le₀ (le_of_lt hr3_α) (le_of_lt hα_pos)
    have h1θ_nonneg : 0 ≤ 1 - θ := sub_nonneg.mpr hθ_le
    have hmul : α_safe * θ = r₃ := mul_div_cancel₀ r₃ (ne_of_gt hα_pos)
    let v' : R3 := (1 - θ) • wtBary3 + θ • v
    have hv'0 : v' 0 = (1 - θ) * (1 / 4) + θ * v 0 := by
      simp [v', wtBary3, BraidClosure.mkR3]
    have hv'1 : v' 1 = (1 - θ) * (1 / 4) + θ * v 1 := by
      simp [v', wtBary3, BraidClosure.mkR3]
    have hv'2 : v' 2 = (1 - θ) * (1 / 4) + θ * v 2 := by
      simp [v', wtBary3, BraidClosure.mkR3]
    refine ⟨v', ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩, ?_⟩
    ext i
    fin_cases i <;>
      (simp [v', wtBary3, BraidClosure.mkR3]; rw [← hmul]; ring)

  have hC2Sep : ∀ t' ∈ K'.tets, (zhTetFinset t' ∩ C'₂).Nonempty →
      ∀ x : {w : Fin K₁.n // w ∉ C_ann}, x.1 ∈ X₀_1 → emb_out x ∉ zhTetFinset t' := by
    intro t' ht' hne_C2 x hx_X0 hx_tet
    obtain ⟨t₁, ht₁, _, hIff_C, hSdiff_eq, _⟩ := hCarrTet t' ht'
    have hne_C1 : (zhTetFinset t₁ ∩ C_ann).Nonempty := hIff_C.mp hne_C2
    have hx_sdiff : emb_out x ∈ zhTetFinset t' \ C'₂ :=
      Finset.mem_sdiff.mpr ⟨hx_tet, (hEmbProps x).1⟩
    rw [hSdiff_eq] at hx_sdiff
    rcases Finset.mem_image.mp hx_sdiff with ⟨y, _, hy_eq⟩
    have hyx : y.1 = x.1 := congrArg (fun z => z.1) (hInj_emb hy_eq)
    have hx_t1 : x.1 ∈ zhTetFinset t₁ := hyx ▸ (Finset.mem_sdiff.mp y.2).1
    have hx_inter : x.1 ∈ zhTetFinset t₁ ∩ X₀_1 := Finset.mem_inter.mpr ⟨hx_t1, hx_X0⟩
    rw [hIso_C t₁ ht₁ hne_C1] at hx_inter
    exact x.2 (Finset.mem_inter.mp hx_inter).2

  have hVj_sub_disj : ∀ j : Fin m_sph,
      Finset.univ.image (ι_sph j) ⊆ X₀_1 ∧ Disjoint (Finset.univ.image (ι_sph j)) C_ann := by
    intro j
    have hErase := (hSph_1 j).2.2.1
    exact hCompDisj (Finset.univ.image (ι_sph j)) (Finset.mem_of_mem_erase hErase)
      C_ann hCann_comp (Finset.ne_of_mem_erase hErase)

  have hs : ∀ (j : Fin m_sph) (s : Fin (S_sph j).n), ι_sph j s ∉ C_ann := by
    intro j s
    exact Finset.disjoint_left.mp (hVj_sub_disj j).2 (Finset.mem_image_of_mem _ (Finset.mem_univ s))

  let ι_sph' : (j : Fin m_sph) → Fin (S_sph j).n → Fin K'.n :=
    fun j s => emb_out ⟨ι_sph j s, hs j s⟩

  have hInj_sph' : ∀ j : Fin m_sph, Function.Injective (ι_sph' j) := by
    intro j a b hab
    have h1 : ι_sph j a = ι_sph j b := congrArg (fun z => z.1) (hInj_emb hab)
    exact (hSph_1 j).2.1 h1

  have hBackVj : ∀ (j : Fin m_sph) (t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
      t' ∈ K'.tets →
      (zhTetFinset t' ∩ Finset.univ.image (ι_sph' j)).Nonempty →
      ∃ t₁ ∈ K₁.tets, ∃ hDisj_t₁ : Disjoint (zhTetFinset t₁) C_ann,
        (zhTetFinset t₁ ∩ Finset.univ.image (ι_sph j)).Nonempty ∧
        zhTetFinset t' = (zhTetFinset t₁).attach.image
          (fun x => emb_out ⟨x.1, Finset.disjoint_left.mp hDisj_t₁ x.2⟩) ∧
        π '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
          zhSimplexCarrier K₁.n (zhTetFinset t₁) := by
    intro j t' ht' hne'
    rcases hne' with ⟨v', hv'_inter⟩
    have hv'_tet : v' ∈ zhTetFinset t' := (Finset.mem_inter.mp hv'_inter).1
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hv'_inter).2 with ⟨s₀, _, rfl⟩
    have hs₀_X0 : ι_sph j s₀ ∈ X₀_1 :=
      (hVj_sub_disj j).1 (Finset.mem_image_of_mem _ (Finset.mem_univ s₀))
    have hNotC2 : ¬ (zhTetFinset t' ∩ C'₂).Nonempty :=
      fun hne_C2 => hC2Sep t' ht' hne_C2 ⟨ι_sph j s₀, hs j s₀⟩ hs₀_X0 hv'_tet
    have hDisj_t' : Disjoint (zhTetFinset t') C'₂ :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hNotC2)
    obtain ⟨t₁, ht₁, _, hIff_C, hSdiff_eq, hPi_sub⟩ := hCarrTet t' ht'
    have hNotC1 : ¬ (zhTetFinset t₁ ∩ C_ann).Nonempty :=
      fun hne_C1 => hNotC2 (hIff_C.mpr hne_C1)
    have hDisj_t₁ : Disjoint (zhTetFinset t₁) C_ann :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hNotC1)
    have ht'_eq : zhTetFinset t' = (zhTetFinset t₁).attach.image
        (fun x => emb_out ⟨x.1, Finset.disjoint_left.mp hDisj_t₁ x.2⟩) := by
      rw [← Finset.sdiff_eq_self_of_disjoint hDisj_t', hSdiff_eq]
      ext u
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_sdiff]
      constructor
      · rintro ⟨w, ⟨hw, _⟩, rfl⟩
        exact ⟨w, hw, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, ⟨hw, Finset.disjoint_left.mp hDisj_t₁ hw⟩, rfl⟩
    have hs₀_t1 : ι_sph j s₀ ∈ zhTetFinset t₁ := by
      have hmem : emb_out ⟨ι_sph j s₀, hs j s₀⟩ ∈ (zhTetFinset t₁).attach.image
          (fun x => emb_out ⟨x.1, Finset.disjoint_left.mp hDisj_t₁ x.2⟩) := by
        rwa [← ht'_eq]
      rcases Finset.mem_image.mp hmem with ⟨x, _, hx_eq⟩
      have hx_val : x.1 = ι_sph j s₀ := congrArg (fun z => z.1) (hInj_emb hx_eq)
      exact hx_val ▸ x.2
    refine ⟨t₁, ht₁, hDisj_t₁, ⟨ι_sph j s₀, Finset.mem_inter.mpr
      ⟨hs₀_t1, Finset.mem_image_of_mem _ (Finset.mem_univ s₀)⟩⟩, ht'_eq, hPi_sub⟩

  
  refine ⟨ι_sph', ?_, ?_, ?_, ?_⟩
  · 
    intro j s
    exact ⟨hs j s, rfl⟩
  · 
    intro t ht hne_C2
    rw [Finset.disjoint_left]
    intro v hv_tet hv_all
    rcases Finset.mem_biUnion.mp hv_all with ⟨j, _, hv_j⟩
    rcases Finset.mem_image.mp hv_j with ⟨s, _, rfl⟩
    have hs_X0 : ι_sph j s ∈ X₀_1 :=
      (hVj_sub_disj j).1 (Finset.mem_image_of_mem _ (Finset.mem_univ s))
    exact hC2Sep t ht hne_C2 ⟨ι_sph j s, hs j s⟩ hs_X0 hv_tet
  · 
    intro j
    let V_j := Finset.univ.image (ι_sph' j)
    let V1_j := Finset.univ.image (ι_sph j)
    have hTriIff_j := hBaryIff (S_sph j) (ι_sph j) (hSph_1 j).2.1
      (hSph_1 j).1.1.2.2.1 (hSph_1 j).2.2.2.2.2
    refine ⟨(hSph_1 j).1, hInj_sph' j, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · 
      rw [Finset.disjoint_left]
      intro v hv hv_C2
      rcases Finset.mem_image.mp hv with ⟨s, _, rfl⟩
      exact (hEmbProps ⟨ι_sph j s, hs j s⟩).1 hv_C2
    · 
      intro i f_b hf_b hmem
      obtain ⟨f₁, hf₁, hi_f₁⟩ := (hEmbBdry ⟨ι_sph j i, hs j i⟩).mp ⟨f_b, hf_b, hmem⟩
      exact (hSph_1 j).2.2.2.2.1 i f₁ hf₁ hi_f₁
    · 
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨s, _, rfl⟩
      change cut2epzH C_ann h_1 c₁ N₂ (emb_out ⟨ι_sph j s, hs j s⟩) = c₁
      rw [(hEmbProps ⟨ι_sph j s, hs j s⟩).2]
      exact hh1_X0 (ι_sph j s) ((hVj_sub_disj j).1 (Finset.mem_image_of_mem _ (Finset.mem_univ s)))
    · 
      intro t ht hsub
      have ht1_mem : t.1 ∈ zhTetFinset t := by simp [zhTetFinset]
      have hne : (zhTetFinset t ∩ V_j).Nonempty := ⟨t.1, Finset.mem_inter.mpr ⟨ht1_mem, hsub ht1_mem⟩⟩
      obtain ⟨t₁, ht₁, hDisj_t₁, _, ht_eq, _⟩ := hBackVj j t ht hne
      apply hNo4_1 t₁ ht₁
      intro w hw
      have hw' : emb_out ⟨w, Finset.disjoint_left.mp hDisj_t₁ hw⟩ ∈ V_j := by
        apply hsub
        rw [ht_eq]
        exact Finset.mem_image.mpr ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩
      rcases Finset.mem_image.mp hw' with ⟨s, _, hs_eq⟩
      have hw_eq : ι_sph j s = w := congrArg (fun z => z.1) (hInj_emb hs_eq)
      exact hw_eq ▸ (hVj_sub_disj j).1 (Finset.mem_image_of_mem _ (Finset.mem_univ s))
    · 
      rintro e he_card2 he_sub ⟨t, ht, he_tet⟩
      have he_pos : 0 < e.card := by omega
      rcases Finset.card_pos.mp he_pos with ⟨v₀, hv₀⟩
      have hne : (zhTetFinset t ∩ V_j).Nonempty :=
        ⟨v₀, Finset.mem_inter.mpr ⟨he_tet hv₀, he_sub hv₀⟩⟩
      obtain ⟨t₁, ht₁, hDisj_t₁, _, ht_eq, _⟩ := hBackVj j t ht hne
      let A : Finset (Fin (S_sph j).n) := Finset.univ.filter (fun i => ι_sph' j i ∈ e)
      have hA_img : A.image (ι_sph' j) = e := by
        ext v
        simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, hi, h⟩ => h ▸ hi,
          fun hv => let ⟨i, _, hi⟩ := Finset.mem_image.mp (he_sub hv); ⟨i, hi ▸ hv, hi⟩⟩
      have hA_card : A.card = 2 := by
        rw [← Finset.card_image_of_injective A (hInj_sph' j), hA_img, he_card2]
      let e₁ : Finset (Fin K₁.n) := A.image (ι_sph j)
      have he₁_card : e₁.card = 2 := by
        rw [Finset.card_image_of_injective A (hSph_1 j).2.1, hA_card]
      have he₁_V1 : e₁ ⊆ V1_j :=
        fun w hw => let ⟨i, _, hi⟩ := Finset.mem_image.mp hw; hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have he₁_X0 : e₁ ⊆ X₀_1 := fun w hw => (hVj_sub_disj j).1 (he₁_V1 hw)
      have he₁_tet : e₁ ⊆ zhTetFinset t₁ := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨i, hiA, rfl⟩
        have hi_e : ι_sph' j i ∈ zhTetFinset t := he_tet (Finset.mem_filter.mp hiA).2
        rw [ht_eq] at hi_e
        rcases Finset.mem_image.mp hi_e with ⟨x, _, hx_eq⟩
        have hx_val : x.1 = ι_sph j i := congrArg (fun z => z.1) (hInj_emb hx_eq)
        exact hx_val ▸ x.2
      have he₁_edge : e₁ ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀_1) :=
        hEdgeFull_1 e₁ he₁_card he₁_X0 ⟨t₁, ht₁, he₁_tet⟩
      rcases (Finset.mem_filter.mp he₁_edge).2.2 with ⟨g₁, hg₁_tris, he₁_g₁⟩
      have hg₁_X0 : g₁ ⊆ X₀_1 :=
        (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hg₁_tris).1)).1
      have hg₁_tet_ex : ∃ t_g ∈ K₁.tets, g₁ ⊆ zhTetFinset t_g := by
        have hd := (List.mem_filter.mp hg₁_tris).2
        simpa only [decide_eq_true_eq] using hd
      rcases hg₁_tet_ex with ⟨t_g, ht_g, hg₁_tg⟩
      have he₁_ne : e₁.Nonempty := Finset.card_pos.mp (by omega)
      rcases he₁_ne with ⟨w₀, hw₀⟩
      have htg_ne : (zhTetFinset t_g ∩ V1_j).Nonempty :=
        ⟨w₀, Finset.mem_inter.mpr ⟨hg₁_tg (he₁_g₁ hw₀), he₁_V1 hw₀⟩⟩
      have hg₁_V1 : g₁ ⊆ V1_j := by
        intro w hw
        have hw_inter : w ∈ zhTetFinset t_g ∩ X₀_1 := Finset.mem_inter.mpr ⟨hg₁_tg hw, hg₁_X0 hw⟩
        rw [(hSph_1 j).2.2.2.1 t_g ht_g htg_ne] at hw_inter
        exact (Finset.mem_inter.mp hw_inter).2
      have hg₁_F1 : g₁ ∈ (fc1SurfTris K₁ X₀_1).filter (fun f => decide (f ⊆ V1_j)) :=
        List.mem_filter.mpr ⟨hg₁_tris, decide_eq_true hg₁_V1⟩
      obtain ⟨f, hf, hg₁_eq⟩ := (hTriIff_j g₁).mp hg₁_F1
      refine ⟨f, hf, ?_⟩
      rw [← hA_img]
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, hiA, rfl⟩
      have hi_g₁ : ι_sph j i ∈ (pbtcTriFinset f).image (ι_sph j) :=
        hg₁_eq ▸ he₁_g₁ (Finset.mem_image_of_mem _ hiA)
      rcases Finset.mem_image.mp hi_g₁ with ⟨s, hs_f, hs_eq⟩
      have hsi : s = i := (hSph_1 j).2.1 hs_eq
      exact Finset.mem_image.mpr ⟨i, hsi ▸ hs_f, rfl⟩
    · 
      rintro g hg_card3 hg_sub ⟨t, ht, hg_tet⟩
      have hg_pos : 0 < g.card := by omega
      rcases Finset.card_pos.mp hg_pos with ⟨v₀, hv₀⟩
      have hne : (zhTetFinset t ∩ V_j).Nonempty :=
        ⟨v₀, Finset.mem_inter.mpr ⟨hg_tet hv₀, hg_sub hv₀⟩⟩
      obtain ⟨t₁, ht₁, _, _, ht_eq, _⟩ := hBackVj j t ht hne
      let A : Finset (Fin (S_sph j).n) := Finset.univ.filter (fun i => ι_sph' j i ∈ g)
      have hA_img : A.image (ι_sph' j) = g := by
        ext v
        simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, hi, h⟩ => h ▸ hi,
          fun hv => let ⟨i, _, hi⟩ := Finset.mem_image.mp (hg_sub hv); ⟨i, hi ▸ hv, hi⟩⟩
      have hA_card : A.card = 3 := by
        rw [← Finset.card_image_of_injective A (hInj_sph' j), hA_img, hg_card3]
      let g₁ : Finset (Fin K₁.n) := A.image (ι_sph j)
      have hg₁_card : g₁.card = 3 := by
        rw [Finset.card_image_of_injective A (hSph_1 j).2.1, hA_card]
      have hg₁_V1 : g₁ ⊆ V1_j :=
        fun w hw => let ⟨i, _, hi⟩ := Finset.mem_image.mp hw; hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have hg₁_X0 : g₁ ⊆ X₀_1 := fun w hw => (hVj_sub_disj j).1 (hg₁_V1 hw)
      have hg₁_tet : g₁ ⊆ zhTetFinset t₁ := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨i, hiA, rfl⟩
        have hi_g : ι_sph' j i ∈ zhTetFinset t := hg_tet (Finset.mem_filter.mp hiA).2
        rw [ht_eq] at hi_g
        rcases Finset.mem_image.mp hi_g with ⟨x, _, hx_eq⟩
        have hx_val : x.1 = ι_sph j i := congrArg (fun z => z.1) (hInj_emb hx_eq)
        exact hx_val ▸ x.2
      have hg₁_tris : g₁ ∈ fc1SurfTris K₁ X₀_1 := by
        refine List.mem_filter.mpr ⟨Finset.mem_toList.mpr
          (Finset.mem_powersetCard.mpr ⟨hg₁_X0, hg₁_card⟩), ?_⟩
        exact decide_eq_true ⟨t₁, ht₁, hg₁_tet⟩
      have hg₁_F1 : g₁ ∈ (fc1SurfTris K₁ X₀_1).filter (fun f => decide (f ⊆ V1_j)) :=
        List.mem_filter.mpr ⟨hg₁_tris, decide_eq_true hg₁_V1⟩
      obtain ⟨f, hf, hg₁_eq⟩ := (hTriIff_j g₁).mp hg₁_F1
      refine ⟨f, hf, ?_⟩
      have hsub_f : g ⊆ (pbtcTriFinset f).image (ι_sph' j) := by
        rw [← hA_img]
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, hiA, rfl⟩
        have hi_g₁ : ι_sph j i ∈ (pbtcTriFinset f).image (ι_sph j) :=
          hg₁_eq ▸ Finset.mem_image_of_mem _ hiA
        rcases Finset.mem_image.mp hi_g₁ with ⟨s, hs_f, hs_eq⟩
        have hsi : s = i := (hSph_1 j).2.1 hs_eq
        exact Finset.mem_image.mpr ⟨i, hsi ▸ hs_f, rfl⟩
      refine Finset.eq_of_subset_of_card_le hsub_f ?_
      rw [hg_card3, Finset.card_image_of_injective _ (hInj_sph' j), (hSph_1 j).1.1.2.2.1 f hf]
    · 
      intro f hf
      let g := (pbtcTriFinset f).image (ι_sph' j)
      let g₁ := (pbtcTriFinset f).image (ι_sph j)
      have hg₁_F1 : g₁ ∈ (fc1SurfTris K₁ X₀_1).filter (fun q => decide (q ⊆ V1_j)) :=
        (hTriIff_j g₁).mpr ⟨f, hf, rfl⟩
      have hg₁_tris : g₁ ∈ fc1SurfTris K₁ X₀_1 := (List.mem_filter.mp hg₁_F1).1
      have hg₁_card : g₁.card = 3 := by
        rw [Finset.card_image_of_injective _ (hSph_1 j).2.1, (hSph_1 j).1.1.2.2.1 f hf]
      have hg₁_ne : g₁.Nonempty := Finset.card_pos.mp (by omega)
      have hg₁_V1 : g₁ ⊆ V1_j :=
        fun w hw => let ⟨s, _, hs_eq⟩ := Finset.mem_image.mp hw; hs_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s)
      obtain ⟨_, ⟨t1_neg, ht1_neg, hg₁_neg, hlt_neg⟩, ⟨t1_pos, ht1_pos, hg₁_pos, hgt_pos⟩⟩ :=
        hTwoSided_X0 g₁ hg₁_tris
      have hDisj_of_sub : ∀ t₁ ∈ K₁.tets, g₁ ⊆ zhTetFinset t₁ → Disjoint (zhTetFinset t₁) C_ann := by
        intro t₁ ht₁ hsub_t₁
        rcases hg₁_ne with ⟨w₀, hw₀⟩
        have hne_V1 : (zhTetFinset t₁ ∩ V1_j).Nonempty :=
          ⟨w₀, Finset.mem_inter.mpr ⟨hsub_t₁ hw₀, hg₁_V1 hw₀⟩⟩
        rw [Finset.disjoint_left]
        intro w hw_t₁ hw_C
        have hw_inter : w ∈ zhTetFinset t₁ ∩ X₀_1 :=
          Finset.mem_inter.mpr ⟨hw_t₁, hCann_sub hw_C⟩
        rw [(hSph_1 j).2.2.2.1 t₁ ht₁ hne_V1] at hw_inter
        exact Finset.disjoint_left.mp (hVj_sub_disj j).2 (Finset.mem_inter.mp hw_inter).2 hw_C
      constructor
      · have hDisj_neg := hDisj_of_sub t1_neg ht1_neg hg₁_neg
        obtain ⟨t_neg, ht_neg, ht_neg_eq⟩ := hFwdLift t1_neg ht1_neg hDisj_neg
        refine ⟨t_neg, ht_neg, ?_, ?_⟩
        · intro v hv
          rcases Finset.mem_image.mp hv with ⟨s, hs_f, rfl⟩
          have hs_t1 : ι_sph j s ∈ zhTetFinset t1_neg :=
            hg₁_neg (Finset.mem_image_of_mem _ hs_f)
          rw [ht_neg_eq]
          exact Finset.mem_image.mpr ⟨⟨ι_sph j s, hs_t1⟩, Finset.mem_attach _ _, rfl⟩
        · intro w' hw'_sdiff
          have hw'_tet : w' ∈ zhTetFinset t_neg := (Finset.mem_sdiff.mp hw'_sdiff).1
          have hw'_notg : w' ∉ g := (Finset.mem_sdiff.mp hw'_sdiff).2
          rw [ht_neg_eq] at hw'_tet
          rcases Finset.mem_image.mp hw'_tet with ⟨x, _, h_eq⟩
          have hx_notg₁ : x.1 ∉ g₁ := by
            intro hx_g₁
            rcases Finset.mem_image.mp hx_g₁ with ⟨s, hs_f, hs_eq⟩
            apply hw'_notg
            rw [← h_eq]
            refine Finset.mem_image.mpr ⟨s, hs_f, ?_⟩
            dsimp only [ι_sph']
            congr 1
            exact Subtype.ext hs_eq
          change cut2epzH C_ann h_1 c₁ N₂ w' < c₁
          rw [← h_eq, (hEmbProps ⟨x.1, Finset.disjoint_left.mp hDisj_neg x.2⟩).2]
          exact hlt_neg x.1 (Finset.mem_sdiff.mpr ⟨x.2, hx_notg₁⟩)
      · have hDisj_pos := hDisj_of_sub t1_pos ht1_pos hg₁_pos
        obtain ⟨t_pos, ht_pos, ht_pos_eq⟩ := hFwdLift t1_pos ht1_pos hDisj_pos
        refine ⟨t_pos, ht_pos, ?_, ?_⟩
        · intro v hv
          rcases Finset.mem_image.mp hv with ⟨s, hs_f, rfl⟩
          have hs_t1 : ι_sph j s ∈ zhTetFinset t1_pos :=
            hg₁_pos (Finset.mem_image_of_mem _ hs_f)
          rw [ht_pos_eq]
          exact Finset.mem_image.mpr ⟨⟨ι_sph j s, hs_t1⟩, Finset.mem_attach _ _, rfl⟩
        · intro w' hw'_sdiff
          have hw'_tet : w' ∈ zhTetFinset t_pos := (Finset.mem_sdiff.mp hw'_sdiff).1
          have hw'_notg : w' ∉ g := (Finset.mem_sdiff.mp hw'_sdiff).2
          rw [ht_pos_eq] at hw'_tet
          rcases Finset.mem_image.mp hw'_tet with ⟨x, _, h_eq⟩
          have hx_notg₁ : x.1 ∉ g₁ := by
            intro hx_g₁
            rcases Finset.mem_image.mp hx_g₁ with ⟨s, hs_f, hs_eq⟩
            apply hw'_notg
            rw [← h_eq]
            refine Finset.mem_image.mpr ⟨s, hs_f, ?_⟩
            dsimp only [ι_sph']
            congr 1
            exact Subtype.ext hs_eq
          change c₁ < cut2epzH C_ann h_1 c₁ N₂ w'
          rw [← h_eq, (hEmbProps ⟨x.1, Finset.disjoint_left.mp hDisj_pos x.2⟩).2]
          exact hgt_pos x.1 (Finset.mem_sdiff.mpr ⟨x.2, hx_notg₁⟩)
    · 
      intro t ht hne
      obtain ⟨t₁, ht₁, hDisj_t₁, hne_V1, ht_eq, hPi_sub⟩ := hBackVj j t ht hne
      have hne_X0 : (zhTetFinset t₁ ∩ X₀_1).Nonempty := by
        rcases hne_V1 with ⟨w₀, hw₀⟩
        exact ⟨w₀, Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hw₀).1, (hVj_sub_disj j).1 (Finset.mem_inter.mp hw₀).2⟩⟩
      refine ⟨?_, ?_, ?_⟩
      · 
        have hSubL : (ι_K₁.comp π) '' zhSimplexCarrier K'.n (zhTetFinset t) ⊆
            ι_K₁ '' zhSimplexCarrier K₁.n (zhTetFinset t₁) := by
          rintro y ⟨w, hw, rfl⟩
          exact ⟨π w, hPi_sub ⟨w, hw, rfl⟩, rfl⟩
        have hSubR : zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃ ⊆
            zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_safe :=
          Set.image_mono hHomSub
        exact Disjoint.mono hSubL hSubR (hDisj_α t₁ ht₁ hne_X0)
      · 
        have hMem_sdiff : ∀ w' ∈ zhTetFinset t \ V_j,
            ∃ x : {w : Fin K₁.n // w ∉ C_ann}, w' = emb_out x ∧ x.1 ∈ zhTetFinset t₁ \ X₀_1 := by
          intro w' hw'
          have hw'_tet : w' ∈ zhTetFinset t := (Finset.mem_sdiff.mp hw').1
          have hw'_notV : w' ∉ V_j := (Finset.mem_sdiff.mp hw').2
          rw [ht_eq] at hw'_tet
          rcases Finset.mem_image.mp hw'_tet with ⟨x, _, rfl⟩
          refine ⟨⟨x.1, Finset.disjoint_left.mp hDisj_t₁ x.2⟩, rfl, ?_⟩
          refine Finset.mem_sdiff.mpr ⟨x.2, ?_⟩
          intro hx_X0
          have hx_inter : x.1 ∈ zhTetFinset t₁ ∩ X₀_1 := Finset.mem_inter.mpr ⟨x.2, hx_X0⟩
          rw [(hSph_1 j).2.2.2.1 t₁ ht₁ hne_V1] at hx_inter
          rcases Finset.mem_image.mp (Finset.mem_inter.mp hx_inter).2 with ⟨s, _, hs_eq⟩
          apply hw'_notV
          refine Finset.mem_image.mpr ⟨s, Finset.mem_univ s, ?_⟩
          dsimp only [ι_sph']
          congr 1
          exact Subtype.ext hs_eq
        rcases (hStar_X0 t₁ ht₁ hne_X0).2.2 with hAllNeg | hAllPos
        · left
          intro w' hw'
          obtain ⟨x, rfl, hx_sdiff⟩ := hMem_sdiff w' hw'
          rw [(hEmbProps x).2]
          exact hAllNeg x.1 hx_sdiff
        · right
          intro w' hw'
          obtain ⟨x, rfl, hx_sdiff⟩ := hMem_sdiff w' hw'
          rw [(hEmbProps x).2]
          exact hAllPos x.1 hx_sdiff
      · 
        intro z hz
        have hπz_mem : π z ∈ zhSimplexCarrier K₁.n (zhTetFinset t₁) :=
          hPi_sub (Set.mem_image_of_mem π hz)
        have hψ1 := (hStar_X0 t₁ ht₁ hne_X0).2.1 (π z) hπz_mem
        dsimp only [K', cut2epzMan] at t hz ht_eq ⊢
        have hz' : z ∈ zhSimplexCarrier (fc1tpzNOut C_ann + N₂)
            ((zhTetFinset t₁).attach.image (fun x => emb_out ⟨x.1, Finset.disjoint_left.mp hDisj_t₁ x.2⟩)) := by
          rwa [← ht_eq]
        change ψ_1 (π z) = QuotientAddGroup.mk
          (∑ k : Fin (fc1tpzNOut C_ann + N₂), z k * cut2epzH C_ann h_1 c₁ N₂ k)
        rw [hψ1, hLinSum (zhTetFinset t₁) hDisj_t₁ z hz']
  · 
    intro j₁ j₂ hj
    constructor
    · rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      rcases Finset.mem_image.mp hv₁ with ⟨s₁, _, rfl⟩
      rcases Finset.mem_image.mp hv₂ with ⟨s₂, _, hs_eq⟩
      have h12 : ι_sph j₁ s₁ = ι_sph j₂ s₂ :=
        congrArg (fun z => z.1) (hInj_emb hs_eq.symm)
      exact Finset.disjoint_left.mp (hSph_disj_1 j₁ j₂ hj).1
        (Finset.mem_image_of_mem _ (Finset.mem_univ s₁))
        (h12 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s₂))
    · rintro t ht ⟨hne₁, hne₂⟩
      obtain ⟨t₁, ht₁, _, hne1_t₁, ht_eq, _⟩ := hBackVj j₁ t ht hne₁
      rcases hne₂ with ⟨v₂, hv₂_inter⟩
      have hv₂_tet : v₂ ∈ zhTetFinset t := (Finset.mem_inter.mp hv₂_inter).1
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hv₂_inter).2 with ⟨s₂, _, rfl⟩
      rw [ht_eq] at hv₂_tet
      rcases Finset.mem_image.mp hv₂_tet with ⟨x, _, hx_eq⟩
      have hx_val : x.1 = ι_sph j₂ s₂ := congrArg (fun z => z.1) (hInj_emb hx_eq)
      have hne2_t₁ : (zhTetFinset t₁ ∩ Finset.univ.image (ι_sph j₂)).Nonempty :=
        ⟨ι_sph j₂ s₂, Finset.mem_inter.mpr
          ⟨hx_val ▸ x.2, Finset.mem_image_of_mem _ (Finset.mem_univ s₂)⟩⟩
      exact (hSph_disj_1 j₁ j₂ hj).2 t₁ ht₁ ⟨hne1_t₁, hne2_t₁⟩


theorem cut2epz_bdry_flanking_and_sd_rel_flag_invariants : ∀ (W₁₁ M₁_ext K₁ : ZHCombMan3)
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
       let π := fc1tpzPi C_ann N₂ ι_surf
       let ι_K' := ι_K₁.comp π
       let vMap := fc1tpzVMap C_ann N₂
       let emb_out := fc1tpzEmbOut C_ann N₂
       let h' := cut2epzH C_ann h_1 c₁ N₂
       let ψ' := ψ_1 ∘ π
       let y₂' := y₂_1 ∘ π
       let T_K'_m := K'.carrier ∩ π ⁻¹' T_K1_m
       let T_K'_p := K'.carrier ∩ π ⁻¹' T_K1_p
       let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
       ∃ ι_sph' : (j : Fin m_sph) → Fin (S_sph j).n → Fin K'.n,
         (∀ (j : Fin m_sph) (s : Fin (S_sph j).n),
           ∃ hs : ι_sph j s ∉ C_ann, ι_sph' j s = emb_out ⟨ι_sph j s, hs⟩) ∧
         (∀ d ∈ cut2eCycleDirEdges cyc₂_m,
           ∃ f_neg f_pos : Finset (Fin K'.n),
             K'.isBdryFace f_neg ∧ K'.isBdryFace f_pos ∧
             zhSimplexCarrier K'.n f_neg ⊆ T_K'_m ∧ zhSimplexCarrier K'.n f_pos ⊆ T_K'_m ∧
             ({vMap d.1, vMap d.2} : Finset (Fin K'.n)) ⊆ f_neg ∧
             ({vMap d.1, vMap d.2} : Finset (Fin K'.n)) ⊆ f_pos ∧
             (∀ b ∈ f_neg \ C'₂, h' b < c₁) ∧ (∀ b ∈ f_pos \ C'₂, c₁ < h' b)) ∧
         (∀ d ∈ cut2eCycleDirEdges cyc₂_p,
           ∃ f_neg f_pos : Finset (Fin K'.n),
             K'.isBdryFace f_neg ∧ K'.isBdryFace f_pos ∧
             zhSimplexCarrier K'.n f_neg ⊆ T_K'_p ∧ zhSimplexCarrier K'.n f_pos ⊆ T_K'_p ∧
             ({vMap d.1, vMap d.2} : Finset (Fin K'.n)) ⊆ f_neg ∧
             ({vMap d.1, vMap d.2} : Finset (Fin K'.n)) ⊆ f_pos ∧
             (∀ b ∈ f_neg \ C'₂, h' b < c₁) ∧ (∀ b ∈ f_pos \ C'₂, c₁ < h' b)) ∧
         (∀ u : Fin N₂,
           (u ∈ cyc₂_m ↔ Pi.single (vMap u) (1 : ℝ) ∈ T_K'_m) ∧
           (u ∈ cyc₂_p ↔ Pi.single (vMap u) (1 : ℝ) ∈ T_K'_p) ∧
           (u ∉ cyc₂_m → u ∉ cyc₂_p → ∀ f_b : Finset (Fin K'.n), K'.isBdryFace f_b → vMap u ∉ f_b) ∧
           ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
             y₂' (Pi.single (vMap u) (1 : ℝ)) = QuotientAddGroup.mk (s₂ * (pFund u).2))) ∧
         (∀ t ∈ K'.tets, ¬ (zhTetFinset t ⊆ C'₂)) ∧
         (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ C'₂ →
           (∃ t ∈ K'.tets, e ⊆ zhTetFinset t) →
           ∃ τ ∈ tris₂, e ⊆ {vMap τ.1, vMap τ.2.1, vMap τ.2.2}) ∧
         (∀ f : Finset (Fin K'.n), f.card = 3 → f ⊆ C'₂ →
           (∃ t ∈ K'.tets, f ⊆ zhTetFinset t) →
           ∃ τ ∈ tris₂, f = {vMap τ.1, vMap τ.2.1, vMap τ.2.2}) ∧
         (∀ τ ∈ tris₂,
           let f := ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n))
           (∃ t_neg ∈ K'.tets, f ⊆ zhTetFinset t_neg ∧ ∀ b ∈ zhTetFinset t_neg \ f, h' b < c₁) ∧
           (∃ t_pos ∈ K'.tets, f ⊆ zhTetFinset t_pos ∧ ∀ b ∈ zhTetFinset t_pos \ f, c₁ < h' b)) ∧
         (∀ u ∈ C'₂, h' u = c₁) ∧
         (let V_sph_all := Finset.univ.biUnion (fun j : Fin m_sph => Finset.univ.image (ι_sph' j))
          ∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty →
            Disjoint (zhTetFinset t) V_sph_all ∧
            Disjoint (ι_K' '' zhSimplexCarrier K'.n (zhTetFinset t))
              (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) ∧
            (∀ v ∈ zhTetFinset t, |h' v - c₁| < 1 / 8 ∧ (h' v = c₁ ↔ v ∈ C'₂)) ∧
            (∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset t),
              ψ' w = QuotientAddGroup.mk (∑ i : Fin K'.n, w i * h' i)) ∧
            ((∀ b ∈ zhTetFinset t \ C'₂, h' b < c₁) ∨
             (∀ b ∈ zhTetFinset t \ C'₂, c₁ < h' b)) ∧
            (∃ b_int ∈ zhTetFinset t \ C'₂, ∀ f_b : Finset (Fin K'.n), K'.isBdryFace f_b → b_int ∉ f_b) ∧
            (∀ b ∈ zhTetFinset t \ C'₂, (∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧ b ∈ f_b) →
              ∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧
                ((f_b : Set (Fin K'.n)) ⊆ {v : Fin K'.n | Pi.single v (1 : ℝ) ∈ T_K'_m} ∨
                 (f_b : Set (Fin K'.n)) ⊆ {v : Fin K'.n | Pi.single v (1 : ℝ) ∈ T_K'_p}) ∧
                (zhTetFinset t ∩ C'₂) ∪ {b} ⊆ f_b)) ∧
         (∀ j : Fin m_sph,
           let V_j := Finset.univ.image (ι_sph' j)
           IsPBTCComb2Sphere (S_sph j) ∧
           Function.Injective (ι_sph' j) ∧
           Disjoint V_j C'₂ ∧
           (∀ i : Fin (S_sph j).n, ∀ f_b : Finset (Fin K'.n), K'.isBdryFace f_b → ι_sph' j i ∉ f_b) ∧
           (∀ v ∈ V_j, h' v = c₁) ∧
           (∀ t ∈ K'.tets, ¬ (zhTetFinset t ⊆ V_j)) ∧
           (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ V_j →
             (∃ t ∈ K'.tets, e ⊆ zhTetFinset t) →
             ∃ f ∈ (S_sph j).tris, e ⊆ (pbtcTriFinset f).image (ι_sph' j)) ∧
           (∀ g : Finset (Fin K'.n), g.card = 3 → g ⊆ V_j →
             (∃ t ∈ K'.tets, g ⊆ zhTetFinset t) →
             ∃ f ∈ (S_sph j).tris, g = (pbtcTriFinset f).image (ι_sph' j)) ∧
           (∀ f ∈ (S_sph j).tris,
             let g := (pbtcTriFinset f).image (ι_sph' j)
             (∃ t_neg ∈ K'.tets, g ⊆ zhTetFinset t_neg ∧ ∀ w ∈ zhTetFinset t_neg \ g, h' w < c₁) ∧
             (∃ t_pos ∈ K'.tets, g ⊆ zhTetFinset t_pos ∧ ∀ w ∈ zhTetFinset t_pos \ g, c₁ < h' w)) ∧
           (∀ t ∈ K'.tets, (zhTetFinset t ∩ V_j).Nonempty →
             Disjoint (ι_K' '' zhSimplexCarrier K'.n (zhTetFinset t))
               (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) ∧
             ((∀ w ∈ zhTetFinset t \ V_j, h' w < c₁) ∨ (∀ w ∈ zhTetFinset t \ V_j, c₁ < h' w)) ∧
             (∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t),
               ψ' z = QuotientAddGroup.mk (∑ k : Fin K'.n, z k * h' k)))) ∧
         (∀ j₁ j₂ : Fin m_sph, j₁ ≠ j₂ →
           Disjoint (Finset.univ.image (ι_sph' j₁)) (Finset.univ.image (ι_sph' j₂)) ∧
           ∀ t ∈ K'.tets, ¬ ((zhTetFinset t ∩ Finset.univ.image (ι_sph' j₁)).Nonempty ∧
                             (zhTetFinset t ∩ Finset.univ.image (ι_sph' j₂)).Nonempty))) :=
by
  intro W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
    g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
    C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
    N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
    hPrep hRef hPatch hCarr hBase
  obtain ⟨hFlank_m, hFlank_p, hvMap_bdry⟩ :=
    cut2epz_bdry_handshake_flanking_and_vmap_cycles W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus
      T_K1_m T_K1_p S_mid_1 g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
      C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
      N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund hPrep hRef hPatch hCarr hBase
  obtain ⟨hNotSub_C2, hFullEdge_C2, hFullTri_C2, hTwoSided_C2, hh'_C2, hStar_geom⟩ :=
    cut2epz_c2_fullness_twosided_and_star_linearity W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus
      T_K1_m T_K1_p S_mid_1 g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
      C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
      N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund hPrep hRef hPatch hCarr hBase
  have hStar_flag :=
    cut2epz_sd_rel_flag_int_and_bdry_witnesses W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus
      T_K1_m T_K1_p S_mid_1 g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
      C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
      N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund hPrep hRef hPatch hCarr hBase
  obtain ⟨ι_sph', hι_sph', hDisj_Vsph, hSph_s5, hSph_disj⟩ :=
    cut2epz_sphere_disjoint_and_star_preservation W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus
      T_K1_m T_K1_p S_mid_1 g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
      C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
      N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund hPrep hRef hPatch hCarr hBase
  refine ⟨ι_sph', hι_sph', hFlank_m, hFlank_p, hvMap_bdry,
    hNotSub_C2, hFullEdge_C2, hFullTri_C2, hTwoSided_C2, hh'_C2, ?_, hSph_s5, hSph_disj⟩
  dsimp only
  intro t ht hne
  obtain ⟨hd_r3, hh'_lt, hψ'_lin, hh'_sgn⟩ := hStar_geom t ht hne
  obtain ⟨hb_int, hb_bdry⟩ := hStar_flag t ht hne
  exact ⟨hDisj_Vsph t ht hne, hd_r3, hh'_lt, hψ'_lin, hh'_sgn, hb_int, hb_bdry⟩

