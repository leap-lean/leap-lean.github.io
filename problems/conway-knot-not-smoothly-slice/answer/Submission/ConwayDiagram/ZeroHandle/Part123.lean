import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part079
import Submission.ConwayDiagram.ZeroHandle.Part121
import Submission.ConwayDiagram.ZeroHandle.Part122

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2ad_postcomps_first_exit_bdry_and_euler : ∀ (K₁ : ZHCombMan3)
      (X₀₁ : Finset (Fin K₁.n))
      (E_box₁ : R3 → (Fin K₁.n → ℝ))
      (K' : ZHCombMan3)
      (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
      (C_star_ref : Finset (Fin K'.n))
      (bystanders : Finset (Finset (Fin K'.n)))
      (tris_rem tris_A_left tris_A_right tris_D_neg tris_D_pos : List (Finset (Fin K'.n))),
      let A_left := {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧ |q 2| ≤ 3 / 4 ∧ q 0 ≤ 0}
      let A_right := {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧ |q 2| ≤ 3 / 4 ∧ 0 ≤ q 0}
      let D_neg := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = -(3 / 4 : ℝ)}
      let D_pos := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = (3 / 4 : ℝ)}
      let X₀_ref := cut2adX0Ref K₁ X₀₁ K' ι_ref
      let X₀' := cut2adX0Prime K₁ X₀₁ E_box₁ K' ι_ref
      let tris_pre := (fc1SurfTris K' X₀_ref).filter (fun f => decide (f ⊆ C_star_ref))
      let tris_post_active := (fc1SurfTris K' X₀').filter (fun f' => decide (Disjoint f' (bystanders.biUnion id)))
      let compHasBdry := fun (M : ZHCombMan3) (X C : Finset (Fin M.n)) =>
        (surf2BdryEdges M.n ((fc1SurfTris M X).filter (fun f => decide (f ⊆ C)))).Nonempty
      Set.InjOn ι_ref K'.carrier →
      ι_ref '' K'.bdryCarrier = K₁.bdryCarrier →
      Set.InjOn E_box₁ (closedCube3 1) →
      E_box₁ '' closedCube3 1 ⊆ K₁.carrier \ K₁.bdryCarrier →
      surf2Verts K'.n (fc1SurfTris K' X₀') = X₀' →
      (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ X₀_ref →
        ((∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧ e ⊆ f_b) ↔
          e ∈ surf2BdryEdges K'.n (fc1SurfTris K' X₀_ref))) →
      (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ X₀' →
        ((∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧ e ⊆ f_b) ↔
          e ∈ surf2BdryEdges K'.n (fc1SurfTris K' X₀'))) →
      C_star_ref ∈ fc1SurfComps K' X₀_ref →
      bystanders = (fc1SurfComps K' X₀_ref).erase C_star_ref →
      surf2Verts K'.n tris_pre = C_star_ref →
      (∀ C_r ∈ bystanders,
        C_r ∈ fc1SurfComps K' X₀' ∧
        Disjoint (ι_ref '' surf2Carrier K'.n ((fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C_r))))
          (E_box₁ '' closedCube3 1) ∧
        (∀ f' ∈ fc1SurfTris K' X₀', (f' ∩ C_r).Nonempty → f' ⊆ C_r)) →
      (∀ v' ∈ X₀' \ bystanders.biUnion id,
        v' ∈ C_star_ref ∨ ι_ref (Pi.single v' 1) ∈ D_neg ∪ D_pos) →
      surf2Carrier K'.n tris_A_left ⊆ K'.carrier →
      surf2Carrier K'.n tris_A_right ⊆ K'.carrier →
      surf2Carrier K'.n tris_D_neg ⊆ K'.carrier →
      surf2Carrier K'.n tris_D_pos ⊆ K'.carrier →
      ι_ref '' surf2Carrier K'.n tris_A_left = E_box₁ '' A_left →
      ι_ref '' surf2Carrier K'.n tris_A_right = E_box₁ '' A_right →
      ι_ref '' surf2Carrier K'.n tris_D_neg = D_neg →
      ι_ref '' surf2Carrier K'.n tris_D_pos = D_pos →
      (∀ f' ∈ tris_rem, f' ∈ fc1SurfTris K' X₀') →
      (∀ f' ∈ tris_D_neg, f' ∈ fc1SurfTris K' X₀') →
      (∀ f' ∈ tris_D_pos, f' ∈ fc1SurfTris K' X₀') →
      List.Perm tris_pre (tris_rem ++ (tris_A_left ++ tris_A_right)) →
      List.Perm tris_post_active (tris_rem ++ (tris_D_neg ++ tris_D_pos)) →
      IsFC1SContractiblePatch K'.n tris_D_neg →
      IsFC1SContractiblePatch K'.n tris_D_pos →
      IsFC1SContractiblePatch K'.n tris_A_left →
      surf2Verts K'.n tris_D_neg ∩ surf2Verts K'.n tris_D_pos = ∅ →
      surf2Edges K'.n tris_D_neg ∩ surf2Edges K'.n tris_D_pos = ∅ →
      ((surf2Verts K'.n tris_A_left ∩ surf2Verts K'.n tris_A_right).card : ℤ) =
        ((surf2Edges K'.n tris_A_left ∩ surf2Edges K'.n tris_A_right).card : ℤ) + 2 →
      surf2Verts K'.n tris_rem ∩ surf2Verts K'.n (tris_A_left ++ tris_A_right) =
        surf2Verts K'.n tris_rem ∩ surf2Verts K'.n (tris_D_neg ++ tris_D_pos) →
      surf2Edges K'.n tris_rem ∩ surf2Edges K'.n (tris_A_left ++ tris_A_right) =
        surf2Edges K'.n tris_rem ∩ surf2Edges K'.n (tris_D_neg ++ tris_D_pos) →
      ∃ (C'_neg C'_pos : Finset (Fin K'.n)),
        let postComps : Finset (Finset (Fin K'.n)) := {C'_neg, C'_pos}
        C'_neg ∈ fc1SurfComps K' X₀' ∧
        C'_pos ∈ fc1SurfComps K' X₀' ∧
        Disjoint bystanders postComps ∧
        fc1SurfComps K' X₀' = bystanders ∪ postComps ∧
        (C'_neg ≠ C'_pos →
          let trisC_neg := (fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C'_neg))
          let trisC_pos := (fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C'_pos))
          (∀ f ∈ tris_D_neg, f ∈ trisC_neg) ∧
          (∀ f ∈ trisC_neg, f ∈ tris_rem ∨ f ∈ tris_D_neg) ∧
          (∀ f ∈ tris_D_pos, f ∈ trisC_pos) ∧
          (∀ f ∈ trisC_pos, f ∈ tris_rem ∨ f ∈ tris_D_pos)) ∧
        (compHasBdry K' X₀_ref C_star_ref ↔ ∃ C' ∈ postComps, compHasBdry K' X₀' C') ∧
        (∑ C' ∈ postComps, fc1edCompChi K' X₀' C') +
            fc1edSurfChi K'.n tris_A_left + fc1edSurfChi K'.n tris_A_right - 2 =
          fc1edCompChi K' X₀_ref C_star_ref +
            fc1edSurfChi K'.n tris_D_neg + fc1edSurfChi K'.n tris_D_pos :=
by
  intro K₁ X₀₁ E_box₁ K' ι_ref C_star_ref bystanders
    tris_rem tris_A_left tris_A_right tris_D_neg tris_D_pos
    A_left A_right D_neg D_pos X₀_ref X₀'
    tris_pre tris_post_active compHasBdry
    hInj_ref hImg_bdry _hE_inj hE_sub hVerts'
    hBdryEdge_ref hBdryEdge'
    hCs_mem hBys_eq hPre_verts hBys_props hAct_verts
    _hSub_AL _hSub_AR hSub_Dn hSub_Dp
    hCar_AL hCar_AR hCar_Dn hCar_Dp
    hRem_in_post hDn_in_post hDp_in_post
    hPerm_pre hPerm_post
    hPatch_Dn hPatch_Dp hPatch_AL
    hDisjV_D hDisjE_D hSeam_LR hRimV_eq hRimE_eq

  
  have hBasis_mem_simp : ∀ (N : ℕ) (f : Finset (Fin N)) (v : Fin N),
      v ∈ f ↔ (Pi.single v (1 : ℝ) : Fin N → ℝ) ∈ simplexCarrier N f := by
    intro N f v
    constructor
    · intro hv
      refine ⟨?_, ?_, ?_⟩
      · intro i
        by_cases hiv : i = v
        · subst hiv; simp [Pi.single_eq_same]
        · simp [Pi.single_eq_of_ne hiv]
      · rw [Finset.sum_eq_single v]
        · simp [Pi.single_eq_same]
        · intro b _ hbv; simp [Pi.single_eq_of_ne hbv]
        · intro hnu; exact absurd (Finset.mem_univ v) hnu
      · intro i hi
        have hiv : i ≠ v := fun h => hi (h ▸ hv)
        simp [Pi.single_eq_of_ne hiv]
    · intro hw
      by_contra hv
      have h0 : (Pi.single v (1 : ℝ) : Fin N → ℝ) v = 0 := hw.2.2 v hv
      rw [Pi.single_eq_same] at h0
      norm_num at h0

  have hVert_iff_car : ∀ (N : ℕ) (L : List (Finset (Fin N))) (v : Fin N),
      v ∈ surf2Verts N L ↔ (Pi.single v (1 : ℝ) : Fin N → ℝ) ∈ surf2Carrier N L := by
    intro N L v
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, surf2Carrier, Set.mem_ofPred_eq]
    exact ⟨fun ⟨f, hf, hv⟩ => ⟨f, hf, (hBasis_mem_simp N f v).mp hv⟩,
           fun ⟨f, hf, hw⟩ => ⟨f, hf, (hBasis_mem_simp N f v).mpr hw⟩⟩

  
  have hSurfTri_props : ∀ (M : ZHCombMan3) (X : Finset (Fin M.n)) (f : Finset (Fin M.n)),
      f ∈ fc1SurfTris M X →
        f ⊆ X ∧ f.card = 3 ∧ ∃ t ∈ M.tets, f ⊆ zhTetFinset t := by
    intro M X f hf
    unfold fc1SurfTris at hf
    rcases List.mem_filter.mp hf with ⟨hf_pow, hf_tet⟩
    rcases Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf_pow) with ⟨hf_sub, hf_card⟩
    exact ⟨hf_sub, hf_card, of_decide_eq_true hf_tet⟩

  have hRTG_symm : ∀ {N : ℕ} {L : List (Finset (Fin N))} {u v : Fin N},
      Relation.ReflTransGen (fc1SurfAdj L) u v →
      Relation.ReflTransGen (fc1SurfAdj L) v u := by
    intro N L u v huv
    induction huv with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      rcases hbc with ⟨f, hf, hb, hc⟩
      exact Relation.ReflTransGen.head ⟨f, hf, hc, hb⟩ ih

  have hRTG_mono : ∀ {N : ℕ} {L₁ L₂ : List (Finset (Fin N))} {u v : Fin N},
      (∀ f ∈ L₁, f ∈ L₂) →
      Relation.ReflTransGen (fc1SurfAdj L₁) u v →
      Relation.ReflTransGen (fc1SurfAdj L₂) u v := by
    intro N L₁ L₂ u v hsub huv
    induction huv with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      rcases hbc with ⟨f, hf, hb, hc⟩
      exact ih.tail ⟨f, hsub f hf, hb, hc⟩

  have hComp_mem_iff : ∀ (M : ZHCombMan3) (X : Finset (Fin M.n)) (v u : Fin M.n),
      u ∈ fc1CompVerts M X v ↔
        u ∈ X ∧ Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris M X)) v u := by
    intro M X v u
    unfold fc1CompVerts
    exact @Finset.mem_filter _ _ (Classical.decPred _) _ _

  have hComp_sub : ∀ (M : ZHCombMan3) (X C : Finset (Fin M.n)),
      C ∈ fc1SurfComps M X → C ⊆ X := by
    intro M X C hC u hu
    rcases Finset.mem_image.mp hC with ⟨v₀, _, rfl⟩
    exact ((hComp_mem_iff M X v₀ u).mp hu).1

  have hComp_eq_of_mem : ∀ (M : ZHCombMan3) (X C : Finset (Fin M.n)),
      C ∈ fc1SurfComps M X → ∀ w ∈ C, fc1CompVerts M X w = C := by
    intro M X C hC w hw
    rcases Finset.mem_image.mp hC with ⟨v₀, _, rfl⟩
    rcases (hComp_mem_iff M X v₀ w).mp hw with ⟨_, hvw⟩
    have hwv := hRTG_symm hvw
    ext u
    rw [hComp_mem_iff, hComp_mem_iff]
    exact ⟨fun ⟨huX, hwu⟩ => ⟨huX, hvw.trans hwu⟩,
           fun ⟨huX, hvu⟩ => ⟨huX, hwv.trans hvu⟩⟩

  have hComp_disj : ∀ (M : ZHCombMan3) (X C₁ C₂ : Finset (Fin M.n)),
      C₁ ∈ fc1SurfComps M X → C₂ ∈ fc1SurfComps M X → C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro M X C₁ C₂ hC₁ hC₂ hne
    exact Finset.disjoint_left.mpr (fun w hw₁ hw₂ =>
      hne ((hComp_eq_of_mem M X C₁ hC₁ w hw₁).symm.trans (hComp_eq_of_mem M X C₂ hC₂ w hw₂)))

  have hComp_trap : ∀ (M : ZHCombMan3) (X C : Finset (Fin M.n)),
      C ∈ fc1SurfComps M X → ∀ f ∈ fc1SurfTris M X, (f ∩ C).Nonempty → f ⊆ C := by
    intro M X C hC f hf hne b hb
    rcases hne with ⟨a, ha_inter⟩
    rcases Finset.mem_inter.mp ha_inter with ⟨ha_f, ha_C⟩
    have hb_X : b ∈ X := (hSurfTri_props M X f hf).1 hb
    have hab : Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris M X)) a b :=
      Relation.ReflTransGen.single ⟨f, hf, ha_f, hb⟩
    rw [← hComp_eq_of_mem M X C hC a ha_C, hComp_mem_iff]
    exact ⟨hb_X, hab⟩

  have hComp_walk_loc : ∀ (M : ZHCombMan3) (X C : Finset (Fin M.n)),
      C ∈ fc1SurfComps M X → ∀ u ∈ C, ∀ w ∈ C,
        Relation.ReflTransGen
          (fc1SurfAdj ((fc1SurfTris M X).filter (fun f => decide (f ⊆ C)))) u w := by
    intro M X C hC u hu w hw
    have hw_comp : w ∈ fc1CompVerts M X u := by
      rw [hComp_eq_of_mem M X C hC u hu]
      exact hw
    have huw : Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris M X)) u w :=
      ((hComp_mem_iff M X u w).mp hw_comp).2
    exact @Relation.ReflTransGen.head_induction_on _ (fc1SurfAdj (fc1SurfTris M X)) w
      (fun a _ => a ∈ C →
        Relation.ReflTransGen
          (fc1SurfAdj ((fc1SurfTris M X).filter (fun f => decide (f ⊆ C)))) a w)
      u huw (fun _ => Relation.ReflTransGen.refl)
      (fun {a c} hstep _ ih ha_C => by
        rcases hstep with ⟨g, hg, ha_g, hc_g⟩
        have hg_sub : g ⊆ C := hComp_trap M X C hC g hg ⟨a, Finset.mem_inter.mpr ⟨ha_g, ha_C⟩⟩
        have hg_filt : g ∈ (fc1SurfTris M X).filter (fun f => decide (f ⊆ C)) :=
          List.mem_filter.mpr ⟨hg, decide_eq_true hg_sub⟩
        exact Relation.ReflTransGen.head ⟨g, hg_filt, ha_g, hc_g⟩ (ih (hg_sub hc_g)))
      hu

  have hComp_surf2Verts : ∀ (M : ZHCombMan3) (X C : Finset (Fin M.n)),
      surf2Verts M.n (fc1SurfTris M X) = X →
      C ∈ fc1SurfComps M X →
      surf2Verts M.n ((fc1SurfTris M X).filter (fun f => decide (f ⊆ C))) = C := by
    intro M X C hVX hC
    ext v
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨f, hf, hv⟩
      exact (of_decide_eq_true (List.mem_filter.mp hf).2) hv
    · intro hv_C
      have hv_X : v ∈ surf2Verts M.n (fc1SurfTris M X) := by
        rw [hVX]; exact hComp_sub M X C hC hv_C
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hv_X
      rcases hv_X with ⟨f, hf, hv_f⟩
      have hf_sub : f ⊆ C := hComp_trap M X C hC f hf ⟨v, Finset.mem_inter.mpr ⟨hv_f, hv_C⟩⟩
      exact ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true hf_sub⟩, hv_f⟩

  
  have hConn_Dn : IsSimpleGraphConn (surf2Verts K'.n tris_D_neg) tris_D_neg :=
    hPatch_Dn.2.2.2.2.2.1
  have hConn_Dp : IsSimpleGraphConn (surf2Verts K'.n tris_D_pos) tris_D_pos :=
    hPatch_Dp.2.2.2.2.2.1
  obtain ⟨v_neg, hv_neg_Dn⟩ := hConn_Dn.1
  obtain ⟨v_pos, hv_pos_Dp⟩ := hConn_Dp.1

  have hVDn_X0' : surf2Verts K'.n tris_D_neg ⊆ X₀' := by
    intro u hu
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hu with ⟨f, hf, hu_f⟩
    exact (hSurfTri_props K' X₀' f (hDn_in_post f hf)).1 hu_f

  have hVDp_X0' : surf2Verts K'.n tris_D_pos ⊆ X₀' := by
    intro u hu
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hu with ⟨f, hf, hu_f⟩
    exact (hSurfTri_props K' X₀' f (hDp_in_post f hf)).1 hu_f

  let C'_neg : Finset (Fin K'.n) := fc1CompVerts K' X₀' v_neg
  let C'_pos : Finset (Fin K'.n) := fc1CompVerts K' X₀' v_pos
  let postComps : Finset (Finset (Fin K'.n)) := {C'_neg, C'_pos}

  have hv_neg_X0' : v_neg ∈ X₀' := hVDn_X0' hv_neg_Dn
  have hv_pos_X0' : v_pos ∈ X₀' := hVDp_X0' hv_pos_Dp
  have hCn_mem : C'_neg ∈ fc1SurfComps K' X₀' := Finset.mem_image_of_mem _ hv_neg_X0'
  have hCp_mem : C'_pos ∈ fc1SurfComps K' X₀' := Finset.mem_image_of_mem _ hv_pos_X0'
  have hv_neg_Cn : v_neg ∈ C'_neg := (hComp_mem_iff K' X₀' v_neg v_neg).mpr ⟨hv_neg_X0', .refl⟩
  have hv_pos_Cp : v_pos ∈ C'_pos := (hComp_mem_iff K' X₀' v_pos v_pos).mpr ⟨hv_pos_X0', .refl⟩

  have hVDn_sub_Cn : surf2Verts K'.n tris_D_neg ⊆ C'_neg := by
    intro u hu
    rw [hComp_mem_iff]
    exact ⟨hVDn_X0' hu, hRTG_mono hDn_in_post (hConn_Dn.2 v_neg hv_neg_Dn u hu)⟩

  have hVDp_sub_Cp : surf2Verts K'.n tris_D_pos ⊆ C'_pos := by
    intro u hu
    rw [hComp_mem_iff]
    exact ⟨hVDp_X0' hu, hRTG_mono hDp_in_post (hConn_Dp.2 v_pos hv_pos_Dp u hu)⟩

  have hTrisDn_sub_Cn : ∀ f ∈ tris_D_neg,
      f ∈ (fc1SurfTris K' X₀').filter (fun g => decide (g ⊆ C'_neg)) := by
    intro f hf
    have hf_sub : f ⊆ C'_neg := fun u hu =>
      hVDn_sub_Cn (Finset.mem_filter.mpr ⟨Finset.mem_univ u, f, hf, hu⟩)
    exact List.mem_filter.mpr ⟨hDn_in_post f hf, decide_eq_true hf_sub⟩

  have hTrisDp_sub_Cp : ∀ f ∈ tris_D_pos,
      f ∈ (fc1SurfTris K' X₀').filter (fun g => decide (g ⊆ C'_pos)) := by
    intro f hf
    have hf_sub : f ⊆ C'_pos := fun u hu =>
      hVDp_sub_Cp (Finset.mem_filter.mpr ⟨Finset.mem_univ u, f, hf, hu⟩)
    exact List.mem_filter.mpr ⟨hDp_in_post f hf, decide_eq_true hf_sub⟩

  have hAL_sub_cube : E_box₁ '' A_left ⊆ E_box₁ '' closedCube3 1 :=
    Set.image_mono (fun _ hq => hq.1)
  have hAR_sub_cube : E_box₁ '' A_right ⊆ E_box₁ '' closedCube3 1 :=
    Set.image_mono (fun _ hq => hq.1)
  have hDn_sub_cube : D_neg ⊆ E_box₁ '' closedCube3 1 :=
    Set.image_mono (fun _ hq => hq.1)
  have hDp_sub_cube : D_pos ⊆ E_box₁ '' closedCube3 1 :=
    Set.image_mono (fun _ hq => hq.1)

  have hDisj_post : Disjoint bystanders postComps := by
    refine Finset.disjoint_left.mpr (fun C_r hCr hCr_post => ?_)
    have hCr_comp : C_r ∈ fc1SurfComps K' X₀' := (hBys_props C_r hCr).1
    have hCr_disj := (hBys_props C_r hCr).2.1
    have hCr_verts :
        surf2Verts K'.n ((fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C_r))) = C_r :=
      hComp_surf2Verts K' X₀' C_r hVerts' hCr_comp
    rcases Finset.mem_insert.mp hCr_post with rfl | hEq_pos
    · have hv_in_Cr :
          (Pi.single v_neg (1 : ℝ) : Fin K'.n → ℝ) ∈
            surf2Carrier K'.n ((fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C'_neg))) :=
        (hVert_iff_car K'.n _ v_neg).mp (by rw [hCr_verts]; exact hv_neg_Cn)
      have hz_Cr :
          ι_ref (Pi.single v_neg 1) ∈
            ι_ref '' surf2Carrier K'.n ((fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C'_neg))) :=
        Set.mem_image_of_mem ι_ref hv_in_Cr
      have hz_Dn : ι_ref (Pi.single v_neg 1) ∈ D_neg := by
        rw [← hCar_Dn]
        exact Set.mem_image_of_mem ι_ref ((hVert_iff_car K'.n tris_D_neg v_neg).mp hv_neg_Dn)
      exact Set.disjoint_left.mp hCr_disj hz_Cr (hDn_sub_cube hz_Dn)
    · have hEq := Finset.mem_singleton.mp hEq_pos
      subst hEq
      have hv_in_Cr :
          (Pi.single v_pos (1 : ℝ) : Fin K'.n → ℝ) ∈
            surf2Carrier K'.n ((fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C'_pos))) :=
        (hVert_iff_car K'.n _ v_pos).mp (by rw [hCr_verts]; exact hv_pos_Cp)
      have hz_Cr :
          ι_ref (Pi.single v_pos 1) ∈
            ι_ref '' surf2Carrier K'.n ((fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C'_pos))) :=
        Set.mem_image_of_mem ι_ref hv_in_Cr
      have hz_Dp : ι_ref (Pi.single v_pos 1) ∈ D_pos := by
        rw [← hCar_Dp]
        exact Set.mem_image_of_mem ι_ref ((hVert_iff_car K'.n tris_D_pos v_pos).mp hv_pos_Dp)
      exact Set.disjoint_left.mp hCr_disj hz_Cr (hDp_sub_cube hz_Dp)

  have hComps_eq : fc1SurfComps K' X₀' = bystanders ∪ postComps := by
    ext C'
    rw [Finset.mem_union]
    constructor
    · intro hC'_mem
      by_cases hC'_bys : C' ∈ bystanders
      · exact Or.inl hC'_bys
      · right
        rcases Finset.mem_image.mp hC'_mem with ⟨w', hw'_X0', rfl⟩
        have hw'_not_biU : w' ∉ bystanders.biUnion id := by
          intro hw_biU
          rcases Finset.mem_biUnion.mp hw_biU with ⟨C_r, hCr_bys, hw_Cr⟩
          have hEq : fc1CompVerts K' X₀' w' = C_r :=
            hComp_eq_of_mem K' X₀' C_r (hBys_props C_r hCr_bys).1 w' hw_Cr
          exact hC'_bys (hEq ▸ hCr_bys)
        suffices hw'_np : w' ∈ C'_neg ∨ w' ∈ C'_pos by
          rcases hw'_np with hw_n | hw_p
          · rw [hComp_eq_of_mem K' X₀' C'_neg hCn_mem w' hw_n]
            exact Finset.mem_insert_self _ _
          · rw [hComp_eq_of_mem K' X₀' C'_pos hCp_mem w' hw_p]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        by_cases hw'_D : w' ∈ surf2Verts K'.n tris_D_neg ∨ w' ∈ surf2Verts K'.n tris_D_pos
        · rcases hw'_D with h | h
          · exact Or.inl (hVDn_sub_Cn h)
          · exact Or.inr (hVDp_sub_Cp h)
        · have hw'_not_Dn : w' ∉ surf2Verts K'.n tris_D_neg := fun h => hw'_D (Or.inl h)
          have hw'_not_Dp : w' ∉ surf2Verts K'.n tris_D_pos := fun h => hw'_D (Or.inr h)
          have hw'_car : (Pi.single w' (1 : ℝ) : Fin K'.n → ℝ) ∈ K'.carrier := by
            have hw'_sv : w' ∈ surf2Verts K'.n (fc1SurfTris K' X₀') := by
              rw [hVerts']; exact hw'_X0'
            simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hw'_sv
            rcases hw'_sv with ⟨f', hf', hw'_f'⟩
            rcases (hSurfTri_props K' X₀' f' hf').2.2 with ⟨t', ht', hf'_tet⟩
            exact ⟨t', ht', (hBasis_mem_simp K'.n (zhTetFinset t') w').mp (hf'_tet hw'_f')⟩
          have hz_not_Dn : ι_ref (Pi.single w' 1) ∉ D_neg := by
            intro hz_in
            rw [← hCar_Dn] at hz_in
            rcases hz_in with ⟨z, hz_car, hz_eq⟩
            have hz_eq_w : z = Pi.single w' 1 := hInj_ref (hSub_Dn hz_car) hw'_car hz_eq
            exact hw'_not_Dn ((hVert_iff_car K'.n tris_D_neg w').mpr (hz_eq_w ▸ hz_car))
          have hz_not_Dp : ι_ref (Pi.single w' 1) ∉ D_pos := by
            intro hz_in
            rw [← hCar_Dp] at hz_in
            rcases hz_in with ⟨z, hz_car, hz_eq⟩
            have hz_eq_w : z = Pi.single w' 1 := hInj_ref (hSub_Dp hz_car) hw'_car hz_eq
            exact hw'_not_Dp ((hVert_iff_car K'.n tris_D_pos w').mpr (hz_eq_w ▸ hz_car))
          have hw'_Cs : w' ∈ C_star_ref := by
            rcases hAct_verts w' (Finset.mem_sdiff.mpr ⟨hw'_X0', hw'_not_biU⟩) with hCs | hD
            · exact hCs
            · rcases hD with hDn | hDp
              · exact absurd hDn hz_not_Dn
              · exact absurd hDp hz_not_Dp
          let V_A : Finset (Fin K'.n) := surf2Verts K'.n (tris_A_left ++ tris_A_right)
          have hw'_not_VA : w' ∉ V_A := by
            intro hw'_VA
            simp only [V_A, surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and,
              List.mem_append] at hw'_VA
            have hEx_q : ∃ q : R3, q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧
                |q 2| ≤ 3 / 4 ∧ E_box₁ q = ι_ref (Pi.single w' 1) := by
              rcases hw'_VA with ⟨f, hf_L | hf_R, hw'_f⟩
              · have hw_AL : w' ∈ surf2Verts K'.n tris_A_left :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ w', f, hf_L, hw'_f⟩
                have hz_AL : ι_ref (Pi.single w' 1) ∈ E_box₁ '' A_left := by
                  rw [← hCar_AL]
                  exact Set.mem_image_of_mem ι_ref ((hVert_iff_car K'.n tris_A_left w').mp hw_AL)
                rcases hz_AL with ⟨q, ⟨hq_c, hq_m, hq_z, _⟩, hq_eq⟩
                exact ⟨q, hq_c, hq_m, hq_z, hq_eq⟩
              · have hw_AR : w' ∈ surf2Verts K'.n tris_A_right :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ w', f, hf_R, hw'_f⟩
                have hz_AR : ι_ref (Pi.single w' 1) ∈ E_box₁ '' A_right := by
                  rw [← hCar_AR]
                  exact Set.mem_image_of_mem ι_ref ((hVert_iff_car K'.n tris_A_right w').mp hw_AR)
                rcases hz_AR with ⟨q, ⟨hq_c, hq_m, hq_z, _⟩, hq_eq⟩
                exact ⟨q, hq_c, hq_m, hq_z, hq_eq⟩
            rcases hEx_q with ⟨q, hq_c, hq_m, hq_z, hq_eq⟩
            have hw'_prime : w' ∈ cut2adX0Prime K₁ X₀₁ E_box₁ K' ι_ref := hw'_X0'
            unfold cut2adX0Prime at hw'_prime
            classical
            rcases (Finset.mem_filter.mp hw'_prime).2 with ⟨_, hz_not_open⟩ | hz_cap
            · have hnot_lt : ¬ (|q 2| < 3 / 4) := fun hlt =>
                hz_not_open ⟨q, ⟨hq_c, hq_m, hlt⟩, hq_eq⟩
              have hq_abs : |q 2| = 3 / 4 := by linarith
              have hq_mle : max (|q 0|) (|q 1|) ≤ 3 / 4 := le_of_eq hq_m
              rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 3 / 4)).mp hq_abs with hzp | hzn
              · exact hz_not_Dp ⟨q, ⟨hq_c, hq_mle, hzp⟩, hq_eq⟩
              · exact hz_not_Dn ⟨q, ⟨hq_c, hq_mle, hzn⟩, hq_eq⟩
            · rcases hz_cap with ⟨q', ⟨hq'_c, hq'_m, hzn | hzp⟩, hq'_eq⟩
              · exact hz_not_Dn ⟨q', ⟨hq'_c, hq'_m, hzn⟩, hq'_eq⟩
              · exact hz_not_Dp ⟨q', ⟨hq'_c, hq'_m, hzp⟩, hq'_eq⟩
          have hw'_rem : w' ∈ surf2Verts K'.n tris_rem := by
            have hw'_pre : w' ∈ surf2Verts K'.n tris_pre := by
              rw [hPre_verts]; exact hw'_Cs
            simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hw'_pre ⊢
            rcases hw'_pre with ⟨f, hf_pre, hw'_f⟩
            rcases List.mem_append.mp (hPerm_pre.mem_iff.mp hf_pre) with hf_rem | hf_A
            · exact ⟨f, hf_rem, hw'_f⟩
            · exfalso
              exact hw'_not_VA (Finset.mem_filter.mpr ⟨Finset.mem_univ w', f, hf_A, hw'_f⟩)
          obtain ⟨u_A, hu_A_AL⟩ := hPatch_AL.2.2.2.2.2.1.1
          simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hu_A_AL
          rcases hu_A_AL with ⟨f_AL, hf_AL, hu_fAL⟩
          have hu_A_VA : u_A ∈ V_A :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ u_A, f_AL, List.mem_append_left _ hf_AL, hu_fAL⟩
          have hu_A_Cs : u_A ∈ C_star_ref := by
            rw [← hPre_verts]
            have hf_pre : f_AL ∈ tris_pre :=
              hPerm_pre.mem_iff.mpr (List.mem_append_right _ (List.mem_append_left _ hf_AL))
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ u_A, f_AL, hf_pre, hu_fAL⟩
          have hWalk_pre : Relation.ReflTransGen (fc1SurfAdj tris_pre) w' u_A :=
            hComp_walk_loc K' X₀_ref C_star_ref hCs_mem w' hw'_Cs u_A hu_A_Cs
          have hExit : ∃ y ∈ surf2Verts K'.n tris_rem ∩ V_A,
              Relation.ReflTransGen (fc1SurfAdj tris_rem) w' y :=
            @Relation.ReflTransGen.head_induction_on _ (fc1SurfAdj tris_pre) u_A
              (fun a _ => a ∈ surf2Verts K'.n tris_rem →
                ∃ y ∈ surf2Verts K'.n tris_rem ∩ V_A,
                  Relation.ReflTransGen (fc1SurfAdj tris_rem) a y)
              w' hWalk_pre
              (fun hu_rem => ⟨u_A, Finset.mem_inter.mpr ⟨hu_rem, hu_A_VA⟩, .refl⟩)
              (fun {a c} hstep _ ih ha_rem => by
                by_cases ha_VA : a ∈ V_A
                · exact ⟨a, Finset.mem_inter.mpr ⟨ha_rem, ha_VA⟩, .refl⟩
                · rcases hstep with ⟨g, hg_pre, ha_g, hc_g⟩
                  have hg_rem : g ∈ tris_rem := by
                    rcases List.mem_append.mp (hPerm_pre.mem_iff.mp hg_pre) with h | hA
                    · exact h
                    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ a, g, hA, ha_g⟩) ha_VA
                  have hc_rem : c ∈ surf2Verts K'.n tris_rem :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ c, g, hg_rem, hc_g⟩
                  rcases ih hc_rem with ⟨y, hy_mem, hcy⟩
                  exact ⟨y, hy_mem, Relation.ReflTransGen.head ⟨g, hg_rem, ha_g, hc_g⟩ hcy⟩)
              hw'_rem
          rcases hExit with ⟨y, hy_inter, hwy_rem⟩
          have hy_inter_D :
              y ∈ surf2Verts K'.n tris_rem ∩ surf2Verts K'.n (tris_D_neg ++ tris_D_pos) := by
            rwa [← hRimV_eq]
          have hy_D : y ∈ surf2Verts K'.n (tris_D_neg ++ tris_D_pos) :=
            (Finset.mem_inter.mp hy_inter_D).2
          have hyw_post : Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K' X₀')) y w' :=
            hRTG_symm (hRTG_mono hRem_in_post hwy_rem)
          simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and,
            List.mem_append] at hy_D
          rcases hy_D with ⟨f_y, hf_Dn | hf_Dp, hy_fy⟩
          · left
            have hy_Cn : y ∈ C'_neg :=
              hVDn_sub_Cn (Finset.mem_filter.mpr ⟨Finset.mem_univ y, f_y, hf_Dn, hy_fy⟩)
            rw [← hComp_eq_of_mem K' X₀' C'_neg hCn_mem y hy_Cn, hComp_mem_iff]
            exact ⟨hw'_X0', hyw_post⟩
          · right
            have hy_Cp : y ∈ C'_pos :=
              hVDp_sub_Cp (Finset.mem_filter.mpr ⟨Finset.mem_univ y, f_y, hf_Dp, hy_fy⟩)
            rw [← hComp_eq_of_mem K' X₀' C'_pos hCp_mem y hy_Cp, hComp_mem_iff]
            exact ⟨hw'_X0', hyw_post⟩
    · rintro (hCr | hPost)
      · exact (hBys_props C' hCr).1
      · rcases Finset.mem_insert.mp hPost with rfl | hEq
        · exact hCn_mem
        · rw [Finset.mem_singleton.mp hEq]
          exact hCp_mem

  have hActTri_iff : ∀ f' ∈ fc1SurfTris K' X₀',
      Disjoint f' (bystanders.biUnion id) ↔ (f' ⊆ C'_neg ∨ f' ⊆ C'_pos) := by
    intro f' hf'
    rcases hSurfTri_props K' X₀' f' hf' with ⟨hf'_X0', hf'_card, _⟩
    constructor
    · intro hDisj_f
      obtain ⟨u, hu_f'⟩ := Finset.card_pos.mp (by omega : 0 < f'.card)
      have hu_X0' : u ∈ X₀' := hf'_X0' hu_f'
      let C_u := fc1CompVerts K' X₀' u
      have hCu_mem : C_u ∈ fc1SurfComps K' X₀' := Finset.mem_image_of_mem _ hu_X0'
      have hu_Cu : u ∈ C_u := (hComp_mem_iff K' X₀' u u).mpr ⟨hu_X0', .refl⟩
      have hf'_sub_Cu : f' ⊆ C_u :=
        hComp_trap K' X₀' C_u hCu_mem f' hf' ⟨u, Finset.mem_inter.mpr ⟨hu_f', hu_Cu⟩⟩
      have hCu_union : C_u ∈ bystanders ∪ postComps := by rwa [← hComps_eq]
      rcases Finset.mem_union.mp hCu_union with hCu_bys | hCu_post
      · exfalso
        have hu_biU : u ∈ bystanders.biUnion id :=
          Finset.mem_biUnion.mpr ⟨C_u, hCu_bys, hu_Cu⟩
        exact Finset.disjoint_left.mp hDisj_f hu_f' hu_biU
      · rcases Finset.mem_insert.mp hCu_post with hEq | hEq
        · exact Or.inl (hEq ▸ hf'_sub_Cu)
        · exact Or.inr ((Finset.mem_singleton.mp hEq) ▸ hf'_sub_Cu)
    · intro hf'_sub
      refine Finset.disjoint_left.mpr (fun x hx_f' hx_biU => ?_)
      rcases Finset.mem_biUnion.mp hx_biU with ⟨C_r, hCr_bys, hx_Cr⟩
      have hCr_mem : C_r ∈ fc1SurfComps K' X₀' := (hBys_props C_r hCr_bys).1
      rcases hf'_sub with hSub_n | hSub_p
      · have hne : C_r ≠ C'_neg := fun hEq =>
          Finset.disjoint_left.mp hDisj_post hCr_bys (hEq ▸ Finset.mem_insert_self _ _)
        exact Finset.disjoint_left.mp (hComp_disj K' X₀' C_r C'_neg hCr_mem hCn_mem hne)
          hx_Cr (hSub_n hx_f')
      · have hne : C_r ≠ C'_pos := fun hEq =>
          Finset.disjoint_left.mp hDisj_post hCr_bys
            (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        exact Finset.disjoint_left.mp (hComp_disj K' X₀' C_r C'_pos hCr_mem hCp_mem hne)
          hx_Cr (hSub_p hx_f')

  have hSep_cov : C'_neg ≠ C'_pos →
      let trisC_neg := (fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C'_neg))
      let trisC_pos := (fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C'_pos))
      (∀ f ∈ tris_D_neg, f ∈ trisC_neg) ∧
      (∀ f ∈ trisC_neg, f ∈ tris_rem ∨ f ∈ tris_D_neg) ∧
      (∀ f ∈ tris_D_pos, f ∈ trisC_pos) ∧
      (∀ f ∈ trisC_pos, f ∈ tris_rem ∨ f ∈ tris_D_pos) := by
    intro hNe
    have hDisj_np : Disjoint C'_neg C'_pos :=
      hComp_disj K' X₀' C'_neg C'_pos hCn_mem hCp_mem hNe
    refine ⟨hTrisDn_sub_Cn, ?_, hTrisDp_sub_Cp, ?_⟩
    · intro f hf_Cn
      rcases List.mem_filter.mp hf_Cn with ⟨hf_X0', hf_sub_b⟩
      have hf_sub : f ⊆ C'_neg := of_decide_eq_true hf_sub_b
      have hf_act : f ∈ tris_post_active :=
        List.mem_filter.mpr ⟨hf_X0', decide_eq_true ((hActTri_iff f hf_X0').mpr (Or.inl hf_sub))⟩
      rcases List.mem_append.mp (hPerm_post.mem_iff.mp hf_act) with hf_rem | hf_D
      · exact Or.inl hf_rem
      · rcases List.mem_append.mp hf_D with hf_Dn | hf_Dp
        · exact Or.inr hf_Dn
        · exfalso
          have hf_sub_p : f ⊆ C'_pos :=
            of_decide_eq_true (List.mem_filter.mp (hTrisDp_sub_Cp f hf_Dp)).2
          have hf_card : f.card = 3 := (hSurfTri_props K' X₀' f hf_X0').2.1
          obtain ⟨u, hu_f⟩ := Finset.card_pos.mp (by omega : 0 < f.card)
          exact Finset.disjoint_left.mp hDisj_np (hf_sub hu_f) (hf_sub_p hu_f)
    · intro f hf_Cp
      rcases List.mem_filter.mp hf_Cp with ⟨hf_X0', hf_sub_b⟩
      have hf_sub : f ⊆ C'_pos := of_decide_eq_true hf_sub_b
      have hf_act : f ∈ tris_post_active :=
        List.mem_filter.mpr ⟨hf_X0', decide_eq_true ((hActTri_iff f hf_X0').mpr (Or.inr hf_sub))⟩
      rcases List.mem_append.mp (hPerm_post.mem_iff.mp hf_act) with hf_rem | hf_D
      · exact Or.inl hf_rem
      · rcases List.mem_append.mp hf_D with hf_Dn | hf_Dp
        · exfalso
          have hf_sub_n : f ⊆ C'_neg :=
            of_decide_eq_true (List.mem_filter.mp (hTrisDn_sub_Cn f hf_Dn)).2
          have hf_card : f.card = 3 := (hSurfTri_props K' X₀' f hf_X0').2.1
          obtain ⟨u, hu_f⟩ := Finset.card_pos.mp (by omega : 0 < f.card)
          exact Finset.disjoint_left.mp hDisj_np (hf_sub_n hu_f) (hf_sub hu_f)
        · exact Or.inr hf_Dp

  
  have hCompBdry_iff : ∀ (M : ZHCombMan3) (X C : Finset (Fin M.n)),
      C ∈ fc1SurfComps M X →
      ∀ e : Finset (Fin M.n),
        e ∈ surf2BdryEdges M.n ((fc1SurfTris M X).filter (fun f => decide (f ⊆ C))) ↔
          (e ⊆ C ∧ e ∈ surf2BdryEdges M.n (fc1SurfTris M X)) := by
    intro M X C hC e
    let trisX := fc1SurfTris M X
    let trisC := trisX.filter (fun f => decide (f ⊆ C))
    have hFilt_eq : e.card = 2 → e ⊆ C →
        trisC.filter (fun f => decide (e ⊆ f)) = trisX.filter (fun f => decide (e ⊆ f)) := by
      intro he_card he_sub
      obtain ⟨v₀, hv₀_e⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
      dsimp only [trisC]
      rw [List.filter_filter]
      refine List.filter_congr (fun f hf_X => ?_)
      by_cases hef : e ⊆ f
      · have hf_C : f ⊆ C :=
          hComp_trap M X C hC f hf_X ⟨v₀, Finset.mem_inter.mpr ⟨hef hv₀_e, he_sub hv₀_e⟩⟩
        simp [hef, hf_C]
      · simp [hef]
    constructor
    · intro he_C
      rcases Finset.mem_filter.mp he_C with ⟨he_edge, hlen_C⟩
      rcases Finset.mem_filter.mp he_edge with ⟨_, he_card, ⟨f₀, hf₀_C, he_f₀⟩⟩
      rcases List.mem_filter.mp hf₀_C with ⟨hf₀_X, hf₀_sub_b⟩
      have he_sub : e ⊆ C := Finset.Subset.trans he_f₀ (of_decide_eq_true hf₀_sub_b)
      refine ⟨he_sub, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_card, f₀, hf₀_X, he_f₀⟩
      · rw [← hFilt_eq he_card he_sub]
        exact hlen_C
    · rintro ⟨he_sub, he_X⟩
      rcases Finset.mem_filter.mp he_X with ⟨he_edge, hlen_X⟩
      rcases Finset.mem_filter.mp he_edge with ⟨_, he_card, ⟨f₀, hf₀_X, he_f₀⟩⟩
      obtain ⟨v₀, hv₀_e⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
      have hf₀_sub : f₀ ⊆ C :=
        hComp_trap M X C hC f₀ hf₀_X ⟨v₀, Finset.mem_inter.mpr ⟨he_f₀ hv₀_e, he_sub hv₀_e⟩⟩
      have hf₀_C : f₀ ∈ trisC := List.mem_filter.mpr ⟨hf₀_X, decide_eq_true hf₀_sub⟩
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_card, f₀, hf₀_C, he_f₀⟩
      · rw [hFilt_eq he_card he_sub]
        exact hlen_X

  have hBdryVert_not_box : ∀ (f_b : Finset (Fin K'.n)) (v : Fin K'.n),
      K'.isBdryFace f_b → v ∈ f_b → ι_ref (Pi.single v 1) ∉ E_box₁ '' closedCube3 1 := by
    intro f_b v hf_b hv_fb hz_box
    have hv_bdry : (Pi.single v (1 : ℝ) : Fin K'.n → ℝ) ∈ K'.bdryCarrier :=
      ⟨f_b, hf_b, (hBasis_mem_simp K'.n f_b v).mp hv_fb⟩
    have hz_bdry1 : ι_ref (Pi.single v 1) ∈ K₁.bdryCarrier := by
      rw [← hImg_bdry]
      exact Set.mem_image_of_mem ι_ref hv_bdry
    exact (hE_sub hz_box).2 hz_bdry1

  have hBdry_iff : compHasBdry K' X₀_ref C_star_ref ↔
      ∃ C' ∈ postComps, compHasBdry K' X₀' C' := by
    constructor
    · rintro ⟨e, he_pre⟩
      rcases (hCompBdry_iff K' X₀_ref C_star_ref hCs_mem e).mp he_pre with ⟨he_sub_Cs, he_bdry_ref⟩
      rcases Finset.mem_filter.mp he_pre with ⟨he_edge_pre, _⟩
      rcases Finset.mem_filter.mp he_edge_pre with ⟨_, he_card, ⟨f₀, hf₀_pre, he_f₀⟩⟩
      have he_sub_ref : e ⊆ X₀_ref :=
        Finset.Subset.trans he_sub_Cs (hComp_sub K' X₀_ref C_star_ref hCs_mem)
      obtain ⟨f_b, hf_b, he_fb⟩ := (hBdryEdge_ref e he_card he_sub_ref).mpr he_bdry_ref
      obtain ⟨v₀, hv₀_e⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
      have hz_not_box : ι_ref (Pi.single v₀ 1) ∉ E_box₁ '' closedCube3 1 :=
        hBdryVert_not_box f_b v₀ hf_b (he_fb hv₀_e)
      have hf₀_rem : f₀ ∈ tris_rem := by
        rcases List.mem_append.mp (hPerm_pre.mem_iff.mp hf₀_pre) with h | hA
        · exact h
        · exfalso
          rcases List.mem_append.mp hA with hf_AL | hf_AR
          · have hv_AL : v₀ ∈ surf2Verts K'.n tris_A_left :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, f₀, hf_AL, he_f₀ hv₀_e⟩
            have hz_AL : ι_ref (Pi.single v₀ 1) ∈ E_box₁ '' A_left := by
              rw [← hCar_AL]
              exact Set.mem_image_of_mem ι_ref ((hVert_iff_car K'.n tris_A_left v₀).mp hv_AL)
            exact hz_not_box (hAL_sub_cube hz_AL)
          · have hv_AR : v₀ ∈ surf2Verts K'.n tris_A_right :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, f₀, hf_AR, he_f₀ hv₀_e⟩
            have hz_AR : ι_ref (Pi.single v₀ 1) ∈ E_box₁ '' A_right := by
              rw [← hCar_AR]
              exact Set.mem_image_of_mem ι_ref ((hVert_iff_car K'.n tris_A_right v₀).mp hv_AR)
            exact hz_not_box (hAR_sub_cube hz_AR)
      have hf₀_post : f₀ ∈ fc1SurfTris K' X₀' := hRem_in_post f₀ hf₀_rem
      have hf₀_X0' : f₀ ⊆ X₀' := (hSurfTri_props K' X₀' f₀ hf₀_post).1
      have he_sub_X0' : e ⊆ X₀' := Finset.Subset.trans he_f₀ hf₀_X0'
      have hv₀_X0' : v₀ ∈ X₀' := he_sub_X0' hv₀_e
      have he_bdry_post : e ∈ surf2BdryEdges K'.n (fc1SurfTris K' X₀') :=
        (hBdryEdge' e he_card he_sub_X0').mp ⟨f_b, hf_b, he_fb⟩
      let C' := fc1CompVerts K' X₀' v₀
      have hC'_mem : C' ∈ fc1SurfComps K' X₀' := Finset.mem_image_of_mem _ hv₀_X0'
      have hv₀_C' : v₀ ∈ C' := (hComp_mem_iff K' X₀' v₀ v₀).mpr ⟨hv₀_X0', .refl⟩
      have hf₀_sub_C' : f₀ ⊆ C' :=
        hComp_trap K' X₀' C' hC'_mem f₀ hf₀_post
          ⟨v₀, Finset.mem_inter.mpr ⟨he_f₀ hv₀_e, hv₀_C'⟩⟩
      have he_sub_C' : e ⊆ C' := Finset.Subset.trans he_f₀ hf₀_sub_C'
      have hC'_post : C' ∈ postComps := by
        have hC'_union : C' ∈ bystanders ∪ postComps := by rwa [← hComps_eq]
        rcases Finset.mem_union.mp hC'_union with hC'_bys | hC'_p
        · exfalso
          rw [hBys_eq] at hC'_bys
          rcases Finset.mem_erase.mp hC'_bys with ⟨hC'_ne_Cs, hC'_ref⟩
          exact Finset.disjoint_left.mp
            (hComp_disj K' X₀_ref C' C_star_ref hC'_ref hCs_mem hC'_ne_Cs)
            hv₀_C' (he_sub_Cs hv₀_e)
        · exact hC'_p
      exact ⟨C', hC'_post,
        ⟨e, (hCompBdry_iff K' X₀' C' hC'_mem e).mpr ⟨he_sub_C', he_bdry_post⟩⟩⟩
    · rintro ⟨C', hC'_post, ⟨e, he_C'⟩⟩
      have hC'_mem : C' ∈ fc1SurfComps K' X₀' := by
        rw [hComps_eq]; exact Finset.mem_union_right _ hC'_post
      rcases (hCompBdry_iff K' X₀' C' hC'_mem e).mp he_C' with ⟨he_sub_C', he_bdry_post⟩
      rcases Finset.mem_filter.mp he_C' with ⟨he_edge_C', _⟩
      rcases Finset.mem_filter.mp he_edge_C' with ⟨_, he_card, ⟨f₀, hf₀_C', he_f₀⟩⟩
      rcases List.mem_filter.mp hf₀_C' with ⟨hf₀_post, hf₀_sub_b⟩
      have hf₀_sub_C' : f₀ ⊆ C' := of_decide_eq_true hf₀_sub_b
      have he_sub_X0' : e ⊆ X₀' := Finset.Subset.trans he_sub_C' (hComp_sub K' X₀' C' hC'_mem)
      obtain ⟨f_b, hf_b, he_fb⟩ := (hBdryEdge' e he_card he_sub_X0').mpr he_bdry_post
      obtain ⟨v₀, hv₀_e⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
      have hz_not_box : ι_ref (Pi.single v₀ 1) ∉ E_box₁ '' closedCube3 1 :=
        hBdryVert_not_box f_b v₀ hf_b (he_fb hv₀_e)
      have hf₀_np : f₀ ⊆ C'_neg ∨ f₀ ⊆ C'_pos := by
        rcases Finset.mem_insert.mp hC'_post with rfl | hEq
        · exact Or.inl hf₀_sub_C'
        · exact Or.inr ((Finset.mem_singleton.mp hEq) ▸ hf₀_sub_C')
      have hf₀_act : f₀ ∈ tris_post_active :=
        List.mem_filter.mpr ⟨hf₀_post, decide_eq_true ((hActTri_iff f₀ hf₀_post).mpr hf₀_np)⟩
      have hf₀_rem : f₀ ∈ tris_rem := by
        rcases List.mem_append.mp (hPerm_post.mem_iff.mp hf₀_act) with h | hD
        · exact h
        · exfalso
          rcases List.mem_append.mp hD with hf_Dn | hf_Dp
          · have hv_Dn : v₀ ∈ surf2Verts K'.n tris_D_neg :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, f₀, hf_Dn, he_f₀ hv₀_e⟩
            have hz_Dn : ι_ref (Pi.single v₀ 1) ∈ D_neg := by
              rw [← hCar_Dn]
              exact Set.mem_image_of_mem ι_ref ((hVert_iff_car K'.n tris_D_neg v₀).mp hv_Dn)
            exact hz_not_box (hDn_sub_cube hz_Dn)
          · have hv_Dp : v₀ ∈ surf2Verts K'.n tris_D_pos :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, f₀, hf_Dp, he_f₀ hv₀_e⟩
            have hz_Dp : ι_ref (Pi.single v₀ 1) ∈ D_pos := by
              rw [← hCar_Dp]
              exact Set.mem_image_of_mem ι_ref ((hVert_iff_car K'.n tris_D_pos v₀).mp hv_Dp)
            exact hz_not_box (hDp_sub_cube hz_Dp)
      have hf₀_pre : f₀ ∈ tris_pre :=
        hPerm_pre.mem_iff.mpr (List.mem_append_left _ hf₀_rem)
      rcases List.mem_filter.mp hf₀_pre with ⟨hf₀_ref, hf₀_sub_Cs_b⟩
      have he_sub_Cs : e ⊆ C_star_ref :=
        Finset.Subset.trans he_f₀ (of_decide_eq_true hf₀_sub_Cs_b)
      have he_sub_ref : e ⊆ X₀_ref :=
        Finset.Subset.trans he_f₀ (hSurfTri_props K' X₀_ref f₀ hf₀_ref).1
      have he_bdry_ref : e ∈ surf2BdryEdges K'.n (fc1SurfTris K' X₀_ref) :=
        (hBdryEdge_ref e he_card he_sub_ref).mp ⟨f_b, hf_b, he_fb⟩
      exact ⟨e, (hCompBdry_iff K' X₀_ref C_star_ref hCs_mem e).mpr ⟨he_sub_Cs, he_bdry_ref⟩⟩

  
  have hPerm_verts : ∀ {N : ℕ} {L₁ L₂ : List (Finset (Fin N))},
      List.Perm L₁ L₂ → surf2Verts N L₁ = surf2Verts N L₂ := by
    intro N L₁ L₂ hP
    ext v
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨f, hf, hv⟩ => ⟨f, hP.mem_iff.mp hf, hv⟩,
           fun ⟨f, hf, hv⟩ => ⟨f, hP.mem_iff.mpr hf, hv⟩⟩

  have hPerm_edges : ∀ {N : ℕ} {L₁ L₂ : List (Finset (Fin N))},
      List.Perm L₁ L₂ → surf2Edges N L₁ = surf2Edges N L₂ := by
    intro N L₁ L₂ hP
    ext e
    simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hc, f, hf, he⟩ => ⟨hc, f, hP.mem_iff.mp hf, he⟩,
           fun ⟨hc, f, hf, he⟩ => ⟨hc, f, hP.mem_iff.mpr hf, he⟩⟩

  have hPerm_chi : ∀ {N : ℕ} {L₁ L₂ : List (Finset (Fin N))},
      List.Perm L₁ L₂ → fc1edSurfChi N L₁ = fc1edSurfChi N L₂ := by
    intro N L₁ L₂ hP
    unfold fc1edSurfChi
    rw [hPerm_verts hP, hPerm_edges hP, hP.length_eq]

  have hApp_verts : ∀ (N : ℕ) (L₁ L₂ : List (Finset (Fin N))),
      surf2Verts N (L₁ ++ L₂) = surf2Verts N L₁ ∪ surf2Verts N L₂ := by
    intro N L₁ L₂
    ext v
    simp only [surf2Verts, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_append]
    constructor
    · rintro ⟨f, h1 | h2, hv⟩
      · exact Or.inl ⟨f, h1, hv⟩
      · exact Or.inr ⟨f, h2, hv⟩
    · rintro (⟨f, hf, hv⟩ | ⟨f, hf, hv⟩)
      · exact ⟨f, Or.inl hf, hv⟩
      · exact ⟨f, Or.inr hf, hv⟩

  have hApp_edges : ∀ (N : ℕ) (L₁ L₂ : List (Finset (Fin N))),
      surf2Edges N (L₁ ++ L₂) = surf2Edges N L₁ ∪ surf2Edges N L₂ := by
    intro N L₁ L₂
    ext e
    simp only [surf2Edges, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_append]
    constructor
    · rintro ⟨hc, f, h1 | h2, he⟩
      · exact Or.inl ⟨hc, f, h1, he⟩
      · exact Or.inr ⟨hc, f, h2, he⟩
    · rintro (⟨hc, f, hf, he⟩ | ⟨hc, f, hf, he⟩)
      · exact ⟨hc, f, Or.inl hf, he⟩
      · exact ⟨hc, f, Or.inr hf, he⟩

  have hApp_chi : ∀ (N : ℕ) (L₁ L₂ : List (Finset (Fin N))),
      fc1edSurfChi N (L₁ ++ L₂) =
        fc1edSurfChi N L₁ + fc1edSurfChi N L₂ -
          (((surf2Verts N L₁ ∩ surf2Verts N L₂).card : ℤ) -
           ((surf2Edges N L₁ ∩ surf2Edges N L₂).card : ℤ)) := by
    intro N L₁ L₂
    unfold fc1edSurfChi
    rw [hApp_verts, hApp_edges, List.length_append]
    have hV : (((surf2Verts N L₁ ∪ surf2Verts N L₂).card : ℤ) +
        ((surf2Verts N L₁ ∩ surf2Verts N L₂).card : ℤ)) =
        ((surf2Verts N L₁).card : ℤ) + ((surf2Verts N L₂).card : ℤ) := by
      exact_mod_cast Finset.card_union_add_card_inter (surf2Verts N L₁) (surf2Verts N L₂)
    have hE : (((surf2Edges N L₁ ∪ surf2Edges N L₂).card : ℤ) +
        ((surf2Edges N L₁ ∩ surf2Edges N L₂).card : ℤ)) =
        ((surf2Edges N L₁).card : ℤ) + ((surf2Edges N L₂).card : ℤ) := by
      exact_mod_cast Finset.card_union_add_card_inter (surf2Edges N L₁) (surf2Edges N L₂)
    push_cast
    linarith

  have hChi_pre_eq : fc1edCompChi K' X₀_ref C_star_ref = fc1edSurfChi K'.n tris_pre := by
    unfold fc1edCompChi fc1edSurfChi
    dsimp only [tris_pre]
    rw [hPre_verts]

  have hChi_post_comp : ∀ C' ∈ fc1SurfComps K' X₀',
      fc1edCompChi K' X₀' C' =
        fc1edSurfChi K'.n ((fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C'))) := by
    intro C' hC'
    unfold fc1edCompChi fc1edSurfChi
    dsimp only
    rw [hComp_surf2Verts K' X₀' C' hVerts' hC']

  let trisC_neg := (fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C'_neg))
  let trisC_pos := (fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C'_pos))

  have hSum_post_eq :
      (∑ C' ∈ postComps, fc1edCompChi K' X₀' C') = fc1edSurfChi K'.n tris_post_active := by
    by_cases hEq : C'_neg = C'_pos
    · have hPost_sing : postComps = {C'_neg} := by
        dsimp only [postComps]
        rw [hEq, Finset.pair_eq_singleton]
      rw [hPost_sing, Finset.sum_singleton, hChi_post_comp C'_neg hCn_mem]
      have hAct_eq_Cn : tris_post_active = trisC_neg := by
        dsimp only [tris_post_active, trisC_neg]
        refine List.filter_congr (fun f' hf' => ?_)
        have hiff := hActTri_iff f' hf'
        rw [← hEq, or_self] at hiff
        exact decide_eq_decide.mpr hiff
      rw [hAct_eq_Cn]
    · dsimp only [postComps]
      rw [Finset.sum_pair hEq, hChi_post_comp C'_neg hCn_mem, hChi_post_comp C'_pos hCp_mem]
      have hDisj_np : Disjoint C'_neg C'_pos :=
        hComp_disj K' X₀' C'_neg C'_pos hCn_mem hCp_mem hEq
      have hNodup_X0' : (fc1SurfTris K' X₀').Nodup :=
        (Finset.nodup_toList _).filter _
      have hNodup_act : tris_post_active.Nodup := hNodup_X0'.filter _
      have hNodup_Cn : trisC_neg.Nodup := hNodup_X0'.filter _
      have hNodup_Cp : trisC_pos.Nodup := hNodup_X0'.filter _
      have hDisj_lists : ∀ f ∈ trisC_neg, f ∉ trisC_pos := by
        intro f hf_n hf_p
        rcases List.mem_filter.mp hf_n with ⟨hf_X0', hfn_b⟩
        rcases List.mem_filter.mp hf_p with ⟨_, hfp_b⟩
        have hf_card : f.card = 3 := (hSurfTri_props K' X₀' f hf_X0').2.1
        obtain ⟨u, hu_f⟩ := Finset.card_pos.mp (by omega : 0 < f.card)
        exact Finset.disjoint_left.mp hDisj_np
          ((of_decide_eq_true hfn_b) hu_f) ((of_decide_eq_true hfp_b) hu_f)
      have hNodup_app : (trisC_neg ++ trisC_pos).Nodup :=
        List.nodup_append.mpr ⟨hNodup_Cn, hNodup_Cp, fun x hx1 _ hx2 hxy =>
          hDisj_lists x hx1 (hxy ▸ hx2)⟩
      have hToFin_eq : tris_post_active.toFinset = (trisC_neg ++ trisC_pos).toFinset := by
        ext f
        simp only [List.mem_toFinset, List.mem_append, tris_post_active, trisC_neg, trisC_pos,
          List.mem_filter, decide_eq_true_eq]
        exact ⟨fun ⟨hf, hd⟩ =>
            ((hActTri_iff f hf).mp hd).elim (fun h => Or.inl ⟨hf, h⟩) (fun h => Or.inr ⟨hf, h⟩),
          fun h => by
            rcases h with ⟨hf, hn⟩ | ⟨hf, hp⟩
            · exact ⟨hf, (hActTri_iff f hf).mpr (Or.inl hn)⟩
            · exact ⟨hf, (hActTri_iff f hf).mpr (Or.inr hp)⟩⟩
      have hPerm_act : List.Perm tris_post_active (trisC_neg ++ trisC_pos) :=
        List.perm_of_nodup_nodup_toFinset_eq hNodup_act hNodup_app hToFin_eq
      have hInterV_np : surf2Verts K'.n trisC_neg ∩ surf2Verts K'.n trisC_pos = ∅ := by
        rw [hComp_surf2Verts K' X₀' C'_neg hVerts' hCn_mem,
            hComp_surf2Verts K' X₀' C'_pos hVerts' hCp_mem]
        exact Finset.disjoint_iff_inter_eq_empty.mp hDisj_np
      have hInterE_np : surf2Edges K'.n trisC_neg ∩ surf2Edges K'.n trisC_pos = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr (fun e he => ?_)
        rcases Finset.mem_inter.mp he with ⟨he_n, he_p⟩
        rcases Finset.mem_filter.mp he_n with ⟨_, he_card, ⟨f₁, hf₁_n, he_f₁⟩⟩
        rcases Finset.mem_filter.mp he_p with ⟨_, _, ⟨f₂, hf₂_p, he_f₂⟩⟩
        obtain ⟨u, hu_e⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
        exact Finset.disjoint_left.mp hDisj_np
          ((of_decide_eq_true (List.mem_filter.mp hf₁_n).2) (he_f₁ hu_e))
          ((of_decide_eq_true (List.mem_filter.mp hf₂_p).2) (he_f₂ hu_e))
      rw [hPerm_chi hPerm_act, hApp_chi, hInterV_np, hInterE_np]
      simp only [Finset.card_empty, Nat.cast_zero, sub_zero]
      rfl

  have hEuler_bal :
      (∑ C' ∈ postComps, fc1edCompChi K' X₀' C') +
          fc1edSurfChi K'.n tris_A_left + fc1edSurfChi K'.n tris_A_right - 2 =
        fc1edCompChi K' X₀_ref C_star_ref +
          fc1edSurfChi K'.n tris_D_neg + fc1edSurfChi K'.n tris_D_pos := by
    have hPre1 := hPerm_chi hPerm_pre
    have hPre2 := hApp_chi K'.n tris_rem (tris_A_left ++ tris_A_right)
    have hPre3 := hApp_chi K'.n tris_A_left tris_A_right
    have hPost1 := hPerm_chi hPerm_post
    have hPost2 := hApp_chi K'.n tris_rem (tris_D_neg ++ tris_D_pos)
    have hPost3 := hApp_chi K'.n tris_D_neg tris_D_pos
    rw [hDisjV_D, hDisjE_D] at hPost3
    simp only [Finset.card_empty, Nat.cast_zero] at hPost3
    rw [hRimV_eq, hRimE_eq] at hPre2
    linarith [hSum_post_eq, hChi_pre_eq, hPre1, hPre2, hPre3, hSeam_LR, hPost1, hPost2, hPost3]

  exact ⟨C'_neg, C'_pos, hCn_mem, hCp_mem, hDisj_post, hComps_eq, hSep_cov, hBdry_iff, hEuler_bal⟩


theorem cut2ad_patch_seams_rims_and_postcomps_euler : FC1SPSquarePatchToolkit →
    ∀ (K₁ : ZHCombMan3)
      (X₀₁ C_star₁ : Finset (Fin K₁.n))
      (E_box₁ : R3 → (Fin K₁.n → ℝ))
      (K' : ZHCombMan3)
      (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
      (C_star_ref : Finset (Fin K'.n))
      (bystanders : Finset (Finset (Fin K'.n))),
      let S_all := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
      let S_Cstar := surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C_star₁)))
      let A_open := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧ |q 2| < 3 / 4}
      let A_left := {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧ |q 2| ≤ 3 / 4 ∧ q 0 ≤ 0}
      let A_right := {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧ |q 2| ≤ 3 / 4 ∧ 0 ≤ q 0}
      let D_neg := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = -(3 / 4 : ℝ)}
      let D_pos := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = (3 / 4 : ℝ)}
      let X₀_ref := cut2adX0Ref K₁ X₀₁ K' ι_ref
      let X₀' := cut2adX0Prime K₁ X₀₁ E_box₁ K' ι_ref
      let tris_pre := (fc1SurfTris K' X₀_ref).filter (fun f => decide (f ⊆ C_star_ref))
      let tris_rem := tris_pre.filter (fun f' =>
        @decide (ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all \ A_open) (Classical.propDecidable _))
      let tris_A_left := tris_pre.filter (fun f' =>
        @decide (ι_ref '' zhSimplexCarrier K'.n f' ⊆ E_box₁ '' A_left) (Classical.propDecidable _))
      let tris_A_right := tris_pre.filter (fun f' =>
        @decide (ι_ref '' zhSimplexCarrier K'.n f' ⊆ E_box₁ '' A_right) (Classical.propDecidable _))
      let tris_D_neg := (fc1SurfTris K' X₀').filter (fun f' =>
        @decide (ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_neg) (Classical.propDecidable _))
      let tris_D_pos := (fc1SurfTris K' X₀').filter (fun f' =>
        @decide (ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_pos) (Classical.propDecidable _))
      let tris_post_active := (fc1SurfTris K' X₀').filter (fun f' => decide (Disjoint f' (bystanders.biUnion id)))
      let compHasBdry := fun (M : ZHCombMan3) (X C : Finset (Fin M.n)) =>
        (surf2BdryEdges M.n ((fc1SurfTris M X).filter (fun f => decide (f ⊆ C)))).Nonempty
      IsFC1CombMan3 K' →
      Set.InjOn ι_ref K'.carrier →
      ι_ref '' K'.carrier = K₁.carrier →
      ι_ref '' K'.bdryCarrier = K₁.bdryCarrier →
      ContinuousOn E_box₁ (closedCube3 1) →
      Set.InjOn E_box₁ (closedCube3 1) →
      E_box₁ '' closedCube3 1 ⊆ K₁.carrier \ K₁.bdryCarrier →
      (∀ q ∈ closedCube3 1, E_box₁ q ∈ S_all ↔ max (|q 0|) (|q 1|) = 3 / 4) →
      (∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) = 3 / 4 → E_box₁ q ∈ S_Cstar) →
      surf2Verts K'.n (fc1SurfTris K' X₀') = X₀' →
      (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ X₀' →
        ((∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧ e ⊆ f_b) ↔
          e ∈ surf2BdryEdges K'.n (fc1SurfTris K' X₀'))) →
      (∀ e ∈ surf2Edges K'.n (fc1SurfTris K' X₀'),
        ((fc1SurfTris K' X₀').filter (fun f => decide (e ⊆ f))).length = 1 ∨
        ((fc1SurfTris K' X₀').filter (fun f => decide (e ⊆ f))).length = 2) →
      Cut2ADSurgeryCoreSpec K₁ X₀₁ E_box₁ K' ι_ref →
      C_star_ref ∈ fc1SurfComps K' X₀_ref →
      bystanders = (fc1SurfComps K' X₀_ref).erase C_star_ref →
      surf2Verts K'.n tris_pre = C_star_ref →
      ι_ref '' surf2Carrier K'.n tris_pre = S_Cstar →
      (∀ f' ∈ fc1SurfTris K' X₀_ref,
        (ι_ref '' zhSimplexCarrier K'.n f' ∩ S_Cstar).Nonempty → f' ⊆ C_star_ref) →
      (∀ C_r ∈ bystanders,
        C_r ∈ fc1SurfComps K' X₀' ∧
        Disjoint (ι_ref '' surf2Carrier K'.n ((fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C_r))))
          (E_box₁ '' closedCube3 1) ∧
        (∀ f' ∈ fc1SurfTris K' X₀', (f' ∩ C_r).Nonempty → f' ⊆ C_r)) →
      (∀ v' ∈ X₀' \ bystanders.biUnion id,
        v' ∈ C_star_ref ∨ ι_ref (Pi.single v' 1) ∈ D_neg ∪ D_pos) →
      surf2Carrier K'.n tris_rem ⊆ K'.carrier →
      surf2Carrier K'.n tris_A_left ⊆ K'.carrier →
      surf2Carrier K'.n tris_A_right ⊆ K'.carrier →
      surf2Carrier K'.n tris_D_neg ⊆ K'.carrier →
      surf2Carrier K'.n tris_D_pos ⊆ K'.carrier →
      ι_ref '' surf2Carrier K'.n tris_rem = S_Cstar \ A_open →
      ι_ref '' surf2Carrier K'.n tris_A_left = E_box₁ '' A_left →
      ι_ref '' surf2Carrier K'.n tris_A_right = E_box₁ '' A_right →
      ι_ref '' surf2Carrier K'.n tris_D_neg = D_neg →
      ι_ref '' surf2Carrier K'.n tris_D_pos = D_pos →
      (∀ f' ∈ tris_rem, f' ∈ fc1SurfTris K' X₀') →
      List.Perm tris_pre (tris_rem ++ (tris_A_left ++ tris_A_right)) →
      List.Perm tris_post_active (tris_rem ++ (tris_D_neg ++ tris_D_pos)) →
      (∀ s' : Finset (Fin K'.n), s'.Nonempty →
        (∃ t' ∈ K'.tets, s' ⊆ zhTetFinset t') →
        (ι_ref '' zhSimplexCarrier K'.n s' ∩ E_box₁ '' closedCube3 (3 / 4)).Nonempty →
        ∃ Q_s : (Fin K'.n → ℝ) →ᵃ[ℝ] R3,
          (∀ w ∈ zhSimplexCarrier K'.n s',
            Q_s w ∈ closedCube3 (7 / 8) ∧ E_box₁ (Q_s w) = ι_ref w) ∧
          (∀ i : Fin 3, ∀ c ∈ ([-(3 / 4 : ℝ), 0, (3 / 4 : ℝ)] : List ℝ),
            (∀ w ∈ zhSimplexCarrier K'.n s', Q_s w i ≤ c) ∨
            (∀ w ∈ zhSimplexCarrier K'.n s', c ≤ Q_s w i)) ∧
          ((∀ w ∈ zhSimplexCarrier K'.n s', Q_s w 0 - Q_s w 1 ≤ 0) ∨
           (∀ w ∈ zhSimplexCarrier K'.n s', 0 ≤ Q_s w 0 - Q_s w 1)) ∧
          ((∀ w ∈ zhSimplexCarrier K'.n s', Q_s w 0 + Q_s w 1 ≤ 0) ∨
           (∀ w ∈ zhSimplexCarrier K'.n s', 0 ≤ Q_s w 0 + Q_s w 1))) →
      IsFC1SContractiblePatch K'.n tris_D_neg ∧
      IsFC1SContractiblePatch K'.n tris_D_pos ∧
      IsFC1SContractiblePatch K'.n tris_A_left ∧
      IsFC1SContractiblePatch K'.n tris_A_right ∧
      ∃ (C'_neg C'_pos : Finset (Fin K'.n)),
        let postComps : Finset (Finset (Fin K'.n)) := {C'_neg, C'_pos}
        C'_neg ∈ fc1SurfComps K' X₀' ∧
        C'_pos ∈ fc1SurfComps K' X₀' ∧
        Disjoint bystanders postComps ∧
        fc1SurfComps K' X₀' = bystanders ∪ postComps ∧
        (C'_neg ≠ C'_pos →
          let trisC_neg := (fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C'_neg))
          let trisC_pos := (fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C'_pos))
          (∀ f ∈ tris_D_neg, f ∈ trisC_neg) ∧
          (∀ f ∈ trisC_neg, f ∈ tris_rem ∨ f ∈ tris_D_neg) ∧
          (∀ f ∈ tris_D_pos, f ∈ trisC_pos) ∧
          (∀ f ∈ trisC_pos, f ∈ tris_rem ∨ f ∈ tris_D_pos)) ∧
        (compHasBdry K' X₀_ref C_star_ref ↔ ∃ C' ∈ postComps, compHasBdry K' X₀' C') ∧
        (∑ C' ∈ postComps, fc1edCompChi K' X₀' C') +
            fc1edSurfChi K'.n tris_A_left + fc1edSurfChi K'.n tris_A_right - 2 =
          fc1edCompChi K' X₀_ref C_star_ref +
            fc1edSurfChi K'.n tris_D_neg + fc1edSurfChi K'.n tris_D_pos :=
by
  intro hTk K₁ X₀₁ C_star₁ E_box₁ K' ι_ref C_star_ref bystanders
    S_all S_Cstar A_open A_left A_right D_neg D_pos X₀_ref X₀'
    tris_pre tris_rem tris_A_left tris_A_right tris_D_neg tris_D_pos
    tris_post_active compHasBdry
    hMan' hInj_ref hImg_car hImg_bdry hE_cont hE_inj hE_sub hE_Sall hE_SCstar
    hVerts' hBdryEdge' hMult' hCore
    hCs_mem hBys_eq hPre_verts hPre_car hPre_hit hBys_props hAct_verts
    hSub_rem hSub_AL hSub_AR hSub_Dn hSub_Dp
    hCar_rem hCar_AL hCar_AR hCar_Dn hCar_Dp
    hRem_in_post hPerm_pre hPerm_post hQ_box
  rcases hCore with ⟨_, _, _, hBdryEdge_ref, hMult_ref, hMem_ref_iff, _, hMem_post_iff, _, _⟩
  have hNodup_ref : (fc1SurfTris K' X₀_ref).Nodup := (Finset.nodup_toList _).filter _
  have hNodup_post : (fc1SurfTris K' X₀').Nodup := (Finset.nodup_toList _).filter _
  have hNodup_pre : tris_pre.Nodup := hNodup_ref.filter _
  have hNodup_AL : tris_A_left.Nodup := hNodup_pre.filter _
  have hNodup_AR : tris_A_right.Nodup := hNodup_pre.filter _
  have hNodup_Dn : tris_D_neg.Nodup := hNodup_post.filter _
  have hNodup_Dp : tris_D_pos.Nodup := hNodup_post.filter _
  have hAL_in_ref : ∀ f ∈ tris_A_left, f ∈ fc1SurfTris K' X₀_ref :=
    fun f hf => (List.mem_filter.mp (List.mem_filter.mp hf).1).1
  have hAR_in_ref : ∀ f ∈ tris_A_right, f ∈ fc1SurfTris K' X₀_ref :=
    fun f hf => (List.mem_filter.mp (List.mem_filter.mp hf).1).1
  have hDn_in_post : ∀ f ∈ tris_D_neg, f ∈ fc1SurfTris K' X₀' :=
    fun f hf => (List.mem_filter.mp hf).1
  have hDp_in_post : ∀ f ∈ tris_D_pos, f ∈ fc1SurfTris K' X₀' :=
    fun f hf => (List.mem_filter.mp hf).1
  have hCardTet_AL : ∀ f ∈ tris_A_left, f.card = 3 ∧ ∃ t' ∈ K'.tets, f ⊆ zhTetFinset t' := by
    intro f hf
    rcases (hMem_ref_iff f).mp (hAL_in_ref f hf) with ⟨hc, ht, _⟩
    exact ⟨hc, ht⟩
  have hCardTet_AR : ∀ f ∈ tris_A_right, f.card = 3 ∧ ∃ t' ∈ K'.tets, f ⊆ zhTetFinset t' := by
    intro f hf
    rcases (hMem_ref_iff f).mp (hAR_in_ref f hf) with ⟨hc, ht, _⟩
    exact ⟨hc, ht⟩
  have hCardTet_Dn : ∀ f ∈ tris_D_neg, f.card = 3 ∧ ∃ t' ∈ K'.tets, f ⊆ zhTetFinset t' := by
    intro f hf
    rcases (hMem_post_iff f).mp (hDn_in_post f hf) with ⟨hc, ht, _⟩
    exact ⟨hc, ht⟩
  have hCardTet_Dp : ∀ f ∈ tris_D_pos, f.card = 3 ∧ ∃ t' ∈ K'.tets, f ⊆ zhTetFinset t' := by
    intro f hf
    rcases (hMem_post_iff f).mp (hDp_in_post f hf) with ⟨hc, ht, _⟩
    exact ⟨hc, ht⟩
  have hNeTet_AL : ∀ f ∈ tris_A_left, f.Nonempty ∧ ∃ t' ∈ K'.tets, f ⊆ zhTetFinset t' := by
    intro f hf
    rcases hCardTet_AL f hf with ⟨hc, ht⟩
    exact ⟨Finset.card_pos.mp (by omega), ht⟩
  have hNeTet_AR : ∀ f ∈ tris_A_right, f.Nonempty ∧ ∃ t' ∈ K'.tets, f ⊆ zhTetFinset t' := by
    intro f hf
    rcases hCardTet_AR f hf with ⟨hc, ht⟩
    exact ⟨Finset.card_pos.mp (by omega), ht⟩
  have hNeTet_Dn : ∀ f ∈ tris_D_neg, f.Nonempty ∧ ∃ t' ∈ K'.tets, f ⊆ zhTetFinset t' := by
    intro f hf
    rcases hCardTet_Dn f hf with ⟨hc, ht⟩
    exact ⟨Finset.card_pos.mp (by omega), ht⟩
  have hNeTet_Dp : ∀ f ∈ tris_D_pos, f.Nonempty ∧ ∃ t' ∈ K'.tets, f ⊆ zhTetFinset t' := by
    intro f hf
    rcases hCardTet_Dp f hf with ⟨hc, ht⟩
    exact ⟨Finset.card_pos.mp (by omega), ht⟩
  rcases cut2ad_four_surgical_patches_square_homeos_and_aff
      K₁ E_box₁ K' ι_ref tris_A_left tris_A_right tris_D_neg tris_D_pos
      hTk hInj_ref hE_cont hE_inj
      hNeTet_AL hNeTet_AR hNeTet_Dn hNeTet_Dp
      hSub_AL hSub_AR hSub_Dn hSub_Dp
      hCar_AL hCar_AR hCar_Dn hCar_Dp hQ_box with
    ⟨⟨φ_Dn, ψ_Dn, hCφ_Dn, hCψ_Dn, hMφ_Dn, hMψ_Dn, hLI_Dn, hRI_Dn, hAff_Dn⟩,
     ⟨φ_Dp, ψ_Dp, hCφ_Dp, hCψ_Dp, hMφ_Dp, hMψ_Dp, hLI_Dp, hRI_Dp, hAff_Dp⟩,
     ⟨φ_AL, ψ_AL, hCφ_AL, hCψ_AL, hMφ_AL, hMψ_AL, hLI_AL, hRI_AL, hAff_AL⟩,
     ⟨φ_AR, ψ_AR, hCφ_AR, hCψ_AR, hMφ_AR, hMψ_AR, hLI_AR, hRI_AR, hAff_AR⟩⟩
  have hPatch_Dn : IsFC1SContractiblePatch K'.n tris_D_neg :=
    cut2ad_proper_affine_square_patch_engine K'.n (fc1SurfTris K' X₀') tris_D_neg φ_Dn ψ_Dn
      hTk hNodup_Dn (fun f hf => (hCardTet_Dn f hf).1) hDn_in_post hMult'
      hCφ_Dn hCψ_Dn hMφ_Dn hMψ_Dn hLI_Dn hRI_Dn hAff_Dn
  have hPatch_Dp : IsFC1SContractiblePatch K'.n tris_D_pos :=
    cut2ad_proper_affine_square_patch_engine K'.n (fc1SurfTris K' X₀') tris_D_pos φ_Dp ψ_Dp
      hTk hNodup_Dp (fun f hf => (hCardTet_Dp f hf).1) hDp_in_post hMult'
      hCφ_Dp hCψ_Dp hMφ_Dp hMψ_Dp hLI_Dp hRI_Dp hAff_Dp
  have hPatch_AL : IsFC1SContractiblePatch K'.n tris_A_left :=
    cut2ad_proper_affine_square_patch_engine K'.n (fc1SurfTris K' X₀_ref) tris_A_left φ_AL ψ_AL
      hTk hNodup_AL (fun f hf => (hCardTet_AL f hf).1) hAL_in_ref hMult_ref
      hCφ_AL hCψ_AL hMφ_AL hMψ_AL hLI_AL hRI_AL hAff_AL
  have hPatch_AR : IsFC1SContractiblePatch K'.n tris_A_right :=
    cut2ad_proper_affine_square_patch_engine K'.n (fc1SurfTris K' X₀_ref) tris_A_right φ_AR ψ_AR
      hTk hNodup_AR (fun f hf => (hCardTet_AR f hf).1) hAR_in_ref hMult_ref
      hCφ_AR hCψ_AR hMφ_AR hMψ_AR hLI_AR hRI_AR hAff_AR
  have hSCstar_sub : S_Cstar ⊆ S_all := by
    intro w hw
    rcases hw with ⟨f, hf, hwf⟩
    exact ⟨f, (List.mem_filter.mp hf).1, hwf⟩
  have hDisj_LR : Disjoint tris_A_left.toFinset tris_A_right.toFinset := by
    have h1 : (tris_rem ++ (tris_A_left ++ tris_A_right)).Nodup :=
      hPerm_pre.nodup_iff.mp hNodup_pre
    have h2 : (tris_A_left ++ tris_A_right).Nodup := (List.nodup_append'.mp h1).2.1
    have h3 : tris_A_left.Disjoint tris_A_right := (List.nodup_append'.mp h2).2.2
    exact Finset.disjoint_left.mpr (fun f hfL hfR =>
      h3 (List.mem_toFinset.mp hfL) (List.mem_toFinset.mp hfR))
  rcases cut2ad_seam_and_rim_intersections_card
      K₁ S_all S_Cstar E_box₁ K' ι_ref
      tris_rem tris_A_left tris_A_right tris_D_neg tris_D_pos
      hInj_ref hE_cont hE_inj hSCstar_sub hE_Sall hE_SCstar
      hCardTet_AL hCardTet_AR hDisj_LR
      hSub_rem hSub_AL hSub_AR hSub_Dn hSub_Dp
      hCar_rem hCar_AL hCar_AR hCar_Dn hCar_Dp hQ_box with
    ⟨hDisjV_D, hDisjE_D, hSeam_LR, hRimV_eq, hRimE_eq⟩
  have hPost := cut2ad_postcomps_first_exit_bdry_and_euler
      K₁ X₀₁ E_box₁ K' ι_ref C_star_ref bystanders
      tris_rem tris_A_left tris_A_right tris_D_neg tris_D_pos
      hInj_ref hImg_bdry hE_inj hE_sub hVerts' hBdryEdge_ref hBdryEdge'
      hCs_mem hBys_eq hPre_verts hBys_props hAct_verts
      hSub_AL hSub_AR hSub_Dn hSub_Dp
      hCar_AL hCar_AR hCar_Dn hCar_Dp
      hRem_in_post hDn_in_post hDp_in_post
      hPerm_pre hPerm_post
      hPatch_Dn hPatch_Dp hPatch_AL
      hDisjV_D hDisjE_D hSeam_LR hRimV_eq hRimE_eq
  exact ⟨hPatch_Dn, hPatch_Dp, hPatch_AL, hPatch_AR, hPost⟩


theorem cut2ad_surgered_patch_decomp_and_euler_jump : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (r₂ r₃ c₁ : ℝ)
      (K₁ : ZHCombMan3)
      (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (T_K₁_m T_K₁_p S_mid_K₁ : Set (Fin K₁.n → ℝ))
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (X₀₁ C_star₁ : Finset (Fin K₁.n))
      (ψ_K₁ : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ))
      (σ_attach α_mid δ_surg : ℝ)
      (E_box₁ : R3 → (Fin K₁.n → ℝ))
      (u_box : R3 → ℝ)
      (cells_E₁ : List PolyCell3)
      (t_of_cell₁ : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (M_grid : ℕ)
      (ℒ : List (Fin K₁.n → ℝ))
      (K' : ZHCombMan3)
      (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (T_K'_m T_K'_p S_mid_K' : Set (Fin K'.n → ℝ))
      (v_r2_K' v_r3_K' : Fin 4 → Fin K'.n)
      (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
      let X₀' := cut2adX0Prime K₁ X₀₁ E_box₁ K' ι_ref
      IsFC1CombMan3 K₁ →
      surf2Verts K₁.n (fc1SurfTris K₁ X₀₁) = X₀₁ →
      (∀ t ∈ K₁.tets, ¬ (zhTetFinset t ⊆ X₀₁)) →
      (∀ e : Finset (Fin K₁.n), e.card = 2 → e ⊆ X₀₁ →
        (∃ t ∈ K₁.tets, e ⊆ zhTetFinset t) → e ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁)) →
      (∀ e : Finset (Fin K₁.n), e.card = 2 → e ⊆ X₀₁ →
        ((∃ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b ∧ e ⊆ f_b) ↔
          e ∈ surf2BdryEdges K₁.n (fc1SurfTris K₁ X₀₁))) →
      (∀ f ∈ fc1SurfTris K₁ X₀₁, ¬ K₁.isBdryFace f) →
      (∀ e ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
        ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (e ⊆ f))).length = 1 ∨
        ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (e ⊆ f))).length = 2) →
      Cut2ADIsolated2HandleSpec W₁₁ t₀ X₁ r₃ c₁ K₁ ι_K₁ v_r2_1 v_r3_1 X₀₁ ψ_K₁
        C_star₁ σ_attach α_mid E_box₁ u_box cells_E₁ t_of_cell₁ →
      Cut2ADShellPreservingArrSpec W₁₁ t₀ K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁
        r₂ r₃ v_r2_1 v_r3_1 δ_surg (cut2adHandleFuncs E_box₁ cells_E₁ t_of_cell₁)
        M_grid ℒ K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' ι_ref →
      surf2Verts K'.n (fc1SurfTris K' X₀') = X₀' →
      (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ X₀' →
        ((∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧ e ⊆ f_b) ↔
          e ∈ surf2BdryEdges K'.n (fc1SurfTris K' X₀'))) →
      (∀ e ∈ surf2Edges K'.n (fc1SurfTris K' X₀'),
        ((fc1SurfTris K' X₀').filter (fun f => decide (e ⊆ f))).length = 1 ∨
        ((fc1SurfTris K' X₀').filter (fun f => decide (e ⊆ f))).length = 2) →
      Cut2ADSurgeryCoreSpec K₁ X₀₁ E_box₁ K' ι_ref →
      Cut2ADPatchEulerDecomp K₁ X₀₁ C_star₁ K' X₀' :=
by
  classical
  intro hArr W₁₁ t₀ X₁ r₂ r₃ c₁ K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1
    X₀₁ C_star₁ ψ_K₁ σ_attach α_mid δ_surg E_box₁ u_box cells_E₁ t_of_cell₁
    M_grid ℒ K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' ι_ref
    X₀' hMan₁ hVerts₁ hNo4₁ hNoChord₁ hBdryEdge₁ hNotBdry₁ hMult₁
    hIso hRef hVerts' hBdryEdge' hMult' hCore
  have hTk : FC1SPSquarePatchToolkit := fc1sp_square_homeo_patch_and_bdry_links
  have hChi1 := fc1ed_contractible_patch_euler_one
  rcases cut2ad_presurgery_subdiv_invariance_and_bystanders hTk hChi1
      W₁₁ t₀ X₁ r₂ r₃ c₁ K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1
      X₀₁ C_star₁ ψ_K₁ σ_attach α_mid δ_surg E_box₁ u_box cells_E₁ t_of_cell₁
      M_grid ℒ K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' ι_ref
      hMan₁ hVerts₁ hNo4₁ hNoChord₁ hBdryEdge₁ hNotBdry₁ hMult₁
      hIso hRef hVerts' hBdryEdge' hMult' hCore with
    ⟨C_star_ref, bystanders, hCs_mem, hBys_eq, hPre_verts, hPre_car, hPre_hit,
     hChi_pre, hBdry_pre, hBys_props, hAct_verts, hWt_bys⟩
  rcases cut2ad_box_trap_and_sliver_safe_patch_carriers hArr hTk
      W₁₁ t₀ X₁ r₂ r₃ c₁ K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1
      X₀₁ C_star₁ ψ_K₁ σ_attach α_mid δ_surg E_box₁ u_box cells_E₁ t_of_cell₁
      M_grid ℒ K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' ι_ref
      C_star_ref bystanders
      hMan₁ hVerts₁ hNo4₁ hNoChord₁ hBdryEdge₁ hNotBdry₁ hMult₁
      hIso hRef hVerts' hBdryEdge' hMult' hCore
      hCs_mem hBys_eq hPre_verts hPre_car hPre_hit hBys_props with
    ⟨hSub_rem, hSub_AL, hSub_AR, hSub_Dn, hSub_Dp,
     hCar_rem, hCar_AL, hCar_AR, hCar_Dn, hCar_Dp,
     hRem_in_post, hPerm_pre, hPerm_post, hQ_box⟩
  rcases hIso with ⟨_, _, hHandle, _⟩
  rcases hHandle with
    ⟨_, _, _, _, _, _, _, hE_cont, hE_inj, hE_sub, _, _, _, hE_Sall, hE_SCstar, hE_notNull, _⟩
  rcases hRef with ⟨hMan', _, _, _, _, _, _, hInj_ref, hImg_car, hImg_bdry, _⟩
  rcases cut2ad_patch_seams_rims_and_postcomps_euler hTk
      K₁ X₀₁ C_star₁ E_box₁ K' ι_ref C_star_ref bystanders
      hMan' hInj_ref hImg_car hImg_bdry hE_cont hE_inj hE_sub hE_Sall hE_SCstar
      hVerts' hBdryEdge' hMult' hCore
      hCs_mem hBys_eq hPre_verts hPre_car hPre_hit hBys_props hAct_verts
      hSub_rem hSub_AL hSub_AR hSub_Dn hSub_Dp
      hCar_rem hCar_AL hCar_AR hCar_Dn hCar_Dp
      hRem_in_post hPerm_pre hPerm_post hQ_box with
    ⟨hPatch_Dn, hPatch_Dp, hPatch_AL, hPatch_AR,
     C'_neg, C'_pos, hCn_mem, hCp_mem, hDisj_post, hComps_eq,
     hSep_cov, hBdry_post, hEuler_bal⟩
  let S_all := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
  let S_Cstar := surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C_star₁)))
  let A_open := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧ |q 2| < 3 / 4}
  let D_neg := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = -(3 / 4 : ℝ)}
  let D_pos := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = (3 / 4 : ℝ)}
  let X₀_ref := cut2adX0Ref K₁ X₀₁ K' ι_ref
  let tris_pre := (fc1SurfTris K' X₀_ref).filter (fun f => decide (f ⊆ C_star_ref))
  let tris_rem := tris_pre.filter (fun f' =>
    @decide (ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all \ A_open) (Classical.propDecidable _))
  let tris_D_neg := (fc1SurfTris K' X₀').filter (fun f' =>
    @decide (ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_neg) (Classical.propDecidable _))
  let tris_D_pos := (fc1SurfTris K' X₀').filter (fun f' =>
    @decide (ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_pos) (Classical.propDecidable _))
  have hChi_Dn : fc1edSurfChi K'.n tris_D_neg = 1 := hChi1 K'.n tris_D_neg hPatch_Dn
  have hChi_Dp : fc1edSurfChi K'.n tris_D_pos = 1 := hChi1 K'.n tris_D_pos hPatch_Dp
  have hChi_AL : fc1edSurfChi K'.n _ = 1 := hChi1 K'.n _ hPatch_AL
  have hChi_AR : fc1edSurfChi K'.n _ = 1 := hChi1 K'.n _ hPatch_AR
  have hChi_jump :
      (∑ C' ∈ ({C'_neg, C'_pos} : Finset (Finset (Fin K'.n))), fc1edCompChi K' X₀' C') =
        fc1edCompChi K₁ X₀₁ C_star₁ + 2 := by
    linarith [hEuler_bal, hChi_pre, hChi_Dn, hChi_Dp, hChi_AL, hChi_AR]
  let ζ : ℝ → ℝ := fun t => (1 / 2 : ℝ) * t + max (-(1 / 2 : ℝ)) (min (1 / 2 : ℝ) t)
  let τ : R3 → R3 := fun u => BraidClosure.mkR3 ((3 / 4 : ℝ) * u 0) ((3 / 4 : ℝ) * u 1) (ζ (u 2))
  let E_safe : R3 → (Fin K₁.n → ℝ) := fun u => E_box₁ (τ u)
  have hmk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun x y z => by
    simp [BraidClosure.mkR3]
  have hmk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun x y z => by
    simp [BraidClosure.mkR3]
  have hmk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun x y z => by
    simp [BraidClosure.mkR3]
  have hζ_mid : ∀ t : ℝ, -(1 / 2 : ℝ) ≤ t → t ≤ (1 / 2 : ℝ) → ζ t = (3 / 2 : ℝ) * t := by
    intro t ht1 ht2
    dsimp only [ζ]
    rw [min_eq_right ht2, max_eq_right ht1]
    ring
  have hζ_strict : StrictMono ζ := fun a b hab => by
    have hclamp : max (-(1 / 2 : ℝ)) (min (1 / 2 : ℝ) a) ≤
        max (-(1 / 2 : ℝ)) (min (1 / 2 : ℝ) b) :=
      max_le_max le_rfl (min_le_min le_rfl (le_of_lt hab))
    dsimp only [ζ]
    linarith
  have hζ_inj : Function.Injective ζ := hζ_strict.injective
  have hζ_cont : Continuous ζ :=
    (continuous_const.mul continuous_id).add
      (continuous_const.max (continuous_const.min continuous_id))
  have hτ_cont : Continuous τ := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi (fun i => ?_))
    fin_cases i
    · change Continuous (fun u : R3 => (3 / 4 : ℝ) * u 0)
      exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)
    · change Continuous (fun u : R3 => (3 / 4 : ℝ) * u 1)
      exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)
    · change Continuous (fun u : R3 => ζ (u 2))
      exact hζ_cont.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
  have hτ_maps : Set.MapsTo τ (closedCube3 1) (closedCube3 1) := by
    intro u hu i
    have hu0 : |u 0| ≤ 1 := hu 0
    have hu1 : |u 1| ≤ 1 := hu 1
    have hu2 : |u 2| ≤ 1 := hu 2
    fin_cases i
    · change |(τ u) 0| ≤ 1
      dsimp only [τ]
      rw [hmk0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
      linarith
    · change |(τ u) 1| ≤ 1
      dsimp only [τ]
      rw [hmk1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
      linarith
    · change |(τ u) 2| ≤ 1
      dsimp only [τ]
      rw [hmk2, abs_le]
      rw [abs_le] at hu2
      have hmin_le : min (1 / 2 : ℝ) (u 2) ≤ 1 / 2 := min_le_left _ _
      have hmax_le : max (-(1 / 2 : ℝ)) (min (1 / 2 : ℝ) (u 2)) ≤ 1 / 2 :=
        max_le (by norm_num) hmin_le
      have hmax_ge : -(1 / 2 : ℝ) ≤ max (-(1 / 2 : ℝ)) (min (1 / 2 : ℝ) (u 2)) :=
        le_max_left _ _
      dsimp only [ζ]
      constructor <;> linarith
  have hτ_inj : Function.Injective τ := by
    intro u v huv
    have h0 : (τ u) 0 = (τ v) 0 := congrArg (fun x : R3 => x 0) huv
    have h1 : (τ u) 1 = (τ v) 1 := congrArg (fun x : R3 => x 1) huv
    have h2 : (τ u) 2 = (τ v) 2 := congrArg (fun x : R3 => x 2) huv
    dsimp only [τ] at h0 h1 h2
    rw [hmk0, hmk0] at h0
    rw [hmk1, hmk1] at h1
    rw [hmk2, hmk2] at h2
    have hu0 : u 0 = v 0 := by linarith
    have hu1 : u 1 = v 1 := by linarith
    have hu2 : u 2 = v 2 := hζ_inj h2
    ext i
    fin_cases i
    · exact hu0
    · exact hu1
    · exact hu2
  have hmax34 : ∀ a b : ℝ,
      max (|(3 / 4 : ℝ) * a|) (|(3 / 4 : ℝ) * b|) = (3 / 4 : ℝ) * max (|a|) (|b|) := by
    intro a b
    have h1 : |(3 / 4 : ℝ) * a| = (3 / 4 : ℝ) * |a| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    have h2 : |(3 / 4 : ℝ) * b| = (3 / 4 : ℝ) * |b| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    rw [h1, h2]
    rcases le_total (|a|) (|b|) with hab | hba
    · rw [max_eq_right hab, max_eq_right (by linarith : (3 / 4 : ℝ) * |a| ≤ (3 / 4 : ℝ) * |b|)]
    · rw [max_eq_left hba, max_eq_left (by linarith : (3 / 4 : ℝ) * |b| ≤ (3 / 4 : ℝ) * |a|)]
  have hEsafe_cont : ContinuousOn E_safe (closedCube3 1) :=
    hE_cont.comp hτ_cont.continuousOn hτ_maps
  have hEsafe_inj : Set.InjOn E_safe (closedCube3 1) :=
    hE_inj.comp hτ_inj.injOn hτ_maps
  have hEsafe_sub : E_safe '' closedCube3 1 ⊆ K₁.carrier := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hE_sub ⟨τ u, hτ_maps hu, rfl⟩).1
  have hEsafe_Sall : ∀ u ∈ closedCube3 1, E_safe u ∈ S_all ↔ max (|u 0|) (|u 1|) = 1 := by
    intro u hu
    have h1 := hE_Sall (τ u) (hτ_maps hu)
    dsimp only [E_safe]
    rw [h1]
    dsimp only [τ]
    rw [hmk0, hmk1, hmax34]
    constructor <;> intro h <;> linarith
  have hEsafe_SCstar : ∀ u ∈ closedCube3 1, max (|u 0|) (|u 1|) = 1 → E_safe u ∈ S_Cstar := by
    intro u hu hmu
    apply hE_SCstar (τ u) (hτ_maps hu)
    dsimp only [τ]
    rw [hmk0, hmk1, hmax34, hmu]
    ring
  have hrim_z : ∀ s : ℝ, (zhSqRim s) 2 = 0 := by
    intro s
    unfold zhSqRim
    split_ifs <;> exact hmk2 _ _ _
  have hτ_rim : ∀ s : ℝ, τ (zhSqRim s) = (3 / 4 : ℝ) • zhSqRim s := by
    intro s
    ext i
    fin_cases i
    · change (τ (zhSqRim s)) 0 = ((3 / 4 : ℝ) • zhSqRim s) 0
      dsimp only [τ]
      rw [hmk0, PiLp.smul_apply, smul_eq_mul]
    · change (τ (zhSqRim s)) 1 = ((3 / 4 : ℝ) • zhSqRim s) 1
      dsimp only [τ]
      rw [hmk1, PiLp.smul_apply, smul_eq_mul]
    · change (τ (zhSqRim s)) 2 = ((3 / 4 : ℝ) • zhSqRim s) 2
      dsimp only [τ]
      rw [hmk2, PiLp.smul_apply, smul_eq_mul, hrim_z s,
        hζ_mid 0 (by norm_num) (by norm_num)]
      ring
  have hEsafe_notNull : ¬ IsZHNullhomotopicLoopIn S_Cstar (fun s => E_safe (zhSqRim s)) := by
    have hfun : (fun s => E_safe (zhSqRim s)) = (fun s => E_box₁ ((3 / 4 : ℝ) • zhSqRim s)) := by
      funext s
      dsimp only [E_safe]
      rw [hτ_rim s]
    rw [hfun]
    exact hE_notNull
  have hτ_Aopen :
      τ '' {u : R3 | u ∈ closedCube3 1 ∧ max (|u 0|) (|u 1|) = 1 ∧ |u 2| < 1 / 2} =
        {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧ |q 2| < 3 / 4} := by
    ext q
    constructor
    · rintro ⟨u, ⟨hu_c, hu_m, hu_z⟩, rfl⟩
      refine ⟨hτ_maps hu_c, ?_, ?_⟩
      · dsimp only [τ]
        rw [hmk0, hmk1, hmax34, hu_m]
        ring
      · dsimp only [τ]
        have huz' := abs_lt.mp hu_z
        rw [hmk2, hζ_mid (u 2) (le_of_lt huz'.1) (le_of_lt huz'.2),
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
        linarith
    · rintro ⟨hq_c, hq_m, hq_z⟩
      let u : R3 := BraidClosure.mkR3 ((4 / 3 : ℝ) * q 0) ((4 / 3 : ℝ) * q 1) ((2 / 3 : ℝ) * q 2)
      have hq0 : |q 0| ≤ 3 / 4 := by
        have := le_max_left (|q 0|) (|q 1|)
        linarith
      have hq1 : |q 1| ≤ 3 / 4 := by
        have := le_max_right (|q 0|) (|q 1|)
        linarith
      have hu0 : |u 0| = (4 / 3 : ℝ) * |q 0| := by
        dsimp only [u]
        rw [hmk0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
      have hu1 : |u 1| = (4 / 3 : ℝ) * |q 1| := by
        dsimp only [u]
        rw [hmk1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
      have hu2 : |u 2| < 1 / 2 := by
        dsimp only [u]
        rw [hmk2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
        linarith
      refine ⟨u, ⟨?_, ?_, hu2⟩, ?_⟩
      · intro i
        fin_cases i
        · change |u 0| ≤ 1; linarith
        · change |u 1| ≤ 1; linarith
        · change |u 2| ≤ 1; linarith
      · rw [hu0, hu1]
        rcases le_total (|q 0|) (|q 1|) with h01 | h10
        · rw [max_eq_right h01] at hq_m
          rw [max_eq_right (by linarith : (4 / 3 : ℝ) * |q 0| ≤ (4 / 3 : ℝ) * |q 1|)]
          linarith
        · rw [max_eq_left h10] at hq_m
          rw [max_eq_left (by linarith : (4 / 3 : ℝ) * |q 1| ≤ (4 / 3 : ℝ) * |q 0|)]
          linarith
      · ext i
        fin_cases i
        · change (τ u) 0 = q 0
          dsimp only [τ, u]
          rw [hmk0, hmk0]
          ring
        · change (τ u) 1 = q 1
          dsimp only [τ, u]
          rw [hmk1, hmk1]
          ring
        · change (τ u) 2 = q 2
          have huz' := abs_lt.mp hu2
          dsimp only [τ]
          rw [hmk2, hζ_mid (u 2) (le_of_lt huz'.1) (le_of_lt huz'.2)]
          dsimp only [u]
          rw [hmk2]
          ring
  have hτ_Dneg :
      τ '' {u : R3 | u ∈ closedCube3 1 ∧ u 2 = -(1 / 2 : ℝ)} =
        {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = -(3 / 4 : ℝ)} := by
    ext q
    constructor
    · rintro ⟨u, ⟨hu_c, hu_z⟩, rfl⟩
      refine ⟨hτ_maps hu_c, ?_, ?_⟩
      · dsimp only [τ]
        rw [hmk0, hmk1, hmax34]
        have h01 : max (|u 0|) (|u 1|) ≤ 1 := max_le (hu_c 0) (hu_c 1)
        linarith
      · dsimp only [τ]
        rw [hmk2, hu_z, hζ_mid (-(1 / 2 : ℝ)) (by norm_num) (by norm_num)]
        ring
    · rintro ⟨_, hq_m, hq_z⟩
      let u : R3 := BraidClosure.mkR3 ((4 / 3 : ℝ) * q 0) ((4 / 3 : ℝ) * q 1) (-(1 / 2 : ℝ))
      have hq0 : |q 0| ≤ 3 / 4 := le_trans (le_max_left _ _) hq_m
      have hq1 : |q 1| ≤ 3 / 4 := le_trans (le_max_right _ _) hq_m
      refine ⟨u, ⟨?_, ?_⟩, ?_⟩
      · intro i
        fin_cases i
        · change |u 0| ≤ 1
          dsimp only [u]
          rw [hmk0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
          linarith
        · change |u 1| ≤ 1
          dsimp only [u]
          rw [hmk1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
          linarith
        · change |u 2| ≤ 1
          dsimp only [u]
          rw [hmk2]
          norm_num
      · dsimp only [u]; exact hmk2 _ _ _
      · ext i
        fin_cases i
        · change (τ u) 0 = q 0; dsimp only [τ, u]; rw [hmk0, hmk0]; ring
        · change (τ u) 1 = q 1; dsimp only [τ, u]; rw [hmk1, hmk1]; ring
        · change (τ u) 2 = q 2
          dsimp only [τ, u]
          rw [hmk2, hmk2, hζ_mid (-(1 / 2 : ℝ)) (by norm_num) (by norm_num), hq_z]
          ring
  have hτ_Dpos :
      τ '' {u : R3 | u ∈ closedCube3 1 ∧ u 2 = (1 / 2 : ℝ)} =
        {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = (3 / 4 : ℝ)} := by
    ext q
    constructor
    · rintro ⟨u, ⟨hu_c, hu_z⟩, rfl⟩
      refine ⟨hτ_maps hu_c, ?_, ?_⟩
      · dsimp only [τ]
        rw [hmk0, hmk1, hmax34]
        have h01 : max (|u 0|) (|u 1|) ≤ 1 := max_le (hu_c 0) (hu_c 1)
        linarith
      · dsimp only [τ]
        rw [hmk2, hu_z, hζ_mid (1 / 2 : ℝ) (by norm_num) (by norm_num)]
        ring
    · rintro ⟨_, hq_m, hq_z⟩
      let u : R3 := BraidClosure.mkR3 ((4 / 3 : ℝ) * q 0) ((4 / 3 : ℝ) * q 1) (1 / 2 : ℝ)
      have hq0 : |q 0| ≤ 3 / 4 := le_trans (le_max_left _ _) hq_m
      have hq1 : |q 1| ≤ 3 / 4 := le_trans (le_max_right _ _) hq_m
      refine ⟨u, ⟨?_, ?_⟩, ?_⟩
      · intro i
        fin_cases i
        · change |u 0| ≤ 1
          dsimp only [u]
          rw [hmk0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
          linarith
        · change |u 1| ≤ 1
          dsimp only [u]
          rw [hmk1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
          linarith
        · change |u 2| ≤ 1
          dsimp only [u]
          rw [hmk2]
          norm_num
      · dsimp only [u]; exact hmk2 _ _ _
      · ext i
        fin_cases i
        · change (τ u) 0 = q 0; dsimp only [τ, u]; rw [hmk0, hmk0]; ring
        · change (τ u) 1 = q 1; dsimp only [τ, u]; rw [hmk1, hmk1]; ring
        · change (τ u) 2 = q 2
          dsimp only [τ, u]
          rw [hmk2, hmk2, hζ_mid (1 / 2 : ℝ) (by norm_num) (by norm_num), hq_z]
          ring
  have hCar_rem_safe :
      ι_ref '' surf2Carrier K'.n tris_rem =
        S_Cstar \ (E_safe '' {u : R3 | u ∈ closedCube3 1 ∧ max (|u 0|) (|u 1|) = 1 ∧ |u 2| < 1 / 2}) := by
    have hEqA :
        E_safe '' {u : R3 | u ∈ closedCube3 1 ∧ max (|u 0|) (|u 1|) = 1 ∧ |u 2| < 1 / 2} = A_open := by
      change (E_box₁ ∘ τ) '' _ = A_open
      rw [Set.image_comp, hτ_Aopen]
    rw [hEqA]
    exact hCar_rem
  have hCar_Dn_safe :
      ι_ref '' surf2Carrier K'.n tris_D_neg =
        E_safe '' {u : R3 | u ∈ closedCube3 1 ∧ u 2 = -(1 / 2 : ℝ)} := by
    have hEqDn :
        E_safe '' {u : R3 | u ∈ closedCube3 1 ∧ u 2 = -(1 / 2 : ℝ)} = D_neg := by
      change (E_box₁ ∘ τ) '' _ = D_neg
      rw [Set.image_comp, hτ_Dneg]
    rw [hEqDn]
    exact hCar_Dn
  have hCar_Dp_safe :
      ι_ref '' surf2Carrier K'.n tris_D_pos =
        E_safe '' {u : R3 | u ∈ closedCube3 1 ∧ u 2 = (1 / 2 : ℝ)} := by
    have hEqDp :
        E_safe '' {u : R3 | u ∈ closedCube3 1 ∧ u 2 = (1 / 2 : ℝ)} = D_pos := by
      change (E_box₁ ∘ τ) '' _ = D_pos
      rw [Set.image_comp, hτ_Dpos]
    rw [hEqDp]
    exact hCar_Dp
  rcases fc1sp_rim_essential_loops_and_punctured_retractions
      K₁ X₀₁ C_star₁ E_safe K' ι_ref tris_rem tris_D_neg tris_D_pos
      hInj_ref hImg_car hEsafe_cont hEsafe_inj hEsafe_sub
      hEsafe_Sall hEsafe_SCstar hEsafe_notNull
      hSub_rem hSub_Dn hSub_Dp hCar_rem_safe hCar_Dn_safe hCar_Dp_safe with
    ⟨γ_neg, γ_pos,
     hγn_cont, hγn_loop, hγn_maps, hγn_notNull,
     hγp_cont, hγp_loop, hγp_maps, hγp_notNull,
     ⟨p_neg, hpn_mem, r_neg, hrn_cont, hrn_maps, hrn_fix⟩,
     ⟨p_pos, hpp_mem, r_pos, hrp_cont, hrp_maps, hrp_fix⟩⟩
  refine ⟨bystanders, C'_neg, C'_pos, tris_rem, tris_D_neg, tris_D_pos,
    γ_neg, γ_pos, p_neg, p_pos, r_neg, r_pos,
    hCn_mem, hCp_mem, hDisj_post, hComps_eq, hWt_bys, ?_,
    hBdry_pre.trans hBdry_post, hSep_cov,
    hγn_cont, hγn_loop, hγn_maps, hγn_notNull,
    hpn_mem, hrn_cont, hrn_maps, hrn_fix,
    hγp_cont, hγp_loop, hγp_maps, hγp_notNull,
    hpp_mem, hrp_cont, hrp_maps, hrp_fix⟩
  exact hChi_jump


theorem cut2ad_coherent_closed_surf_even_and_le_two : ∀ (N : ℕ) (C : Finset (Fin N)) (trisC : List (Finset (Fin N))),
      FC1EDCoherentOriSurf2 N C trisC →
      let chi : ℤ := (C.card : ℤ) - ((surf2Edges N trisC).card : ℤ) + (trisC.length : ℤ)
      Even chi ∧ chi ≤ 2 :=
by
  have hEven : ∀ (N : ℕ) (C : Finset (Fin N)) (trisC : List (Finset (Fin N))),
      FC1EDCoherentOriSurf2 N C trisC →
      Even ((C.card : ℤ) - ((surf2Edges N trisC).card : ℤ) + (trisC.length : ℤ)) := by
    intro N C trisC hOri
    classical
    rcases hOri with ⟨_hC_ne, hClosed, hVerts, _hConn, oriTris, hMapEq, hNoDupDir⟩
    rcases hClosed with ⟨_hTris_ne, hTris_nodup, hCard3, hEdge2, hLk⟩
    let triSet : Fin N × Fin N × Fin N → Finset (Fin N) := fun q => {q.1, q.2.1, q.2.2}
    let E_C : Finset (Finset (Fin N)) := surf2Edges N trisC
    have hOri_nodup : oriTris.Nodup := List.Nodup.of_map triSet (hMapEq ▸ hTris_nodup)
    have hOri_len : oriTris.length = trisC.length := by
      rw [← hMapEq, List.length_map]
    have hOri_card : oriTris.toFinset.card = trisC.length := by
      rw [List.toFinset_card_of_nodup hOri_nodup, hOri_len]
    have hTriSet_mem : ∀ q ∈ oriTris, triSet q ∈ trisC := by
      intro q hq; rw [← hMapEq]; exact List.mem_map_of_mem hq
    have hDist : ∀ q ∈ oriTris, q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2 ∧ q.2.2 ≠ q.1 := by
      intro q hq
      have hc3 : (triSet q).card = 3 := hCard3 (triSet q) (hTriSet_mem q hq)
      refine ⟨?_, ?_, ?_⟩
      · intro hEq
        have hle : (triSet q).card ≤ 2 := by
          dsimp [triSet]; rw [hEq, Finset.insert_eq_of_mem (by simp)]; exact Finset.card_le_two
        omega
      · intro hEq
        have hle : (triSet q).card ≤ 2 := by
          dsimp [triSet]; rw [hEq, Finset.pair_eq_singleton]; exact Finset.card_le_two
        omega
      · intro hEq
        have hle : (triSet q).card ≤ 2 := by
          dsimp [triSet]; rw [← hEq]
          have : ({q.2.2, q.2.1, q.2.2} : Finset (Fin N)) = {q.2.2, q.2.1} := by ext z; simp; tauto
          rw [this]; exact Finset.card_le_two
        omega
    let thirdOf : (Fin N × Fin N × Fin N) → Fin N → Fin N :=
      fun q u => if u = q.1 then q.2.2 else if u = q.2.1 then q.1 else q.2.1
    have hDirFlip : ∀ q ∈ oriTris, ∀ u v : Fin N,
        u ≠ v → ({u, v} : Finset (Fin N)) ⊆ triSet q →
        (fc1edTriHasDirEdge q u v = true ↔ fc1edTriHasDirEdge q v u = false) := by
      intro q hq u v huv hsub
      obtain ⟨h12, h23, h31⟩ := hDist q hq
      have hu_in : u ∈ ({q.1, q.2.1, q.2.2} : Finset (Fin N)) := hsub (by simp)
      have hv_in : v ∈ ({q.1, q.2.1, q.2.2} : Finset (Fin N)) := hsub (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in hv_in
      rcases hu_in with rfl | rfl | rfl <;> rcases hv_in with rfl | rfl | rfl
      · exact absurd rfl huv
      · simp only [fc1edTriHasDirEdge, h12, h12.symm, h23, h31.symm,
          and_self, and_false, false_and, or_self, or_false, decide_true, decide_false]
      · simp only [fc1edTriHasDirEdge, h12, h23.symm, h31, h31.symm,
          and_self, and_false, false_and, or_self, false_or, decide_true, decide_false]
        decide
      · simp only [fc1edTriHasDirEdge, h12, h12.symm, h23, h31.symm,
          and_self, and_false, false_and, or_self, or_false, decide_true, decide_false]
        decide
      · exact absurd rfl huv
      · simp only [fc1edTriHasDirEdge, h12.symm, h23, h23.symm, h31,
          and_self, and_false, false_and, or_self, or_false, false_or, decide_true, decide_false]
      · simp only [fc1edTriHasDirEdge, h12, h23.symm, h31, h31.symm,
          and_self, and_false, false_and, or_self, false_or, decide_true, decide_false]
      · simp only [fc1edTriHasDirEdge, h12.symm, h23, h23.symm, h31,
          and_self, and_false, false_and, or_self, or_false, false_or, decide_true, decide_false]
        decide
      · exact absurd rfl huv
    have hDirStep : ∀ q ∈ oriTris, ∀ u v : Fin N,
        fc1edTriHasDirEdge q u v = true →
        let w := thirdOf q u
        u ≠ v ∧ v ≠ w ∧ w ≠ u ∧
        triSet q = {u, v, w} ∧
        fc1edTriHasDirEdge q v w = true ∧
        fc1edTriHasDirEdge q w u = true ∧
        thirdOf q v = u ∧
        thirdOf q w = v := by
      intro q hq u v hdir
      obtain ⟨h12, h23, h31⟩ := hDist q hq
      have hth1 : thirdOf q q.1 = q.2.2 := by simp [thirdOf]
      have hth2 : thirdOf q q.2.1 = q.1 := by simp [thirdOf, h12.symm]
      have hth3 : thirdOf q q.2.2 = q.2.1 := by simp [thirdOf, h31, h23.symm]
      rcases of_decide_eq_true hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only
        rw [hth1]
        refine ⟨h12, h23, h31, rfl, ?_, ?_, hth2, hth3⟩
        · simp [fc1edTriHasDirEdge]
        · simp [fc1edTriHasDirEdge]
      · dsimp only
        rw [hth2]
        refine ⟨h23, h31, h12, ?_, ?_, ?_, hth3, hth1⟩
        · ext z; simp [triSet]; tauto
        · simp [fc1edTriHasDirEdge]
        · simp [fc1edTriHasDirEdge]
      · dsimp only
        rw [hth3]
        refine ⟨h31, h12, h23, ?_, ?_, ?_, hth1, hth2⟩
        · ext z; simp [triSet]; tauto
        · simp [fc1edTriHasDirEdge]
        · simp [fc1edTriHasDirEdge]
    let D : Finset (Fin N × Fin N) :=
      Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset (Fin N)) ∈ E_C)
    have hDirInD : ∀ q ∈ oriTris, ∀ u v : Fin N,
        fc1edTriHasDirEdge q u v = true → (u, v) ∈ D := by
      intro q hq u v hdir
      obtain ⟨huv, _, _, hSetEq, _, _, _, _⟩ := hDirStep q hq u v hdir
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv, triSet q,
        hTriSet_mem q hq, ?_⟩
      rw [hSetEq]
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · simp
      · rw [Finset.mem_singleton.mp hz']; simp
    have hD_card : D.card = 2 * E_C.card := by
      let fib : Finset (Fin N) → Finset (Fin N × Fin N) :=
        fun e => Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset (Fin N)) = e)
      have hBiU : D = E_C.biUnion fib := by
        ext p
        simp only [D, fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        exact ⟨fun ⟨hne, he⟩ => ⟨{p.1, p.2}, he, hne, rfl⟩,
          fun ⟨e, he, hne, hEq⟩ => ⟨hne, hEq ▸ he⟩⟩
      have hDisj : (E_C : Set (Finset (Fin N))).PairwiseDisjoint fib := by
        intro e₁ _ e₂ _ hne
        change Disjoint (fib e₁) (fib e₂)
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        exact hne (((Finset.mem_filter.mp hp₁).2.2).symm.trans (Finset.mem_filter.mp hp₂).2.2)
      have hFibCard : ∀ e ∈ E_C, (fib e).card = 2 := by
        intro e he
        rcases Finset.card_eq_two.mp (Finset.mem_filter.mp he).2.1 with ⟨a, b, hab, rfl⟩
        have hPairEq : fib {a, b} = {(a, b), (b, a)} := by
          ext ⟨x, y⟩
          simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨hxy, hEq⟩
            have hx : x ∈ ({a, b} : Finset (Fin N)) := by rw [← hEq]; simp
            have hy : y ∈ ({a, b} : Finset (Fin N)) := by rw [← hEq]; simp
            rcases Finset.mem_insert.mp hx with rfl | hx' <;>
              rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact absurd rfl hxy
            · left; exact ⟨rfl, Finset.mem_singleton.mp hy'⟩
            · right; exact ⟨Finset.mem_singleton.mp hx', rfl⟩
            · rw [Finset.mem_singleton.mp hx', Finset.mem_singleton.mp hy'] at hxy
              exact absurd rfl hxy
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨hab, rfl⟩
            · exact ⟨hab.symm, Finset.pair_comm x y⟩
        rw [hPairEq]
        exact Finset.card_pair (fun h => hab (Prod.mk.inj h).1)
      rw [hBiU, Finset.card_biUnion hDisj, Finset.sum_congr rfl hFibCard, Finset.sum_const,
        smul_eq_mul, mul_comm]
    have hExTri : ∀ d : ↥D, ∃ q ∈ oriTris, fc1edTriHasDirEdge q d.1.1 d.1.2 = true := by
      intro ⟨⟨u, v⟩, hd⟩
      obtain ⟨huv, he_EC⟩ := (Finset.mem_filter.mp hd).2
      let e : Finset (Fin N) := {u, v}
      have hLen2 : (trisC.filter (fun f => decide (e ⊆ f))).length = 2 := hEdge2 e he_EC
      rcases hfl : trisC.filter (fun f => decide (e ⊆ f)) with _ | ⟨f₁, _ | ⟨f₂, _ | _⟩⟩
      · rw [hfl] at hLen2; simp at hLen2
      · rw [hfl] at hLen2; simp at hLen2
      · have hnd_fl : (trisC.filter (fun f => decide (e ⊆ f))).Nodup := hTris_nodup.filter _
        rw [hfl] at hnd_fl
        have hf12 : f₁ ≠ f₂ := fun h => (List.nodup_cons.mp hnd_fl).1 (by simp [h])
        have hf₁_fl : f₁ ∈ trisC.filter (fun f => decide (e ⊆ f)) := by rw [hfl]; simp
        have hf₂_fl : f₂ ∈ trisC.filter (fun f => decide (e ⊆ f)) := by rw [hfl]; simp
        have hf₁_mem : f₁ ∈ trisC := (List.mem_filter.mp hf₁_fl).1
        have he_f₁ : e ⊆ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁_fl).2
        have hf₂_mem : f₂ ∈ trisC := (List.mem_filter.mp hf₂_fl).1
        have he_f₂ : e ⊆ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂_fl).2
        rw [← hMapEq] at hf₁_mem hf₂_mem
        rcases List.mem_map.mp hf₁_mem with ⟨q₁, hq₁, hEq₁⟩
        rcases List.mem_map.mp hf₂_mem with ⟨q₂, hq₂, hEq₂⟩
        have hq12 : q₁ ≠ q₂ := fun h => hf12 (by rw [← hEq₁, ← hEq₂, h])
        by_cases h1 : fc1edTriHasDirEdge q₁ u v = true
        · exact ⟨q₁, hq₁, h1⟩
        · by_cases h2 : fc1edTriHasDirEdge q₂ u v = true
          · exact ⟨q₂, hq₂, h2⟩
          · exfalso
            have h1f : fc1edTriHasDirEdge q₁ u v = false := Bool.eq_false_iff.mpr h1
            have h2f : fc1edTriHasDirEdge q₂ u v = false := Bool.eq_false_iff.mpr h2
            have hsub₁ : ({v, u} : Finset (Fin N)) ⊆ triSet q₁ := by
              rw [Finset.pair_comm v u]
              change e ⊆ {q₁.1, q₁.2.1, q₁.2.2}
              rw [hEq₁]; exact he_f₁
            have hsub₂ : ({v, u} : Finset (Fin N)) ⊆ triSet q₂ := by
              rw [Finset.pair_comm v u]
              change e ⊆ {q₂.1, q₂.2.1, q₂.2.2}
              rw [hEq₂]; exact he_f₂
            have h1rev : fc1edTriHasDirEdge q₁ v u = true :=
              (hDirFlip q₁ hq₁ v u huv.symm hsub₁).mpr h1f
            have h2rev : fc1edTriHasDirEdge q₂ v u = true :=
              (hDirFlip q₂ hq₂ v u huv.symm hsub₂).mpr h2f
            exact hNoDupDir q₁ hq₁ q₂ hq₂ hq12 v u ⟨h1rev, h2rev⟩
      · rw [hfl] at hLen2; simp at hLen2
    let triOf : ↥D → Fin N × Fin N × Fin N := fun d => Classical.choose (hExTri d)
    have htriOf_mem : ∀ d : ↥D, triOf d ∈ oriTris :=
      fun d => (Classical.choose_spec (hExTri d)).1
    have htriOf_dir : ∀ d : ↥D, fc1edTriHasDirEdge (triOf d) d.1.1 d.1.2 = true :=
      fun d => (Classical.choose_spec (hExTri d)).2
    have htriOf_uniq : ∀ (d : ↥D) (q : Fin N × Fin N × Fin N),
        q ∈ oriTris → fc1edTriHasDirEdge q d.1.1 d.1.2 = true → triOf d = q := by
      intro d q hq hdir
      by_contra hne
      exact hNoDupDir (triOf d) (htriOf_mem d) q hq hne d.1.1 d.1.2 ⟨htriOf_dir d, hdir⟩
    let step1 : ↥D → ↥D := fun d =>
      ⟨(d.1.2, d.1.1), by
        obtain ⟨huv, he⟩ := (Finset.mem_filter.mp d.2).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm, Finset.pair_comm d.1.2 d.1.1 ▸ he⟩⟩
    let σ₁ : Equiv.Perm ↥D :=
      { toFun := step1
        invFun := step1
        left_inv := fun d => Subtype.ext (Prod.ext rfl rfl)
        right_inv := fun d => Subtype.ext (Prod.ext rfl rfl) }
    let step2 : ↥D → ↥D := fun d =>
      ⟨(d.1.2, thirdOf (triOf d) d.1.1),
       hDirInD (triOf d) (htriOf_mem d) d.1.2 (thirdOf (triOf d) d.1.1)
         (hDirStep (triOf d) (htriOf_mem d) d.1.1 d.1.2 (htriOf_dir d)).2.2.2.2.1⟩
    have htriOf_step2 : ∀ d : ↥D, triOf (step2 d) = triOf d := fun d =>
      htriOf_uniq (step2 d) (triOf d) (htriOf_mem d)
        (hDirStep (triOf d) (htriOf_mem d) d.1.1 d.1.2 (htriOf_dir d)).2.2.2.2.1
    have hstep2_cubed : ∀ d : ↥D, step2 (step2 (step2 d)) = d := by
      intro d
      obtain ⟨_, _, _, _, _, _, hth_v, hth_w⟩ :=
        hDirStep (triOf d) (htriOf_mem d) d.1.1 d.1.2 (htriOf_dir d)
      have h2 : (step2 (step2 d)).1 = (thirdOf (triOf d) d.1.1, d.1.1) := by
        change ((step2 d).1.2, thirdOf (triOf (step2 d)) (step2 d).1.1) = _
        rw [htriOf_step2 d]
        exact Prod.ext rfl hth_v
      have htri2 : triOf (step2 (step2 d)) = triOf d := by
        rw [htriOf_step2 (step2 d), htriOf_step2 d]
      refine Subtype.ext (Prod.ext ?_ ?_)
      · change (step2 (step2 d)).1.2 = d.1.1
        rw [h2]
      · change thirdOf (triOf (step2 (step2 d))) (step2 (step2 d)).1.1 = d.1.2
        rw [htri2, h2, hth_w]
    let σ₂ : Equiv.Perm ↥D :=
      { toFun := step2
        invFun := fun d => step2 (step2 d)
        left_inv := hstep2_cubed
        right_inv := hstep2_cubed }
    let σ₀ : Equiv.Perm ↥D := σ₂ * σ₁
    have hFpf1 : ∀ d : ↥D, σ₁ d ≠ d := by
      intro d hEq
      exact (Finset.mem_filter.mp d.2).2.1 (congrArg (fun x : ↥D => x.1.1) hEq).symm
    have hFpf2 : ∀ d : ↥D, σ₂ d ≠ d := by
      intro d hEq
      exact (Finset.mem_filter.mp d.2).2.1 (congrArg (fun x : ↥D => x.1.1) hEq).symm
    have hFpf0 : ∀ d : ↥D, σ₀ d ≠ d := by
      intro d hEq
      have hEq2 : thirdOf (triOf (σ₁ d)) d.1.2 = d.1.2 :=
        congrArg (fun x : ↥D => x.1.2) hEq
      have hne := (hDirStep (triOf (σ₁ d)) (htriOf_mem (σ₁ d)) d.1.2 d.1.1 (htriOf_dir (σ₁ d))).2.2.1
      exact hne hEq2
    have hInvZpow : ∀ {ι : Type} (g : Equiv.Perm ↥D) (π : ↥D → ι),
        (∀ d : ↥D, π (g d) = π d) →
        ∀ x y : ↥D, g.SameCycle x y → π x = π y := by
      intro ι g π hInv
      have hNat : ∀ (k : ℕ) (d : ↥D), π ((g ^ k) d) = π d := by
        intro k; induction k with
        | zero => intro d; rfl
        | succ k ih =>
          intro d
          rw [pow_succ', Equiv.Perm.mul_apply, hInv, ih]
      intro x y ⟨m, hm⟩
      rw [← hm]
      rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
      · exact (hNat k x).symm
      · calc π x = π ((g ^ k) ((g ^ (-(k : ℤ))) x)) := by
              have hmul : (g ^ k) ((g ^ (-(k : ℤ))) x) = ((g ^ (k : ℤ)) * (g ^ (-(k : ℤ)))) x := rfl
              rw [hmul, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply]
          _ = π ((g ^ (-(k : ℤ))) x) := hNat k _
    have hFiberCycles : ∀ {ι : Type} [DecidableEq ι] (g : Equiv.Perm ↥D)
        (I : Finset ι) (π : ↥D → ι),
        (∀ d : ↥D, g d ≠ d) →
        (∀ d : ↥D, π d ∈ I) →
        (∀ i ∈ I, ∃ d : ↥D, π d = i) →
        (∀ x y : ↥D, g.SameCycle x y ↔ π x = π y) →
        g.cycleType.sum = D.card ∧ g.cycleType.card = I.card := by
      intro ι _ g I π hFpf hMaps hSurj hSame
      have hSupp : g.support = Finset.univ := by
        ext d; simp [Equiv.Perm.mem_support, hFpf d]
      have hSum : g.cycleType.sum = D.card := by
        rw [Equiv.Perm.sum_cycleType, hSupp, Finset.card_univ, Fintype.card_coe]
      have hBij : I.card = g.cycleFactorsFinset.card := by
        refine Finset.card_bij (fun i hi => g.cycleOf (Classical.choose (hSurj i hi))) ?_ ?_ ?_
        · intro i hi
          exact Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
            (Equiv.Perm.mem_support.mpr (hFpf _))
        · intro i₁ hi₁ i₂ hi₂ hEq
          have hsc : g.SameCycle (Classical.choose (hSurj i₁ hi₁))
              (Classical.choose (hSurj i₂ hi₂)) :=
            (Equiv.Perm.sameCycle_iff_cycleOf_eq_of_mem_support
              (Equiv.Perm.mem_support.mpr (hFpf _))
              (Equiv.Perm.mem_support.mpr (hFpf _))).mpr hEq
          calc i₁ = π (Classical.choose (hSurj i₁ hi₁)) := (Classical.choose_spec (hSurj i₁ hi₁)).symm
            _ = π (Classical.choose (hSurj i₂ hi₂)) := (hSame _ _).mp hsc
            _ = i₂ := Classical.choose_spec (hSurj i₂ hi₂)
        · intro c hc
          have hCyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
          have hne_empty : c.support ≠ ∅ :=
            mt Equiv.Perm.support_eq_empty_iff.mp hCyc.ne_one
          obtain ⟨x, hx_c⟩ := Finset.nonempty_iff_ne_empty.mpr hne_empty
          refine ⟨π x, hMaps x, ?_⟩
          let x₀ := Classical.choose (hSurj (π x) (hMaps x))
          have hπ_eq : π x₀ = π x := Classical.choose_spec (hSurj (π x) (hMaps x))
          have hsc : g.SameCycle x₀ x := (hSame x₀ x).mpr hπ_eq
          have hc_eq : c = g.cycleOf x := Equiv.Perm.cycle_is_cycleOf hx_c hc
          rw [hc_eq]
          exact (Equiv.Perm.sameCycle_iff_cycleOf_eq_of_mem_support
            (Equiv.Perm.mem_support.mpr (hFpf x₀))
            (Equiv.Perm.mem_support.mpr (hFpf x))).mp hsc
      have hCard : g.cycleType.card = I.card := by
        rw [Equiv.Perm.cycleType_def, Multiset.card_map, ← Finset.card_def, ← hBij]
      exact ⟨hSum, hCard⟩
    let π₁ : ↥D → Finset (Fin N) := fun d => {d.1.1, d.1.2}
    have ⟨hSum1, hCard1⟩ := hFiberCycles σ₁ E_C π₁
      hFpf1
      (fun d => (Finset.mem_filter.mp d.2).2.2)
      (fun e he => by
        rcases Finset.card_eq_two.mp (Finset.mem_filter.mp he).2.1 with ⟨a, b, hab, rfl⟩
        exact ⟨⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, he⟩⟩, rfl⟩)
      (fun x y => by
        constructor
        · exact hInvZpow σ₁ π₁ (fun d => Finset.pair_comm d.1.2 d.1.1) x y
        · intro hEq
          dsimp only [π₁] at hEq
          have hx1 : x.1.1 ∈ ({y.1.1, y.1.2} : Finset (Fin N)) := by rw [← hEq]; simp
          have hx2 : x.1.2 ∈ ({y.1.1, y.1.2} : Finset (Fin N)) := by rw [← hEq]; simp
          have hne_x : x.1.1 ≠ x.1.2 := (Finset.mem_filter.mp x.2).2.1
          rcases Finset.mem_insert.mp hx1 with h1 | h1 <;>
            rcases Finset.mem_insert.mp hx2 with h2 | h2
          · exact absurd (h1.trans h2.symm) hne_x
          · have hyEq : y = x :=
              Subtype.ext (Prod.ext h1.symm (Finset.mem_singleton.mp h2).symm)
            rw [hyEq]
          · refine ⟨(1 : ℤ), ?_⟩
            change σ₁ x = y
            exact Subtype.ext (Prod.ext h2 (Finset.mem_singleton.mp h1))
          · rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2] at hne_x
            exact absurd rfl hne_x)
    have ⟨hSum2, hCard2_raw⟩ := hFiberCycles σ₂ oriTris.toFinset triOf
      hFpf2
      (fun d => List.mem_toFinset.mpr (htriOf_mem d))
      (fun q hq_fin => by
        have hq : q ∈ oriTris := List.mem_toFinset.mp hq_fin
        have hdir : fc1edTriHasDirEdge q q.1 q.2.1 = true := by simp [fc1edTriHasDirEdge]
        let d_q : ↥D := ⟨(q.1, q.2.1), hDirInD q hq q.1 q.2.1 hdir⟩
        exact ⟨d_q, htriOf_uniq d_q q hq hdir⟩)
      (fun x y => by
        constructor
        · exact hInvZpow σ₂ triOf htriOf_step2 x y
        · intro hEq
          let q := triOf x
          have hq : q ∈ oriTris := htriOf_mem x
          have hdir0 : fc1edTriHasDirEdge q q.1 q.2.1 = true := by simp [fc1edTriHasDirEdge]
          let d_q : ↥D := ⟨(q.1, q.2.1), hDirInD q hq q.1 q.2.1 hdir0⟩
          have hInOrb : ∀ z : ↥D, triOf z = q → σ₂.SameCycle d_q z := by
            intro z hzq
            have hz_dir : fc1edTriHasDirEdge q z.1.1 z.1.2 = true := hzq ▸ htriOf_dir z
            obtain ⟨h12, _, _⟩ := hDist q hq
            have htri_dq : triOf d_q = q := htriOf_uniq d_q q hq hdir0
            rcases of_decide_eq_true hz_dir with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hz_eq : z = d_q := Subtype.ext (Prod.ext h1 h2)
              rw [hz_eq]
            · refine ⟨(1 : ℤ), ?_⟩
              change step2 d_q = z
              refine Subtype.ext (Prod.ext h1.symm ?_)
              change thirdOf (triOf d_q) q.1 = z.1.2
              rw [htri_dq, h2]; simp [thirdOf]
            · refine ⟨(2 : ℤ), ?_⟩
              change step2 (step2 d_q) = z
              have hd1 : (step2 d_q).1 = (q.2.1, q.2.2) := by
                refine Prod.ext rfl ?_
                change thirdOf (triOf d_q) q.1 = q.2.2
                rw [htri_dq]; simp [thirdOf]
              have htri1 : triOf (step2 d_q) = q := by rw [htriOf_step2 d_q, htri_dq]
              refine Subtype.ext (Prod.ext ?_ ?_)
              · change (step2 d_q).1.2 = z.1.1; rw [hd1, h1]
              · change thirdOf (triOf (step2 d_q)) (step2 d_q).1.1 = z.1.2
                rw [htri1, hd1, h2]; simp [thirdOf, h12.symm]
          exact (hInOrb x rfl).symm.trans (hInOrb y hEq.symm))
    have hCard2 : σ₂.cycleType.card = trisC.length := hCard2_raw.trans hOri_card
    have hFirst0 : ∀ d : ↥D, (σ₀ d).1.1 = d.1.1 := fun _ => rfl
    have hFirstInC : ∀ d : ↥D, d.1.1 ∈ C := by
      intro d
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp d.2).2.2).2.2 with ⟨f, hf, hsub⟩
      rw [← hVerts]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hsub (by simp)⟩
    have ⟨hSum0, hCard0⟩ := hFiberCycles σ₀ C (fun d => d.1.1)
      hFpf0
      hFirstInC
      (fun u hu => by
        have hu_surf : u ∈ surf2Verts N trisC := hVerts ▸ hu
        rcases (Finset.mem_filter.mp hu_surf).2 with ⟨f, hf, hu_f⟩
        have hEr : 0 < (f.erase u).card := by
          rw [Finset.card_erase_of_mem hu_f, hCard3 f hf]; omega
        obtain ⟨v, hv_er⟩ := Finset.card_pos.mp hEr
        have huv : u ≠ v := (Finset.mem_erase.mp hv_er).1.symm
        have hv_f : v ∈ f := (Finset.mem_erase.mp hv_er).2
        have he_EC : ({u, v} : Finset (Fin N)) ∈ E_C := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv, f, hf, ?_⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hu_f
          · rw [Finset.mem_singleton.mp hz']; exact hv_f
        exact ⟨⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, he_EC⟩⟩, rfl⟩)
      (fun x y => by
        constructor
        · exact hInvZpow σ₀ (fun d => d.1.1) hFirst0 x y
        · intro hEq
          let u := x.1.1
          have hu_C : u ∈ C := hFirstInC x
          have hu_surf : u ∈ surf2Verts N trisC := hVerts ▸ hu_C
          let lkEdges := (trisC.filter (fun f => decide (u ∈ f))).map (fun f => f \ {u})
          let lkVerts := Finset.univ.filter (fun w => ∃ s ∈ lkEdges, w ∈ s)
          have hLkConn : IsSimpleGraphConn lkVerts lkEdges := (hLk u hu_surf).1
          have hStepLk : ∀ (a b : Fin N) (ha : (u, a) ∈ D) (hb : (u, b) ∈ D),
              (∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s) →
              σ₀.SameCycle ⟨(u, a), ha⟩ ⟨(u, b), hb⟩ := by
            rintro a b ha hb ⟨s, hs_lk, ha_s, hb_s⟩
            by_cases hab : a = b
            · subst hab; exact Equiv.Perm.SameCycle.refl _ _
            · rcases List.mem_map.mp hs_lk with ⟨f, hf_fil, rfl⟩
              have hf_mem : f ∈ trisC := (List.mem_filter.mp hf_fil).1
              have hu_f : u ∈ f := of_decide_eq_true (List.mem_filter.mp hf_fil).2
              have ha_ne_u : a ≠ u := fun h => (Finset.mem_sdiff.mp ha_s).2 (by simp [h])
              have hb_ne_u : b ≠ u := fun h => (Finset.mem_sdiff.mp hb_s).2 (by simp [h])
              have ha_f : a ∈ f := (Finset.mem_sdiff.mp ha_s).1
              have hb_f : b ∈ f := (Finset.mem_sdiff.mp hb_s).1
              have hf_eq : f = {u, a, b} := by
                have h3_uab : ({u, a, b} : Finset (Fin N)).card = 3 :=
                  Finset.card_eq_three.mpr ⟨u, a, b, ha_ne_u.symm, hb_ne_u.symm, hab, rfl⟩
                refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hCard3 f hf_mem, h3_uab])).symm
                intro z hz
                rcases Finset.mem_insert.mp hz with rfl | hz1
                · exact hu_f
                · rcases Finset.mem_insert.mp hz1 with rfl | hz2
                  · exact ha_f
                  · rw [Finset.mem_singleton.mp hz2]; exact hb_f
              have hf_map : f ∈ oriTris.map triSet := hMapEq.symm ▸ hf_mem
              rcases List.mem_map.mp hf_map with ⟨q, hq, hq_set⟩
              by_cases h_au : fc1edTriHasDirEdge q a u = true
              · obtain ⟨_, _, _, hSet_q, _, _, _, _⟩ := hDirStep q hq a u h_au
                have hth_eq : thirdOf q a = b := by
                  have hb_in : b ∈ ({a, u, thirdOf q a} : Finset (Fin N)) := by
                    rw [← hSet_q, hq_set, hf_eq]; simp
                  rcases Finset.mem_insert.mp hb_in with h1 | h1
                  · exact absurd h1.symm hab
                  · rcases Finset.mem_insert.mp h1 with h2 | h2
                    · exact absurd h2 hb_ne_u
                    · exact (Finset.mem_singleton.mp h2).symm
                let d_au : ↥D := σ₁ ⟨(u, a), ha⟩
                have htri_au : triOf d_au = q := htriOf_uniq d_au q hq h_au
                refine ⟨(1 : ℤ), ?_⟩
                change σ₀ ⟨(u, a), ha⟩ = ⟨(u, b), hb⟩
                refine Subtype.ext (Prod.ext rfl ?_)
                change thirdOf (triOf d_au) a = b
                rw [htri_au, hth_eq]
              · have h_au_f : fc1edTriHasDirEdge q a u = false := Bool.eq_false_iff.mpr h_au
                have h_ua : fc1edTriHasDirEdge q u a = true := by
                  refine (hDirFlip q hq u a ha_ne_u.symm ?_).mpr h_au_f
                  rw [hq_set, hf_eq]
                  intro z hz
                  rcases Finset.mem_insert.mp hz with rfl | hz'
                  · simp
                  · rw [Finset.mem_singleton.mp hz']; simp
                obtain ⟨_, _, _, hSet_ua, _, h_wu, _, hth_w⟩ := hDirStep q hq u a h_ua
                have hth_u_eq : thirdOf q u = b := by
                  have hb_in : b ∈ ({u, a, thirdOf q u} : Finset (Fin N)) := by
                    rw [← hSet_ua, hq_set, hf_eq]; simp
                  rcases Finset.mem_insert.mp hb_in with h1 | h1
                  · exact absurd h1 hb_ne_u
                  · rcases Finset.mem_insert.mp h1 with h2 | h2
                    · exact absurd h2.symm hab
                    · exact (Finset.mem_singleton.mp h2).symm
                rw [hth_u_eq] at h_wu hth_w
                let d_bu : ↥D := σ₁ ⟨(u, b), hb⟩
                have htri_bu : triOf d_bu = q := htriOf_uniq d_bu q hq h_wu
                refine Equiv.Perm.SameCycle.symm ⟨(1 : ℤ), ?_⟩
                change σ₀ ⟨(u, b), hb⟩ = ⟨(u, a), ha⟩
                refine Subtype.ext (Prod.ext rfl ?_)
                change thirdOf (triOf d_bu) b = a
                rw [htri_bu, hth_w]
          have hInD_of_lk : ∀ a ∈ lkVerts, (u, a) ∈ D := by
            intro a ha_lk
            rcases (Finset.mem_filter.mp ha_lk).2 with ⟨s, hs_lk, ha_s⟩
            rcases List.mem_map.mp hs_lk with ⟨f, hf_fil, rfl⟩
            have hf_mem : f ∈ trisC := (List.mem_filter.mp hf_fil).1
            have hu_f : u ∈ f := of_decide_eq_true (List.mem_filter.mp hf_fil).2
            have hua : u ≠ a := fun h => (Finset.mem_sdiff.mp ha_s).2 (by simp [h])
            have ha_f : a ∈ f := (Finset.mem_sdiff.mp ha_s).1
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hua, ?_⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hua, f, hf_mem, ?_⟩
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hu_f
            · rw [Finset.mem_singleton.mp hz']; exact ha_f
          have hWalkLk : ∀ a b : Fin N,
              Relation.ReflTransGen (fun z₁ z₂ => ∃ s ∈ lkEdges, z₁ ∈ s ∧ z₂ ∈ s) a b →
              ∀ (ha : (u, a) ∈ D) (hb : (u, b) ∈ D),
                σ₀.SameCycle ⟨(u, a), ha⟩ ⟨(u, b), hb⟩ := by
            intro a b hwk
            induction hwk with
            | refl => intro ha _; exact Equiv.Perm.SameCycle.refl _ _
            | @tail m b _ hstep ih =>
              intro ha hb
              rcases hstep with ⟨s, hs_lk, hm_s, hb_s⟩
              have hm_lk : m ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs_lk, hm_s⟩
              have hm_D : (u, m) ∈ D := hInD_of_lk m hm_lk
              exact (ih ha hm_D).trans (hStepLk m b hm_D hb ⟨s, hs_lk, hm_s, hb_s⟩)
          have hMemLk : ∀ d : ↥D, d.1.1 = u → d.1.2 ∈ lkVerts := by
            intro d hd_u
            obtain ⟨hne_d, he_d⟩ := (Finset.mem_filter.mp d.2).2
            rcases (Finset.mem_filter.mp he_d).2.2 with ⟨f, hf, hsub⟩
            have hu_f : u ∈ f := hd_u ▸ hsub (by simp)
            have hv_f : d.1.2 ∈ f := hsub (by simp)
            have hv_ne_u : d.1.2 ≠ u := hd_u ▸ hne_d.symm
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {u}, ?_, ?_⟩
            · exact List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true hu_f⟩, rfl⟩
            · exact Finset.mem_sdiff.mpr ⟨hv_f, by simp [hv_ne_u]⟩
          have hx_lk : x.1.2 ∈ lkVerts := hMemLk x rfl
          have hy_lk : y.1.2 ∈ lkVerts := hMemLk y hEq.symm
          have hy_D : (u, y.1.2) ∈ D := by
            have : (u, y.1.2) = y.1 := Prod.ext hEq rfl
            rw [this]; exact y.2
          have hx_eq : (⟨(u, x.1.2), x.2⟩ : ↥D) = x := Subtype.ext (Prod.ext rfl rfl)
          have hy_eq : (⟨(u, y.1.2), hy_D⟩ : ↥D) = y := Subtype.ext (Prod.ext hEq rfl)
          rw [← hx_eq, ← hy_eq]
          exact hWalkLk x.1.2 y.1.2 (hLkConn.2 x.1.2 hx_lk y.1.2 hy_lk) x.2 hy_D)
    have hSignMul : Equiv.Perm.sign σ₀ = Equiv.Perm.sign σ₂ * Equiv.Perm.sign σ₁ :=
      map_mul Equiv.Perm.sign σ₂ σ₁
    rw [Equiv.Perm.sign_of_cycleType σ₀, Equiv.Perm.sign_of_cycleType σ₂,
        Equiv.Perm.sign_of_cycleType σ₁,
        hSum0, hCard0, hSum2, hCard2, hSum1, hCard1, hD_card] at hSignMul
    have hSignInt :
        ((-1 : ℤ) ^ (2 * E_C.card + C.card)) =
        ((-1 : ℤ) ^ (2 * E_C.card + trisC.length)) * ((-1 : ℤ) ^ (2 * E_C.card + E_C.card)) := by
      simpa [Units.val_mul, Units.val_pow_eq_pow_val] using congrArg (Units.val : ℤˣ → ℤ) hSignMul
    have hNegPow2 : ∀ (m k : ℕ), (-1 : ℤ) ^ (2 * m + k) = (-1 : ℤ) ^ k := by
      intro m k
      rw [pow_add, pow_mul]
      norm_num
    rw [hNegPow2 E_C.card C.card, hNegPow2 E_C.card trisC.length, hNegPow2 E_C.card E_C.card,
        ← pow_add] at hSignInt
    have hNegPowMod : ∀ n : ℕ, (-1 : ℤ) ^ n = if n % 2 = 0 then 1 else -1 := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ih]
        split_ifs with h1 h2 <;> omega
    rw [hNegPowMod C.card, hNegPowMod (trisC.length + E_C.card)] at hSignInt
    have hModEq : C.card % 2 = (trisC.length + E_C.card) % 2 := by
      split_ifs at hSignInt <;> omega
    dsimp only [E_C] at hModEq
    exact Int.even_iff.mpr (by omega)

  have hLe2 : ∀ (N : ℕ) (C : Finset (Fin N)) (trisC : List (Finset (Fin N))),
      IsClosedCombSurf2 N trisC →
      surf2Verts N trisC = C →
      IsSimpleGraphConn C trisC →
      (C.card : ℤ) - ((surf2Edges N trisC).card : ℤ) + (trisC.length : ℤ) ≤ 2 := by
    intro N C trisC hClosed hVerts hConn
    classical
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rcases hClosed with ⟨hTris_ne, hTris_nodup, hCard3, hEdge2, hLk⟩
    let E_C : Finset (Finset (Fin N)) := surf2Edges N trisC
    let F_C : Finset (Finset (Fin N)) := trisC.toFinset
    have hFC_card : F_C.card = trisC.length := List.toFinset_card_of_nodup hTris_nodup
    let d2 : (↥F_C → ZMod 2) →ₗ[ZMod 2] (↥E_C → ZMod 2) :=
      { toFun := fun c e => ∑ f : ↥F_C, if e.1 ⊆ f.1 then c f else 0
        map_add' := fun c₁ c₂ => by
          ext e
          change (∑ f : ↥F_C, if e.1 ⊆ f.1 then c₁ f + c₂ f else 0) =
            (∑ f : ↥F_C, if e.1 ⊆ f.1 then c₁ f else 0) +
            (∑ f : ↥F_C, if e.1 ⊆ f.1 then c₂ f else 0)
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun f _ => ?_
          split_ifs <;> simp
        map_smul' := fun r c => by
          ext e
          change (∑ f : ↥F_C, if e.1 ⊆ f.1 then r * c f else 0) =
            r * (∑ f : ↥F_C, if e.1 ⊆ f.1 then c f else 0)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ => ?_
          split_ifs <;> simp }
    let d1 : (↥E_C → ZMod 2) →ₗ[ZMod 2] (↥C → ZMod 2) :=
      { toFun := fun w v => ∑ e : ↥E_C, if v.1 ∈ e.1 then w e else 0
        map_add' := fun w₁ w₂ => by
          ext v
          change (∑ e : ↥E_C, if v.1 ∈ e.1 then w₁ e + w₂ e else 0) =
            (∑ e : ↥E_C, if v.1 ∈ e.1 then w₁ e else 0) +
            (∑ e : ↥E_C, if v.1 ∈ e.1 then w₂ e else 0)
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> simp
        map_smul' := fun r w => by
          ext v
          change (∑ e : ↥E_C, if v.1 ∈ e.1 then r * w e else 0) =
            r * (∑ e : ↥E_C, if v.1 ∈ e.1 then w e else 0)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> simp }
    let aug : (↥C → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => ∑ v : ↥C, x v
        map_add' := fun x₁ x₂ => Finset.sum_add_distrib
        map_smul' := fun r x => by simp [Finset.mul_sum] }
    have hRangeD2_le_KerD1 : LinearMap.range d2 ≤ LinearMap.ker d1 := by
      rintro _ ⟨c, rfl⟩
      rw [LinearMap.mem_ker]
      ext v
      change (∑ e : ↥E_C, if v.1 ∈ e.1 then (∑ f : ↥F_C, if e.1 ⊆ f.1 then c f else 0) else 0) = 0
      have hSwap :
          (∑ e : ↥E_C, if v.1 ∈ e.1 then (∑ f : ↥F_C, if e.1 ⊆ f.1 then c f else 0) else 0) =
          ∑ f : ↥F_C, ∑ e : ↥E_C, if v.1 ∈ e.1 ∧ e.1 ⊆ f.1 then c f else 0 := by
        rw [← Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hv : v.1 ∈ e.1 <;> simp [hv]
      rw [hSwap]
      refine Finset.sum_eq_zero fun f _ => ?_
      have hf_mem : f.1 ∈ trisC := List.mem_toFinset.mp f.2
      by_cases hvf : v.1 ∈ f.1
      · have hErCard : (f.1.erase v.1).card = 2 := by
          rw [Finset.card_erase_of_mem hvf, hCard3 f.1 hf_mem]
        rcases Finset.card_eq_two.mp hErCard with ⟨u₁, u₂, hu12, hErEq⟩
        have hu₁_er : u₁ ∈ f.1.erase v.1 := by rw [hErEq]; simp
        have hu₂_er : u₂ ∈ f.1.erase v.1 := by rw [hErEq]; simp
        have hu₁_ne : u₁ ≠ v.1 := (Finset.mem_erase.mp hu₁_er).1
        have hu₁_f : u₁ ∈ f.1 := (Finset.mem_erase.mp hu₁_er).2
        have hu₂_ne : u₂ ≠ v.1 := (Finset.mem_erase.mp hu₂_er).1
        have hu₂_f : u₂ ∈ f.1 := (Finset.mem_erase.mp hu₂_er).2
        have he₁_mem : ({v.1, u₁} : Finset (Fin N)) ∈ E_C := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hu₁_ne.symm,
            f.1, hf_mem, ?_⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hvf
          · rw [Finset.mem_singleton.mp hz']; exact hu₁_f
        have he₂_mem : ({v.1, u₂} : Finset (Fin N)) ∈ E_C := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hu₂_ne.symm,
            f.1, hf_mem, ?_⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hvf
          · rw [Finset.mem_singleton.mp hz']; exact hu₂_f
        let e₁ : ↥E_C := ⟨{v.1, u₁}, he₁_mem⟩
        let e₂ : ↥E_C := ⟨{v.1, u₂}, he₂_mem⟩
        have he12 : e₁ ≠ e₂ := by
          intro hEq
          have hSetEq : ({v.1, u₁} : Finset (Fin N)) = {v.1, u₂} := congrArg Subtype.val hEq
          have hu₁_in : u₁ ∈ ({v.1, u₂} : Finset (Fin N)) := by rw [← hSetEq]; simp
          rcases Finset.mem_insert.mp hu₁_in with h1 | h2
          · exact hu₁_ne h1
          · exact hu12 (Finset.mem_singleton.mp h2)
        have hFilEq :
            (Finset.univ : Finset ↥E_C).filter (fun e => v.1 ∈ e.1 ∧ e.1 ⊆ f.1) = {e₁, e₂} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hve, hef⟩
            have he_card : e.1.card = 2 := (Finset.mem_filter.mp e.2).2.1
            have h_er1 : (e.1.erase v.1).card = 1 := by
              rw [Finset.card_erase_of_mem hve, he_card]
            rcases Finset.card_eq_one.mp h_er1 with ⟨u, hu_eq⟩
            have hu_in_e : u ∈ e.1.erase v.1 := by rw [hu_eq]; simp
            have hu_in_f : u ∈ f.1.erase v.1 := Finset.erase_subset_erase v.1 hef hu_in_e
            have he_val : e.1 = {v.1, u} := by
              calc e.1 = insert v.1 (e.1.erase v.1) := (Finset.insert_erase hve).symm
                _ = {v.1, u} := by rw [hu_eq]
            rw [hErEq] at hu_in_f
            rcases Finset.mem_insert.mp hu_in_f with rfl | hu₂_s
            · left; exact Subtype.ext he_val
            · right; rw [Finset.mem_singleton.mp hu₂_s] at he_val; exact Subtype.ext he_val
          · rintro (rfl | rfl)
            · refine ⟨by simp [e₁], fun z hz => ?_⟩
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hvf
              · rw [Finset.mem_singleton.mp hz']; exact hu₁_f
            · refine ⟨by simp [e₂], fun z hz => ?_⟩
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hvf
              · rw [Finset.mem_singleton.mp hz']; exact hu₂_f
        rw [← Finset.sum_filter, hFilEq, Finset.sum_pair he12, CharTwo.add_self_eq_zero]
      · refine Finset.sum_eq_zero fun e _ => ?_
        have hnot : ¬ (v.1 ∈ e.1 ∧ e.1 ⊆ f.1) := fun h => hvf (h.2 h.1)
        simp [hnot]
    have hRk2_le_Ker1 :
        Module.finrank (ZMod 2) ↥(LinearMap.range d2) ≤
        Module.finrank (ZMod 2) ↥(LinearMap.ker d1) :=
      Submodule.finrank_mono hRangeD2_le_KerD1
    have hStepD1 : ∀ a b : ↥C, (∃ f ∈ trisC, a.1 ∈ f ∧ b.1 ∈ f) →
        Pi.single a (1 : ZMod 2) + Pi.single b (1 : ZMod 2) ∈ LinearMap.range d1 := by
      rintro a b ⟨f, hf, ha_f, hb_f⟩
      by_cases hab : a = b
      · subst hab
        convert Submodule.zero_mem (LinearMap.range d1)
        ext u
        simp [CharTwo.add_self_eq_zero]
      · have hab_val : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
        have he_mem : ({a.1, b.1} : Finset (Fin N)) ∈ E_C := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hab_val, f, hf, ?_⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact ha_f
          · rw [Finset.mem_singleton.mp hz']; exact hb_f
        let e : ↥E_C := ⟨{a.1, b.1}, he_mem⟩
        refine ⟨Pi.single e (1 : ZMod 2), ?_⟩
        ext u
        change (∑ e' : ↥E_C, if u.1 ∈ e'.1 then (Pi.single e 1 : ↥E_C → ZMod 2) e' else 0) =
          (Pi.single a 1 : ↥C → ZMod 2) u + (Pi.single b 1 : ↥C → ZMod 2) u
        rw [Finset.sum_eq_single e
          (fun e' _ he' => by simp [Pi.single_eq_of_ne he'])
          (fun he_not => absurd (Finset.mem_univ e) he_not)]
        simp only [Pi.single_eq_same]
        by_cases hua : u = a
        · subst hua
          simp [e, Pi.single_eq_of_ne hab]
        · by_cases hub : u = b
          · subst hub
            simp [e, Pi.single_eq_of_ne (Ne.symm hab)]
          · have hua_v : u.1 ≠ a.1 := fun h => hua (Subtype.ext h)
            have hub_v : u.1 ≠ b.1 := fun h => hub (Subtype.ext h)
            simp [e, hua_v, hub_v, Pi.single_eq_of_ne hua, Pi.single_eq_of_ne hub]
    have hWalkD1 : ∀ u w : Fin N,
        Relation.ReflTransGen (fun x y => ∃ f ∈ trisC, x ∈ f ∧ y ∈ f) u w →
        ∀ (hu : u ∈ C) (hw : w ∈ C),
          Pi.single (⟨u, hu⟩ : ↥C) (1 : ZMod 2) + Pi.single (⟨w, hw⟩ : ↥C) (1 : ZMod 2) ∈
            LinearMap.range d1 := by
      intro u w hwalk
      induction hwalk with
      | refl =>
        intro hu _
        convert Submodule.zero_mem (LinearMap.range d1)
        ext z
        simp [CharTwo.add_self_eq_zero]
      | @tail m b _ hstep ih =>
        intro hu hb
        rcases hstep with ⟨f, hf, hm_f, hb_f⟩
        have hm : m ∈ C := by
          rw [← hVerts]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hm_f⟩
        have h1 := ih hu hm
        have h2 := hStepD1 ⟨m, hm⟩ ⟨b, hb⟩ ⟨f, hf, hm_f, hb_f⟩
        convert Submodule.add_mem (LinearMap.range d1) h1 h2 using 1
        ext z
        simp only [Pi.add_apply]
        have hself : (Pi.single (⟨m, hm⟩ : ↥C) 1 : ↥C → ZMod 2) z +
            (Pi.single (⟨m, hm⟩ : ↥C) 1 : ↥C → ZMod 2) z = 0 :=
          CharTwo.add_self_eq_zero _
        calc (Pi.single (⟨u, hu⟩ : ↥C) 1 : ↥C → ZMod 2) z +
                (Pi.single (⟨b, hb⟩ : ↥C) 1 : ↥C → ZMod 2) z
            = (Pi.single (⟨u, hu⟩ : ↥C) 1 : ↥C → ZMod 2) z + 0 +
                (Pi.single (⟨b, hb⟩ : ↥C) 1 : ↥C → ZMod 2) z := by simp
          _ = (Pi.single (⟨u, hu⟩ : ↥C) 1 : ↥C → ZMod 2) z +
              ((Pi.single (⟨m, hm⟩ : ↥C) 1 : ↥C → ZMod 2) z +
                (Pi.single (⟨m, hm⟩ : ↥C) 1 : ↥C → ZMod 2) z) +
              (Pi.single (⟨b, hb⟩ : ↥C) 1 : ↥C → ZMod 2) z := by rw [hself]
          _ = ((Pi.single (⟨u, hu⟩ : ↥C) 1 : ↥C → ZMod 2) z +
                (Pi.single (⟨m, hm⟩ : ↥C) 1 : ↥C → ZMod 2) z) +
              ((Pi.single (⟨m, hm⟩ : ↥C) 1 : ↥C → ZMod 2) z +
                (Pi.single (⟨b, hb⟩ : ↥C) 1 : ↥C → ZMod 2) z) := by
              abel
    obtain ⟨v₀, hv₀⟩ := hConn.1
    let vhat₀ : ↥C := ⟨v₀, hv₀⟩
    have hKerAug_le_RangeD1 : LinearMap.ker aug ≤ LinearMap.range d1 := by
      intro x hx
      have hsum0 : ∑ v : ↥C, x v = 0 := LinearMap.mem_ker.mp hx
      have hmem :
          ∑ v : ↥C, x v • (Pi.single vhat₀ (1 : ZMod 2) + Pi.single v (1 : ZMod 2)) ∈
            LinearMap.range d1 :=
        Submodule.sum_mem _ fun v _ =>
          Submodule.smul_mem _ _ (hWalkD1 v₀ v.1 (hConn.2 v₀ hv₀ v.1 v.2) hv₀ v.2)
      convert hmem using 1
      ext u
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, ← Finset.sum_mul, hsum0, zero_mul, zero_add]
      rw [Finset.sum_eq_single u
        (fun v _ hvu => by simp [Pi.single_eq_of_ne (Ne.symm hvu)])
        (fun hu_not => absurd (Finset.mem_univ u) hu_not)]
      simp
    have hAugRN :
        Module.finrank (ZMod 2) ↥(LinearMap.range aug) +
        Module.finrank (ZMod 2) ↥(LinearMap.ker aug) = C.card := by
      rw [LinearMap.finrank_range_add_finrank_ker aug, Module.finrank_fintype_fun_eq_card,
        Fintype.card_coe]
    have hAugRkLe1 : Module.finrank (ZMod 2) ↥(LinearMap.range aug) ≤ 1 := by
      calc Module.finrank (ZMod 2) ↥(LinearMap.range aug)
          ≤ Module.finrank (ZMod 2) (ZMod 2) := Submodule.finrank_le _
        _ = 1 := Module.finrank_self (ZMod 2)
    have hKerAug_le_Rk1 :
        Module.finrank (ZMod 2) ↥(LinearMap.ker aug) ≤
        Module.finrank (ZMod 2) ↥(LinearMap.range d1) :=
      Submodule.finrank_mono hKerAug_le_RangeD1
    obtain ⟨f₀, hf₀⟩ := List.exists_mem_of_ne_nil trisC hTris_ne
    let fhat₀ : ↥F_C := ⟨f₀, List.mem_toFinset.mpr hf₀⟩
    let ev₀ : ↥(LinearMap.ker d2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun w => w.1 fhat₀
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hKerEv0 : LinearMap.ker ev₀ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro w hw0
      have hw_ker : d2 w.1 = 0 := LinearMap.mem_ker.mp w.2
      have hw_f0 : w.1 fhat₀ = 0 := LinearMap.mem_ker.mp hw0
      have hConstEdge : ∀ (h₁ h₂ : ↥F_C) (e : ↥E_C),
          e.1 ⊆ h₁.1 → e.1 ⊆ h₂.1 → w.1 h₁ = w.1 h₂ := by
        intro h₁ h₂ e he₁ he₂
        by_cases h12 : h₁ = h₂
        · rw [h12]
        · have hLen2 : (trisC.filter (fun f => decide (e.1 ⊆ f))).length = 2 :=
            hEdge2 e.1 e.2
          rcases hfl : trisC.filter (fun f => decide (e.1 ⊆ f)) with _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩
          · rw [hfl] at hLen2; simp at hLen2
          · rw [hfl] at hLen2; simp at hLen2
          · have hSubEq : (Finset.univ : Finset ↥F_C).filter (fun f => e.1 ⊆ f.1) = {h₁, h₂} := by
              have hIn12 : ∀ f : ↥F_C, e.1 ⊆ f.1 → f.1 = x₁ ∨ f.1 = x₂ := by
                intro f hef
                have hmem_fl : f.1 ∈ trisC.filter (fun g => decide (e.1 ⊆ g)) :=
                  List.mem_filter.mpr ⟨List.mem_toFinset.mp f.2, decide_eq_true hef⟩
                rw [hfl] at hmem_fl
                simpa using hmem_fl
              have hCardLe2 : ((Finset.univ : Finset ↥F_C).filter (fun f => e.1 ⊆ f.1)).card ≤ 2 := by
                have hImgSub :
                    ((Finset.univ : Finset ↥F_C).filter (fun f => e.1 ⊆ f.1)).image Subtype.val ⊆
                    ({x₁, x₂} : Finset (Finset (Fin N))) := by
                  intro y hy
                  rcases Finset.mem_image.mp hy with ⟨f, hf_fil, rfl⟩
                  rcases hIn12 f (Finset.mem_filter.mp hf_fil).2 with h_eq | h_eq <;> simp [h_eq]
                calc ((Finset.univ : Finset ↥F_C).filter (fun f => e.1 ⊆ f.1)).card
                    = (((Finset.univ : Finset ↥F_C).filter (fun f => e.1 ⊆ f.1)).image Subtype.val).card :=
                      (Finset.card_image_of_injective _ Subtype.val_injective).symm
                  _ ≤ ({x₁, x₂} : Finset (Finset (Fin N))).card := Finset.card_le_card hImgSub
                  _ ≤ 2 := Finset.card_le_two
              refine (Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair h12]; exact hCardLe2)).symm
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁⟩
              · rw [Finset.mem_singleton.mp hx']
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₂⟩
            have hEval0 : (d2 w.1) e = 0 := by rw [hw_ker]; rfl
            change (∑ f : ↥F_C, if e.1 ⊆ f.1 then w.1 f else 0) = 0 at hEval0
            rw [← Finset.sum_filter, hSubEq, Finset.sum_pair h12] at hEval0
            exact CharTwo.add_eq_zero.mp hEval0
          · rw [hfl] at hLen2; simp at hLen2
      have hConstVert : ∀ (h₁ h₂ : ↥F_C) (v : Fin N),
          v ∈ h₁.1 → v ∈ h₂.1 → w.1 h₁ = w.1 h₂ := by
        intro h₁ h₂ v hv₁ hv₂
        have hf₁_mem : h₁.1 ∈ trisC := List.mem_toFinset.mp h₁.2
        have hf₂_mem : h₂.1 ∈ trisC := List.mem_toFinset.mp h₂.2
        have hv_surf : v ∈ surf2Verts N trisC :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁.1, hf₁_mem, hv₁⟩
        let lkEdges := (trisC.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        have hLkConn : IsSimpleGraphConn lkVerts lkEdges := (hLk v hv_surf).1
        have hSameRay : ∀ (u : Fin N) (g₁ g₂ : ↥F_C),
            v ∈ g₁.1 → u ∈ g₁.1 \ {v} → v ∈ g₂.1 → u ∈ g₂.1 \ {v} → w.1 g₁ = w.1 g₂ := by
          intro u g₁ g₂ hvg₁ hug₁ hvg₂ hug₂
          have huv : v ≠ u := fun h => (Finset.mem_sdiff.mp hug₁).2 (Finset.mem_singleton.mpr h.symm)
          have he_mem : ({v, u} : Finset (Fin N)) ∈ E_C := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv,
              g₁.1, List.mem_toFinset.mp g₁.2, ?_⟩
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hvg₁
            · rw [Finset.mem_singleton.mp hz']; exact (Finset.mem_sdiff.mp hug₁).1
          refine hConstEdge g₁ g₂ ⟨{v, u}, he_mem⟩ ?_ ?_
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hvg₁
            · rw [Finset.mem_singleton.mp hz']; exact (Finset.mem_sdiff.mp hug₁).1
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hvg₂
            · rw [Finset.mem_singleton.mp hz']; exact (Finset.mem_sdiff.mp hug₂).1
        have hLkWalk : ∀ a b : Fin N,
            Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges, x ∈ s ∧ y ∈ s) a b →
            ∀ (g₁ g₂ : ↥F_C),
              v ∈ g₁.1 → a ∈ g₁.1 \ {v} → v ∈ g₂.1 → b ∈ g₂.1 \ {v} → w.1 g₁ = w.1 g₂ := by
          intro a b hwk
          induction hwk with
          | refl =>
            intro g₁ g₂ hvg₁ hag₁ hvg₂ hag₂
            exact hSameRay a g₁ g₂ hvg₁ hag₁ hvg₂ hag₂
          | @tail m b _ hstep ih =>
            intro g₁ g₂ hvg₁ hag₁ hvg₂ hbg₂
            rcases hstep with ⟨s, hs_lk, hm_s, hb_s⟩
            rcases List.mem_map.mp hs_lk with ⟨f_s, hf_fil, rfl⟩
            have hf_s_mem : f_s ∈ trisC := (List.mem_filter.mp hf_fil).1
            have hv_fs : v ∈ f_s := of_decide_eq_true (List.mem_filter.mp hf_fil).2
            let g_s : ↥F_C := ⟨f_s, List.mem_toFinset.mpr hf_s_mem⟩
            exact (ih g₁ g_s hvg₁ hag₁ hv_fs hm_s).trans
              (hSameRay b g_s g₂ hv_fs hb_s hvg₂ hbg₂)
        have hEr1_pos : 0 < (h₁.1 \ {v}).card := by
          have : (h₁.1 \ {v}).card = (h₁.1.erase v).card := by rw [Finset.sdiff_singleton_eq_erase]
          rw [this, Finset.card_erase_of_mem hv₁, hCard3 h₁.1 hf₁_mem]
          omega
        have hEr2_pos : 0 < (h₂.1 \ {v}).card := by
          have : (h₂.1 \ {v}).card = (h₂.1.erase v).card := by rw [Finset.sdiff_singleton_eq_erase]
          rw [this, Finset.card_erase_of_mem hv₂, hCard3 h₂.1 hf₂_mem]
          omega
        obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp hEr1_pos
        obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp hEr2_pos
        have hu₁_lk : u₁ ∈ lkVerts := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁.1 \ {v}, ?_, hu₁⟩
          exact List.mem_map.mpr ⟨h₁.1, List.mem_filter.mpr ⟨hf₁_mem, decide_eq_true hv₁⟩, rfl⟩
        have hu₂_lk : u₂ ∈ lkVerts := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂.1 \ {v}, ?_, hu₂⟩
          exact List.mem_map.mpr ⟨h₂.1, List.mem_filter.mpr ⟨hf₂_mem, decide_eq_true hv₂⟩, rfl⟩
        exact hLkWalk u₁ u₂ (hLkConn.2 u₁ hu₁_lk u₂ hu₂_lk) h₁ h₂ hv₁ hu₁ hv₂ hu₂
      have hGlobalWalk : ∀ a b : Fin N,
          Relation.ReflTransGen (fun x y => ∃ f ∈ trisC, x ∈ f ∧ y ∈ f) a b →
          ∀ (g₁ g₂ : ↥F_C), a ∈ g₁.1 → b ∈ g₂.1 → w.1 g₁ = w.1 g₂ := by
        intro a b hwk
        induction hwk with
        | refl =>
          intro g₁ g₂ hag₁ hag₂
          exact hConstVert g₁ g₂ a hag₁ hag₂
        | @tail m b _ hstep ih =>
          intro g₁ g₂ hag₁ hbg₂
          rcases hstep with ⟨f_s, hf_s, hm_fs, hb_fs⟩
          let g_s : ↥F_C := ⟨f_s, List.mem_toFinset.mpr hf_s⟩
          exact (ih g₁ g_s hag₁ hm_fs).trans (hConstVert g_s g₂ b hb_fs hbg₂)
      ext h
      change w.1 h = 0
      have hf₀_pos : 0 < f₀.card := by rw [hCard3 f₀ hf₀]; omega
      obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hf₀_pos
      have hh_mem : h.1 ∈ trisC := List.mem_toFinset.mp h.2
      have hh_pos : 0 < h.1.card := by rw [hCard3 h.1 hh_mem]; omega
      obtain ⟨a_h, ha_h⟩ := Finset.card_pos.mp hh_pos
      have ha₀_C : a₀ ∈ C := by
        rw [← hVerts]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀, hf₀, ha₀⟩
      have ha_h_C : a_h ∈ C := by
        rw [← hVerts]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, hh_mem, ha_h⟩
      rw [hGlobalWalk a_h a₀ (hConn.2 a_h ha_h_C a₀ ha₀_C) h fhat₀ ha_h ha₀, hw_f0]
    have hEvRN :
        Module.finrank (ZMod 2) ↥(LinearMap.range ev₀) +
        Module.finrank (ZMod 2) ↥(LinearMap.ker ev₀) =
        Module.finrank (ZMod 2) ↥(LinearMap.ker d2) :=
      LinearMap.finrank_range_add_finrank_ker ev₀
    rw [hKerEv0, finrank_bot, add_zero] at hEvRN
    have hKer2Le1 : Module.finrank (ZMod 2) ↥(LinearMap.ker d2) ≤ 1 := by
      rw [← hEvRN]
      calc Module.finrank (ZMod 2) ↥(LinearMap.range ev₀)
          ≤ Module.finrank (ZMod 2) (ZMod 2) := Submodule.finrank_le _
        _ = 1 := Module.finrank_self (ZMod 2)
    have hD2RN :
        Module.finrank (ZMod 2) ↥(LinearMap.range d2) +
        Module.finrank (ZMod 2) ↥(LinearMap.ker d2) = trisC.length := by
      rw [LinearMap.finrank_range_add_finrank_ker d2, Module.finrank_fintype_fun_eq_card,
        Fintype.card_coe, hFC_card]
    have hD1RN :
        Module.finrank (ZMod 2) ↥(LinearMap.range d1) +
        Module.finrank (ZMod 2) ↥(LinearMap.ker d1) = (surf2Edges N trisC).card := by
      rw [LinearMap.finrank_range_add_finrank_ker d1, Module.finrank_fintype_fun_eq_card,
        Fintype.card_coe]
    omega

  intro N C trisC hCoh
  dsimp only
  exact ⟨hEven N C trisC hCoh, hLe2 N C trisC hCoh.2.1 hCoh.2.2.1 hCoh.2.2.2.1⟩


theorem cut2ad_two_sided_ori_and_two_cycle_cone_cap : ∀ (M : ZHCombMan3)
      (X : Finset (Fin M.n))
      (c₁ : ℝ)
      (h_M : Fin M.n → ℝ),
      let trisX := fc1SurfTris M X
      IsFC1CombMan3 M →
      surf2Verts M.n trisX = X →
      (∀ t ∈ M.tets, ¬ (zhTetFinset t ⊆ X)) →
      (∀ e : Finset (Fin M.n), e.card = 2 → e ⊆ X →
        ((∃ f_b : Finset (Fin M.n), M.isBdryFace f_b ∧ e ⊆ f_b) ↔
          e ∈ surf2BdryEdges M.n trisX)) →
      (∀ v ∈ X, h_M v = c₁) →
      (∀ t ∈ M.tets, (zhTetFinset t ∩ X).Nonempty →
        (∀ v ∈ zhTetFinset t, |h_M v - c₁| < 1 / 8 ∧ (h_M v = c₁ ↔ v ∈ X)) ∧
        ((∀ v ∈ zhTetFinset t \ X, h_M v < c₁) ∨ (∀ v ∈ zhTetFinset t \ X, c₁ < h_M v))) →
      (∀ f ∈ trisX,
        ¬ M.isBdryFace f ∧
        (∃ t_neg ∈ M.tets, f ⊆ zhTetFinset t_neg ∧ ∀ v ∈ zhTetFinset t_neg \ f, h_M v < c₁) ∧
        (∃ t_pos ∈ M.tets, f ⊆ zhTetFinset t_pos ∧ ∀ v ∈ zhTetFinset t_pos \ f, c₁ < h_M v)) →
      (∀ e ∈ surf2Edges M.n trisX,
        (trisX.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (trisX.filter (fun f => decide (e ⊆ f))).length = 2) →
      (∀ v ∈ X,
        let lkEdges := (trisX.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges M.n trisX, v ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges M.n trisX, v ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) →
      (∃ oriTrisX : List (Fin M.n × Fin M.n × Fin M.n),
        oriTrisX.map (fun q => ({q.1, q.2.1, q.2.2} : Finset (Fin M.n))) = trisX ∧
        ∀ q₁ ∈ oriTrisX, ∀ q₂ ∈ oriTrisX, q₁ ≠ q₂ →
          ∀ u v : Fin M.n,
            ¬ (fc1edTriHasDirEdge q₁ u v = true ∧ fc1edTriHasDirEdge q₂ u v = true)) ∧
      (∀ C ∈ fc1SurfComps M X,
        let trisC := trisX.filter (fun f => decide (f ⊆ C))
        (surf2BdryEdges M.n trisC = ∅ → FC1EDCoherentOriSurf2 M.n C trisC) ∧
        (∀ (V_m V_p : Finset (Fin M.n)) (L_m L_p : List (Finset (Fin M.n))),
          let E_b := surf2BdryEdges M.n trisC
          V_m.Nonempty →
          V_p.Nonempty →
          Disjoint V_m V_p →
          V_m ∪ V_p = E_b.biUnion id →
          (∀ e ∈ E_b, e ⊆ V_m ∨ e ⊆ V_p) →
          (∀ e : Finset (Fin M.n), e ∈ L_m ↔ (e ∈ E_b ∧ e ⊆ V_m)) →
          (∀ e : Finset (Fin M.n), e ∈ L_p ↔ (e ∈ E_b ∧ e ⊆ V_p)) →
          IsSimpleGraphConn V_m L_m →
          IsSimpleGraphConn V_p L_p →
          ∃ (C_hat : Finset (Fin (M.n + 2))) (tris_hat : List (Finset (Fin (M.n + 2)))),
            FC1EDCoherentOriSurf2 (M.n + 2) C_hat tris_hat ∧
            ((C_hat.card : ℤ) - ((surf2Edges (M.n + 2) tris_hat).card : ℤ) + (tris_hat.length : ℤ)) =
              ((C.card : ℤ) - ((surf2Edges M.n trisC).card : ℤ) + (trisC.length : ℤ)) + 2)) :=
by
  have hS1 : ∀ (M : ZHCombMan3) (X : Finset (Fin M.n)) (c₁ : ℝ) (h_M : Fin M.n → ℝ),
      let trisX := fc1SurfTris M X
      IsFC1CombMan3 M →
      (∀ e : Finset (Fin M.n), e.card = 2 → e ⊆ X →
        ((∃ f_b : Finset (Fin M.n), M.isBdryFace f_b ∧ e ⊆ f_b) ↔
          e ∈ surf2BdryEdges M.n trisX)) →
      (∀ v ∈ X, h_M v = c₁) →
      (∀ t ∈ M.tets, (zhTetFinset t ∩ X).Nonempty →
        (∀ v ∈ zhTetFinset t, |h_M v - c₁| < 1 / 8 ∧ (h_M v = c₁ ↔ v ∈ X)) ∧
        ((∀ v ∈ zhTetFinset t \ X, h_M v < c₁) ∨ (∀ v ∈ zhTetFinset t \ X, c₁ < h_M v))) →
      (∀ f ∈ trisX,
        ¬ M.isBdryFace f ∧
        (∃ t_neg ∈ M.tets, f ⊆ zhTetFinset t_neg ∧ ∀ v ∈ zhTetFinset t_neg \ f, h_M v < c₁) ∧
        (∃ t_pos ∈ M.tets, f ⊆ zhTetFinset t_pos ∧ ∀ v ∈ zhTetFinset t_pos \ f, c₁ < h_M v)) →
      (∀ e ∈ surf2Edges M.n trisX,
        (trisX.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (trisX.filter (fun f => decide (e ⊆ f))).length = 2) →
      ∃ oriTrisX : List (Fin M.n × Fin M.n × Fin M.n),
        oriTrisX.map (fun q => ({q.1, q.2.1, q.2.2} : Finset (Fin M.n))) = trisX ∧
        ∀ q₁ ∈ oriTrisX, ∀ q₂ ∈ oriTrisX, q₁ ≠ q₂ →
          ∀ u v : Fin M.n,
            ¬ (fc1edTriHasDirEdge q₁ u v = true ∧ fc1edTriHasDirEdge q₂ u v = true) := by
    intro M X c₁ h_M trisX hFC1 hBdryEdge hValX hTetSign hTwoSided hMult
    let tStd : Fin 4 × Fin 4 × Fin 4 × Fin 4 := (0, 1, 2, 3)
    have hStdP1 : ∀ i j k : Fin 4,
        zhTetHasOrientedFace tStd i j k = zhTetHasOrientedFace tStd j k i := by decide
    have hStdP2 : ∀ i j k : Fin 4, i ≠ j → j ≠ k → k ≠ i →
        zhTetHasOrientedFace tStd i k j = ! zhTetHasOrientedFace tStd i j k := by decide
    have hStdP3 : ∀ i j k₁ k₂ : Fin 4,
        i ≠ j → i ≠ k₁ → i ≠ k₂ → j ≠ k₁ → j ≠ k₂ → k₁ ≠ k₂ →
        zhTetHasOrientedFace tStd i j k₂ = ! zhTetHasOrientedFace tStd i j k₁ := by
      intro i; fin_cases i <;> decide
    obtain ⟨_, hTetsMapNodup, hTet4, _, hFaceMult, hOriCancel, _⟩ := hFC1
    have hTets_nodup : M.tets.Nodup := List.Nodup.of_map zhTetFinset hTetsMapNodup
    have hX_nodup : trisX.Nodup := ((X.powersetCard 3).nodup_toList).filter _
    have hX_mem_spec : ∀ f ∈ trisX, f ⊆ X ∧ f.card = 3 ∧ (∃ t ∈ M.tets, f ⊆ zhTetFinset t) := by
      intro f hf
      have h1 := (List.mem_filter.mp hf).1
      have h2 : ∃ t ∈ M.tets, f ⊆ zhTetFinset t := of_decide_eq_true (List.mem_filter.mp hf).2
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_toList.mp h1)
      exact ⟨hsub, hcard, h2⟩
    have hMemTrisX_of : ∀ f : Finset (Fin M.n),
        f ⊆ X → f.card = 3 → (∃ t ∈ M.tets, f ⊆ zhTetFinset t) → f ∈ trisX := by
      intro f hsub hcard hex
      dsimp only [trisX, fc1SurfTris]
      exact List.mem_filter.mpr
        ⟨Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩),
         decide_eq_true_eq.mpr hex⟩
    classical
    let slotIdx : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → Fin M.n → Fin 4 :=
      fun t z => if z = t.1 then 0 else if z = t.2.1 then 1 else if z = t.2.2.1 then 2 else 3
    have hTetDist : ∀ t ∈ M.tets,
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
        t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
      intro t ht
      have hc4 : (zhTetFinset t).card = 4 := hTet4 t ht
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hEq
      · have hle : (zhTetFinset t).card ≤ 3 := by
          have : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by ext z; simp [zhTetFinset, hEq]
          rw [this]; exact Finset.card_le_three
        omega
      · have hle : (zhTetFinset t).card ≤ 3 := by
          have : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by ext z; simp [zhTetFinset, hEq]
          rw [this]; exact Finset.card_le_three
        omega
      · have hle : (zhTetFinset t).card ≤ 3 := by
          have : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by ext z; simp [zhTetFinset, hEq]
          rw [this]; exact Finset.card_le_three
        omega
      · have hle : (zhTetFinset t).card ≤ 3 := by
          have : zhTetFinset t = {t.1, t.2.2.1, t.2.2.2} := by ext z; simp [zhTetFinset, hEq]
          rw [this]; exact Finset.card_le_three
        omega
      · have hle : (zhTetFinset t).card ≤ 3 := by
          have : zhTetFinset t = {t.1, t.2.2.1, t.2.2.2} := by ext z; simp [zhTetFinset, hEq]
          rw [this]; exact Finset.card_le_three
        omega
      · have hle : (zhTetFinset t).card ≤ 3 := by
          have : zhTetFinset t = {t.1, t.2.1, t.2.2.2} := by ext z; simp [zhTetFinset, hEq]
          rw [this]; exact Finset.card_le_three
        omega
    have hSlotInj : ∀ t ∈ M.tets, ∀ u ∈ zhTetFinset t, ∀ v ∈ zhTetFinset t,
        (slotIdx t u = slotIdx t v ↔ u = v) := by
      intro t ht u hu v hv
      obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hTetDist t ht
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
        simp [slotIdx, h12, h12.symm, h13, h13.symm, h14, h14.symm,
          h23, h23.symm, h24, h24.symm, h34, h34.symm]
    have hTetSlot : ∀ t ∈ M.tets,
        ∀ a ∈ zhTetFinset t, ∀ b ∈ zhTetFinset t, ∀ c ∈ zhTetFinset t,
          zhTetHasOrientedFace t a b c =
            zhTetHasOrientedFace tStd (slotIdx t a) (slotIdx t b) (slotIdx t c) := by
      intro t ht a ha b hb c hc
      obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hTetDist t ht
      have h0 : slotIdx t t.1 = 0 := by simp [slotIdx]
      have h1 : slotIdx t t.2.1 = 1 := by simp [slotIdx, h12.symm]
      have h2 : slotIdx t t.2.2.1 = 2 := by simp [slotIdx, h13.symm, h23.symm]
      have h3 : slotIdx t t.2.2.2 = 3 := by simp [slotIdx, h14.symm, h24.symm, h34.symm]
      have hCycEq : ∀ x ∈ zhTetFinset t, ∀ y ∈ zhTetFinset t, ∀ z ∈ zhTetFinset t,
          zhEvenCycle3 x y z a b c =
            zhEvenCycle3 (slotIdx t x) (slotIdx t y) (slotIdx t z)
              (slotIdx t a) (slotIdx t b) (slotIdx t c) := by
        intro x hx y hy z hz
        unfold zhEvenCycle3
        refine decide_eq_decide.mpr ?_
        simp only [hSlotInj t ht a ha x hx, hSlotInj t ht b hb y hy, hSlotInj t ht c hc z hz,
          hSlotInj t ht a ha y hy, hSlotInj t ht b hb z hz, hSlotInj t ht c hc x hx,
          hSlotInj t ht a ha z hz, hSlotInj t ht b hb x hx, hSlotInj t ht c hc y hy]
      have hm1 : t.1 ∈ zhTetFinset t := by simp [zhTetFinset]
      have hm2 : t.2.1 ∈ zhTetFinset t := by simp [zhTetFinset]
      have hm3 : t.2.2.1 ∈ zhTetFinset t := by simp [zhTetFinset]
      have hm4 : t.2.2.2 ∈ zhTetFinset t := by simp [zhTetFinset]
      unfold zhTetHasOrientedFace
      rw [hCycEq _ hm2 _ hm3 _ hm4, hCycEq _ hm1 _ hm4 _ hm3,
          hCycEq _ hm1 _ hm2 _ hm4, hCycEq _ hm1 _ hm3 _ hm2,
          h0, h1, h2, h3]
    have hP1 : ∀ t ∈ M.tets, ∀ a ∈ zhTetFinset t, ∀ b ∈ zhTetFinset t, ∀ c ∈ zhTetFinset t,
        zhTetHasOrientedFace t a b c = zhTetHasOrientedFace t b c a := by
      intro t ht a ha b hb c hc
      rw [hTetSlot t ht a ha b hb c hc, hTetSlot t ht b hb c hc a ha]
      exact hStdP1 _ _ _
    have hP2 : ∀ t ∈ M.tets, ∀ a ∈ zhTetFinset t, ∀ b ∈ zhTetFinset t, ∀ c ∈ zhTetFinset t,
        a ≠ b → b ≠ c → c ≠ a →
        zhTetHasOrientedFace t a c b = ! zhTetHasOrientedFace t a b c := by
      intro t ht a ha b hb c hc hab hbc hca
      rw [hTetSlot t ht a ha c hc b hb, hTetSlot t ht a ha b hb c hc]
      exact hStdP2 _ _ _
        (mt (hSlotInj t ht a ha b hb).mp hab)
        (mt (hSlotInj t ht b hb c hc).mp hbc)
        (mt (hSlotInj t ht c hc a ha).mp hca)
    have hP3 : ∀ t ∈ M.tets,
        ∀ x ∈ zhTetFinset t, ∀ y ∈ zhTetFinset t,
        ∀ w₁ ∈ zhTetFinset t, ∀ w₂ ∈ zhTetFinset t,
        x ≠ y → x ≠ w₁ → x ≠ w₂ → y ≠ w₁ → y ≠ w₂ → w₁ ≠ w₂ →
        zhTetHasOrientedFace t x y w₂ = ! zhTetHasOrientedFace t x y w₁ := by
      intro t ht x hx y hy w₁ hw₁ w₂ hw₂ hxy hxw1 hxw2 hyw1 hyw2 hw12
      rw [hTetSlot t ht x hx y hy w₂ hw₂, hTetSlot t ht x hx y hy w₁ hw₁]
      exact hStdP3 _ _ _ _
        (mt (hSlotInj t ht x hx y hy).mp hxy)
        (mt (hSlotInj t ht x hx w₁ hw₁).mp hxw1)
        (mt (hSlotInj t ht x hx w₂ hw₂).mp hxw2)
        (mt (hSlotInj t ht y hy w₁ hw₁).mp hyw1)
        (mt (hSlotInj t ht y hy w₂ hw₂).mp hyw2)
        (mt (hSlotInj t ht w₁ hw₁ w₂ hw₂).mp hw12)
    have hUniquePosTet : ∀ f ∈ trisX,
        ∃ t_pos : Fin M.n × Fin M.n × Fin M.n × Fin M.n,
          t_pos ∈ M.tets ∧ f ⊆ zhTetFinset t_pos ∧
          M.tets.toFinset.filter (fun t => f ⊆ zhTetFinset t ∧ ∀ u ∈ zhTetFinset t \ X, c₁ < h_M u) =
            {t_pos} := by
      intro f hfX
      obtain ⟨hf_sub_X, hf_card3, hf_ex⟩ := hX_mem_spec f hfX
      obtain ⟨hNotBdry_f, ⟨t_neg, ht_neg, hf_neg, hlt_neg⟩, ⟨t_pos, ht_pos, hf_pos, hgt_pos⟩⟩ :=
        hTwoSided f hfX
      have hLen2 : (M.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 := by
        rcases hFaceMult f hf_card3 hf_ex with h1 | h2
        · exact absurd ⟨hf_card3, h1⟩ hNotBdry_f
        · exact h2
      have hSdCard1 : (zhTetFinset t_neg \ f).card = 1 := by
        have hU := Finset.sdiff_union_of_subset hf_neg
        have hC := Finset.card_union_of_disjoint
          (Finset.sdiff_disjoint : Disjoint (zhTetFinset t_neg \ f) f)
        rw [hU, hTet4 t_neg ht_neg, hf_card3] at hC
        omega
      obtain ⟨u_neg, hu_neg⟩ := Finset.card_pos.mp (show 0 < (zhTetFinset t_neg \ f).card by omega)
      have hlt_uneg : h_M u_neg < c₁ := hlt_neg u_neg hu_neg
      have huneg_notX : u_neg ∉ X := fun hx => by
        have := hValX u_neg hx; linarith
      have huneg_t : u_neg ∈ zhTetFinset t_neg := (Finset.mem_sdiff.mp hu_neg).1
      have ht_ne : t_neg ≠ t_pos := fun hEq => by
        rw [hEq] at hu_neg
        have := hgt_pos u_neg hu_neg
        linarith
      have hOnlyTwo : ∀ t ∈ M.tets, f ⊆ zhTetFinset t → t = t_neg ∨ t = t_pos := by
        rcases hfl : M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
          _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩
        · rw [hfl] at hLen2; simp at hLen2
        · rw [hfl] at hLen2; simp at hLen2
        · have hTwoSet : ({t_neg, t_pos} : Finset _) = {x₁, x₂} := by
            refine Finset.eq_of_subset_of_card_le ?_
              (by rw [Finset.card_pair ht_ne]; exact Finset.card_le_two)
            intro z hz
            rcases Finset.mem_insert.mp hz with hz_eq | hz'
            · rw [hz_eq]
              have hm : t_neg ∈ M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
                List.mem_filter.mpr ⟨ht_neg, decide_eq_true hf_neg⟩
              rw [hfl] at hm; simpa using hm
            · rw [Finset.mem_singleton.mp hz']
              have hm : t_pos ∈ M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
                List.mem_filter.mpr ⟨ht_pos, decide_eq_true hf_pos⟩
              rw [hfl] at hm; simpa using hm
          intro t ht hft
          have hm : t ∈ ({x₁, x₂} : Finset _) := by
            have hmf : t ∈ M.tets.filter (fun z => decide (f ⊆ zhTetFinset z)) :=
              List.mem_filter.mpr ⟨ht, decide_eq_true hft⟩
            rw [hfl] at hmf; simpa using hmf
          rw [← hTwoSet] at hm
          simpa using hm
        · rw [hfl] at hLen2; simp at hLen2
      refine ⟨t_pos, ht_pos, hf_pos, ?_⟩
      ext t
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨ht, hft, hpos_t⟩
        rcases hOnlyTwo t ht hft with rfl | rfl
        · exfalso
          have := hpos_t u_neg (Finset.mem_sdiff.mpr ⟨huneg_t, huneg_notX⟩)
          linarith
        · rfl
      · rintro rfl
        refine ⟨ht_pos, hf_pos, fun u hu => ?_⟩
        exact hgt_pos u (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hu).1,
          fun huf => (Finset.mem_sdiff.mp hu).2 (hf_sub_X huf)⟩)
    let tPos : (f : Finset (Fin M.n)) → f ∈ trisX → Fin M.n × Fin M.n × Fin M.n × Fin M.n :=
      fun f hfX => Classical.choose (hUniquePosTet f hfX)
    have htPos_spec : ∀ (f : Finset (Fin M.n)) (hfX : f ∈ trisX),
        tPos f hfX ∈ M.tets ∧
        f ⊆ zhTetFinset (tPos f hfX) ∧
        M.tets.toFinset.filter (fun t => f ⊆ zhTetFinset t ∧ ∀ u ∈ zhTetFinset t \ X, c₁ < h_M u) =
          {tPos f hfX} :=
      fun f hfX => Classical.choose_spec (hUniquePosTet f hfX)
    have hExOriTriple : ∀ (f : Finset (Fin M.n)) (hfX : f ∈ trisX),
        ∃ q : Fin M.n × Fin M.n × Fin M.n,
          ({q.1, q.2.1, q.2.2} : Finset (Fin M.n)) = f ∧
          zhTetHasOrientedFace (tPos f hfX) q.1 q.2.1 q.2.2 = true := by
      intro f hfX
      obtain ⟨ht_mem, hf_sub, _⟩ := htPos_spec f hfX
      have hf3 : f.card = 3 := (hX_mem_spec f hfX).2.1
      rcases Finset.card_eq_three.mp hf3 with ⟨a, b, c, hab, hac, hbc, hf_abc⟩
      have ha : a ∈ zhTetFinset (tPos f hfX) := hf_sub (by rw [hf_abc]; simp)
      have hb : b ∈ zhTetFinset (tPos f hfX) := hf_sub (by rw [hf_abc]; simp)
      have hc : c ∈ zhTetFinset (tPos f hfX) := hf_sub (by rw [hf_abc]; simp)
      by_cases h_abc : zhTetHasOrientedFace (tPos f hfX) a b c = true
      · exact ⟨(a, b, c), hf_abc.symm, h_abc⟩
      · refine ⟨(a, c, b), ?_, ?_⟩
        · rw [hf_abc]; ext z; simp; tauto
        · rw [hP2 (tPos f hfX) ht_mem a ha b hb c hc hab hbc hac.symm,
              Bool.eq_false_iff.mpr h_abc]
          rfl
    let oriOf : (f : Finset (Fin M.n)) → f ∈ trisX → Fin M.n × Fin M.n × Fin M.n :=
      fun f hfX => Classical.choose (hExOriTriple f hfX)
    have horiOf_set : ∀ (f : Finset (Fin M.n)) (hfX : f ∈ trisX),
        ({(oriOf f hfX).1, (oriOf f hfX).2.1, (oriOf f hfX).2.2} : Finset (Fin M.n)) = f :=
      fun f hfX => (Classical.choose_spec (hExOriTriple f hfX)).1
    have horiOf_face : ∀ (f : Finset (Fin M.n)) (hfX : f ∈ trisX),
        zhTetHasOrientedFace (tPos f hfX) (oriOf f hfX).1 (oriOf f hfX).2.1 (oriOf f hfX).2.2 = true :=
      fun f hfX => (Classical.choose_spec (hExOriTriple f hfX)).2
    let oriTrisX : List (Fin M.n × Fin M.n × Fin M.n) :=
      trisX.attach.map (fun ⟨f, hfX⟩ => oriOf f hfX)
    have hMapEq : oriTrisX.map (fun q => ({q.1, q.2.1, q.2.2} : Finset (Fin M.n))) = trisX := by
      dsimp [oriTrisX]
      rw [List.map_map]
      calc List.map _ trisX.attach
          = List.map Subtype.val trisX.attach :=
            List.map_congr_left fun ⟨f, hfX⟩ _ => horiOf_set f hfX
        _ = trisX := List.unattach_attach
    have hUnpackDir : ∀ (f : Finset (Fin M.n)) (hfX : f ∈ trisX) (x y : Fin M.n),
        fc1edTriHasDirEdge (oriOf f hfX) x y = true →
        ∃ z : Fin M.n,
          x ≠ y ∧ z ∉ ({x, y} : Finset (Fin M.n)) ∧
          f = {x, y, z} ∧
          zhTetHasOrientedFace (tPos f hfX) x y z = true := by
      intro f hfX x y hdir
      let q := oriOf f hfX
      change fc1edTriHasDirEdge q x y = true at hdir
      have hq_set : ({q.1, q.2.1, q.2.2} : Finset (Fin M.n)) = f := horiOf_set f hfX
      have hq_face : zhTetHasOrientedFace (tPos f hfX) q.1 q.2.1 q.2.2 = true := horiOf_face f hfX
      obtain ⟨ht_mem, hf_sub, _⟩ := htPos_spec f hfX
      have hf3 : f.card = 3 := (hX_mem_spec f hfX).2.1
      have hq12 : q.1 ≠ q.2.1 := fun h => by
        rw [← hq_set, h, Finset.insert_eq_of_mem (by simp)] at hf3
        exact absurd hf3 (by have := @Finset.card_le_two _ _ q.2.1 q.2.2; omega)
      have hq23 : q.2.1 ≠ q.2.2 := fun h => by
        rw [← hq_set, h, Finset.pair_eq_singleton] at hf3
        exact absurd hf3 (by have := @Finset.card_le_two _ _ q.1 q.2.2; omega)
      have hq31 : q.2.2 ≠ q.1 := fun h => by
        have hsub2 : ({q.1, q.2.1, q.2.2} : Finset (Fin M.n)) = {q.1, q.2.1} := by
          rw [h]; ext w; simp; tauto
        rw [← hq_set, hsub2] at hf3
        exact absurd hf3 (by have := @Finset.card_le_two _ _ q.1 q.2.1; omega)
      have h1_t : q.1 ∈ zhTetFinset (tPos f hfX) := hf_sub (hq_set ▸ by simp)
      have h2_t : q.2.1 ∈ zhTetFinset (tPos f hfX) := hf_sub (hq_set ▸ by simp)
      have h3_t : q.2.2 ∈ zhTetFinset (tPos f hfX) := hf_sub (hq_set ▸ by simp)
      rcases of_decide_eq_true hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨q.2.2, hq12, ?_, hq_set.symm, hq_face⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hq31, hq23.symm⟩
      · refine ⟨q.1, hq23, ?_, ?_, ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hq12, hq31.symm⟩
        · rw [← hq_set]; ext w; simp; tauto
        · rw [← hP1 (tPos f hfX) ht_mem q.1 h1_t q.2.1 h2_t q.2.2 h3_t]; exact hq_face
      · refine ⟨q.2.1, hq31, ?_, ?_, ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hq23, hq12.symm⟩
        · rw [← hq_set]; ext w; simp; tauto
        · rw [← hP1 (tPos f hfX) ht_mem q.2.1 h2_t q.2.2 h3_t q.1 h1_t,
              ← hP1 (tPos f hfX) ht_mem q.1 h1_t q.2.1 h2_t q.2.2 h3_t]
          exact hq_face
    refine ⟨oriTrisX, hMapEq, ?_⟩
    rintro q₁ hq₁ q₂ hq₂ hq12 x y ⟨hdir₁, hdir₂⟩
    rcases List.mem_map.mp hq₁ with ⟨⟨f₁, hf₁X⟩, _, rfl⟩
    rcases List.mem_map.mp hq₂ with ⟨⟨f₂, hf₂X⟩, _, rfl⟩
    have hf12 : f₁ ≠ f₂ := fun h => by subst h; exact hq12 rfl
    obtain ⟨z₁, hxy, hz₁_not, hf₁_eq, hface₁⟩ := hUnpackDir f₁ hf₁X x y hdir₁
    obtain ⟨z₂, _, hz₂_not, hf₂_eq, hface₂⟩ := hUnpackDir f₂ hf₂X x y hdir₂
    have hz12 : z₁ ≠ z₂ := fun h => hf12 (by rw [hf₁_eq, hf₂_eq, h])
    let e : Finset (Fin M.n) := {x, y}
    have he_f₁ : e ⊆ f₁ := by
      rw [hf₁_eq]; intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · simp
      · rw [Finset.mem_singleton.mp hw']; simp
    have he_f₂ : e ⊆ f₂ := by
      rw [hf₂_eq]; intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · simp
      · rw [Finset.mem_singleton.mp hw']; simp
    have hf₁_sub_X : f₁ ⊆ X := (hX_mem_spec f₁ hf₁X).1
    have he_sub_X : e ⊆ X := Finset.Subset.trans he_f₁ hf₁_sub_X
    have hxX : x ∈ X := he_sub_X (by simp [e])
    have hyX : y ∈ X := he_sub_X (by simp [e])
    have he_surfX : e ∈ surf2Edges M.n trisX :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hxy, f₁, hf₁X, he_f₁⟩
    have he_fil_eq :
        (trisX.filter (fun f => decide (e ⊆ f))).length = 2 ∧
        (∀ f ∈ trisX, e ⊆ f → f = f₁ ∨ f = f₂) := by
      have hLen12 : (trisX.filter (fun f => decide (e ⊆ f))).length = 1 ∨
          (trisX.filter (fun f => decide (e ⊆ f))).length = 2 := hMult e he_surfX
      have hf₁_mem : f₁ ∈ trisX.filter (fun f => decide (e ⊆ f)) :=
        List.mem_filter.mpr ⟨hf₁X, decide_eq_true he_f₁⟩
      have hf₂_mem : f₂ ∈ trisX.filter (fun f => decide (e ⊆ f)) :=
        List.mem_filter.mpr ⟨hf₂X, decide_eq_true he_f₂⟩
      rcases hLen12 with hL1 | hL2
      · exfalso
        rcases hfl : trisX.filter (fun f => decide (e ⊆ f)) with _ | ⟨g, _ | _⟩
        · rw [hfl] at hL1; simp at hL1
        · rw [hfl] at hf₁_mem hf₂_mem
          have h1 : f₁ = g := by simpa using hf₁_mem
          have h2 : f₂ = g := by simpa using hf₂_mem
          exact hf12 (h1.trans h2.symm)
        · rw [hfl] at hL1; simp at hL1
      · refine ⟨hL2, ?_⟩
        rcases hfl : trisX.filter (fun f => decide (e ⊆ f)) with _ | ⟨g₁, _ | ⟨g₂, _ | _⟩⟩
        · rw [hfl] at hL2; simp at hL2
        · rw [hfl] at hL2; simp at hL2
        · have hTwoSet : ({f₁, f₂} : Finset _) = {g₁, g₂} := by
            refine Finset.eq_of_subset_of_card_le ?_
              (by rw [Finset.card_pair hf12]; exact Finset.card_le_two)
            intro f hf_pair
            rcases Finset.mem_insert.mp hf_pair with rfl | hf_s
            · rw [hfl] at hf₁_mem; simpa using hf₁_mem
            · rw [Finset.mem_singleton.mp hf_s]; rw [hfl] at hf₂_mem; simpa using hf₂_mem
          intro f hfX hef
          have hm : f ∈ ({g₁, g₂} : Finset _) := by
            have hmf : f ∈ trisX.filter (fun f => decide (e ⊆ f)) :=
              List.mem_filter.mpr ⟨hfX, decide_eq_true hef⟩
            rw [hfl] at hmf; simpa using hmf
          rw [← hTwoSet] at hm; simpa using hm
        · rw [hfl] at hL2; simp at hL2
    obtain ⟨he_len2, hOnlyF12⟩ := he_fil_eq
    have he_not_bdry : e ∉ surf2BdryEdges M.n trisX := by
      intro hb
      have hL1 : (trisX.filter (fun f => decide (e ⊆ f))).length = 1 :=
        (Finset.mem_filter.mp hb).2
      omega
    have hNoBdry_e : ¬ ∃ f_b : Finset (Fin M.n), M.isBdryFace f_b ∧ e ⊆ f_b :=
      mt (hBdryEdge e (Finset.card_pair hxy) he_sub_X).mp he_not_bdry
    let T_e : Finset (Fin M.n × Fin M.n × Fin M.n × Fin M.n) :=
      M.tets.toFinset.filter (fun t => e ⊆ zhTetFinset t ∧ ∀ u ∈ zhTetFinset t \ X, c₁ < h_M u)
    let sgn : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → Fin M.n → ℤ :=
      fun t w => if zhTetHasOrientedFace t x y w = true then 1 else -1
    have hRowZero :
        (∑ t ∈ T_e, ∑ w ∈ Finset.univ \ e, if w ∈ zhTetFinset t then sgn t w else 0) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      obtain ⟨ht_fin, he_t, _⟩ := Finset.mem_filter.mp ht
      have ht_mem : t ∈ M.tets := List.mem_toFinset.mp ht_fin
      have hFilEq : (Finset.univ \ e).filter (fun w => w ∈ zhTetFinset t) = zhTetFinset t \ e := by
        ext w; simp [Finset.mem_sdiff, and_comm]
      have hSd2 : (zhTetFinset t \ e).card = 2 := by
        have hU := Finset.sdiff_union_of_subset he_t
        have hC := Finset.card_union_of_disjoint
          (Finset.sdiff_disjoint : Disjoint (zhTetFinset t \ e) e)
        rw [hU, hTet4 t ht_mem, Finset.card_pair hxy] at hC
        omega
      rcases Finset.card_eq_two.mp hSd2 with ⟨w₁, w₂, hw12, hPair⟩
      have hw₁_sd : w₁ ∈ zhTetFinset t \ e := by rw [hPair]; simp
      have hw₂_sd : w₂ ∈ zhTetFinset t \ e := by rw [hPair]; simp
      have hw₁_t : w₁ ∈ zhTetFinset t := (Finset.mem_sdiff.mp hw₁_sd).1
      have hw₂_t : w₂ ∈ zhTetFinset t := (Finset.mem_sdiff.mp hw₂_sd).1
      have hw₁_ne_e : w₁ ∉ e := (Finset.mem_sdiff.mp hw₁_sd).2
      have hw₂_ne_e : w₂ ∉ e := (Finset.mem_sdiff.mp hw₂_sd).2
      have hx_t : x ∈ zhTetFinset t := he_t (by simp [e])
      have hy_t : y ∈ zhTetFinset t := he_t (by simp [e])
      have hxw1 : x ≠ w₁ := fun h => hw₁_ne_e (by simp [e, h])
      have hyw1 : y ≠ w₁ := fun h => hw₁_ne_e (by simp [e, h])
      have hxw2 : x ≠ w₂ := fun h => hw₂_ne_e (by simp [e, h])
      have hyw2 : y ≠ w₂ := fun h => hw₂_ne_e (by simp [e, h])
      have hAlt := hP3 t ht_mem x hx_t y hy_t w₁ hw₁_t w₂ hw₂_t hxy hxw1 hxw2 hyw1 hyw2 hw12
      rw [← Finset.sum_filter, hFilEq, hPair, Finset.sum_pair hw12]
      dsimp [sgn]
      rw [hAlt]
      cases zhTetHasOrientedFace t x y w₁ <;> simp
    let S : Fin M.n → ℤ := fun w => ∑ t ∈ T_e.filter (fun t => w ∈ zhTetFinset t), sgn t w
    have hColSumZero : (∑ w ∈ Finset.univ \ e, S w) = 0 := by
      have hEq : (∑ w ∈ Finset.univ \ e, S w) =
          ∑ t ∈ T_e, ∑ w ∈ Finset.univ \ e, if w ∈ zhTetFinset t then sgn t w else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        dsimp [S]
        rw [Finset.sum_filter]
      rw [hEq, hRowZero]
    have hColOther : ∀ w ∈ Finset.univ \ e, w ≠ z₁ → w ≠ z₂ → S w = 0 := by
      intro w hw_not_e hw_z1 hw_z2
      have hw_ne : w ∉ e := (Finset.mem_sdiff.mp hw_not_e).2
      have hwx : x ≠ w := fun h => hw_ne (by simp [e, h])
      have hwy : y ≠ w := fun h => hw_ne (by simp [e, h])
      let f_w : Finset (Fin M.n) := {x, y, w}
      have hfw_card3 : f_w.card = 3 :=
        Finset.card_eq_three.mpr ⟨x, y, w, hxy, hwx, hwy, rfl⟩
      have he_fw : e ⊆ f_w := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz1
        · simp [f_w]
        · rw [Finset.mem_singleton.mp hz1]; simp [f_w]
      let A_w := T_e.filter (fun t => w ∈ zhTetFinset t)
      have hMemAw : ∀ t, t ∈ A_w ↔
          t ∈ M.tets ∧ f_w ⊆ zhTetFinset t ∧ ∀ u ∈ zhTetFinset t \ X, c₁ < h_M u := by
        intro t
        simp only [A_w, T_e, Finset.mem_filter, List.mem_toFinset]
        constructor
        · rintro ⟨⟨ht, het, hpos⟩, hwt⟩
          refine ⟨ht, ?_, hpos⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz1
          · exact het (by simp [e])
          · rcases Finset.mem_insert.mp hz1 with rfl | hz2
            · exact het (by simp [e])
            · rw [Finset.mem_singleton.mp hz2]; exact hwt
        · rintro ⟨ht, hfwt, hpos⟩
          exact ⟨⟨ht, Finset.Subset.trans he_fw hfwt, hpos⟩, hfwt (by simp [f_w])⟩
      by_cases hwX : w ∈ X
      · have hAw_empty : A_w = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro t₀ ht₀
          obtain ⟨ht₀_mem, hfw_t₀, _⟩ := (hMemAw t₀).mp ht₀
          have hfw_sub_X : f_w ⊆ X := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz1
            · exact hxX
            · rcases Finset.mem_insert.mp hz1 with rfl | hz2
              · exact hyX
              · rw [Finset.mem_singleton.mp hz2]; exact hwX
          have hfw_trisX : f_w ∈ trisX := hMemTrisX_of f_w hfw_sub_X hfw_card3 ⟨t₀, ht₀_mem, hfw_t₀⟩
          rcases hOnlyF12 f_w hfw_trisX he_fw with hEq1 | hEq2
          · have hw_in : w ∈ ({x, y, z₁} : Finset (Fin M.n)) := by
              rw [← hf₁_eq, ← hEq1]; simp [f_w]
            rcases Finset.mem_insert.mp hw_in with rfl | hw1
            · exact hwx rfl
            · rcases Finset.mem_insert.mp hw1 with rfl | hw2
              · exact hwy rfl
              · exact hw_z1 (Finset.mem_singleton.mp hw2)
          · have hw_in : w ∈ ({x, y, z₂} : Finset (Fin M.n)) := by
              rw [← hf₂_eq, ← hEq2]; simp [f_w]
            rcases Finset.mem_insert.mp hw_in with rfl | hw1
            · exact hwx rfl
            · rcases Finset.mem_insert.mp hw1 with rfl | hw2
              · exact hwy rfl
              · exact hw_z2 (Finset.mem_singleton.mp hw2)
        change (∑ t ∈ A_w, sgn t w) = 0
        rw [hAw_empty, Finset.sum_empty]
      · by_cases hAw_ne : A_w.Nonempty
        · obtain ⟨t₀, ht₀_Aw⟩ := hAw_ne
          obtain ⟨ht₀_mem, hfw_t₀, hpos_t₀⟩ := (hMemAw t₀).mp ht₀_Aw
          have hgt_w : c₁ < h_M w :=
            hpos_t₀ w (Finset.mem_sdiff.mpr ⟨hfw_t₀ (by simp [f_w]), hwX⟩)
          have hAllPos : ∀ t ∈ M.tets, f_w ⊆ zhTetFinset t → t ∈ A_w := by
            intro t ht hfwt
            refine (hMemAw t).mpr ⟨ht, hfwt, ?_⟩
            have hne_inter : (zhTetFinset t ∩ X).Nonempty :=
              ⟨x, Finset.mem_inter.mpr ⟨hfwt (by simp [f_w]), hxX⟩⟩
            rcases (hTetSign t ht hne_inter).2 with h_neg | h_pos
            · exfalso
              have := h_neg w (Finset.mem_sdiff.mpr ⟨hfwt (by simp [f_w]), hwX⟩)
              linarith
            · exact h_pos
          have hNotBdry_fw : ¬ M.isBdryFace f_w := fun hbdry => hNoBdry_e ⟨f_w, hbdry, he_fw⟩
          have hLen2 : (M.tets.filter (fun t => decide (f_w ⊆ zhTetFinset t))).length = 2 := by
            rcases hFaceMult f_w hfw_card3 ⟨t₀, ht₀_mem, hfw_t₀⟩ with h1 | h2
            · exact absurd ⟨hfw_card3, h1⟩ hNotBdry_fw
            · exact h2
          rcases hfl : M.tets.filter (fun t => decide (f_w ⊆ zhTetFinset t)) with
            _ | ⟨t_a, _ | ⟨t_b, _ | _⟩⟩
          · rw [hfl] at hLen2; simp at hLen2
          · rw [hfl] at hLen2; simp at hLen2
          · have hnd_fl : (M.tets.filter (fun t => decide (f_w ⊆ zhTetFinset t))).Nodup :=
              hTets_nodup.filter _
            rw [hfl] at hnd_fl
            have hne_ab : t_a ≠ t_b := fun h => (List.nodup_cons.mp hnd_fl).1 (by simp [h])
            have hta_fl : t_a ∈ M.tets.filter (fun t => decide (f_w ⊆ zhTetFinset t)) := by
              rw [hfl]; simp
            have htb_fl : t_b ∈ M.tets.filter (fun t => decide (f_w ⊆ zhTetFinset t)) := by
              rw [hfl]; simp
            have hta_mem : t_a ∈ M.tets := (List.mem_filter.mp hta_fl).1
            have hfw_ta : f_w ⊆ zhTetFinset t_a := of_decide_eq_true (List.mem_filter.mp hta_fl).2
            have htb_mem : t_b ∈ M.tets := (List.mem_filter.mp htb_fl).1
            have hfw_tb : f_w ⊆ zhTetFinset t_b := of_decide_eq_true (List.mem_filter.mp htb_fl).2
            have hAw_eq : A_w = {t_a, t_b} := by
              ext t
              simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · intro ht_Aw
                obtain ⟨ht_mem, hfwt, _⟩ := (hMemAw t).mp ht_Aw
                have hm : t ∈ M.tets.filter (fun z => decide (f_w ⊆ zhTetFinset z)) :=
                  List.mem_filter.mpr ⟨ht_mem, decide_eq_true hfwt⟩
                rw [hfl] at hm; simpa using hm
              · rintro (ht_eq | ht_eq)
                · rw [ht_eq]; exact hAllPos t_a hta_mem hfw_ta
                · rw [ht_eq]; exact hAllPos t_b htb_mem hfw_tb
            change (∑ t ∈ A_w, sgn t w) = 0
            rw [hAw_eq, Finset.sum_pair hne_ab]
            dsimp [sgn]
            cases hba : zhTetHasOrientedFace t_a x y w <;>
              cases hbb : zhTetHasOrientedFace t_b x y w
            · exfalso
              have hflip_a : zhTetHasOrientedFace t_a x w y = true := by
                rw [hP2 t_a hta_mem x (hfw_ta (by simp [f_w])) y (hfw_ta (by simp [f_w]))
                  w (hfw_ta (by simp [f_w])) hxy hwy hwx.symm, hba]
                rfl
              have hflip_b : zhTetHasOrientedFace t_b x w y = true := by
                rw [hP2 t_b htb_mem x (hfw_tb (by simp [f_w])) y (hfw_tb (by simp [f_w]))
                  w (hfw_tb (by simp [f_w])) hxy hwy hwx.symm, hbb]
                rfl
              exact hOriCancel t_a hta_mem t_b htb_mem hne_ab x w y ⟨hflip_a, hflip_b⟩
            · simp
            · simp
            · exfalso
              exact hOriCancel t_a hta_mem t_b htb_mem hne_ab x y w ⟨hba, hbb⟩
          · rw [hfl] at hLen2; simp at hLen2
        · rw [Finset.not_nonempty_iff_eq_empty] at hAw_ne
          change (∑ t ∈ A_w, sgn t w) = 0
          rw [hAw_ne, Finset.sum_empty]
    have hSz : ∀ (f_r : Finset (Fin M.n)) (hf_r : f_r ∈ trisX) (z_r : Fin M.n),
        f_r = {x, y, z_r} →
        zhTetHasOrientedFace (tPos f_r hf_r) x y z_r = true →
        S z_r = 1 := by
      intro f_r hf_r z_r hfr_eq hface_r
      have hFilEq : T_e.filter (fun t => z_r ∈ zhTetFinset t) =
          M.tets.toFinset.filter (fun t => f_r ⊆ zhTetFinset t ∧ ∀ u ∈ zhTetFinset t \ X, c₁ < h_M u) := by
        ext t
        simp only [T_e, Finset.mem_filter, List.mem_toFinset]
        constructor
        · rintro ⟨⟨ht, het, hpos⟩, hzt⟩
          refine ⟨ht, ?_, hpos⟩
          rw [hfr_eq]; intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw1
          · exact het (by simp [e])
          · rcases Finset.mem_insert.mp hw1 with rfl | hw2
            · exact het (by simp [e])
            · rw [Finset.mem_singleton.mp hw2]; exact hzt
        · rintro ⟨ht, hfrt, hpos⟩
          refine ⟨⟨ht, ?_, hpos⟩, hfrt (by rw [hfr_eq]; simp)⟩
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw1
          · exact hfrt (by rw [hfr_eq]; simp)
          · rw [Finset.mem_singleton.mp hw1]; exact hfrt (by rw [hfr_eq]; simp)
      dsimp [S]
      rw [hFilEq, (htPos_spec f_r hf_r).2.2, Finset.sum_singleton]
      dsimp [sgn]
      rw [hface_r]
      simp
    have hSz1 : S z₁ = 1 := hSz f₁ hf₁X z₁ hf₁_eq hface₁
    have hSz2 : S z₂ = 1 := hSz f₂ hf₂X z₂ hf₂_eq hface₂
    have hz₁_mem : z₁ ∈ Finset.univ \ e := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz₁_not⟩
    have hz₂_mem : z₂ ∈ Finset.univ \ e := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz₂_not⟩
    have hz₂_er : z₂ ∈ (Finset.univ \ e).erase z₁ := Finset.mem_erase.mpr ⟨hz12.symm, hz₂_mem⟩
    have hRestZero : (∑ w ∈ ((Finset.univ \ e).erase z₁).erase z₂, S w) = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      have hw2 : w ≠ z₂ := (Finset.mem_erase.mp hw).1
      have hw_er1 := (Finset.mem_erase.mp hw).2
      have hw1 : w ≠ z₁ := (Finset.mem_erase.mp hw_er1).1
      exact hColOther w (Finset.mem_erase.mp hw_er1).2 hw1 hw2
    have hSplit1 := (Finset.add_sum_erase (Finset.univ \ e) S hz₁_mem).symm
    have hSplit2 := (Finset.add_sum_erase ((Finset.univ \ e).erase z₁) S hz₂_er).symm
    rw [hColSumZero, hSplit2, hRestZero, hSz1, hSz2] at hSplit1
    omega

  have hS2 : ∀ (N : ℕ) (C V_m V_p : Finset (Fin N)) (trisC L_em L_ep : List (Finset (Fin N))),
      let E_b := surf2BdryEdges N trisC
      let old : Fin N → Fin (N + 2) := Fin.castAdd 2
      let v_m : Fin (N + 2) := ⟨N, by omega⟩
      let v_p : Fin (N + 2) := ⟨N + 1, by omega⟩
      let C_hat : Finset (Fin (N + 2)) := C.image old ∪ {v_m, v_p}
      let tris_hat : List (Finset (Fin (N + 2))) :=
        trisC.map (fun f => f.image old) ++
        L_em.map (fun e => insert v_m (e.image old)) ++
        L_ep.map (fun e => insert v_p (e.image old))
      C.Nonempty →
      trisC ≠ [] →
      trisC.Nodup →
      (∀ f ∈ trisC, f.card = 3) →
      surf2Verts N trisC = C →
      IsSimpleGraphConn C trisC →
      (∀ e ∈ surf2Edges N trisC,
        (trisC.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (trisC.filter (fun f => decide (e ⊆ f))).length = 2) →
      (∀ v ∈ C,
        let lkEdges := (trisC.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ E_b, v ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ E_b, v ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) →
      V_m.Nonempty →
      V_p.Nonempty →
      Disjoint V_m V_p →
      V_m ∪ V_p = E_b.biUnion id →
      (∀ e ∈ E_b, e ⊆ V_m ∨ e ⊆ V_p) →
      L_em.Nodup →
      L_ep.Nodup →
      (∀ e : Finset (Fin N), e ∈ L_em ↔ (e ∈ E_b ∧ e ⊆ V_m)) →
      (∀ e : Finset (Fin N), e ∈ L_ep ↔ (e ∈ E_b ∧ e ⊆ V_p)) →
      IsSimpleGraphConn V_m L_em →
      IsSimpleGraphConn V_p L_ep →
      C_hat.Nonempty ∧
      IsClosedCombSurf2 (N + 2) tris_hat ∧
      surf2Verts (N + 2) tris_hat = C_hat ∧
      IsSimpleGraphConn C_hat tris_hat ∧
      ((C_hat.card : ℤ) - ((surf2Edges (N + 2) tris_hat).card : ℤ) + (tris_hat.length : ℤ)) =
        ((C.card : ℤ) - ((surf2Edges N trisC).card : ℤ) + (trisC.length : ℤ)) + 2 := by
    intro N C V_m V_p trisC L_em L_ep E_b old v_m v_p C_hat tris_hat
      hC_ne htris_ne htris_nodup htris_card3 hVertsC hConnC hMultC hLkC
      hVm_ne hVp_ne hDisj_mp hUnion_mp hSub_mp hLem_nodup hLep_nodup
      hLem_iff hLep_iff hConn_m hConn_p
    have hFilterAnd : ∀ {α : Type} (l : List α) (p q r : α → Bool),
        (∀ x ∈ l, (p x = true ∧ q x = true) ↔ r x = true) →
        (l.filter p).filter q = l.filter r := by
      intro α l p q r h
      induction l with
      | nil => rfl
      | cons x xs ih =>
        have ih' := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
        have hx := h x List.mem_cons_self
        cases hp : p x <;> cases hq : q x <;> cases hr : r x <;>
          simp [List.filter, hp, hq, hr, ih'] at hx ⊢
    have hLkEdgeMult : ∀ {K : ℕ} (tris : List (Finset (Fin K))) (w u : Fin K),
        u ≠ w →
        (((tris.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})).filter
          (fun s => decide (u ∈ s))).length =
          (tris.filter (fun f => decide (({w, u} : Finset (Fin K)) ⊆ f))).length := by
      intro K tris w u huw
      rw [List.filter_map, List.length_map]
      congr 1
      refine hFilterAnd tris _ _ _ fun f _ => ?_
      simp only [Function.comp_apply, decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, hu, _⟩ z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hw
        · rw [Finset.mem_singleton.mp hz']; exact hu
      · intro hsub
        exact ⟨hsub (Finset.mem_insert_self w {u}),
          hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)), huw⟩
    have hNodupFilterEq : ∀ {α : Type} [DecidableEq α] (l : List α) (a : α),
        l.Nodup → (l.filter (fun x => decide (a = x))).length = if a ∈ l then 1 else 0 := by
      intro α _ l a hnd
      induction l with
      | nil => simp
      | cons x xs ih =>
        obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
        by_cases hax : a = x
        · subst hax
          have hxs0 : (xs.filter (fun y => decide (a = y))).length = 0 := by
            rw [ih hxs_nd]; simp [hx_not]
          simp [List.filter, hxs0]
        · simp [List.filter, hax, ih hxs_nd]
    have hRTG_symm : ∀ {K : ℕ} (cells : List (Finset (Fin K))) {a b : Fin K},
        Relation.ReflTransGen (fun x y => ∃ c ∈ cells, x ∈ c ∧ y ∈ c) a b →
        Relation.ReflTransGen (fun x y => ∃ c ∈ cells, x ∈ c ∧ y ∈ c) b a := by
      intro K cells a b h
      induction h with
      | refl => exact .refl
      | tail _ hstep ih =>
        rcases hstep with ⟨c, hc, hx, hy⟩
        exact Relation.ReflTransGen.head ⟨c, hc, hy, hx⟩ ih
    have hRTG_mono : ∀ {α : Type} {R₁ R₂ : α → α → Prop},
        (∀ x y, R₁ x y → R₂ x y) →
        ∀ {a b : α}, Relation.ReflTransGen R₁ a b → Relation.ReflTransGen R₂ a b := by
      intro α R₁ R₂ hImp a b h
      induction h with
      | refl => exact .refl
      | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (hImp _ _ hstep)
    have hPushConn : ∀ {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂)
        (V : Finset (Fin n₁)) (E : List (Finset (Fin n₁))),
        IsSimpleGraphConn V E →
        IsSimpleGraphConn (V.image φ) (E.map (fun s => s.image φ)) := by
      intro n₁ n₂ φ V E ⟨hV_ne, hWalk⟩
      refine ⟨hV_ne.image φ, fun u' hu' v' hv' => ?_⟩
      rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
      have hw := hWalk u hu v hv
      clear hu' hv' hu hv
      induction hw with
      | refl => exact .refl
      | tail _ hstep ih =>
        rcases hstep with ⟨s, hs, ha, hb⟩
        exact Relation.ReflTransGen.tail ih
          ⟨s.image φ, List.mem_map_of_mem hs,
           Finset.mem_image_of_mem φ ha, Finset.mem_image_of_mem φ hb⟩
    have hTrisSubC : ∀ f ∈ trisC, f ⊆ C := by
      intro f hf x hxf
      rw [← hVertsC]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hxf⟩
    have hEb_spec : ∀ e ∈ E_b,
        e.card = 2 ∧ e ⊆ C ∧ (∃ f ∈ trisC, e ⊆ f) ∧
        (trisC.filter (fun f => decide (e ⊆ f))).length = 1 := by
      intro e he
      obtain ⟨he_surf, hlen1⟩ := Finset.mem_filter.mp he
      obtain ⟨he2, f, hf, hef⟩ := (Finset.mem_filter.mp he_surf).2
      exact ⟨he2, Finset.Subset.trans hef (hTrisSubC f hf), ⟨f, hf, hef⟩, hlen1⟩
    have hVm_sub_C : V_m ⊆ C := by
      intro v hv
      have hu : v ∈ E_b.biUnion id := hUnion_mp ▸ Finset.mem_union_left V_p hv
      rcases Finset.mem_biUnion.mp hu with ⟨e, he, hve⟩
      exact (hEb_spec e he).2.1 hve
    have hVp_sub_C : V_p ⊆ C := by
      intro v hv
      have hu : v ∈ E_b.biUnion id := hUnion_mp ▸ Finset.mem_union_right V_m hv
      rcases Finset.mem_biUnion.mp hu with ⟨e, he, hve⟩
      exact (hEb_spec e he).2.1 hve
    have hEb_excl : ∀ e ∈ E_b, (e ∈ L_em ∧ e ∉ L_ep) ∨ (e ∉ L_em ∧ e ∈ L_ep) := by
      intro e he
      have he_ne : e.Nonempty := Finset.card_pos.mp (by rw [(hEb_spec e he).1]; decide)
      obtain ⟨z, hze⟩ := he_ne
      rcases hSub_mp e he with hsub_m | hsub_p
      · left
        refine ⟨(hLem_iff e).mpr ⟨he, hsub_m⟩, fun hep => ?_⟩
        exact Finset.disjoint_left.mp hDisj_mp (hsub_m hze) (((hLep_iff e).mp hep).2 hze)
      · right
        refine ⟨fun hem => ?_, (hLep_iff e).mpr ⟨he, hsub_p⟩⟩
        exact Finset.disjoint_left.mp hDisj_mp (((hLem_iff e).mp hem).2 hze) (hsub_p hze)
    have hBdryCard2 : ∀ v ∈ V_m ∪ V_p, (E_b.filter (fun e => v ∈ e)).card = 2 := by
      intro v hv_mp
      have hv_bi : v ∈ E_b.biUnion id := hUnion_mp ▸ hv_mp
      rcases Finset.mem_biUnion.mp hv_bi with ⟨e₀, he₀, hv_e₀⟩
      have hvC : v ∈ C := (hEb_spec e₀ he₀).2.1 hv_e₀
      let lkE := (trisC.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkV := Finset.univ.filter (fun u => ∃ s ∈ lkE, u ∈ s)
      let bdryLk := lkV.filter (fun u => (lkE.filter (fun s => decide (u ∈ s))).length = 1)
      have hCardBdryLk : bdryLk.card = 2 := ((hLkC v hvC).2.1 ⟨e₀, he₀, hv_e₀⟩).1
      have hBij : (E_b.filter (fun e => v ∈ e)).card = bdryLk.card := by
        symm
        refine Finset.card_bij (fun u _ => ({v, u} : Finset (Fin N))) ?_ ?_ ?_
        · intro u hu
          obtain ⟨hu_lkV, hu_len1⟩ := Finset.mem_filter.mp hu
          rcases (Finset.mem_filter.mp hu_lkV).2 with ⟨s, hs_lkE, hus⟩
          rcases List.mem_map.mp hs_lkE with ⟨f, hf_fil, rfl⟩
          have hf_tris : f ∈ trisC := (List.mem_filter.mp hf_fil).1
          have hvf : v ∈ f := of_decide_eq_true (List.mem_filter.mp hf_fil).2
          have huf : u ∈ f := (Finset.mem_sdiff.mp hus).1
          have huv : u ≠ v := mt Finset.mem_singleton.mpr (Finset.mem_sdiff.mp hus).2
          have he_sub : ({v, u} : Finset (Fin N)) ⊆ f := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hvf
            · rw [Finset.mem_singleton.mp hz']; exact huf
          have he_surf : ({v, u} : Finset (Fin N)) ∈ surf2Edges N trisC :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv.symm, f, hf_tris, he_sub⟩
          have hlen_eq : (trisC.filter (fun g => decide (({v, u} : Finset (Fin N)) ⊆ g))).length = 1 := by
            rw [← hLkEdgeMult trisC v u huv]; exact hu_len1
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he_surf, hlen_eq⟩, by simp⟩
        · intro u₁ hu₁ u₂ _ hEq
          obtain ⟨hu₁_lkV, _⟩ := Finset.mem_filter.mp hu₁
          rcases (Finset.mem_filter.mp hu₁_lkV).2 with ⟨s, hs_lkE, hus⟩
          rcases List.mem_map.mp hs_lkE with ⟨f, _, rfl⟩
          have hu₁v : u₁ ≠ v := mt Finset.mem_singleton.mpr (Finset.mem_sdiff.mp hus).2
          have hmem : u₁ ∈ ({v, u₂} : Finset (Fin N)) := by rw [← hEq]; simp
          rcases Finset.mem_insert.mp hmem with rfl | h2
          · exact absurd rfl hu₁v
          · exact Finset.mem_singleton.mp h2
        · intro e he_fil
          obtain ⟨he_b, hve⟩ := Finset.mem_filter.mp he_fil
          obtain ⟨he2, _, ⟨f, hf_tris, hef⟩, hlen1⟩ := hEb_spec e he_b
          rcases Finset.card_eq_two.mp he2 with ⟨a, b, hab, rfl⟩
          rcases Finset.mem_insert.mp hve with rfl | hvb
          · refine ⟨b, ?_, rfl⟩
            have hs_mem : f \ {v} ∈ lkE :=
              List.mem_map_of_mem (List.mem_filter.mpr ⟨hf_tris, decide_eq_true (hef (by simp))⟩)
            have hb_s : b ∈ f \ {v} :=
              Finset.mem_sdiff.mpr ⟨hef (by simp), mt Finset.mem_singleton.mp hab.symm⟩
            have hb_lkV : b ∈ lkV := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {v}, hs_mem, hb_s⟩
            refine Finset.mem_filter.mpr ⟨hb_lkV, ?_⟩
            rw [hLkEdgeMult trisC v b hab.symm]
            exact hlen1
          · have hvb' : v = b := Finset.mem_singleton.mp hvb
            subst hvb'
            have hpair : ({v, a} : Finset (Fin N)) = {a, v} := Finset.pair_comm v a
            refine ⟨a, ?_, hpair⟩
            have hs_mem : f \ {v} ∈ lkE :=
              List.mem_map_of_mem (List.mem_filter.mpr ⟨hf_tris, decide_eq_true (hef (by simp))⟩)
            have ha_s : a ∈ f \ {v} :=
              Finset.mem_sdiff.mpr ⟨hef (by simp), mt Finset.mem_singleton.mp hab⟩
            have ha_lkV : a ∈ lkV := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {v}, hs_mem, ha_s⟩
            refine Finset.mem_filter.mpr ⟨ha_lkV, ?_⟩
            rw [hLkEdgeMult trisC v a hab, hpair]
            exact hlen1
      rw [hBij, hCardBdryLk]
    have hPartDegAndLen : ∀ (V₀ V₁ : Finset (Fin N)) (L₀ : List (Finset (Fin N))),
        Disjoint V₀ V₁ →
        V₀ ⊆ V_m ∪ V_p →
        (∀ e ∈ E_b, e ⊆ V₀ ∨ e ⊆ V₁) →
        L₀.Nodup →
        (∀ e : Finset (Fin N), e ∈ L₀ ↔ (e ∈ E_b ∧ e ⊆ V₀)) →
        (∀ v ∈ V₀, (L₀.filter (fun e => decide (v ∈ e))).length = 2) ∧
        L₀.length = V₀.card := by
      intro V₀ V₁ L₀ hDisj hV₀_mp hSub01 hL₀_nd hL₀_iff
      have hDeg : ∀ v ∈ V₀, (L₀.filter (fun e => decide (v ∈ e))).length = 2 := by
        intro v hv₀
        have hnd_f : (L₀.filter (fun e => decide (v ∈ e))).Nodup := hL₀_nd.filter _
        have hFinEq : (L₀.filter (fun e => decide (v ∈ e))).toFinset =
            E_b.filter (fun e => v ∈ e) := by
          ext e
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, hL₀_iff,
            Finset.mem_filter]
          constructor
          · rintro ⟨⟨heb, _⟩, hve⟩; exact ⟨heb, hve⟩
          · rintro ⟨heb, hve⟩
            rcases hSub01 e heb with h0 | h1
            · exact ⟨⟨heb, h0⟩, hve⟩
            · exact absurd (h1 hve) (Finset.disjoint_left.mp hDisj hv₀)
        rw [← List.toFinset_card_of_nodup hnd_f, hFinEq]
        exact hBdryCard2 v (hV₀_mp hv₀)
      have hDbl : ∀ L : List (Finset (Fin N)),
          (∀ e ∈ L, e.card = 2 ∧ e ⊆ V₀) →
          (∑ v ∈ V₀, (L.filter (fun e => decide (v ∈ e))).length) = 2 * L.length := by
        intro L hL
        induction L with
        | nil => simp
        | cons e es ih =>
          obtain ⟨he2, he_sub⟩ := hL e List.mem_cons_self
          have ih' := ih (fun s hs => hL s (List.mem_cons_of_mem e hs))
          have hStep : ∀ v ∈ V₀,
              ((e :: es).filter (fun s => decide (v ∈ s))).length =
                (if v ∈ e then 1 else 0) + (es.filter (fun s => decide (v ∈ s))).length := by
            intro v _
            by_cases hve : v ∈ e
            · simp [List.filter, hve]; omega
            · simp [List.filter, hve]
          calc (∑ v ∈ V₀, ((e :: es).filter (fun s => decide (v ∈ s))).length)
              = ∑ v ∈ V₀, ((if v ∈ e then 1 else 0) +
                  (es.filter (fun s => decide (v ∈ s))).length) :=
                Finset.sum_congr rfl hStep
            _ = (∑ v ∈ V₀, if v ∈ e then 1 else 0) +
                (∑ v ∈ V₀, (es.filter (fun s => decide (v ∈ s))).length) :=
                Finset.sum_add_distrib
            _ = (V₀.filter (fun v => v ∈ e)).card + 2 * es.length := by
                rw [Finset.sum_boole, Nat.cast_id, ih']
            _ = e.card + 2 * es.length := by
                have hfeq : V₀.filter (fun v => v ∈ e) = e := by
                  ext v; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨he_sub h, h⟩⟩
                rw [hfeq]
            _ = 2 * (e :: es).length := by rw [he2, List.length_cons]; omega
      have hSum2 : (∑ v ∈ V₀, (L₀.filter (fun e => decide (v ∈ e))).length) = 2 * V₀.card := by
        calc (∑ v ∈ V₀, (L₀.filter (fun e => decide (v ∈ e))).length)
            = ∑ _v ∈ V₀, 2 := Finset.sum_congr rfl hDeg
          _ = 2 * V₀.card := by simp [Nat.mul_comm]
      have hL₀_spec : ∀ e ∈ L₀, e.card = 2 ∧ e ⊆ V₀ := fun e he =>
        ⟨(hEb_spec e ((hL₀_iff e).mp he).1).1, ((hL₀_iff e).mp he).2⟩
      have hEq2 := hSum2.symm.trans (hDbl L₀ hL₀_spec)
      exact ⟨hDeg, by omega⟩
    obtain ⟨hDeg_m, hLen_m⟩ := hPartDegAndLen V_m V_p L_em
      hDisj_mp Finset.subset_union_left hSub_mp hLem_nodup hLem_iff
    obtain ⟨hDeg_p, hLen_p⟩ := hPartDegAndLen V_p V_m L_ep
      hDisj_mp.symm Finset.subset_union_right
      (fun e he => (hSub_mp e he).symm) hLep_nodup hLep_iff
    have hold_inj : Function.Injective old := Fin.castAdd_injective N 2
    have hold_ne_vm : ∀ x : Fin N, old x ≠ v_m := fun x h => by
      have := congrArg Fin.val h; dsimp [old, v_m] at this; omega
    have hold_ne_vp : ∀ x : Fin N, old x ≠ v_p := fun x h => by
      have := congrArg Fin.val h; dsimp [old, v_p] at this; omega
    have hvm_ne_vp : v_m ≠ v_p := fun h => by
      have := congrArg Fin.val h; dsimp [v_m, v_p] at this; omega
    have hFinCases : ∀ w : Fin (N + 2), (∃ x : Fin N, w = old x) ∨ w = v_m ∨ w = v_p := by
      intro w
      by_cases hw : w.val < N
      · exact Or.inl ⟨⟨w.val, hw⟩, Fin.ext rfl⟩
      · by_cases hw1 : w.val = N
        · exact Or.inr (Or.inl (Fin.ext hw1))
        · exact Or.inr (Or.inr (Fin.ext (by dsimp [v_p]; omega)))
    let tris_old : List (Finset (Fin (N + 2))) := trisC.map (fun f => f.image old)
    let tris_m : List (Finset (Fin (N + 2))) := L_em.map (fun e => insert v_m (e.image old))
    let tris_p : List (Finset (Fin (N + 2))) := L_ep.map (fun e => insert v_p (e.image old))
    have htris_hat_eq : tris_hat = tris_old ++ tris_m ++ tris_p := rfl
    have hvm_not_img : ∀ s : Finset (Fin N), v_m ∉ s.image old := by
      rintro s hmem
      rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
      exact hold_ne_vm x hx
    have hvp_not_img : ∀ s : Finset (Fin N), v_p ∉ s.image old := by
      rintro s hmem
      rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
      exact hold_ne_vp x hx
    have hConeInj : ∀ (v_ap : Fin (N + 2)),
        (∀ x : Fin N, old x ≠ v_ap) →
        Function.Injective (fun e : Finset (Fin N) => insert v_ap (e.image old)) := by
      intro v_ap hv_ap e₁ e₂ hEq
      dsimp only at hEq
      have hn1 : v_ap ∉ e₁.image old := by
        rintro hm; rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩; exact hv_ap x hx
      have hn2 : v_ap ∉ e₂.image old := by
        rintro hm; rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩; exact hv_ap x hx
      have hImgEq : e₁.image old = e₂.image old := by
        calc e₁.image old = (insert v_ap (e₁.image old)).erase v_ap := (Finset.erase_insert hn1).symm
          _ = (insert v_ap (e₂.image old)).erase v_ap := by rw [hEq]
          _ = e₂.image old := Finset.erase_insert hn2
      exact Finset.image_injective hold_inj hImgEq
    have htris_old_nd : tris_old.Nodup :=
      List.Nodup.map (Finset.image_injective hold_inj) htris_nodup
    have htris_m_nd : tris_m.Nodup :=
      List.Nodup.map (hConeInj v_m hold_ne_vm) hLem_nodup
    have htris_p_nd : tris_p.Nodup :=
      List.Nodup.map (hConeInj v_p hold_ne_vp) hLep_nodup
    have hSig_old : ∀ f' ∈ tris_old, v_m ∉ f' ∧ v_p ∉ f' := by
      intro f' hf'
      rcases List.mem_map.mp hf' with ⟨f, _, rfl⟩
      exact ⟨hvm_not_img f, hvp_not_img f⟩
    have hSig_m : ∀ f' ∈ tris_m, v_m ∈ f' ∧ v_p ∉ f' := by
      intro f' hf'
      rcases List.mem_map.mp hf' with ⟨e, _, rfl⟩
      refine ⟨Finset.mem_insert_self _ _, fun hp => ?_⟩
      rcases Finset.mem_insert.mp hp with hEq | hmem
      · exact hvm_ne_vp hEq.symm
      · exact hvp_not_img e hmem
    have hSig_p : ∀ f' ∈ tris_p, v_m ∉ f' ∧ v_p ∈ f' := by
      intro f' hf'
      rcases List.mem_map.mp hf' with ⟨e, _, rfl⟩
      refine ⟨fun hm => ?_, Finset.mem_insert_self _ _⟩
      rcases Finset.mem_insert.mp hm with hEq | hmem
      · exact hvm_ne_vp hEq
      · exact hvm_not_img e hmem
    have htris_hat_nd : tris_hat.Nodup := by
      rw [htris_hat_eq]
      refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨htris_old_nd, htris_m_nd, ?_⟩, htris_p_nd, ?_⟩
      · rintro f' h1 _ h2 rfl
        exact (hSig_old f' h1).1 (hSig_m f' h2).1
      · rintro f' h12 _ h3 rfl
        rcases List.mem_append.mp h12 with h1 | h2
        · exact (hSig_old f' h1).2 (hSig_p f' h3).2
        · exact (hSig_m f' h2).2 (hSig_p f' h3).2
    have htris_hat_ne : tris_hat ≠ [] := by
      intro hnil
      rcases List.exists_mem_of_ne_nil trisC htris_ne with ⟨f₀, hf₀⟩
      have hm : f₀.image old ∈ tris_hat :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hf₀))
      rw [hnil] at hm
      exact List.not_mem_nil hm
    have htris_hat_card3 : ∀ f' ∈ tris_hat, f'.card = 3 := by
      intro f' hf'
      rcases List.mem_append.mp hf' with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨f, hf, rfl⟩
          rw [Finset.card_image_of_injective f hold_inj, htris_card3 f hf]
        · rcases List.mem_map.mp h2 with ⟨e, he, rfl⟩
          rw [Finset.card_insert_of_notMem (hvm_not_img e),
              Finset.card_image_of_injective e hold_inj,
              (hEb_spec e ((hLem_iff e).mp he).1).1]
      · rcases List.mem_map.mp h3 with ⟨e, he, rfl⟩
        rw [Finset.card_insert_of_notMem (hvp_not_img e),
            Finset.card_image_of_injective e hold_inj,
            (hEb_spec e ((hLep_iff e).mp he).1).1]
    have hVerts_hat : surf2Verts (N + 2) tris_hat = C_hat := by
      ext w
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, C_hat,
        Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨f', hf', hwf'⟩
        rcases List.mem_append.mp hf' with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · rcases List.mem_map.mp h1 with ⟨f, hf, rfl⟩
            rcases Finset.mem_image.mp hwf' with ⟨x, hxf, rfl⟩
            exact Or.inl ⟨x, hTrisSubC f hf hxf, rfl⟩
          · rcases List.mem_map.mp h2 with ⟨e, he, rfl⟩
            rcases Finset.mem_insert.mp hwf' with rfl | hmem
            · exact Or.inr (Or.inl rfl)
            · rcases Finset.mem_image.mp hmem with ⟨x, hxe, rfl⟩
              exact Or.inl ⟨x, hVm_sub_C (((hLem_iff e).mp he).2 hxe), rfl⟩
        · rcases List.mem_map.mp h3 with ⟨e, he, rfl⟩
          rcases Finset.mem_insert.mp hwf' with rfl | hmem
          · exact Or.inr (Or.inr rfl)
          · rcases Finset.mem_image.mp hmem with ⟨x, hxe, rfl⟩
            exact Or.inl ⟨x, hVp_sub_C (((hLep_iff e).mp he).2 hxe), rfl⟩
      · rintro (⟨x, hxC, rfl⟩ | rfl | rfl)
        · have hx_s : x ∈ surf2Verts N trisC := hVertsC.symm ▸ hxC
          rcases (Finset.mem_filter.mp hx_s).2 with ⟨f, hf, hxf⟩
          exact ⟨f.image old,
            List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hf)),
            Finset.mem_image_of_mem old hxf⟩
        · obtain ⟨x₀, hx₀⟩ := hVm_ne
          have hpos : 0 < (L_em.filter (fun e => decide (x₀ ∈ e))).length := by
            rw [hDeg_m x₀ hx₀]; decide
          obtain ⟨e₀, he₀_fil⟩ := List.exists_mem_of_length_pos hpos
          have he₀ : e₀ ∈ L_em := (List.mem_filter.mp he₀_fil).1
          exact ⟨insert v_m (e₀.image old),
            List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem he₀)),
            Finset.mem_insert_self _ _⟩
        · obtain ⟨y₀, hy₀⟩ := hVp_ne
          have hpos : 0 < (L_ep.filter (fun e => decide (y₀ ∈ e))).length := by
            rw [hDeg_p y₀ hy₀]; decide
          obtain ⟨e₀, he₀_fil⟩ := List.exists_mem_of_length_pos hpos
          have he₀ : e₀ ∈ L_ep := (List.mem_filter.mp he₀_fil).1
          exact ⟨insert v_p (e₀.image old),
            List.mem_append_right _ (List.mem_map_of_mem he₀),
            Finset.mem_insert_self _ _⟩
    have hChat_ne : C_hat.Nonempty := ⟨v_m, by simp [C_hat]⟩
    let E_old : Finset (Finset (Fin (N + 2))) := (surf2Edges N trisC).image (fun e => e.image old)
    let E_rad_m : Finset (Finset (Fin (N + 2))) :=
      V_m.image (fun v => ({v_m, old v} : Finset (Fin (N + 2))))
    let E_rad_p : Finset (Finset (Fin (N + 2))) :=
      V_p.image (fun v => ({v_p, old v} : Finset (Fin (N + 2))))
    have hMemTrisHat3 : ∀ {f' : Finset (Fin (N + 2))},
        f' ∈ tris_hat → f' ∈ tris_old ∨ f' ∈ tris_m ∨ f' ∈ tris_p := by
      intro f' hf'
      rcases List.mem_append.mp hf' with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    have hEdges_hat_eq : surf2Edges (N + 2) tris_hat = E_old ∪ E_rad_m ∪ E_rad_p := by
      ext e'
      simp only [Finset.mem_union]
      constructor
      · intro he'_surf
        obtain ⟨he'2, f', hf', he'f'⟩ := (Finset.mem_filter.mp he'_surf).2
        by_cases hvm_e' : v_m ∈ e'
        · left; right
          have hvm_f' : v_m ∈ f' := he'f' hvm_e'
          have hf'_m : f' ∈ tris_m := by
            rcases hMemTrisHat3 hf' with h1 | h2 | h3
            · exact absurd hvm_f' (hSig_old f' h1).1
            · exact h2
            · exact absurd hvm_f' (hSig_p f' h3).1
          rcases List.mem_map.mp hf'_m with ⟨e, he_m, rfl⟩
          have hsd1 : (e' \ {v_m}).card = 1 := by
            have hU := Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hvm_e')
            have hC := Finset.card_union_of_disjoint
              (Finset.sdiff_disjoint : Disjoint (e' \ {v_m}) {v_m})
            rw [hU, he'2, Finset.card_singleton] at hC; omega
          obtain ⟨w, hw_sd⟩ := Finset.card_pos.mp (by omega : 0 < (e' \ {v_m}).card)
          have hwe' : w ∈ e' := (Finset.mem_sdiff.mp hw_sd).1
          have hw_ne : w ≠ v_m := mt Finset.mem_singleton.mpr (Finset.mem_sdiff.mp hw_sd).2
          have hw_img : w ∈ e.image old := by
            rcases Finset.mem_insert.mp (he'f' hwe') with rfl | hm
            · exact absurd rfl hw_ne
            · exact hm
          rcases Finset.mem_image.mp hw_img with ⟨v, hve, rfl⟩
          have he'_pair : e' = {v_m, old v} := by
            symm
            refine Finset.eq_of_subset_of_card_le ?_
              (by rw [he'2, Finset.card_pair (hold_ne_vm v).symm])
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hvm_e'
            · rw [Finset.mem_singleton.mp hz']; exact hwe'
          exact Finset.mem_image.mpr ⟨v, ((hLem_iff e).mp he_m).2 hve, he'_pair.symm⟩
        · by_cases hvp_e' : v_p ∈ e'
          · right
            have hvp_f' : v_p ∈ f' := he'f' hvp_e'
            have hf'_p : f' ∈ tris_p := by
              rcases hMemTrisHat3 hf' with h1 | h2 | h3
              · exact absurd hvp_f' (hSig_old f' h1).2
              · exact absurd hvp_f' (hSig_m f' h2).2
              · exact h3
            rcases List.mem_map.mp hf'_p with ⟨e, he_p, rfl⟩
            have hsd1 : (e' \ {v_p}).card = 1 := by
              have hU := Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hvp_e')
              have hC := Finset.card_union_of_disjoint
                (Finset.sdiff_disjoint : Disjoint (e' \ {v_p}) {v_p})
              rw [hU, he'2, Finset.card_singleton] at hC; omega
            obtain ⟨w, hw_sd⟩ := Finset.card_pos.mp (by omega : 0 < (e' \ {v_p}).card)
            have hwe' : w ∈ e' := (Finset.mem_sdiff.mp hw_sd).1
            have hw_ne : w ≠ v_p := mt Finset.mem_singleton.mpr (Finset.mem_sdiff.mp hw_sd).2
            have hw_img : w ∈ e.image old := by
              rcases Finset.mem_insert.mp (he'f' hwe') with rfl | hm
              · exact absurd rfl hw_ne
              · exact hm
            rcases Finset.mem_image.mp hw_img with ⟨v, hve, rfl⟩
            have he'_pair : e' = {v_p, old v} := by
              symm
              refine Finset.eq_of_subset_of_card_le ?_
                (by rw [he'2, Finset.card_pair (hold_ne_vp v).symm])
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hvp_e'
              · rw [Finset.mem_singleton.mp hz']; exact hwe'
            exact Finset.mem_image.mpr ⟨v, ((hLep_iff e).mp he_p).2 hve, he'_pair.symm⟩
          · left; left
            let e₀ : Finset (Fin N) := Finset.univ.filter (fun x => old x ∈ e')
            have he₀_img : e₀.image old = e' := by
              ext w
              simp only [e₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨x, hx, rfl⟩; exact hx
              · intro hw
                rcases hFinCases w with ⟨x, rfl⟩ | rfl | rfl
                · exact ⟨x, hw, rfl⟩
                · exact absurd hw hvm_e'
                · exact absurd hw hvp_e'
            have he₀_card2 : e₀.card = 2 := by
              have hc := Finset.card_image_of_injective e₀ hold_inj
              rw [he₀_img, he'2] at hc; exact hc.symm
            have he₀_surf : e₀ ∈ surf2Edges N trisC := by
              rcases hMemTrisHat3 hf' with h1 | h2 | h3
              · rcases List.mem_map.mp h1 with ⟨f, hf, rfl⟩
                rw [← he₀_img, Finset.image_subset_image_iff hold_inj] at he'f'
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀_card2, f, hf, he'f'⟩
              · rcases List.mem_map.mp h2 with ⟨e, he_m, rfl⟩
                have hsub_img : e₀.image old ⊆ e.image old := by
                  rw [he₀_img]; intro w hw
                  rcases Finset.mem_insert.mp (he'f' hw) with rfl | hm
                  · exact absurd hw hvm_e'
                  · exact hm
                have hsub : e₀ ⊆ e := (Finset.image_subset_image_iff hold_inj).mp hsub_img
                have heb : e ∈ E_b := ((hLem_iff e).mp he_m).1
                have heq_e : e₀ = e := Finset.eq_of_subset_of_card_le hsub
                  (by rw [(hEb_spec e heb).1, he₀_card2])
                rw [heq_e]; exact (Finset.mem_filter.mp heb).1
              · rcases List.mem_map.mp h3 with ⟨e, he_p, rfl⟩
                have hsub_img : e₀.image old ⊆ e.image old := by
                  rw [he₀_img]; intro w hw
                  rcases Finset.mem_insert.mp (he'f' hw) with rfl | hm
                  · exact absurd hw hvp_e'
                  · exact hm
                have hsub : e₀ ⊆ e := (Finset.image_subset_image_iff hold_inj).mp hsub_img
                have heb : e ∈ E_b := ((hLep_iff e).mp he_p).1
                have heq_e : e₀ = e := Finset.eq_of_subset_of_card_le hsub
                  (by rw [(hEb_spec e heb).1, he₀_card2])
                rw [heq_e]; exact (Finset.mem_filter.mp heb).1
            exact Finset.mem_image.mpr ⟨e₀, he₀_surf, he₀_img⟩
      · rintro ((he_old | he_rm) | he_rp)
        · rcases Finset.mem_image.mp he_old with ⟨e₀, he₀_surf, rfl⟩
          obtain ⟨he₀2, f, hf, he₀f⟩ := (Finset.mem_filter.mp he₀_surf).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [Finset.card_image_of_injective e₀ hold_inj, he₀2],
            f.image old,
            List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hf)),
            Finset.image_subset_image he₀f⟩
        · rcases Finset.mem_image.mp he_rm with ⟨v, hv_m, rfl⟩
          have hpos : 0 < (L_em.filter (fun e => decide (v ∈ e))).length := by
            rw [hDeg_m v hv_m]; decide
          obtain ⟨e, he_fil⟩ := List.exists_mem_of_length_pos hpos
          have he_m : e ∈ L_em := (List.mem_filter.mp he_fil).1
          have hve : v ∈ e := of_decide_eq_true (List.mem_filter.mp he_fil).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair (hold_ne_vm v).symm,
            insert v_m (e.image old),
            List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem he_m)), ?_⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_insert_self _ _
          · rw [Finset.mem_singleton.mp hz']
            exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem old hve)
        · rcases Finset.mem_image.mp he_rp with ⟨v, hv_p, rfl⟩
          have hpos : 0 < (L_ep.filter (fun e => decide (v ∈ e))).length := by
            rw [hDeg_p v hv_p]; decide
          obtain ⟨e, he_fil⟩ := List.exists_mem_of_length_pos hpos
          have he_p : e ∈ L_ep := (List.mem_filter.mp he_fil).1
          have hve : v ∈ e := of_decide_eq_true (List.mem_filter.mp he_fil).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair (hold_ne_vp v).symm,
            insert v_p (e.image old),
            List.mem_append_right _ (List.mem_map_of_mem he_p), ?_⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_insert_self _ _
          · rw [Finset.mem_singleton.mp hz']
            exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem old hve)
    have hEdge2_hat : ∀ e' ∈ surf2Edges (N + 2) tris_hat,
        (tris_hat.filter (fun f' => decide (e' ⊆ f'))).length = 2 := by
      intro e' he'_surf
      rw [hEdges_hat_eq] at he'_surf
      rw [htris_hat_eq, List.filter_append, List.filter_append,
          List.length_append, List.length_append]
      rcases Finset.mem_union.mp he'_surf with he_12 | he_rp
      · rcases Finset.mem_union.mp he_12 with he_old | he_rm
        · rcases Finset.mem_image.mp he_old with ⟨e₀, he₀_surf, rfl⟩
          have he₀2 : e₀.card = 2 := (Finset.mem_filter.mp he₀_surf).2.1
          have hLenOld : (tris_old.filter (fun f' => decide (e₀.image old ⊆ f'))).length =
              (trisC.filter (fun f => decide (e₀ ⊆ f))).length := by
            dsimp [tris_old]
            rw [List.filter_map, List.length_map]
            congr 1
            refine List.filter_congr fun f _ => ?_
            exact decide_eq_decide.mpr (Finset.image_subset_image_iff hold_inj)
          have hConeSubEq : ∀ (v_ap : Fin (N + 2)) (hv_ap : ∀ x, old x ≠ v_ap) (L₀ : List (Finset (Fin N))),
              (∀ e ∈ L₀, e.card = 2) → L₀.Nodup →
              ((L₀.map (fun e => insert v_ap (e.image old))).filter
                (fun f' => decide (e₀.image old ⊆ f'))).length =
                if e₀ ∈ L₀ then 1 else 0 := by
            intro v_ap hv_ap L₀ hL₀_2 hL₀_nd
            rw [List.filter_map, List.length_map, ← hNodupFilterEq L₀ e₀ hL₀_nd]
            congr 1
            refine List.filter_congr fun e he => decide_eq_decide.mpr ?_
            constructor
            · intro hsub
              have hsub' : e₀.image old ⊆ e.image old := by
                intro w hw
                rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
                rcases Finset.mem_insert.mp (hsub hw) with hEq | hm
                · exact absurd hEq (hv_ap x)
                · exact hm
              exact Finset.eq_of_subset_of_card_le
                ((Finset.image_subset_image_iff hold_inj).mp hsub')
                (by rw [hL₀_2 e he, he₀2])
            · rintro rfl
              exact Finset.subset_insert _ _
          have hLenM := hConeSubEq v_m hold_ne_vm L_em
            (fun e he => (hEb_spec e ((hLem_iff e).mp he).1).1) hLem_nodup
          have hLenP := hConeSubEq v_p hold_ne_vp L_ep
            (fun e he => (hEb_spec e ((hLep_iff e).mp he).1).1) hLep_nodup
          rw [hLenOld, hLenM, hLenP]
          by_cases heb : e₀ ∈ E_b
          · have h1 : (trisC.filter (fun f => decide (e₀ ⊆ f))).length = 1 :=
              (Finset.mem_filter.mp heb).2
            rcases hEb_excl e₀ heb with ⟨hm, hnm⟩ | ⟨hnm, hm⟩ <;> simp [h1, hm, hnm]
          · have h2 : (trisC.filter (fun f => decide (e₀ ⊆ f))).length = 2 := by
              rcases hMultC e₀ he₀_surf with h1 | h2
              · exact absurd (Finset.mem_filter.mpr ⟨he₀_surf, h1⟩) heb
              · exact h2
            have hnm : e₀ ∉ L_em := fun hm => heb ((hLem_iff e₀).mp hm).1
            have hnp : e₀ ∉ L_ep := fun hp => heb ((hLep_iff e₀).mp hp).1
            simp [h2, hnm, hnp]
        · rcases Finset.mem_image.mp he_rm with ⟨v, hv_m, rfl⟩
          have h0_old : (tris_old.filter (fun f' => decide (({v_m, old v} : Finset _) ⊆ f'))).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro f' hf' hdec
            exact (hSig_old f' hf').1 ((of_decide_eq_true hdec) (by simp))
          have h0_p : (tris_p.filter (fun f' => decide (({v_m, old v} : Finset _) ⊆ f'))).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro f' hf' hdec
            exact (hSig_p f' hf').1 ((of_decide_eq_true hdec) (by simp))
          have h2_m : (tris_m.filter (fun f' => decide (({v_m, old v} : Finset _) ⊆ f'))).length = 2 := by
            dsimp [tris_m]
            rw [List.filter_map, List.length_map]
            refine Eq.trans ?_ (hDeg_m v hv_m)
            congr 1
            refine List.filter_congr fun e _ => decide_eq_decide.mpr ?_
            constructor
            · intro hsub
              have hm : old v ∈ insert v_m (e.image old) := hsub (by simp)
              rcases Finset.mem_insert.mp hm with hEq | himg
              · exact absurd hEq (hold_ne_vm v)
              · rcases Finset.mem_image.mp himg with ⟨u, hue, hu_eq⟩
                rwa [← hold_inj hu_eq]
            · intro hve z hz
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact Finset.mem_insert_self _ _
              · rw [Finset.mem_singleton.mp hz']
                exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem old hve)
          rw [h0_old, h2_m, h0_p]
      · rcases Finset.mem_image.mp he_rp with ⟨v, hv_p, rfl⟩
        have h0_old : (tris_old.filter (fun f' => decide (({v_p, old v} : Finset _) ⊆ f'))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro f' hf' hdec
          exact (hSig_old f' hf').2 ((of_decide_eq_true hdec) (by simp))
        have h0_m : (tris_m.filter (fun f' => decide (({v_p, old v} : Finset _) ⊆ f'))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro f' hf' hdec
          exact (hSig_m f' hf').2 ((of_decide_eq_true hdec) (by simp))
        have h2_p : (tris_p.filter (fun f' => decide (({v_p, old v} : Finset _) ⊆ f'))).length = 2 := by
          dsimp [tris_p]
          rw [List.filter_map, List.length_map]
          refine Eq.trans ?_ (hDeg_p v hv_p)
          congr 1
          refine List.filter_congr fun e _ => decide_eq_decide.mpr ?_
          constructor
          · intro hsub
            have hm : old v ∈ insert v_p (e.image old) := hsub (by simp)
            rcases Finset.mem_insert.mp hm with hEq | himg
            · exact absurd hEq (hold_ne_vp v)
            · rcases Finset.mem_image.mp himg with ⟨u, hue, hu_eq⟩
              rwa [← hold_inj hu_eq]
          · intro hve z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_insert_self _ _
            · rw [Finset.mem_singleton.mp hz']
              exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem old hve)
        rw [h0_old, h0_m, h2_p]
    have hLk_hat : ∀ w ∈ surf2Verts (N + 2) tris_hat,
        let lkEdges := (tris_hat.filter (fun f' => decide (w ∈ f'))).map (fun f' => f' \ {w})
        let lkVerts := Finset.univ.filter (fun u' => ∃ s' ∈ lkEdges, u' ∈ s')
        IsSimpleGraphConn lkVerts lkEdges ∧
        ∀ u' ∈ lkVerts, (lkEdges.filter (fun s' => decide (u' ∈ s'))).length = 2 := by
      intro w hw_s
      dsimp only
      let lkEdges := (tris_hat.filter (fun f' => decide (w ∈ f'))).map (fun f' => f' \ {w})
      let lkVerts := Finset.univ.filter (fun u' => ∃ s' ∈ lkEdges, u' ∈ s')
      have hDeg2 : ∀ u' ∈ lkVerts, (lkEdges.filter (fun s' => decide (u' ∈ s'))).length = 2 := by
        intro u' hu'
        rcases (Finset.mem_filter.mp hu').2 with ⟨s', hs'_lk, hu's'⟩
        rcases List.mem_map.mp hs'_lk with ⟨f', hf'_fil, rfl⟩
        have hf'_mem : f' ∈ tris_hat := (List.mem_filter.mp hf'_fil).1
        have hwf' : w ∈ f' := of_decide_eq_true (List.mem_filter.mp hf'_fil).2
        have hu'f' : u' ∈ f' := (Finset.mem_sdiff.mp hu's').1
        have hu'w : u' ≠ w := mt Finset.mem_singleton.mpr (Finset.mem_sdiff.mp hu's').2
        have he'_surf : ({w, u'} : Finset (Fin (N + 2))) ∈ surf2Edges (N + 2) tris_hat := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hu'w.symm, f', hf'_mem, ?_⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hwf'
          · rw [Finset.mem_singleton.mp hz']; exact hu'f'
        dsimp [lkEdges]
        rw [hLkEdgeMult tris_hat w u' hu'w]
        exact hEdge2_hat {w, u'} he'_surf
      refine ⟨?_, hDeg2⟩
      change IsSimpleGraphConn lkVerts lkEdges
      have hw_Chat : w ∈ C_hat := hVerts_hat ▸ hw_s
      rcases Finset.mem_union.mp hw_Chat with hw_old | hw_ap
      · rcases Finset.mem_image.mp hw_old with ⟨v, hvC, rfl⟩
        let lkE_v := (trisC.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkV_v := Finset.univ.filter (fun u => ∃ s ∈ lkE_v, u ∈ s)
        have hSubLkOld : ∀ s ∈ lkE_v, s.image old ∈ lkEdges := by
          intro s hs
          rcases List.mem_map.mp hs with ⟨f, hf_fil, rfl⟩
          have hf_mem : f ∈ trisC := (List.mem_filter.mp hf_fil).1
          have hvf : v ∈ f := of_decide_eq_true (List.mem_filter.mp hf_fil).2
          have hf'_mem : f.image old ∈ tris_hat :=
            List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hf_mem))
          have hsdiff_eq : (f.image old) \ {old v} = (f \ {v}).image old := by
            ext z
            simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨x, hxf, rfl⟩, hne⟩
              exact ⟨x, ⟨hxf, fun hxv => hne (congrArg old hxv)⟩, rfl⟩
            · rintro ⟨x, ⟨hxf, hxv⟩, rfl⟩
              exact ⟨⟨x, hxf, rfl⟩, fun hEq => hxv (hold_inj hEq)⟩
          rw [← hsdiff_eq]
          exact List.mem_map_of_mem
            (List.mem_filter.mpr ⟨hf'_mem, decide_eq_true (Finset.mem_image_of_mem old hvf)⟩)
        have hOldWalk : ∀ u₁ ∈ lkV_v, ∀ u₂ ∈ lkV_v,
            Relation.ReflTransGen (fun a b => ∃ s' ∈ lkEdges, a ∈ s' ∧ b ∈ s')
              (old u₁) (old u₂) := by
          intro u₁ hu₁ u₂ hu₂
          have hw_push := (hPushConn old lkV_v lkE_v (hLkC v hvC).1).2
            (old u₁) (Finset.mem_image_of_mem old hu₁)
            (old u₂) (Finset.mem_image_of_mem old hu₂)
          refine hRTG_mono (fun a b hstep => ?_) hw_push
          rcases hstep with ⟨s', hs', ha, hb⟩
          rcases List.mem_map.mp hs' with ⟨s, hs, rfl⟩
          exact ⟨s.image old, hSubLkOld s hs, ha, hb⟩
        have hOldInLkV : ∀ u ∈ lkV_v, old u ∈ lkVerts := by
          intro u hu
          rcases (Finset.mem_filter.mp hu).2 with ⟨s, hs, hus⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.image old, hSubLkOld s hs,
            Finset.mem_image_of_mem old hus⟩
        have hEbInLkV : ∀ e ∈ E_b, v ∈ e → ∀ u ∈ e, u ≠ v → u ∈ lkV_v := by
          intro e heb hve u hue huv
          obtain ⟨_, _, ⟨f, hf, hef⟩, _⟩ := hEb_spec e heb
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {v},
            List.mem_map_of_mem (List.mem_filter.mpr ⟨hf, decide_eq_true (hef hve)⟩),
            Finset.mem_sdiff.mpr ⟨hef hue, mt Finset.mem_singleton.mp huv⟩⟩
        by_cases hv_m : v ∈ V_m
        · have hv_not_p : v ∉ V_p := Finset.disjoint_left.mp hDisj_mp hv_m
          have hpos : 0 < (L_em.filter (fun e => decide (v ∈ e))).length := by
            rw [hDeg_m v hv_m]; decide
          obtain ⟨e₀, he₀_fil⟩ := List.exists_mem_of_length_pos hpos
          have he₀_m : e₀ ∈ L_em := (List.mem_filter.mp he₀_fil).1
          have hve₀ : v ∈ e₀ := of_decide_eq_true (List.mem_filter.mp he₀_fil).2
          have he₀_b : e₀ ∈ E_b := ((hLem_iff e₀).mp he₀_m).1
          have hsd1 : (e₀ \ {v}).card = 1 := by
            have hU := Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hve₀)
            have hC := Finset.card_union_of_disjoint
              (Finset.sdiff_disjoint : Disjoint (e₀ \ {v}) {v})
            rw [hU, (hEb_spec e₀ he₀_b).1, Finset.card_singleton] at hC; omega
          obtain ⟨u₀, hu₀_sd⟩ := Finset.card_pos.mp (by omega : 0 < (e₀ \ {v}).card)
          have hu₀_e₀ : u₀ ∈ e₀ := (Finset.mem_sdiff.mp hu₀_sd).1
          have hu₀_ne : u₀ ≠ v := mt Finset.mem_singleton.mpr (Finset.mem_sdiff.mp hu₀_sd).2
          have hu₀_lkV : u₀ ∈ lkV_v := hEbInLkV e₀ he₀_b hve₀ u₀ hu₀_e₀ hu₀_ne
          have hvm_step : Relation.ReflTransGen (fun a b => ∃ s' ∈ lkEdges, a ∈ s' ∧ b ∈ s')
              v_m (old u₀) := by
            let f'₀ := insert v_m (e₀.image old)
            have hf'₀_mem : f'₀ ∈ tris_hat :=
              List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem he₀_m))
            have hs'₀_mem : f'₀ \ {old v} ∈ lkEdges :=
              List.mem_map_of_mem (List.mem_filter.mpr ⟨hf'₀_mem, decide_eq_true
                (Finset.mem_insert_of_mem (Finset.mem_image_of_mem old hve₀))⟩)
            exact Relation.ReflTransGen.single ⟨f'₀ \ {old v}, hs'₀_mem,
              Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,
                mt Finset.mem_singleton.mp (hold_ne_vm v).symm⟩,
              Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem old hu₀_e₀),
                mt Finset.mem_singleton.mp (fun h => hu₀_ne (hold_inj h))⟩⟩
          have hToHub : ∀ z ∈ lkVerts,
              Relation.ReflTransGen (fun a b => ∃ s' ∈ lkEdges, a ∈ s' ∧ b ∈ s') z (old u₀) := by
            intro z hz
            rcases (Finset.mem_filter.mp hz).2 with ⟨s', hs'_lk, hzs'⟩
            rcases List.mem_map.mp hs'_lk with ⟨f', hf'_fil, rfl⟩
            have hf'_mem : f' ∈ tris_hat := (List.mem_filter.mp hf'_fil).1
            have hvf' : old v ∈ f' := of_decide_eq_true (List.mem_filter.mp hf'_fil).2
            have hzf' : z ∈ f' := (Finset.mem_sdiff.mp hzs').1
            have hzv : z ≠ old v := mt Finset.mem_singleton.mpr (Finset.mem_sdiff.mp hzs').2
            rcases hMemTrisHat3 hf'_mem with h1 | h2 | h3
            · rcases List.mem_map.mp h1 with ⟨f, hf, rfl⟩
              rcases Finset.mem_image.mp hvf' with ⟨v', hv'f, hv'_eq⟩
              have hvf : v ∈ f := hold_inj hv'_eq ▸ hv'f
              rcases Finset.mem_image.mp hzf' with ⟨u, huf, rfl⟩
              have huv : u ≠ v := fun h => hzv (congrArg old h)
              have hu_lkV : u ∈ lkV_v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {v},
                List.mem_map_of_mem (List.mem_filter.mpr ⟨hf, decide_eq_true hvf⟩),
                Finset.mem_sdiff.mpr ⟨huf, mt Finset.mem_singleton.mp huv⟩⟩
              exact hOldWalk u hu_lkV u₀ hu₀_lkV
            · rcases List.mem_map.mp h2 with ⟨e, he_m, rfl⟩
              have hve : v ∈ e := by
                rcases Finset.mem_insert.mp hvf' with hEq | himg
                · exact absurd hEq (hold_ne_vm v)
                · rcases Finset.mem_image.mp himg with ⟨v', hv'e, hv'_eq⟩
                  exact hold_inj hv'_eq ▸ hv'e
              rcases Finset.mem_insert.mp hzf' with rfl | himg
              · exact hvm_step
              · rcases Finset.mem_image.mp himg with ⟨u, hue, rfl⟩
                have huv : u ≠ v := fun h => hzv (congrArg old h)
                exact hOldWalk u (hEbInLkV e ((hLem_iff e).mp he_m).1 hve u hue huv) u₀ hu₀_lkV
            · rcases List.mem_map.mp h3 with ⟨e, he_p, rfl⟩
              exfalso
              rcases Finset.mem_insert.mp hvf' with hEq | himg
              · exact hold_ne_vp v hEq
              · rcases Finset.mem_image.mp himg with ⟨v', hv'e, hv'_eq⟩
                exact hv_not_p (((hLep_iff e).mp he_p).2 (hold_inj hv'_eq ▸ hv'e))
          exact ⟨⟨old u₀, hOldInLkV u₀ hu₀_lkV⟩, fun a ha b hb =>
            (hToHub a ha).trans (hRTG_symm lkEdges (hToHub b hb))⟩
        · by_cases hv_p : v ∈ V_p
          · have hpos : 0 < (L_ep.filter (fun e => decide (v ∈ e))).length := by
              rw [hDeg_p v hv_p]; decide
            obtain ⟨e₀, he₀_fil⟩ := List.exists_mem_of_length_pos hpos
            have he₀_p : e₀ ∈ L_ep := (List.mem_filter.mp he₀_fil).1
            have hve₀ : v ∈ e₀ := of_decide_eq_true (List.mem_filter.mp he₀_fil).2
            have he₀_b : e₀ ∈ E_b := ((hLep_iff e₀).mp he₀_p).1
            have hsd1 : (e₀ \ {v}).card = 1 := by
              have hU := Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hve₀)
              have hC := Finset.card_union_of_disjoint
                (Finset.sdiff_disjoint : Disjoint (e₀ \ {v}) {v})
              rw [hU, (hEb_spec e₀ he₀_b).1, Finset.card_singleton] at hC; omega
            obtain ⟨u₀, hu₀_sd⟩ := Finset.card_pos.mp (by omega : 0 < (e₀ \ {v}).card)
            have hu₀_e₀ : u₀ ∈ e₀ := (Finset.mem_sdiff.mp hu₀_sd).1
            have hu₀_ne : u₀ ≠ v := mt Finset.mem_singleton.mpr (Finset.mem_sdiff.mp hu₀_sd).2
            have hu₀_lkV : u₀ ∈ lkV_v := hEbInLkV e₀ he₀_b hve₀ u₀ hu₀_e₀ hu₀_ne
            have hvp_step : Relation.ReflTransGen (fun a b => ∃ s' ∈ lkEdges, a ∈ s' ∧ b ∈ s')
                v_p (old u₀) := by
              let f'₀ := insert v_p (e₀.image old)
              have hf'₀_mem : f'₀ ∈ tris_hat :=
                List.mem_append_right _ (List.mem_map_of_mem he₀_p)
              have hs'₀_mem : f'₀ \ {old v} ∈ lkEdges :=
                List.mem_map_of_mem (List.mem_filter.mpr ⟨hf'₀_mem, decide_eq_true
                  (Finset.mem_insert_of_mem (Finset.mem_image_of_mem old hve₀))⟩)
              exact Relation.ReflTransGen.single ⟨f'₀ \ {old v}, hs'₀_mem,
                Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,
                  mt Finset.mem_singleton.mp (hold_ne_vp v).symm⟩,
                Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem old hu₀_e₀),
                  mt Finset.mem_singleton.mp (fun h => hu₀_ne (hold_inj h))⟩⟩
            have hToHub : ∀ z ∈ lkVerts,
                Relation.ReflTransGen (fun a b => ∃ s' ∈ lkEdges, a ∈ s' ∧ b ∈ s') z (old u₀) := by
              intro z hz
              rcases (Finset.mem_filter.mp hz).2 with ⟨s', hs'_lk, hzs'⟩
              rcases List.mem_map.mp hs'_lk with ⟨f', hf'_fil, rfl⟩
              have hf'_mem : f' ∈ tris_hat := (List.mem_filter.mp hf'_fil).1
              have hvf' : old v ∈ f' := of_decide_eq_true (List.mem_filter.mp hf'_fil).2
              have hzf' : z ∈ f' := (Finset.mem_sdiff.mp hzs').1
              have hzv : z ≠ old v := mt Finset.mem_singleton.mpr (Finset.mem_sdiff.mp hzs').2
              rcases hMemTrisHat3 hf'_mem with h1 | h2 | h3
              · rcases List.mem_map.mp h1 with ⟨f, hf, rfl⟩
                rcases Finset.mem_image.mp hvf' with ⟨v', hv'f, hv'_eq⟩
                have hvf : v ∈ f := hold_inj hv'_eq ▸ hv'f
                rcases Finset.mem_image.mp hzf' with ⟨u, huf, rfl⟩
                have huv : u ≠ v := fun h => hzv (congrArg old h)
                have hu_lkV : u ∈ lkV_v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {v},
                  List.mem_map_of_mem (List.mem_filter.mpr ⟨hf, decide_eq_true hvf⟩),
                  Finset.mem_sdiff.mpr ⟨huf, mt Finset.mem_singleton.mp huv⟩⟩
                exact hOldWalk u hu_lkV u₀ hu₀_lkV
              · rcases List.mem_map.mp h2 with ⟨e, he_m, rfl⟩
                exfalso
                rcases Finset.mem_insert.mp hvf' with hEq | himg
                · exact hold_ne_vm v hEq
                · rcases Finset.mem_image.mp himg with ⟨v', hv'e, hv'_eq⟩
                  exact hv_m (((hLem_iff e).mp he_m).2 (hold_inj hv'_eq ▸ hv'e))
              · rcases List.mem_map.mp h3 with ⟨e, he_p, rfl⟩
                have hve : v ∈ e := by
                  rcases Finset.mem_insert.mp hvf' with hEq | himg
                  · exact absurd hEq (hold_ne_vp v)
                  · rcases Finset.mem_image.mp himg with ⟨v', hv'e, hv'_eq⟩
                    exact hold_inj hv'_eq ▸ hv'e
                rcases Finset.mem_insert.mp hzf' with rfl | himg
                · exact hvp_step
                · rcases Finset.mem_image.mp himg with ⟨u, hue, rfl⟩
                  have huv : u ≠ v := fun h => hzv (congrArg old h)
                  exact hOldWalk u (hEbInLkV e ((hLep_iff e).mp he_p).1 hve u hue huv) u₀ hu₀_lkV
            exact ⟨⟨old u₀, hOldInLkV u₀ hu₀_lkV⟩, fun a ha b hb =>
              (hToHub a ha).trans (hRTG_symm lkEdges (hToHub b hb))⟩
          · obtain ⟨u₀, hu₀_lkV⟩ := (hLkC v hvC).1.1
            have hToHub : ∀ z ∈ lkVerts,
                Relation.ReflTransGen (fun a b => ∃ s' ∈ lkEdges, a ∈ s' ∧ b ∈ s') z (old u₀) := by
              intro z hz
              rcases (Finset.mem_filter.mp hz).2 with ⟨s', hs'_lk, hzs'⟩
              rcases List.mem_map.mp hs'_lk with ⟨f', hf'_fil, rfl⟩
              have hf'_mem : f' ∈ tris_hat := (List.mem_filter.mp hf'_fil).1
              have hvf' : old v ∈ f' := of_decide_eq_true (List.mem_filter.mp hf'_fil).2
              have hzf' : z ∈ f' := (Finset.mem_sdiff.mp hzs').1
              have hzv : z ≠ old v := mt Finset.mem_singleton.mpr (Finset.mem_sdiff.mp hzs').2
              rcases hMemTrisHat3 hf'_mem with h1 | h2 | h3
              · rcases List.mem_map.mp h1 with ⟨f, hf, rfl⟩
                rcases Finset.mem_image.mp hvf' with ⟨v', hv'f, hv'_eq⟩
                have hvf : v ∈ f := hold_inj hv'_eq ▸ hv'f
                rcases Finset.mem_image.mp hzf' with ⟨u, huf, rfl⟩
                have huv : u ≠ v := fun h => hzv (congrArg old h)
                have hu_lkV : u ∈ lkV_v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {v},
                  List.mem_map_of_mem (List.mem_filter.mpr ⟨hf, decide_eq_true hvf⟩),
                  Finset.mem_sdiff.mpr ⟨huf, mt Finset.mem_singleton.mp huv⟩⟩
                exact hOldWalk u hu_lkV u₀ hu₀_lkV
              · rcases List.mem_map.mp h2 with ⟨e, he_m, rfl⟩
                exfalso
                rcases Finset.mem_insert.mp hvf' with hEq | himg
                · exact hold_ne_vm v hEq
                · rcases Finset.mem_image.mp himg with ⟨v', hv'e, hv'_eq⟩
                  exact hv_m (((hLem_iff e).mp he_m).2 (hold_inj hv'_eq ▸ hv'e))
              · rcases List.mem_map.mp h3 with ⟨e, he_p, rfl⟩
                exfalso
                rcases Finset.mem_insert.mp hvf' with hEq | himg
                · exact hold_ne_vp v hEq
                · rcases Finset.mem_image.mp himg with ⟨v', hv'e, hv'_eq⟩
                  exact hv_p (((hLep_iff e).mp he_p).2 (hold_inj hv'_eq ▸ hv'e))
            exact ⟨⟨old u₀, hOldInLkV u₀ hu₀_lkV⟩, fun a ha b hb =>
              (hToHub a ha).trans (hRTG_symm lkEdges (hToHub b hb))⟩
      · rcases Finset.mem_insert.mp hw_ap with hw_vm | hw_vp
        · subst hw_vm
          have hLkEdges_vm : lkEdges = L_em.map (fun e => e.image old) := by
            dsimp [lkEdges]
            rw [htris_hat_eq, List.filter_append, List.filter_append]
            have h0_old : tris_old.filter (fun f' => decide (v_m ∈ f')) = [] :=
              List.filter_eq_nil_iff.mpr fun f' hf' hd => (hSig_old f' hf').1 (of_decide_eq_true hd)
            have h0_p : tris_p.filter (fun f' => decide (v_m ∈ f')) = [] :=
              List.filter_eq_nil_iff.mpr fun f' hf' hd => (hSig_p f' hf').1 (of_decide_eq_true hd)
            have h_m : tris_m.filter (fun f' => decide (v_m ∈ f')) = tris_m :=
              List.filter_eq_self.mpr fun f' hf' => decide_eq_true (hSig_m f' hf').1
            rw [h0_old, h0_p, h_m, List.nil_append, List.append_nil]
            dsimp [tris_m]
            rw [List.map_map]
            refine List.map_congr_left fun e _ => ?_
            ext z
            simp only [Function.comp_apply, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | hz, hne⟩
              · exact absurd rfl hne
              · exact hz
            · intro hz
              exact ⟨Or.inr hz, fun hEq => hvm_not_img e (hEq ▸ hz)⟩
          have hLkVerts_vm : lkVerts = V_m.image old := by
            ext z
            simp only [lkVerts, hLkEdges_vm, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨s', hs', hzs'⟩
              rcases List.mem_map.mp hs' with ⟨e, he_m, rfl⟩
              rcases Finset.mem_image.mp hzs' with ⟨x, hxe, rfl⟩
              exact Finset.mem_image_of_mem old (((hLem_iff e).mp he_m).2 hxe)
            · intro hz
              rcases Finset.mem_image.mp hz with ⟨x, hx_m, rfl⟩
              have hpos : 0 < (L_em.filter (fun e => decide (x ∈ e))).length := by
                rw [hDeg_m x hx_m]; decide
              obtain ⟨e, he_fil⟩ := List.exists_mem_of_length_pos hpos
              exact ⟨e.image old, List.mem_map_of_mem (List.mem_filter.mp he_fil).1,
                Finset.mem_image_of_mem old (of_decide_eq_true (List.mem_filter.mp he_fil).2)⟩
          rw [hLkVerts_vm, hLkEdges_vm]
          exact hPushConn old V_m L_em hConn_m
        · have hw_vp' : w = v_p := Finset.mem_singleton.mp hw_vp
          subst hw_vp'
          have hLkEdges_vp : lkEdges = L_ep.map (fun e => e.image old) := by
            dsimp [lkEdges]
            rw [htris_hat_eq, List.filter_append, List.filter_append]
            have h0_old : tris_old.filter (fun f' => decide (v_p ∈ f')) = [] :=
              List.filter_eq_nil_iff.mpr fun f' hf' hd => (hSig_old f' hf').2 (of_decide_eq_true hd)
            have h0_m : tris_m.filter (fun f' => decide (v_p ∈ f')) = [] :=
              List.filter_eq_nil_iff.mpr fun f' hf' hd => (hSig_m f' hf').2 (of_decide_eq_true hd)
            have h_p : tris_p.filter (fun f' => decide (v_p ∈ f')) = tris_p :=
              List.filter_eq_self.mpr fun f' hf' => decide_eq_true (hSig_p f' hf').2
            rw [h0_old, h0_m, h_p, List.nil_append, List.nil_append]
            dsimp [tris_p]
            rw [List.map_map]
            refine List.map_congr_left fun e _ => ?_
            ext z
            simp only [Function.comp_apply, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | hz, hne⟩
              · exact absurd rfl hne
              · exact hz
            · intro hz
              exact ⟨Or.inr hz, fun hEq => hvp_not_img e (hEq ▸ hz)⟩
          have hLkVerts_vp : lkVerts = V_p.image old := by
            ext z
            simp only [lkVerts, hLkEdges_vp, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨s', hs', hzs'⟩
              rcases List.mem_map.mp hs' with ⟨e, he_p, rfl⟩
              rcases Finset.mem_image.mp hzs' with ⟨x, hxe, rfl⟩
              exact Finset.mem_image_of_mem old (((hLep_iff e).mp he_p).2 hxe)
            · intro hz
              rcases Finset.mem_image.mp hz with ⟨x, hx_p, rfl⟩
              have hpos : 0 < (L_ep.filter (fun e => decide (x ∈ e))).length := by
                rw [hDeg_p x hx_p]; decide
              obtain ⟨e, he_fil⟩ := List.exists_mem_of_length_pos hpos
              exact ⟨e.image old, List.mem_map_of_mem (List.mem_filter.mp he_fil).1,
                Finset.mem_image_of_mem old (of_decide_eq_true (List.mem_filter.mp he_fil).2)⟩
          rw [hLkVerts_vp, hLkEdges_vp]
          exact hPushConn old V_p L_ep hConn_p
    have hClosed_hat : IsClosedCombSurf2 (N + 2) tris_hat :=
      ⟨htris_hat_ne, htris_hat_nd, htris_hat_card3, hEdge2_hat, hLk_hat⟩
    have hConn_hat : IsSimpleGraphConn C_hat tris_hat := by
      obtain ⟨x₀, hx₀_m⟩ := hVm_ne
      obtain ⟨y₀, hy₀_p⟩ := hVp_ne
      have hx₀C : x₀ ∈ C := hVm_sub_C hx₀_m
      have hy₀C : y₀ ∈ C := hVp_sub_C hy₀_p
      have hOldConn : ∀ u₁ ∈ C, ∀ u₂ ∈ C,
          Relation.ReflTransGen (fun a b => ∃ f' ∈ tris_hat, a ∈ f' ∧ b ∈ f')
            (old u₁) (old u₂) := by
        intro u₁ hu₁ u₂ hu₂
        have hw := (hPushConn old C trisC hConnC).2
          (old u₁) (Finset.mem_image_of_mem old hu₁)
          (old u₂) (Finset.mem_image_of_mem old hu₂)
        refine hRTG_mono (fun a b hstep => ?_) hw
        rcases hstep with ⟨f', hf', ha, hb⟩
        exact ⟨f', List.mem_append_left _ (List.mem_append_left _ hf'), ha, hb⟩
      have hToX0 : ∀ z ∈ C_hat,
          Relation.ReflTransGen (fun a b => ∃ f' ∈ tris_hat, a ∈ f' ∧ b ∈ f') z (old x₀) := by
        intro z hz
        rcases Finset.mem_union.mp hz with hz_old | hz_ap
        · rcases Finset.mem_image.mp hz_old with ⟨u, huC, rfl⟩
          exact hOldConn u huC x₀ hx₀C
        · rcases Finset.mem_insert.mp hz_ap with rfl | hz_vp
          · have hpos : 0 < (L_em.filter (fun e => decide (x₀ ∈ e))).length := by
              rw [hDeg_m x₀ hx₀_m]; decide
            obtain ⟨e₀, he₀_fil⟩ := List.exists_mem_of_length_pos hpos
            exact Relation.ReflTransGen.single
              ⟨insert v_m (e₀.image old),
               List.mem_append_left _ (List.mem_append_right _
                 (List.mem_map_of_mem (List.mem_filter.mp he₀_fil).1)),
               Finset.mem_insert_self _ _,
               Finset.mem_insert_of_mem (Finset.mem_image_of_mem old
                 (of_decide_eq_true (List.mem_filter.mp he₀_fil).2))⟩
          · rw [Finset.mem_singleton] at hz_vp
            subst hz_vp
            have hpos : 0 < (L_ep.filter (fun e => decide (y₀ ∈ e))).length := by
              rw [hDeg_p y₀ hy₀_p]; decide
            obtain ⟨e₁, he₁_fil⟩ := List.exists_mem_of_length_pos hpos
            have hStep : Relation.ReflTransGen (fun a b => ∃ f' ∈ tris_hat, a ∈ f' ∧ b ∈ f')
                v_p (old y₀) :=
              Relation.ReflTransGen.single
                ⟨insert v_p (e₁.image old),
                 List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mp he₁_fil).1),
                 Finset.mem_insert_self _ _,
                 Finset.mem_insert_of_mem (Finset.mem_image_of_mem old
                   (of_decide_eq_true (List.mem_filter.mp he₁_fil).2))⟩
            exact hStep.trans (hOldConn y₀ hy₀C x₀ hx₀C)
      exact ⟨hChat_ne, fun a ha b hb =>
        (hToX0 a ha).trans (hRTG_symm tris_hat (hToX0 b hb))⟩
    have hChat_card : C_hat.card = C.card + 2 := by
      have hDisj_C : Disjoint (C.image old) ({v_m, v_p} : Finset (Fin (N + 2))) := by
        rw [Finset.disjoint_left]
        intro z hz hpair
        rcases Finset.mem_insert.mp hpair with rfl | hz'
        · exact hvm_not_img C hz
        · have hzv : z = v_p := Finset.mem_singleton.mp hz'
          subst hzv; exact hvp_not_img C hz
      dsimp [C_hat]
      rw [Finset.card_union_of_disjoint hDisj_C, Finset.card_image_of_injective C hold_inj,
          Finset.card_pair hvm_ne_vp]
    have hEdges_hat_card :
        (surf2Edges (N + 2) tris_hat).card = (surf2Edges N trisC).card + V_m.card + V_p.card := by
      have hDisj_old_m : Disjoint E_old E_rad_m := by
        rw [Finset.disjoint_left]
        intro e' he1 he2
        rcases Finset.mem_image.mp he1 with ⟨e₀, _, rfl⟩
        rcases Finset.mem_image.mp he2 with ⟨v, _, hEq⟩
        exact hvm_not_img e₀ (hEq ▸ Finset.mem_insert_self _ _)
      have hDisj_old_p : Disjoint E_old E_rad_p := by
        rw [Finset.disjoint_left]
        intro e' he1 he2
        rcases Finset.mem_image.mp he1 with ⟨e₀, _, rfl⟩
        rcases Finset.mem_image.mp he2 with ⟨v, _, hEq⟩
        exact hvp_not_img e₀ (hEq ▸ Finset.mem_insert_self _ _)
      have hDisj_m_p : Disjoint E_rad_m E_rad_p := by
        rw [Finset.disjoint_left]
        intro e' he1 he2
        rcases Finset.mem_image.mp he1 with ⟨v₁, _, rfl⟩
        rcases Finset.mem_image.mp he2 with ⟨v₂, _, hEq⟩
        have hm : v_m ∈ ({v_p, old v₂} : Finset _) := hEq ▸ Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hm with h1 | h2
        · exact hvm_ne_vp h1
        · exact hold_ne_vm v₂ (Finset.mem_singleton.mp h2).symm
      have hRadInj : ∀ (v_ap : Fin (N + 2)), (∀ x : Fin N, old x ≠ v_ap) →
          Function.Injective (fun v : Fin N => ({v_ap, old v} : Finset (Fin (N + 2)))) := by
        intro v_ap hv_ap v₁ v₂ hEq
        dsimp only at hEq
        have hm : old v₁ ∈ ({v_ap, old v₂} : Finset _) := by rw [← hEq]; simp
        rcases Finset.mem_insert.mp hm with h1 | h2
        · exact absurd h1 (hv_ap v₁)
        · exact hold_inj (Finset.mem_singleton.mp h2)
      rw [hEdges_hat_eq,
          Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDisj_old_p, hDisj_m_p⟩),
          Finset.card_union_of_disjoint hDisj_old_m,
          Finset.card_image_of_injective _ (Finset.image_injective hold_inj),
          Finset.card_image_of_injective _ (hRadInj v_m hold_ne_vm),
          Finset.card_image_of_injective _ (hRadInj v_p hold_ne_vp)]
    have hTris_hat_len : tris_hat.length = trisC.length + V_m.card + V_p.card := by
      rw [htris_hat_eq, List.length_append, List.length_append]
      dsimp [tris_old, tris_m, tris_p]
      rw [List.length_map, List.length_map, List.length_map, hLen_m, hLen_p]
    have hChi_hat :
        ((C_hat.card : ℤ) - ((surf2Edges (N + 2) tris_hat).card : ℤ) + (tris_hat.length : ℤ)) =
          ((C.card : ℤ) - ((surf2Edges N trisC).card : ℤ) + (trisC.length : ℤ)) + 2 := by
      rw [hChat_card, hEdges_hat_card, hTris_hat_len]
      push_cast
      ring
    exact ⟨hChat_ne, hClosed_hat, hVerts_hat, hConn_hat, hChi_hat⟩

  have hS3 : ∀ (N : ℕ) (C V_m V_p : Finset (Fin N))
      (trisC L_em L_ep : List (Finset (Fin N)))
      (oriTrisC : List (Fin N × Fin N × Fin N)),
      let E_b := surf2BdryEdges N trisC
      let old : Fin N → Fin (N + 2) := Fin.castAdd 2
      let v_m : Fin (N + 2) := ⟨N, by omega⟩
      let v_p : Fin (N + 2) := ⟨N + 1, by omega⟩
      let tris_hat : List (Finset (Fin (N + 2))) :=
        trisC.map (fun f => f.image old) ++
        L_em.map (fun e => insert v_m (e.image old)) ++
        L_ep.map (fun e => insert v_p (e.image old))
      trisC.Nodup →
      (∀ f ∈ trisC, f.card = 3) →
      surf2Verts N trisC = C →
      (∀ e ∈ surf2Edges N trisC,
        (trisC.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (trisC.filter (fun f => decide (e ⊆ f))).length = 2) →
      (∀ v ∈ C, (∃ e ∈ E_b, v ∈ e) →
        let lkEdges := (trisC.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2) →
      oriTrisC.map (fun q => ({q.1, q.2.1, q.2.2} : Finset (Fin N))) = trisC →
      (∀ q₁ ∈ oriTrisC, ∀ q₂ ∈ oriTrisC, q₁ ≠ q₂ →
        ∀ u v : Fin N, ¬ (fc1edTriHasDirEdge q₁ u v = true ∧ fc1edTriHasDirEdge q₂ u v = true)) →
      Disjoint V_m V_p →
      V_m ∪ V_p = E_b.biUnion id →
      (∀ e : Finset (Fin N), e ∈ L_em ↔ (e ∈ E_b ∧ e ⊆ V_m)) →
      (∀ e : Finset (Fin N), e ∈ L_ep ↔ (e ∈ E_b ∧ e ⊆ V_p)) →
      ∃ oriTris_hat : List (Fin (N + 2) × Fin (N + 2) × Fin (N + 2)),
        oriTris_hat.map (fun q => ({q.1, q.2.1, q.2.2} : Finset (Fin (N + 2)))) = tris_hat ∧
        ∀ q₁ ∈ oriTris_hat, ∀ q₂ ∈ oriTris_hat, q₁ ≠ q₂ →
          ∀ u v : Fin (N + 2),
            ¬ (fc1edTriHasDirEdge q₁ u v = true ∧ fc1edTriHasDirEdge q₂ u v = true) := by
    intro N C V_m V_p trisC L_em L_ep oriTrisC E_b old v_m v_p tris_hat
      htris_nodup htris_card3 hVertsC hMultC hLkBdry2 hMapC hNoDupC
      hDisj_mp hUnion_mp hLem_iff hLep_iff
    let triSet : (Fin N × Fin N × Fin N) → Finset (Fin N) := fun q => {q.1, q.2.1, q.2.2}
    have hori_nodup : oriTrisC.Nodup :=
      List.Nodup.of_map triSet (by simpa [triSet] using hMapC.symm ▸ htris_nodup)
    have hq_card3 : ∀ q ∈ oriTrisC, (triSet q).card = 3 := by
      intro q hq
      have hmem : triSet q ∈ trisC := by
        rw [← hMapC]; exact List.mem_map_of_mem hq
      exact htris_card3 (triSet q) hmem
    have hq_dist : ∀ q ∈ oriTrisC, q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2 ∧ q.2.2 ≠ q.1 := by
      intro q hq
      have hc3 := hq_card3 q hq
      refine ⟨?_, ?_, ?_⟩ <;> intro hEq
      · dsimp [triSet] at hc3
        rw [hEq, Finset.insert_eq_of_mem (by simp)] at hc3
        have := @Finset.card_le_two _ _ q.2.1 q.2.2; omega
      · dsimp [triSet] at hc3
        rw [hEq, Finset.pair_eq_singleton] at hc3
        have := @Finset.card_le_two _ _ q.1 q.2.2; omega
      · have hsub2 : triSet q = {q.1, q.2.1} := by
          dsimp [triSet]; rw [hEq]; ext w; simp; tauto
        rw [hsub2] at hc3
        have := @Finset.card_le_two _ _ q.1 q.2.1; omega
    have hDirSub : ∀ q ∈ oriTrisC, ∀ x y : Fin N,
        fc1edTriHasDirEdge q x y = true → x ≠ y ∧ x ∈ triSet q ∧ y ∈ triSet q := by
      intro q hq x y hdir
      obtain ⟨h12, h23, h31⟩ := hq_dist q hq
      rcases of_decide_eq_true hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h12, by simp [triSet], by simp [triSet]⟩
      · exact ⟨h23, by simp [triSet], by simp [triSet]⟩
      · exact ⟨h31, by simp [triSet], by simp [triSet]⟩
    have hDirFlip : ∀ q ∈ oriTrisC, ∀ x y : Fin N,
        x ≠ y → x ∈ triSet q → y ∈ triSet q →
        fc1edTriHasDirEdge q y x = ! fc1edTriHasDirEdge q x y := by
      intro q hq x y hxy hx hy
      obtain ⟨h12, h23, h31⟩ := hq_dist q hq
      simp only [triSet, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · unfold fc1edTriHasDirEdge; simp [h12, h12.symm, h23, h31.symm]
      · unfold fc1edTriHasDirEdge; simp [h12, h23.symm, h31, h31.symm]
      · unfold fc1edTriHasDirEdge; simp [h12, h12.symm, h23, h31.symm]
      · exact absurd rfl hxy
      · unfold fc1edTriHasDirEdge; simp [h12.symm, h23, h23.symm, h31]
      · unfold fc1edTriHasDirEdge; simp [h12, h23.symm, h31, h31.symm]
      · unfold fc1edTriHasDirEdge; simp [h12.symm, h23, h23.symm, h31]
      · exact absurd rfl hxy
    have hFilOriLen : ∀ e : Finset (Fin N),
        (oriTrisC.filter (fun q => decide (e ⊆ triSet q))).length =
          (trisC.filter (fun f => decide (e ⊆ f))).length := by
      intro e
      change (oriTrisC.filter ((fun f => decide (e ⊆ f)) ∘ triSet)).length = _
      rw [← List.length_map (f := triSet), ← List.filter_map, hMapC]
    have hTrisSubC : ∀ f ∈ trisC, f ⊆ C := by
      intro f hf x hxf
      rw [← hVertsC]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hxf⟩
    have hEb_spec : ∀ e ∈ E_b,
        e.card = 2 ∧ e ⊆ C ∧ (∃ f ∈ trisC, e ⊆ f) ∧
        (trisC.filter (fun f => decide (e ⊆ f))).length = 1 := by
      intro e he
      obtain ⟨he_surf, hlen1⟩ := Finset.mem_filter.mp he
      obtain ⟨he2, f, hf, hef⟩ := (Finset.mem_filter.mp he_surf).2
      exact ⟨he2, Finset.Subset.trans hef (hTrisSubC f hf), ⟨f, hf, hef⟩, hlen1⟩
    have hExBdryPair : ∀ (e : Finset (Fin N)), e ∈ E_b →
        ∃ p : Fin N × Fin N,
          p.1 ≠ p.2 ∧
          ({p.1, p.2} : Finset (Fin N)) = e ∧
          (∃ q ∈ oriTrisC, fc1edTriHasDirEdge q p.1 p.2 = true) ∧
          (∀ q ∈ oriTrisC, ∀ x y : Fin N,
            ({x, y} : Finset (Fin N)) = e → fc1edTriHasDirEdge q x y = true →
            x = p.1 ∧ y = p.2) := by
      intro e heb
      obtain ⟨he2, _, _, hlen1⟩ := hEb_spec e heb
      have hlen_ori : (oriTrisC.filter (fun q => decide (e ⊆ triSet q))).length = 1 := by
        rw [hFilOriLen e]; exact hlen1
      rcases hfl : oriTrisC.filter (fun q => decide (e ⊆ triSet q)) with _ | ⟨q₀, _ | _⟩
      · rw [hfl] at hlen_ori; simp at hlen_ori
      · have hq₀_fl : q₀ ∈ oriTrisC.filter (fun q => decide (e ⊆ triSet q)) := by
          rw [hfl]; simp
        have hq₀ : q₀ ∈ oriTrisC := (List.mem_filter.mp hq₀_fl).1
        have he_q₀ : e ⊆ triSet q₀ := of_decide_eq_true (List.mem_filter.mp hq₀_fl).2
        have hOnlyQ₀ : ∀ q ∈ oriTrisC, e ⊆ triSet q → q = q₀ := by
          intro q hq heq
          have hm : q ∈ oriTrisC.filter (fun z => decide (e ⊆ triSet z)) :=
            List.mem_filter.mpr ⟨hq, decide_eq_true heq⟩
          rw [hfl] at hm; simpa using hm
        rcases Finset.card_eq_two.mp he2 with ⟨a, b, hab, he_ab⟩
        have ha_q₀ : a ∈ triSet q₀ := he_q₀ (he_ab ▸ by simp)
        have hb_q₀ : b ∈ triSet q₀ := he_q₀ (he_ab ▸ by simp)
        by_cases hab_dir : fc1edTriHasDirEdge q₀ a b = true
        · refine ⟨(a, b), hab, he_ab.symm, ⟨q₀, hq₀, hab_dir⟩, ?_⟩
          intro q hq x y hxy_e hxy_dir
          obtain ⟨hxy_ne, hx_q, hy_q⟩ := hDirSub q hq x y hxy_dir
          have he_sub_q : e ⊆ triSet q := by
            rw [← hxy_e]; intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hx_q
            · rw [Finset.mem_singleton.mp hz']; exact hy_q
          have hq_eq : q = q₀ := hOnlyQ₀ q hq he_sub_q
          subst hq_eq
          have hx_mem : x ∈ ({a, b} : Finset (Fin N)) := by rw [← he_ab, ← hxy_e]; simp
          have hy_mem : y ∈ ({a, b} : Finset (Fin N)) := by rw [← he_ab, ← hxy_e]; simp
          rcases Finset.mem_insert.mp hx_mem with rfl | hxb
          · rcases Finset.mem_insert.mp hy_mem with rfl | hyb
            · exact absurd rfl hxy_ne
            · exact ⟨rfl, Finset.mem_singleton.mp hyb⟩
          · have hxb' : x = b := Finset.mem_singleton.mp hxb
            subst hxb'
            rcases Finset.mem_insert.mp hy_mem with hy_eq | hyb
            · subst hy_eq
              exfalso
              have hflip := hDirFlip q hq y x hab ha_q₀ hb_q₀
              rw [hab_dir, hxy_dir] at hflip
              simp at hflip
            · exact absurd (Finset.mem_singleton.mp hyb).symm hxy_ne
        · have hba_dir : fc1edTriHasDirEdge q₀ b a = true := by
            rw [hDirFlip q₀ hq₀ a b hab ha_q₀ hb_q₀, Bool.eq_false_iff.mpr hab_dir]
            rfl
          have he_ba : ({b, a} : Finset (Fin N)) = e := (Finset.pair_comm b a).trans he_ab.symm
          refine ⟨(b, a), hab.symm, he_ba, ⟨q₀, hq₀, hba_dir⟩, ?_⟩
          intro q hq x y hxy_e hxy_dir
          obtain ⟨hxy_ne, hx_q, hy_q⟩ := hDirSub q hq x y hxy_dir
          have he_sub_q : e ⊆ triSet q := by
            rw [← hxy_e]; intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hx_q
            · rw [Finset.mem_singleton.mp hz']; exact hy_q
          have hq_eq : q = q₀ := hOnlyQ₀ q hq he_sub_q
          subst hq_eq
          have hx_mem : x ∈ ({a, b} : Finset (Fin N)) := by rw [← he_ab, ← hxy_e]; simp
          have hy_mem : y ∈ ({a, b} : Finset (Fin N)) := by rw [← he_ab, ← hxy_e]; simp
          rcases Finset.mem_insert.mp hx_mem with rfl | hxb
          · rcases Finset.mem_insert.mp hy_mem with rfl | hyb
            · exact absurd rfl hxy_ne
            · have hyb' : y = b := Finset.mem_singleton.mp hyb
              subst hyb'
              exact absurd hxy_dir hab_dir
          · have hxb' : x = b := Finset.mem_singleton.mp hxb
            subst hxb'
            rcases Finset.mem_insert.mp hy_mem with rfl | hyb
            · exact ⟨rfl, rfl⟩
            · exact absurd (Finset.mem_singleton.mp hyb).symm hxy_ne
      · rw [hfl] at hlen_ori; simp at hlen_ori
    let bdryPair : (e : Finset (Fin N)) → e ∈ E_b → Fin N × Fin N :=
      fun e he => Classical.choose (hExBdryPair e he)
    let src : (e : Finset (Fin N)) → e ∈ E_b → Fin N := fun e he => (bdryPair e he).1
    let dst : (e : Finset (Fin N)) → e ∈ E_b → Fin N := fun e he => (bdryPair e he).2
    have hPairSpec : ∀ (e : Finset (Fin N)) (he : e ∈ E_b),
        src e he ≠ dst e he ∧
        ({src e he, dst e he} : Finset (Fin N)) = e ∧
        (∃ q ∈ oriTrisC, fc1edTriHasDirEdge q (src e he) (dst e he) = true) ∧
        (∀ q ∈ oriTrisC, ∀ x y : Fin N,
          ({x, y} : Finset (Fin N)) = e → fc1edTriHasDirEdge q x y = true →
          x = src e he ∧ y = dst e he) :=
      fun e he => Classical.choose_spec (hExBdryPair e he)
    have hFilterAnd : ∀ {α : Type} (l : List α) (p q r : α → Bool),
        (∀ x ∈ l, (p x = true ∧ q x = true) ↔ r x = true) →
        (l.filter p).filter q = l.filter r := by
      intro α l p q r h
      induction l with
      | nil => rfl
      | cons x xs ih =>
        have ih' := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
        have hx := h x List.mem_cons_self
        cases hp : p x <;> cases hq : q x <;> cases hr : r x <;>
          simp [List.filter, hp, hq, hr, ih'] at hx ⊢
    have hLkEdgeMult : ∀ (v u : Fin N),
        u ≠ v →
        (((trisC.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})).filter
          (fun s => decide (u ∈ s))).length =
          (trisC.filter (fun f => decide (({v, u} : Finset (Fin N)) ⊆ f))).length := by
      intro v u huv
      rw [List.filter_map, List.length_map]
      congr 1
      refine hFilterAnd trisC _ _ _ fun f _ => ?_
      simp only [Function.comp_apply, decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, hu, _⟩ z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hv
        · rw [Finset.mem_singleton.mp hz']; exact hu
      · intro hsub
        exact ⟨hsub (Finset.mem_insert_self v {u}),
          hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)), huv⟩
    have hBdryCard2 : ∀ v ∈ V_m ∪ V_p, (E_b.filter (fun e => v ∈ e)).card = 2 := by
      intro v hv_mp
      have hv_bi : v ∈ E_b.biUnion id := hUnion_mp ▸ hv_mp
      rcases Finset.mem_biUnion.mp hv_bi with ⟨e₀, he₀, hv_e₀⟩
      have hvC : v ∈ C := (hEb_spec e₀ he₀).2.1 hv_e₀
      let lkE := (trisC.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkV := Finset.univ.filter (fun u => ∃ s ∈ lkE, u ∈ s)
      let bdryLk := lkV.filter (fun u => (lkE.filter (fun s => decide (u ∈ s))).length = 1)
      have hCardBdryLk : bdryLk.card = 2 := hLkBdry2 v hvC ⟨e₀, he₀, hv_e₀⟩
      have hBij : (E_b.filter (fun e => v ∈ e)).card = bdryLk.card := by
        symm
        refine Finset.card_bij (fun u _ => ({v, u} : Finset (Fin N))) ?_ ?_ ?_
        · intro u hu
          obtain ⟨hu_lkV, hu_len1⟩ := Finset.mem_filter.mp hu
          rcases (Finset.mem_filter.mp hu_lkV).2 with ⟨s, hs_lkE, hus⟩
          rcases List.mem_map.mp hs_lkE with ⟨f, hf_fil, rfl⟩
          have hf_tris : f ∈ trisC := (List.mem_filter.mp hf_fil).1
          have hvf : v ∈ f := of_decide_eq_true (List.mem_filter.mp hf_fil).2
          have huf : u ∈ f := (Finset.mem_sdiff.mp hus).1
          have huv : u ≠ v := mt Finset.mem_singleton.mpr (Finset.mem_sdiff.mp hus).2
          have he_sub : ({v, u} : Finset (Fin N)) ⊆ f := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hvf
            · rw [Finset.mem_singleton.mp hz']; exact huf
          have he_surf : ({v, u} : Finset (Fin N)) ∈ surf2Edges N trisC :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv.symm, f, hf_tris, he_sub⟩
          have hlen_eq : (trisC.filter (fun g => decide (({v, u} : Finset (Fin N)) ⊆ g))).length = 1 := by
            rw [← hLkEdgeMult v u huv]; exact hu_len1
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he_surf, hlen_eq⟩, by simp⟩
        · intro u₁ hu₁ u₂ _ hEq
          obtain ⟨hu₁_lkV, _⟩ := Finset.mem_filter.mp hu₁
          rcases (Finset.mem_filter.mp hu₁_lkV).2 with ⟨s, hs_lkE, hus⟩
          rcases List.mem_map.mp hs_lkE with ⟨f, _, rfl⟩
          have hu₁v : u₁ ≠ v := mt Finset.mem_singleton.mpr (Finset.mem_sdiff.mp hus).2
          have hmem : u₁ ∈ ({v, u₂} : Finset (Fin N)) := by rw [← hEq]; simp
          rcases Finset.mem_insert.mp hmem with rfl | h2
          · exact absurd rfl hu₁v
          · exact Finset.mem_singleton.mp h2
        · intro e he_fil
          obtain ⟨he_b, hve⟩ := Finset.mem_filter.mp he_fil
          obtain ⟨he2, _, ⟨f, hf_tris, hef⟩, hlen1⟩ := hEb_spec e he_b
          rcases Finset.card_eq_two.mp he2 with ⟨a, b, hab, rfl⟩
          rcases Finset.mem_insert.mp hve with rfl | hvb
          · refine ⟨b, ?_, rfl⟩
            have hs_mem : f \ {v} ∈ lkE :=
              List.mem_map_of_mem (List.mem_filter.mpr ⟨hf_tris, decide_eq_true (hef (by simp))⟩)
            have hb_s : b ∈ f \ {v} :=
              Finset.mem_sdiff.mpr ⟨hef (by simp), mt Finset.mem_singleton.mp hab.symm⟩
            have hb_lkV : b ∈ lkV := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {v}, hs_mem, hb_s⟩
            refine Finset.mem_filter.mpr ⟨hb_lkV, ?_⟩
            rw [hLkEdgeMult v b hab.symm]
            exact hlen1
          · have hvb' : v = b := Finset.mem_singleton.mp hvb
            subst hvb'
            have hpair : ({v, a} : Finset (Fin N)) = {a, v} := Finset.pair_comm v a
            refine ⟨a, ?_, hpair⟩
            have hs_mem : f \ {v} ∈ lkE :=
              List.mem_map_of_mem (List.mem_filter.mpr ⟨hf_tris, decide_eq_true (hef (by simp))⟩)
            have ha_s : a ∈ f \ {v} :=
              Finset.mem_sdiff.mpr ⟨hef (by simp), mt Finset.mem_singleton.mp hab⟩
            have ha_lkV : a ∈ lkV := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {v}, hs_mem, ha_s⟩
            refine Finset.mem_filter.mpr ⟨ha_lkV, ?_⟩
            rw [hLkEdgeMult v a hab, hpair]
            exact hlen1
      rw [hBij, hCardBdryLk]
    have hFlowUniq : ∀ v ∈ V_m ∪ V_p,
        (∀ (e_a : Finset (Fin N)) (he_a : e_a ∈ E_b)
           (e_b : Finset (Fin N)) (he_b : e_b ∈ E_b),
           dst e_a he_a = v → dst e_b he_b = v → e_a = e_b) ∧
        (∀ (e_a : Finset (Fin N)) (he_a : e_a ∈ E_b)
           (e_b : Finset (Fin N)) (he_b : e_b ∈ E_b),
           src e_a he_a = v → src e_b he_b = v → e_a = e_b) := by
      intro v hv_mp
      let F : (Fin N × Fin N × Fin N) → Fin N → ℤ := fun q u =>
        (if fc1edTriHasDirEdge q v u = true then 1 else 0) -
        (if fc1edTriHasDirEdge q u v = true then 1 else 0)
      have hSingleIndicator : ∀ (u₀ : Fin N), u₀ ≠ v →
          ∀ (P : Fin N → Prop) [DecidablePred P],
          (∀ u : Fin N, P u ↔ u = u₀) →
          (∑ u ∈ Finset.univ \ {v}, if P u then (1 : ℤ) else 0) = 1 := by
        intro u₀ hu₀v P _ hP
        rw [Finset.sum_boole]
        have hfeq : (Finset.univ \ {v}).filter P = {u₀} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_singleton, hP u]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hu₀v, h⟩⟩
        rw [hfeq, Finset.card_singleton]
        rfl
      have hRowZero : ∀ q ∈ oriTrisC.toFinset, (∑ u ∈ Finset.univ \ {v}, F q u) = 0 := by
        intro q hq_fin
        have hq : q ∈ oriTrisC := List.mem_toFinset.mp hq_fin
        obtain ⟨h12, h23, h31⟩ := hq_dist q hq
        by_cases hvq : v ∈ triSet q
        · have hExOutIn : ∃ u_out u_in : Fin N,
              u_out ≠ v ∧ u_in ≠ v ∧
              (∀ u : Fin N, fc1edTriHasDirEdge q v u = true ↔ u = u_out) ∧
              (∀ u : Fin N, fc1edTriHasDirEdge q u v = true ↔ u = u_in) := by
            simp only [triSet, Finset.mem_insert, Finset.mem_singleton] at hvq
            rcases hvq with rfl | rfl | rfl
            · refine ⟨q.2.1, q.2.2, h12.symm, h31, fun u => ?_, fun u => ?_⟩
              · constructor
                · intro hd
                  rcases of_decide_eq_true hd with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact h2
                  · exact absurd h1 h12
                  · exact absurd h1 h31.symm
                · rintro rfl; exact decide_eq_true (Or.inl ⟨rfl, rfl⟩)
              · constructor
                · intro hd
                  rcases of_decide_eq_true hd with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
                  · exact absurd h2 h12
                  · exact absurd h2 h31.symm
                  · exact h1
                · rintro rfl; exact decide_eq_true (Or.inr (Or.inr ⟨rfl, rfl⟩))
            · refine ⟨q.2.2, q.1, h23.symm, h12, fun u => ?_, fun u => ?_⟩
              · constructor
                · intro hd
                  rcases of_decide_eq_true hd with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
                  · exact absurd h1 h12.symm
                  · exact h2
                  · exact absurd h1 h23
                · rintro rfl; exact decide_eq_true (Or.inr (Or.inl ⟨rfl, rfl⟩))
              · constructor
                · intro hd
                  rcases of_decide_eq_true hd with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
                  · exact h1
                  · exact absurd h2 h23
                  · exact absurd h2 h12.symm
                · rintro rfl; exact decide_eq_true (Or.inl ⟨rfl, rfl⟩)
            · refine ⟨q.1, q.2.1, h31.symm, h23, fun u => ?_, fun u => ?_⟩
              · constructor
                · intro hd
                  rcases of_decide_eq_true hd with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact absurd h1 h31
                  · exact absurd h1 h23.symm
                  · exact h2
                · rintro rfl; exact decide_eq_true (Or.inr (Or.inr ⟨rfl, rfl⟩))
              · constructor
                · intro hd
                  rcases of_decide_eq_true hd with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact absurd h2 h23.symm
                  · exact h1
                  · exact absurd h2 h31
                · rintro rfl; exact decide_eq_true (Or.inr (Or.inl ⟨rfl, rfl⟩))
          obtain ⟨u_out, u_in, hu_out, hu_in, hOutIff, hInIff⟩ := hExOutIn
          dsimp [F]
          rw [Finset.sum_sub_distrib,
              hSingleIndicator u_out hu_out _ hOutIff,
              hSingleIndicator u_in hu_in _ hInIff,
              sub_self]
        · refine Finset.sum_eq_zero fun u _ => ?_
          have h1 : fc1edTriHasDirEdge q v u ≠ true :=
            fun hd => hvq (hDirSub q hq v u hd).2.1
          have h2 : fc1edTriHasDirEdge q u v ≠ true :=
            fun hd => hvq (hDirSub q hq u v hd).2.2
          dsimp [F]
          simp [h1, h2]
      let S_v : Fin N → ℤ := fun u => ∑ q ∈ oriTrisC.toFinset, F q u
      have hColSumZero : (∑ u ∈ Finset.univ \ {v}, S_v u) = 0 := by
        dsimp [S_v]
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero hRowZero
      have hSv_eval : ∀ u ∈ Finset.univ \ {v},
          let e_u : Finset (Fin N) := {v, u}
          (e_u ∉ E_b → S_v u = 0) ∧
          (∀ he_u : e_u ∈ E_b,
            (dst e_u he_u = v → S_v u = -1) ∧
            (src e_u he_u = v → S_v u = 1)) := by
        intro u hu_sd
        have huv : u ≠ v := mt Finset.mem_singleton.mpr (Finset.mem_sdiff.mp hu_sd).2
        let e_u : Finset (Fin N) := {v, u}
        have hSv_fil : S_v u =
            ∑ q ∈ (oriTrisC.filter (fun q => decide (e_u ⊆ triSet q))).toFinset, F q u := by
          have hFinEq : (oriTrisC.filter (fun q => decide (e_u ⊆ triSet q))).toFinset =
              oriTrisC.toFinset.filter (fun q => e_u ⊆ triSet q) := by
            ext q; simp
          rw [hFinEq, Finset.sum_filter]
          refine Finset.sum_congr rfl fun q hq_fin => ?_
          have hq : q ∈ oriTrisC := List.mem_toFinset.mp hq_fin
          by_cases hsub : e_u ⊆ triSet q
          · simp [hsub]
          · have h1 : fc1edTriHasDirEdge q v u ≠ true := fun hd => hsub (by
              obtain ⟨_, hvq, huq⟩ := hDirSub q hq v u hd
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hvq
              · rw [Finset.mem_singleton.mp hz']; exact huq)
            have h2 : fc1edTriHasDirEdge q u v ≠ true := fun hd => hsub (by
              obtain ⟨_, huq, hvq⟩ := hDirSub q hq u v hd
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hvq
              · rw [Finset.mem_singleton.mp hz']; exact huq)
            simp [hsub, F, h1, h2]
        refine ⟨?_, ?_⟩
        · intro hnot_eb
          by_cases he_surf : e_u ∈ surf2Edges N trisC
          · have hlen2 : (oriTrisC.filter (fun q => decide (e_u ⊆ triSet q))).length = 2 := by
              rw [hFilOriLen e_u]
              rcases hMultC e_u he_surf with h1 | h2
              · exact absurd (Finset.mem_filter.mpr ⟨he_surf, h1⟩) hnot_eb
              · exact h2
            rcases hfl : oriTrisC.filter (fun q => decide (e_u ⊆ triSet q)) with
              _ | ⟨q₁, _ | ⟨q₂, _ | _⟩⟩
            · rw [hfl] at hlen2; simp at hlen2
            · rw [hfl] at hlen2; simp at hlen2
            · have hnd_fl := hori_nodup.filter (fun q => decide (e_u ⊆ triSet q))
              rw [hfl] at hnd_fl
              have hq12 : q₁ ≠ q₂ := fun h => (List.nodup_cons.mp hnd_fl).1 (by simp [h])
              have hq₁_fl : q₁ ∈ oriTrisC.filter (fun q => decide (e_u ⊆ triSet q)) := by
                rw [hfl]; simp
              have hq₂_fl : q₂ ∈ oriTrisC.filter (fun q => decide (e_u ⊆ triSet q)) := by
                rw [hfl]; simp
              have hq₁ : q₁ ∈ oriTrisC := (List.mem_filter.mp hq₁_fl).1
              have he_q₁ : e_u ⊆ triSet q₁ := of_decide_eq_true (List.mem_filter.mp hq₁_fl).2
              have hq₂ : q₂ ∈ oriTrisC := (List.mem_filter.mp hq₂_fl).1
              have he_q₂ : e_u ⊆ triSet q₂ := of_decide_eq_true (List.mem_filter.mp hq₂_fl).2
              have htf_pair : ([q₁, q₂] : List _).toFinset = {q₁, q₂} := by ext z; simp
              rw [hSv_fil, hfl, htf_pair, Finset.sum_pair hq12]
              have hfl1 := hDirFlip q₁ hq₁ v u huv.symm
                (he_q₁ (by simp [e_u])) (he_q₁ (by simp [e_u]))
              have hfl2 := hDirFlip q₂ hq₂ v u huv.symm
                (he_q₂ (by simp [e_u])) (he_q₂ (by simp [e_u]))
              dsimp [F]
              rw [hfl1, hfl2]
              cases hb1 : fc1edTriHasDirEdge q₁ v u <;>
                cases hb2 : fc1edTriHasDirEdge q₂ v u
              · exfalso
                rw [hb1] at hfl1; rw [hb2] at hfl2
                exact hNoDupC q₁ hq₁ q₂ hq₂ hq12 u v ⟨hfl1, hfl2⟩
              · simp
              · simp
              · exfalso
                exact hNoDupC q₁ hq₁ q₂ hq₂ hq12 v u ⟨hb1, hb2⟩
            · rw [hfl] at hlen2; simp at hlen2
          · have hnil : oriTrisC.filter (fun q => decide (e_u ⊆ triSet q)) = [] := by
              rw [← List.length_eq_zero_iff, hFilOriLen e_u, List.length_eq_zero_iff,
                  List.filter_eq_nil_iff]
              intro f hf hdec
              exact he_surf (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.card_pair huv.symm, f, hf, of_decide_eq_true hdec⟩)
            rw [hSv_fil, hnil]; simp
        · intro he_u
          have hlen1 : (oriTrisC.filter (fun q => decide (e_u ⊆ triSet q))).length = 1 := by
            rw [hFilOriLen e_u]; exact (hEb_spec e_u he_u).2.2.2
          rcases hfl : oriTrisC.filter (fun q => decide (e_u ⊆ triSet q)) with _ | ⟨q₀, _ | _⟩
          · rw [hfl] at hlen1; simp at hlen1
          · have hq₀_fl : q₀ ∈ oriTrisC.filter (fun q => decide (e_u ⊆ triSet q)) := by
              rw [hfl]; simp
            have hq₀ : q₀ ∈ oriTrisC := (List.mem_filter.mp hq₀_fl).1
            have he_q₀ : e_u ⊆ triSet q₀ := of_decide_eq_true (List.mem_filter.mp hq₀_fl).2
            have hOnlyQ₀ : ∀ q ∈ oriTrisC, e_u ⊆ triSet q → q = q₀ := by
              intro q hq heq
              have hm : q ∈ oriTrisC.filter (fun z => decide (e_u ⊆ triSet z)) :=
                List.mem_filter.mpr ⟨hq, decide_eq_true heq⟩
              rw [hfl] at hm; simpa using hm
            obtain ⟨hsd_ne, hsd_eq, ⟨q_p, hq_p, hdir_p⟩, _⟩ := hPairSpec e_u he_u
            have hqp_eq : q_p = q₀ := by
              apply hOnlyQ₀ q_p hq_p
              rw [← hsd_eq]; intro z hz
              obtain ⟨_, h1, h2⟩ := hDirSub q_p hq_p _ _ hdir_p
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact h1
              · rw [Finset.mem_singleton.mp hz']; exact h2
            subst hqp_eq
            have htf_one : ([q_p] : List _).toFinset = {q_p} := by ext z; simp
            rw [hSv_fil, hfl, htf_one, Finset.sum_singleton]
            have hfl0 := hDirFlip q_p hq_p v u huv.symm
              (he_q₀ (by simp [e_u])) (he_q₀ (by simp [e_u]))
            refine ⟨?_, ?_⟩
            · intro hdst_v
              have hsrc_u : src e_u he_u = u := by
                have hm : src e_u he_u ∈ ({src e_u he_u, dst e_u he_u} : Finset (Fin N)) := by simp
                rw [hsd_eq] at hm
                rcases Finset.mem_insert.mp hm with h1 | h2
                · exact absurd (h1.trans hdst_v.symm) hsd_ne
                · exact Finset.mem_singleton.mp h2
              rw [hsrc_u, hdst_v] at hdir_p
              have hvu_f : fc1edTriHasDirEdge q_p v u = false := by
                cases hb : fc1edTriHasDirEdge q_p v u
                · rfl
                · rw [hb] at hfl0; rw [hdir_p] at hfl0; simp at hfl0
              dsimp [F]; rw [hvu_f, hdir_p]; simp
            · intro hsrc_v
              have hdst_u : dst e_u he_u = u := by
                have hm : dst e_u he_u ∈ ({src e_u he_u, dst e_u he_u} : Finset (Fin N)) := by simp
                rw [hsd_eq] at hm
                rcases Finset.mem_insert.mp hm with h1 | h2
                · exact absurd (hsrc_v.trans h1.symm) hsd_ne
                · exact Finset.mem_singleton.mp h2
              rw [hsrc_v, hdst_u] at hdir_p
              have huv_f : fc1edTriHasDirEdge q_p u v = false := by
                rw [hfl0, hdir_p]; rfl
              dsimp [F]; rw [hdir_p, huv_f]; simp
          · rw [hfl] at hlen1; simp at hlen1
      rcases Finset.card_eq_two.mp (hBdryCard2 v hv_mp) with ⟨e₁, e₂, he12, hEbPair⟩
      have he₁_fil : e₁ ∈ E_b.filter (fun e => v ∈ e) := by rw [hEbPair]; simp
      have he₂_fil : e₂ ∈ E_b.filter (fun e => v ∈ e) := by rw [hEbPair]; simp
      obtain ⟨he₁_b, hv_e₁⟩ := Finset.mem_filter.mp he₁_fil
      obtain ⟨he₂_b, hv_e₂⟩ := Finset.mem_filter.mp he₂_fil
      have hExOther : ∀ (e : Finset (Fin N)), e ∈ E_b → v ∈ e →
          ∃ u : Fin N, u ≠ v ∧ e = {v, u} := by
        intro e heb hve
        rcases Finset.card_eq_two.mp (hEb_spec e heb).1 with ⟨a, b, hab, rfl⟩
        rcases Finset.mem_insert.mp hve with rfl | hvb
        · exact ⟨b, hab.symm, rfl⟩
        · have hvb' : v = b := Finset.mem_singleton.mp hvb
          subst hvb'
          exact ⟨a, hab, Finset.pair_comm a v⟩
      obtain ⟨u₁, hu₁_ne, he₁_eq⟩ := hExOther e₁ he₁_b hv_e₁
      obtain ⟨u₂, hu₂_ne, he₂_eq⟩ := hExOther e₂ he₂_b hv_e₂
      have hu12 : u₁ ≠ u₂ := fun h => he12 (by rw [he₁_eq, he₂_eq, h])
      have hu₁_mem : u₁ ∈ Finset.univ \ {v} :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, mt Finset.mem_singleton.mp hu₁_ne⟩
      have hu₂_mem : u₂ ∈ Finset.univ \ {v} :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, mt Finset.mem_singleton.mp hu₂_ne⟩
      have hu₂_er : u₂ ∈ (Finset.univ \ {v}).erase u₁ :=
        Finset.mem_erase.mpr ⟨hu12.symm, hu₂_mem⟩
      have hRestZero : (∑ u ∈ ((Finset.univ \ {v}).erase u₁).erase u₂, S_v u) = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        have hu_ne2 : u ≠ u₂ := (Finset.mem_erase.mp hu).1
        have hu_er1 := (Finset.mem_erase.mp hu).2
        have hu_ne1 : u ≠ u₁ := (Finset.mem_erase.mp hu_er1).1
        have hu_sd := (Finset.mem_erase.mp hu_er1).2
        refine (hSv_eval u hu_sd).1 (fun heb_u => ?_)
        have hm : ({v, u} : Finset (Fin N)) ∈ E_b.filter (fun e => v ∈ e) :=
          Finset.mem_filter.mpr ⟨heb_u, by simp⟩
        rw [hEbPair] at hm
        rcases Finset.mem_insert.mp hm with hEq1 | hEq2
        · rw [he₁_eq] at hEq1
          have hmem : u ∈ ({v, u₁} : Finset (Fin N)) := by rw [← hEq1]; simp
          rcases Finset.mem_insert.mp hmem with rfl | h1
          · exact mt Finset.mem_singleton.mpr (Finset.mem_sdiff.mp hu_sd).2 rfl
          · exact hu_ne1 (Finset.mem_singleton.mp h1)
        · have hEq2' : ({v, u} : Finset (Fin N)) = e₂ := Finset.mem_singleton.mp hEq2
          rw [he₂_eq] at hEq2'
          have hmem : u ∈ ({v, u₂} : Finset (Fin N)) := by rw [← hEq2']; simp
          rcases Finset.mem_insert.mp hmem with rfl | h2
          · exact mt Finset.mem_singleton.mpr (Finset.mem_sdiff.mp hu_sd).2 rfl
          · exact hu_ne2 (Finset.mem_singleton.mp h2)
      have hSum12 : S_v u₁ + S_v u₂ = 0 := by
        have hSp1 := (Finset.add_sum_erase (Finset.univ \ {v}) S_v hu₁_mem).symm
        have hSp2 := (Finset.add_sum_erase ((Finset.univ \ {v}).erase u₁) S_v hu₂_er).symm
        rw [hColSumZero, hSp2, hRestZero] at hSp1
        omega
      have hPairMatch : ∀ (e_a e_b : Finset (Fin N)),
          e_a ≠ e_b → e_a ∈ E_b → v ∈ e_a → e_b ∈ E_b → v ∈ e_b →
          (e₁ = e_a ∨ e₁ = e_b) ∧ (e₂ = e_a ∨ e₂ = e_b) := by
        intro e_a e_b hne ha_b hva hb_b hvb
        have hTwo : ({e_a, e_b} : Finset _) = {e₁, e₂} := by
          refine Finset.eq_of_subset_of_card_le ?_
            (by rw [Finset.card_pair hne, Finset.card_pair he12])
          intro e he_ab
          rw [← hEbPair]
          rcases Finset.mem_insert.mp he_ab with rfl | he_s
          · exact Finset.mem_filter.mpr ⟨ha_b, hva⟩
          · rw [Finset.mem_singleton.mp he_s]; exact Finset.mem_filter.mpr ⟨hb_b, hvb⟩
        have hm1 : e₁ ∈ ({e_a, e_b} : Finset _) := by rw [hTwo]; simp
        have hm2 : e₂ ∈ ({e_a, e_b} : Finset _) := by rw [hTwo]; simp
        exact ⟨by simpa using hm1, by simpa using hm2⟩
      refine ⟨?_, ?_⟩
      · intro e_a he_a e_b he_b hda hdb
        by_contra hne
        have hva : v ∈ e_a := by rw [← (hPairSpec e_a he_a).2.1, ← hda]; simp
        have hvb : v ∈ e_b := by rw [← (hPairSpec e_b he_b).2.1, ← hdb]; simp
        obtain ⟨hm1, hm2⟩ := hPairMatch e_a e_b hne he_a hva he_b hvb
        have hd1 : dst {v, u₁} (he₁_eq ▸ he₁_b) = v := by
          rcases hm1 with rfl | rfl
          · subst he₁_eq; exact hda
          · subst he₁_eq; exact hdb
        have hd2 : dst {v, u₂} (he₂_eq ▸ he₂_b) = v := by
          rcases hm2 with rfl | rfl
          · subst he₂_eq; exact hda
          · subst he₂_eq; exact hdb
        have hs1 : S_v u₁ = -1 := ((hSv_eval u₁ hu₁_mem).2 (he₁_eq ▸ he₁_b)).1 hd1
        have hs2 : S_v u₂ = -1 := ((hSv_eval u₂ hu₂_mem).2 (he₂_eq ▸ he₂_b)).1 hd2
        omega
      · intro e_a he_a e_b he_b hsa hsb
        by_contra hne
        have hva : v ∈ e_a := by rw [← (hPairSpec e_a he_a).2.1, ← hsa]; simp
        have hvb : v ∈ e_b := by rw [← (hPairSpec e_b he_b).2.1, ← hsb]; simp
        obtain ⟨hm1, hm2⟩ := hPairMatch e_a e_b hne he_a hva he_b hvb
        have hs1_eq : src {v, u₁} (he₁_eq ▸ he₁_b) = v := by
          rcases hm1 with rfl | rfl
          · subst he₁_eq; exact hsa
          · subst he₁_eq; exact hsb
        have hs2_eq : src {v, u₂} (he₂_eq ▸ he₂_b) = v := by
          rcases hm2 with rfl | rfl
          · subst he₂_eq; exact hsa
          · subst he₂_eq; exact hsb
        have hs1 : S_v u₁ = 1 := ((hSv_eval u₁ hu₁_mem).2 (he₁_eq ▸ he₁_b)).2 hs1_eq
        have hs2 : S_v u₂ = 1 := ((hSv_eval u₂ hu₂_mem).2 (he₂_eq ▸ he₂_b)).2 hs2_eq
        omega
    have hold_inj : Function.Injective old := Fin.castAdd_injective N 2
    have hold_ne_vm : ∀ x : Fin N, old x ≠ v_m := fun x h => by
      have := congrArg Fin.val h; dsimp [old, v_m] at this; omega
    have hold_ne_vp : ∀ x : Fin N, old x ≠ v_p := fun x h => by
      have := congrArg Fin.val h; dsimp [old, v_p] at this; omega
    have hvm_ne_vp : v_m ≠ v_p := fun h => by
      have := congrArg Fin.val h; dsimp [v_m, v_p] at this; omega
    have hFinCases : ∀ w : Fin (N + 2), (∃ x : Fin N, w = old x) ∨ w = v_m ∨ w = v_p := by
      intro w
      by_cases hw : w.val < N
      · exact Or.inl ⟨⟨w.val, hw⟩, Fin.ext rfl⟩
      · by_cases hw1 : w.val = N
        · exact Or.inr (Or.inl (Fin.ext hw1))
        · exact Or.inr (Or.inr (Fin.ext (by dsimp [v_p]; omega)))
    let coneTri : Fin (N + 2) → (e : Finset (Fin N)) → e ∈ E_b →
        Fin (N + 2) × Fin (N + 2) × Fin (N + 2) :=
      fun v_ap e hb => (v_ap, old (dst e hb), old (src e hb))
    let ori_old : List (Fin (N + 2) × Fin (N + 2) × Fin (N + 2)) :=
      oriTrisC.map (fun q => (old q.1, old q.2.1, old q.2.2))
    let ori_m : List (Fin (N + 2) × Fin (N + 2) × Fin (N + 2)) :=
      L_em.attach.map (fun ⟨e, he⟩ => coneTri v_m e ((hLem_iff e).mp he).1)
    let ori_p : List (Fin (N + 2) × Fin (N + 2) × Fin (N + 2)) :=
      L_ep.attach.map (fun ⟨e, he⟩ => coneTri v_p e ((hLep_iff e).mp he).1)
    let oriTris_hat : List (Fin (N + 2) × Fin (N + 2) × Fin (N + 2)) :=
      ori_old ++ ori_m ++ ori_p
    have hMap_hat :
        oriTris_hat.map (fun P => ({P.1, P.2.1, P.2.2} : Finset (Fin (N + 2)))) = tris_hat := by
      dsimp [oriTris_hat, tris_hat]
      rw [List.map_append, List.map_append]
      have h1 : ori_old.map (fun P => ({P.1, P.2.1, P.2.2} : Finset (Fin (N + 2)))) =
          trisC.map (fun f => f.image old) := by
        dsimp [ori_old]
        rw [← hMapC, List.map_map, List.map_map]
        refine List.map_congr_left fun q _ => ?_
        ext z; simp [Function.comp_apply]
      have hConeSet : ∀ (v_ap : Fin (N + 2)) (e : Finset (Fin N)) (hb : e ∈ E_b),
          ({(coneTri v_ap e hb).1, (coneTri v_ap e hb).2.1, (coneTri v_ap e hb).2.2} :
            Finset (Fin (N + 2))) = insert v_ap (e.image old) := by
        intro v_ap e hb
        dsimp [coneTri]
        have hed : ({dst e hb, src e hb} : Finset (Fin N)) = e :=
          (Finset.pair_comm (dst e hb) (src e hb)).trans (hPairSpec e hb).2.1
        calc ({v_ap, old (dst e hb), old (src e hb)} : Finset (Fin (N + 2)))
            = insert v_ap (({dst e hb, src e hb} : Finset (Fin N)).image old) := by ext z; simp
          _ = insert v_ap (e.image old) := by rw [hed]
      have h2 : ori_m.map (fun P => ({P.1, P.2.1, P.2.2} : Finset (Fin (N + 2)))) =
          L_em.map (fun e => insert v_m (e.image old)) := by
        dsimp [ori_m]
        rw [List.map_map]
        calc List.map _ L_em.attach
            = List.map ((fun e => insert v_m (e.image old)) ∘ Subtype.val) L_em.attach :=
              List.map_congr_left fun ⟨e, he⟩ _ => hConeSet v_m e ((hLem_iff e).mp he).1
          _ = L_em.map (fun e => insert v_m (e.image old)) := by
              rw [← List.map_map]
              congr 1
              exact List.unattach_attach
      have h3 : ori_p.map (fun P => ({P.1, P.2.1, P.2.2} : Finset (Fin (N + 2)))) =
          L_ep.map (fun e => insert v_p (e.image old)) := by
        dsimp [ori_p]
        rw [List.map_map]
        calc List.map _ L_ep.attach
            = List.map ((fun e => insert v_p (e.image old)) ∘ Subtype.val) L_ep.attach :=
              List.map_congr_left fun ⟨e, he⟩ _ => hConeSet v_p e ((hLep_iff e).mp he).1
          _ = L_ep.map (fun e => insert v_p (e.image old)) := by
              rw [← List.map_map]
              congr 1
              exact List.unattach_attach
      rw [h1, h2, h3]
    have hMemOriHat3 : ∀ {P : Fin (N + 2) × Fin (N + 2) × Fin (N + 2)},
        P ∈ oriTris_hat → P ∈ ori_old ∨ P ∈ ori_m ∨ P ∈ ori_p := by
      intro P hP
      rcases List.mem_append.mp hP with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    refine ⟨oriTris_hat, hMap_hat, ?_⟩
    rintro P₁ hP₁ P₂ hP₂ hP12 X_u X_v ⟨hdir₁, hdir₂⟩
    have hOldOld_dir : ∀ {q : Fin N × Fin N × Fin N} {u v : Fin N},
        fc1edTriHasDirEdge (old q.1, old q.2.1, old q.2.2) (old u) (old v) = true →
        fc1edTriHasDirEdge q u v = true := by
      intro q u v hd
      rcases of_decide_eq_true hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact decide_eq_true (Or.inl ⟨hold_inj h1, hold_inj h2⟩)
      · exact decide_eq_true (Or.inr (Or.inl ⟨hold_inj h1, hold_inj h2⟩))
      · exact decide_eq_true (Or.inr (Or.inr ⟨hold_inj h1, hold_inj h2⟩))
    have hConeOldOld : ∀ (v_ap : Fin (N + 2)) (hv_ap : ∀ x, old x ≠ v_ap)
        (e : Finset (Fin N)) (hb : e ∈ E_b) (u v : Fin N),
        fc1edTriHasDirEdge (coneTri v_ap e hb) (old u) (old v) = true →
        dst e hb = u ∧ src e hb = v ∧ e = {u, v} := by
      intro v_ap hv_ap e hb u v hd
      dsimp [coneTri] at hd
      rcases of_decide_eq_true hd with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩
      · exact absurd h1 (hv_ap u)
      · have hdu : dst e hb = u := (hold_inj h1).symm
        have hsv : src e hb = v := (hold_inj h2).symm
        refine ⟨hdu, hsv, ?_⟩
        rw [← (hPairSpec e hb).2.1, hdu, hsv, Finset.pair_comm]
      · exact absurd h2 (hv_ap v)
    have hRefuteOldVsCone : ∀ (q : Fin N × Fin N × Fin N), q ∈ oriTrisC →
        ∀ (e : Finset (Fin N)) (hb : e ∈ E_b) (u v : Fin N),
        fc1edTriHasDirEdge q u v = true →
        dst e hb = u → src e hb = v → e = {u, v} → False := by
      intro q hq e hb u v hq_dir hdu _hsv he_uv
      obtain ⟨hsd_ne, _, _, hUniq⟩ := hPairSpec e hb
      obtain ⟨hu_src, _⟩ := hUniq q hq u v he_uv.symm hq_dir
      exact hsd_ne (hu_src.symm.trans hdu.symm)
    rcases hFinCases X_u with ⟨u, rfl⟩ | rfl | rfl
    · rcases hFinCases X_v with ⟨v, rfl⟩ | rfl | rfl
      · rcases hMemOriHat3 hP₁ with h1_old | h1_m | h1_p <;>
          rcases hMemOriHat3 hP₂ with h2_old | h2_m | h2_p
        · rcases List.mem_map.mp h1_old with ⟨q₁, hq₁, rfl⟩
          rcases List.mem_map.mp h2_old with ⟨q₂, hq₂, rfl⟩
          have hq12 : q₁ ≠ q₂ := fun h => hP12 (by rw [h])
          exact hNoDupC q₁ hq₁ q₂ hq₂ hq12 u v ⟨hOldOld_dir hdir₁, hOldOld_dir hdir₂⟩
        · rcases List.mem_map.mp h1_old with ⟨q₁, hq₁, rfl⟩
          rcases List.mem_map.mp h2_m with ⟨⟨e₂, he₂⟩, _, rfl⟩
          obtain ⟨hd2, hs2, he2_eq⟩ :=
            hConeOldOld v_m hold_ne_vm e₂ ((hLem_iff e₂).mp he₂).1 u v hdir₂
          exact hRefuteOldVsCone q₁ hq₁ e₂ ((hLem_iff e₂).mp he₂).1 u v
            (hOldOld_dir hdir₁) hd2 hs2 he2_eq
        · rcases List.mem_map.mp h1_old with ⟨q₁, hq₁, rfl⟩
          rcases List.mem_map.mp h2_p with ⟨⟨e₂, he₂⟩, _, rfl⟩
          obtain ⟨hd2, hs2, he2_eq⟩ :=
            hConeOldOld v_p hold_ne_vp e₂ ((hLep_iff e₂).mp he₂).1 u v hdir₂
          exact hRefuteOldVsCone q₁ hq₁ e₂ ((hLep_iff e₂).mp he₂).1 u v
            (hOldOld_dir hdir₁) hd2 hs2 he2_eq
        · rcases List.mem_map.mp h1_m with ⟨⟨e₁, he₁⟩, _, rfl⟩
          rcases List.mem_map.mp h2_old with ⟨q₂, hq₂, rfl⟩
          obtain ⟨hd1, hs1, he1_eq⟩ :=
            hConeOldOld v_m hold_ne_vm e₁ ((hLem_iff e₁).mp he₁).1 u v hdir₁
          exact hRefuteOldVsCone q₂ hq₂ e₁ ((hLem_iff e₁).mp he₁).1 u v
            (hOldOld_dir hdir₂) hd1 hs1 he1_eq
        · rcases List.mem_map.mp h1_m with ⟨⟨e₁, he₁⟩, _, rfl⟩
          rcases List.mem_map.mp h2_m with ⟨⟨e₂, he₂⟩, _, rfl⟩
          obtain ⟨_, _, he1_eq⟩ :=
            hConeOldOld v_m hold_ne_vm e₁ ((hLem_iff e₁).mp he₁).1 u v hdir₁
          obtain ⟨_, _, he2_eq⟩ :=
            hConeOldOld v_m hold_ne_vm e₂ ((hLem_iff e₂).mp he₂).1 u v hdir₂
          have he12 : e₁ = e₂ := he1_eq.trans he2_eq.symm
          subst he12
          exact hP12 rfl
        · rcases List.mem_map.mp h1_m with ⟨⟨e₁, he₁⟩, _, rfl⟩
          rcases List.mem_map.mp h2_p with ⟨⟨e₂, he₂⟩, _, rfl⟩
          obtain ⟨_, _, he1_eq⟩ :=
            hConeOldOld v_m hold_ne_vm e₁ ((hLem_iff e₁).mp he₁).1 u v hdir₁
          obtain ⟨_, _, he2_eq⟩ :=
            hConeOldOld v_p hold_ne_vp e₂ ((hLep_iff e₂).mp he₂).1 u v hdir₂
          have hu_m : u ∈ V_m := ((hLem_iff e₁).mp he₁).2 (by rw [he1_eq]; simp)
          have hu_p : u ∈ V_p := ((hLep_iff e₂).mp he₂).2 (by rw [he2_eq]; simp)
          exact Finset.disjoint_left.mp hDisj_mp hu_m hu_p
        · rcases List.mem_map.mp h1_p with ⟨⟨e₁, he₁⟩, _, rfl⟩
          rcases List.mem_map.mp h2_old with ⟨q₂, hq₂, rfl⟩
          obtain ⟨hd1, hs1, he1_eq⟩ :=
            hConeOldOld v_p hold_ne_vp e₁ ((hLep_iff e₁).mp he₁).1 u v hdir₁
          exact hRefuteOldVsCone q₂ hq₂ e₁ ((hLep_iff e₁).mp he₁).1 u v
            (hOldOld_dir hdir₂) hd1 hs1 he1_eq
        · rcases List.mem_map.mp h1_p with ⟨⟨e₁, he₁⟩, _, rfl⟩
          rcases List.mem_map.mp h2_m with ⟨⟨e₂, he₂⟩, _, rfl⟩
          obtain ⟨_, _, he1_eq⟩ :=
            hConeOldOld v_p hold_ne_vp e₁ ((hLep_iff e₁).mp he₁).1 u v hdir₁
          obtain ⟨_, _, he2_eq⟩ :=
            hConeOldOld v_m hold_ne_vm e₂ ((hLem_iff e₂).mp he₂).1 u v hdir₂
          have hu_p : u ∈ V_p := ((hLep_iff e₁).mp he₁).2 (by rw [he1_eq]; simp)
          have hu_m : u ∈ V_m := ((hLem_iff e₂).mp he₂).2 (by rw [he2_eq]; simp)
          exact Finset.disjoint_left.mp hDisj_mp hu_m hu_p
        · rcases List.mem_map.mp h1_p with ⟨⟨e₁, he₁⟩, _, rfl⟩
          rcases List.mem_map.mp h2_p with ⟨⟨e₂, he₂⟩, _, rfl⟩
          obtain ⟨_, _, he1_eq⟩ :=
            hConeOldOld v_p hold_ne_vp e₁ ((hLep_iff e₁).mp he₁).1 u v hdir₁
          obtain ⟨_, _, he2_eq⟩ :=
            hConeOldOld v_p hold_ne_vp e₂ ((hLep_iff e₂).mp he₂).1 u v hdir₂
          have he12 : e₁ = e₂ := he1_eq.trans he2_eq.symm
          subst he12
          exact hP12 rfl
      · have hToVm : ∀ {P : Fin (N + 2) × Fin (N + 2) × Fin (N + 2)},
            P ∈ oriTris_hat → fc1edTriHasDirEdge P (old u) v_m = true →
            ∃ (e : Finset (Fin N)) (he : e ∈ L_em),
              P = coneTri v_m e ((hLem_iff e).mp he).1 ∧
              src e ((hLem_iff e).mp he).1 = u := by
          intro P hP hd
          rcases hMemOriHat3 hP with h_old | h_m | h_p
          · rcases List.mem_map.mp h_old with ⟨q, _, rfl⟩
            rcases of_decide_eq_true hd with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
            · exact absurd h2.symm (hold_ne_vm q.2.1)
            · exact absurd h2.symm (hold_ne_vm q.2.2)
            · exact absurd h2.symm (hold_ne_vm q.1)
          · rcases List.mem_map.mp h_m with ⟨⟨e, he⟩, _, rfl⟩
            refine ⟨e, he, rfl, ?_⟩
            dsimp [coneTri] at hd
            rcases of_decide_eq_true hd with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
            · exact absurd h1 (hold_ne_vm u)
            · exact absurd h2.symm (hold_ne_vm _)
            · exact (hold_inj h1).symm
          · rcases List.mem_map.mp h_p with ⟨⟨e, he⟩, _, rfl⟩
            dsimp [coneTri] at hd
            rcases of_decide_eq_true hd with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
            · exact absurd h1 (hold_ne_vp u)
            · exact absurd h2.symm (hold_ne_vm _)
            · exact absurd h2 hvm_ne_vp
        obtain ⟨e₁, he₁, rfl, hs₁⟩ := hToVm hP₁ hdir₁
        obtain ⟨e₂, he₂, rfl, hs₂⟩ := hToVm hP₂ hdir₂
        have hu_mp : u ∈ V_m ∪ V_p := Finset.mem_union_left V_p
          (((hLem_iff e₁).mp he₁).2 (by rw [← (hPairSpec e₁ ((hLem_iff e₁).mp he₁).1).2.1, hs₁]; simp))
        have he12 : e₁ = e₂ := (hFlowUniq u hu_mp).2
          e₁ ((hLem_iff e₁).mp he₁).1 e₂ ((hLem_iff e₂).mp he₂).1 hs₁ hs₂
        subst he12
        exact hP12 rfl
      · have hToVp : ∀ {P : Fin (N + 2) × Fin (N + 2) × Fin (N + 2)},
            P ∈ oriTris_hat → fc1edTriHasDirEdge P (old u) v_p = true →
            ∃ (e : Finset (Fin N)) (he : e ∈ L_ep),
              P = coneTri v_p e ((hLep_iff e).mp he).1 ∧
              src e ((hLep_iff e).mp he).1 = u := by
          intro P hP hd
          rcases hMemOriHat3 hP with h_old | h_m | h_p
          · rcases List.mem_map.mp h_old with ⟨q, _, rfl⟩
            rcases of_decide_eq_true hd with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
            · exact absurd h2.symm (hold_ne_vp q.2.1)
            · exact absurd h2.symm (hold_ne_vp q.2.2)
            · exact absurd h2.symm (hold_ne_vp q.1)
          · rcases List.mem_map.mp h_m with ⟨⟨e, he⟩, _, rfl⟩
            dsimp [coneTri] at hd
            rcases of_decide_eq_true hd with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
            · exact absurd h1 (hold_ne_vm u)
            · exact absurd h2.symm (hold_ne_vp _)
            · exact absurd h2.symm hvm_ne_vp
          · rcases List.mem_map.mp h_p with ⟨⟨e, he⟩, _, rfl⟩
            refine ⟨e, he, rfl, ?_⟩
            dsimp [coneTri] at hd
            rcases of_decide_eq_true hd with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
            · exact absurd h1 (hold_ne_vp u)
            · exact absurd h2.symm (hold_ne_vp _)
            · exact (hold_inj h1).symm
        obtain ⟨e₁, he₁, rfl, hs₁⟩ := hToVp hP₁ hdir₁
        obtain ⟨e₂, he₂, rfl, hs₂⟩ := hToVp hP₂ hdir₂
        have hu_mp : u ∈ V_m ∪ V_p := Finset.mem_union_right V_m
          (((hLep_iff e₁).mp he₁).2 (by rw [← (hPairSpec e₁ ((hLep_iff e₁).mp he₁).1).2.1, hs₁]; simp))
        have he12 : e₁ = e₂ := (hFlowUniq u hu_mp).2
          e₁ ((hLep_iff e₁).mp he₁).1 e₂ ((hLep_iff e₂).mp he₂).1 hs₁ hs₂
        subst he12
        exact hP12 rfl
    · rcases hFinCases X_v with ⟨v, rfl⟩ | rfl | rfl
      · have hFromVm : ∀ {P : Fin (N + 2) × Fin (N + 2) × Fin (N + 2)},
            P ∈ oriTris_hat → fc1edTriHasDirEdge P v_m (old v) = true →
            ∃ (e : Finset (Fin N)) (he : e ∈ L_em),
              P = coneTri v_m e ((hLem_iff e).mp he).1 ∧
              dst e ((hLem_iff e).mp he).1 = v := by
          intro P hP hd
          rcases hMemOriHat3 hP with h_old | h_m | h_p
          · rcases List.mem_map.mp h_old with ⟨q, _, rfl⟩
            rcases of_decide_eq_true hd with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact absurd h1.symm (hold_ne_vm q.1)
            · exact absurd h1.symm (hold_ne_vm q.2.1)
            · exact absurd h1.symm (hold_ne_vm q.2.2)
          · rcases List.mem_map.mp h_m with ⟨⟨e, he⟩, _, rfl⟩
            refine ⟨e, he, rfl, ?_⟩
            dsimp [coneTri] at hd
            rcases of_decide_eq_true hd with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact (hold_inj h2).symm
            · exact absurd h1.symm (hold_ne_vm _)
            · exact absurd h1.symm (hold_ne_vm _)
          · rcases List.mem_map.mp h_p with ⟨⟨e, he⟩, _, rfl⟩
            dsimp [coneTri] at hd
            rcases of_decide_eq_true hd with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact absurd h1 hvm_ne_vp
            · exact absurd h1.symm (hold_ne_vm _)
            · exact absurd h1.symm (hold_ne_vm _)
        obtain ⟨e₁, he₁, rfl, hd₁⟩ := hFromVm hP₁ hdir₁
        obtain ⟨e₂, he₂, rfl, hd₂⟩ := hFromVm hP₂ hdir₂
        have hv_mp : v ∈ V_m ∪ V_p := Finset.mem_union_left V_p
          (((hLem_iff e₁).mp he₁).2 (by rw [← (hPairSpec e₁ ((hLem_iff e₁).mp he₁).1).2.1, hd₁]; simp))
        have he12 : e₁ = e₂ := (hFlowUniq v hv_mp).1
          e₁ ((hLem_iff e₁).mp he₁).1 e₂ ((hLem_iff e₂).mp he₂).1 hd₁ hd₂
        subst he12
        exact hP12 rfl
      · rcases hMemOriHat3 hP₁ with h_old | h_m | h_p
        · rcases List.mem_map.mp h_old with ⟨q, _, rfl⟩
          rcases of_decide_eq_true hdir₁ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hold_ne_vm q.1 h1.symm
          · exact hold_ne_vm q.2.1 h1.symm
          · exact hold_ne_vm q.2.2 h1.symm
        · rcases List.mem_map.mp h_m with ⟨⟨e, he⟩, _, rfl⟩
          dsimp [coneTri] at hdir₁
          rcases of_decide_eq_true hdir₁ with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hold_ne_vm _ h2.symm
          · exact hold_ne_vm _ h1.symm
          · exact hold_ne_vm _ h1.symm
        · rcases List.mem_map.mp h_p with ⟨⟨e, he⟩, _, rfl⟩
          dsimp [coneTri] at hdir₁
          rcases of_decide_eq_true hdir₁ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hvm_ne_vp h1
          · exact hold_ne_vm _ h1.symm
          · exact hold_ne_vm _ h1.symm
      · rcases hMemOriHat3 hP₁ with h_old | h_m | h_p
        · rcases List.mem_map.mp h_old with ⟨q, _, rfl⟩
          rcases of_decide_eq_true hdir₁ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hold_ne_vm q.1 h1.symm
          · exact hold_ne_vm q.2.1 h1.symm
          · exact hold_ne_vm q.2.2 h1.symm
        · rcases List.mem_map.mp h_m with ⟨⟨e, he⟩, _, rfl⟩
          dsimp [coneTri] at hdir₁
          rcases of_decide_eq_true hdir₁ with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hold_ne_vp _ h2.symm
          · exact hold_ne_vm _ h1.symm
          · exact hold_ne_vm _ h1.symm
        · rcases List.mem_map.mp h_p with ⟨⟨e, he⟩, _, rfl⟩
          dsimp [coneTri] at hdir₁
          rcases of_decide_eq_true hdir₁ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hvm_ne_vp h1
          · exact hold_ne_vm _ h1.symm
          · exact hold_ne_vm _ h1.symm
    · rcases hFinCases X_v with ⟨v, rfl⟩ | rfl | rfl
      · have hFromVp : ∀ {P : Fin (N + 2) × Fin (N + 2) × Fin (N + 2)},
            P ∈ oriTris_hat → fc1edTriHasDirEdge P v_p (old v) = true →
            ∃ (e : Finset (Fin N)) (he : e ∈ L_ep),
              P = coneTri v_p e ((hLep_iff e).mp he).1 ∧
              dst e ((hLep_iff e).mp he).1 = v := by
          intro P hP hd
          rcases hMemOriHat3 hP with h_old | h_m | h_p
          · rcases List.mem_map.mp h_old with ⟨q, _, rfl⟩
            rcases of_decide_eq_true hd with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact absurd h1.symm (hold_ne_vp q.1)
            · exact absurd h1.symm (hold_ne_vp q.2.1)
            · exact absurd h1.symm (hold_ne_vp q.2.2)
          · rcases List.mem_map.mp h_m with ⟨⟨e, he⟩, _, rfl⟩
            dsimp [coneTri] at hd
            rcases of_decide_eq_true hd with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact absurd h1.symm hvm_ne_vp
            · exact absurd h1.symm (hold_ne_vp _)
            · exact absurd h1.symm (hold_ne_vp _)
          · rcases List.mem_map.mp h_p with ⟨⟨e, he⟩, _, rfl⟩
            refine ⟨e, he, rfl, ?_⟩
            dsimp [coneTri] at hd
            rcases of_decide_eq_true hd with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact (hold_inj h2).symm
            · exact absurd h1.symm (hold_ne_vp _)
            · exact absurd h1.symm (hold_ne_vp _)
        obtain ⟨e₁, he₁, rfl, hd₁⟩ := hFromVp hP₁ hdir₁
        obtain ⟨e₂, he₂, rfl, hd₂⟩ := hFromVp hP₂ hdir₂
        have hv_mp : v ∈ V_m ∪ V_p := Finset.mem_union_right V_m
          (((hLep_iff e₁).mp he₁).2 (by rw [← (hPairSpec e₁ ((hLep_iff e₁).mp he₁).1).2.1, hd₁]; simp))
        have he12 : e₁ = e₂ := (hFlowUniq v hv_mp).1
          e₁ ((hLep_iff e₁).mp he₁).1 e₂ ((hLep_iff e₂).mp he₂).1 hd₁ hd₂
        subst he12
        exact hP12 rfl
      · rcases hMemOriHat3 hP₁ with h_old | h_m | h_p
        · rcases List.mem_map.mp h_old with ⟨q, _, rfl⟩
          rcases of_decide_eq_true hdir₁ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hold_ne_vp q.1 h1.symm
          · exact hold_ne_vp q.2.1 h1.symm
          · exact hold_ne_vp q.2.2 h1.symm
        · rcases List.mem_map.mp h_m with ⟨⟨e, he⟩, _, rfl⟩
          dsimp [coneTri] at hdir₁
          rcases of_decide_eq_true hdir₁ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hvm_ne_vp h1.symm
          · exact hold_ne_vp _ h1.symm
          · exact hold_ne_vp _ h1.symm
        · rcases List.mem_map.mp h_p with ⟨⟨e, he⟩, _, rfl⟩
          dsimp [coneTri] at hdir₁
          rcases of_decide_eq_true hdir₁ with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hold_ne_vm _ h2.symm
          · exact hold_ne_vp _ h1.symm
          · exact hold_ne_vp _ h1.symm
      · rcases hMemOriHat3 hP₁ with h_old | h_m | h_p
        · rcases List.mem_map.mp h_old with ⟨q, _, rfl⟩
          rcases of_decide_eq_true hdir₁ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hold_ne_vp q.1 h1.symm
          · exact hold_ne_vp q.2.1 h1.symm
          · exact hold_ne_vp q.2.2 h1.symm
        · rcases List.mem_map.mp h_m with ⟨⟨e, he⟩, _, rfl⟩
          dsimp [coneTri] at hdir₁
          rcases of_decide_eq_true hdir₁ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hvm_ne_vp h1.symm
          · exact hold_ne_vp _ h1.symm
          · exact hold_ne_vp _ h1.symm
        · rcases List.mem_map.mp h_p with ⟨⟨e, he⟩, _, rfl⟩
          dsimp [coneTri] at hdir₁
          rcases of_decide_eq_true hdir₁ with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hold_ne_vp _ h2.symm
          · exact hold_ne_vp _ h1.symm
          · exact hold_ne_vp _ h1.symm

  intro M X c₁ h_M trisX hFC1 hVertsX _hNo4 hBdryEdge hValX hTetSign hTwoSided hMult hVertLk
  obtain ⟨oriTrisX, hMapX, hNoDupX⟩ :=
    hS1 M X c₁ h_M hFC1 hBdryEdge hValX hTetSign hTwoSided hMult
  refine ⟨⟨oriTrisX, hMapX, hNoDupX⟩, ?_⟩
  intro C hC trisC
  have hX_nodup : trisX.Nodup := ((X.powersetCard 3).nodup_toList).filter _
  have hX_card3 : ∀ f ∈ trisX, f.card = 3 := by
    intro f hf
    exact (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf).1)).2
  let R := fc1SurfAdj trisX
  have hR_symm : ∀ {a b : Fin M.n}, R a b → R b a :=
    fun ⟨f, hf, ha, hb⟩ => ⟨f, hf, hb, ha⟩
  have hRTG_symm : ∀ {a b : Fin M.n},
      Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact Relation.ReflTransGen.head (hR_symm hstep) ih
  rcases Finset.mem_image.mp hC with ⟨v₀, hv₀X, hC_eq⟩
  have hMemC : ∀ u : Fin M.n, u ∈ C ↔ u ∈ X ∧ Relation.ReflTransGen R v₀ u := by
    intro u
    rw [← hC_eq]
    simp [fc1CompVerts, R, trisX]
  have hv₀C : v₀ ∈ C := (hMemC v₀).mpr ⟨hv₀X, .refl⟩
  have hC_ne : C.Nonempty := ⟨v₀, hv₀C⟩
  have hC_sub_X : C ⊆ X := fun u hu => ((hMemC u).mp hu).1
  have hTrap : ∀ f ∈ trisX, ∀ u ∈ f, u ∈ C → f ⊆ C := by
    intro f hf u huf huC w hwf
    have hwX : w ∈ X := by
      rw [← hVertsX]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hwf⟩
    exact (hMemC w).mpr ⟨hwX,
      Relation.ReflTransGen.tail ((hMemC u).mp huC).2 ⟨f, hf, huf, hwf⟩⟩
  have hVertsC : surf2Verts M.n trisC = C := by
    ext u
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨f, hfC, huf⟩
      exact (of_decide_eq_true (List.mem_filter.mp hfC).2) huf
    · intro huC
      have huX : u ∈ surf2Verts M.n trisX := hVertsX.symm ▸ hC_sub_X huC
      rcases (Finset.mem_filter.mp huX).2 with ⟨f, hfX, huf⟩
      exact ⟨f, List.mem_filter.mpr ⟨hfX, decide_eq_true (hTrap f hfX u huf huC)⟩, huf⟩
  have htrisC_ne : trisC ≠ [] := by
    intro hnil
    have hv₀_s : v₀ ∈ surf2Verts M.n trisC := hVertsC.symm ▸ hv₀C
    rcases (Finset.mem_filter.mp hv₀_s).2 with ⟨f, hf, _⟩
    rw [hnil] at hf
    exact List.not_mem_nil hf
  have htrisC_nodup : trisC.Nodup := hX_nodup.filter _
  have htrisC_card3 : ∀ f ∈ trisC, f.card = 3 :=
    fun f hf => hX_card3 f (List.mem_filter.mp hf).1
  have hConnC : IsSimpleGraphConn C trisC := by
    refine ⟨hC_ne, fun u huC w hwC => ?_⟩
    have huw : Relation.ReflTransGen R u w :=
      (hRTG_symm ((hMemC u).mp huC).2).trans ((hMemC w).mp hwC).2
    have hLift : ∀ a b : Fin M.n, Relation.ReflTransGen R a b → a ∈ C →
        b ∈ C ∧ Relation.ReflTransGen (fun x y => ∃ f ∈ trisC, x ∈ f ∧ y ∈ f) a b := by
      intro a b hab
      induction hab with
      | refl => intro ha; exact ⟨ha, .refl⟩
      | @tail m b _ hstep ih =>
        intro ha
        obtain ⟨hmC, hwk⟩ := ih ha
        rcases hstep with ⟨f, hfX, hmf, hbf⟩
        have hfC_sub : f ⊆ C := hTrap f hfX m hmf hmC
        have hfC : f ∈ trisC := List.mem_filter.mpr ⟨hfX, decide_eq_true hfC_sub⟩
        exact ⟨hfC_sub hbf, Relation.ReflTransGen.tail hwk ⟨f, hfC, hmf, hbf⟩⟩
    exact (hLift u w huw huC).2
  have hFilterImp : ∀ {α : Type} (l : List α) (p q : α → Bool),
      (∀ x ∈ l, q x = true → p x = true) → (l.filter p).filter q = l.filter q := by
    intro α l p q h
    induction l with
    | nil => rfl
    | cons x xs ih =>
      have ih' := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      by_cases hp : p x = true
      · simp [List.filter, hp, ih']
      · have hq : q x = false :=
          Bool.eq_false_iff.mpr fun hqt => hp (h x List.mem_cons_self hqt)
        simp [List.filter, hp, hq, ih']
  have hFilEdgeC : ∀ (e : Finset (Fin M.n)), (∃ u ∈ e, u ∈ C) →
      trisC.filter (fun f => decide (e ⊆ f)) = trisX.filter (fun f => decide (e ⊆ f)) := by
    rintro e ⟨u₀, hu₀e, hu₀C⟩
    refine hFilterImp trisX _ _ fun f hfX hef => ?_
    exact decide_eq_true (hTrap f hfX u₀ ((of_decide_eq_true hef) hu₀e) hu₀C)
  have hFilVertC : ∀ v ∈ C,
      trisC.filter (fun f => decide (v ∈ f)) = trisX.filter (fun f => decide (v ∈ f)) := by
    intro v hvC
    refine hFilterImp trisX _ _ fun f hfX hvf => ?_
    exact decide_eq_true (hTrap f hfX v (of_decide_eq_true hvf) hvC)
  have hMultC : ∀ e ∈ surf2Edges M.n trisC,
      (trisC.filter (fun f => decide (e ⊆ f))).length = 1 ∨
      (trisC.filter (fun f => decide (e ⊆ f))).length = 2 := by
    intro e he
    obtain ⟨he2, f₀, hf₀C, hef₀⟩ := (Finset.mem_filter.mp he).2
    obtain ⟨u₀, hu₀e⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
    have hu₀C : u₀ ∈ C := (of_decide_eq_true (List.mem_filter.mp hf₀C).2) (hef₀ hu₀e)
    have heX : e ∈ surf2Edges M.n trisX :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2, f₀, (List.mem_filter.mp hf₀C).1, hef₀⟩
    rw [hFilEdgeC e ⟨u₀, hu₀e, hu₀C⟩]
    exact hMult e heX
  have hBdryVertIff : ∀ v ∈ C,
      (∃ e ∈ surf2BdryEdges M.n trisC, v ∈ e) ↔
      (∃ e ∈ surf2BdryEdges M.n trisX, v ∈ e) := by
    intro v hvC
    constructor
    · rintro ⟨e, hebC, hve⟩
      obtain ⟨he_surfC, hlen1⟩ := Finset.mem_filter.mp hebC
      obtain ⟨he2, f₀, hf₀C, hef₀⟩ := (Finset.mem_filter.mp he_surfC).2
      have he_surfX : e ∈ surf2Edges M.n trisX :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2, f₀, (List.mem_filter.mp hf₀C).1, hef₀⟩
      rw [hFilEdgeC e ⟨v, hve, hvC⟩] at hlen1
      exact ⟨e, Finset.mem_filter.mpr ⟨he_surfX, hlen1⟩, hve⟩
    · rintro ⟨e, hebX, hve⟩
      obtain ⟨he_surfX, hlen1⟩ := Finset.mem_filter.mp hebX
      obtain ⟨he2, f₀, hf₀X, hef₀⟩ := (Finset.mem_filter.mp he_surfX).2
      have hf₀C : f₀ ∈ trisC :=
        List.mem_filter.mpr ⟨hf₀X, decide_eq_true (hTrap f₀ hf₀X v (hef₀ hve) hvC)⟩
      have he_surfC : e ∈ surf2Edges M.n trisC :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2, f₀, hf₀C, hef₀⟩
      rw [← hFilEdgeC e ⟨v, hve, hvC⟩] at hlen1
      exact ⟨e, Finset.mem_filter.mpr ⟨he_surfC, hlen1⟩, hve⟩
  have hLkC : ∀ v ∈ C,
      let lkEdges := (trisC.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ((∃ e ∈ surf2BdryEdges M.n trisC, v ∈ e) →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((¬ ∃ e ∈ surf2BdryEdges M.n trisC, v ∈ e) →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro v hvC
    dsimp only
    rw [hFilVertC v hvC, hBdryVertIff v hvC]
    exact hVertLk v (hC_sub_X hvC)
  let oriTrisC : List (Fin M.n × Fin M.n × Fin M.n) :=
    oriTrisX.filter (fun q => decide (({q.1, q.2.1, q.2.2} : Finset (Fin M.n)) ⊆ C))
  have hMapC : oriTrisC.map (fun q => ({q.1, q.2.1, q.2.2} : Finset (Fin M.n))) = trisC := by
    change (oriTrisX.filter ((fun f => decide (f ⊆ C)) ∘
      fun q => ({q.1, q.2.1, q.2.2} : Finset (Fin M.n)))).map _ = trisC
    rw [← List.filter_map, hMapX]
  have hNoDupC : ∀ q₁ ∈ oriTrisC, ∀ q₂ ∈ oriTrisC, q₁ ≠ q₂ →
      ∀ u v : Fin M.n, ¬ (fc1edTriHasDirEdge q₁ u v = true ∧ fc1edTriHasDirEdge q₂ u v = true) :=
    fun q₁ hq₁ q₂ hq₂ hq12 => hNoDupX q₁ (List.mem_filter.mp hq₁).1 q₂ (List.mem_filter.mp hq₂).1 hq12
  refine ⟨?_, ?_⟩
  · intro hEmpty
    have hEdge2C : ∀ e ∈ surf2Edges M.n trisC,
        (trisC.filter (fun f => decide (e ⊆ f))).length = 2 := by
      intro e he
      rcases hMultC e he with h1 | h2
      · exfalso
        have hm : e ∈ surf2BdryEdges M.n trisC := Finset.mem_filter.mpr ⟨he, h1⟩
        rw [hEmpty] at hm
        exact Finset.notMem_empty e hm
      · exact h2
    have hLkClosedC : ∀ v ∈ surf2Verts M.n trisC,
        let lkEdges := (trisC.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
      intro v hv_s
      have hvC : v ∈ C := hVertsC ▸ hv_s
      have hnb : ¬ ∃ e ∈ surf2BdryEdges M.n trisC, v ∈ e := by
        rintro ⟨e, heb, _⟩
        rw [hEmpty] at heb
        exact Finset.notMem_empty e heb
      exact ⟨(hLkC v hvC).1, (hLkC v hvC).2.2 hnb⟩
    exact ⟨hC_ne, ⟨htrisC_ne, htrisC_nodup, htrisC_card3, hEdge2C, hLkClosedC⟩,
      hVertsC, hConnC, oriTrisC, hMapC, hNoDupC⟩
  · intro V_m V_p L_m L_p E_b hVm_ne hVp_ne hDisj_mp hUnion_mp hSub_mp
      hLm_iff hLp_iff hConn_Lm hConn_Lp
    let L_em := L_m.dedup
    let L_ep := L_p.dedup
    have hLem_nodup : L_em.Nodup := List.nodup_dedup L_m
    have hLep_nodup : L_ep.Nodup := List.nodup_dedup L_p
    have hLem_iff : ∀ e : Finset (Fin M.n), e ∈ L_em ↔ (e ∈ E_b ∧ e ⊆ V_m) :=
      fun e => List.mem_dedup.trans (hLm_iff e)
    have hLep_iff : ∀ e : Finset (Fin M.n), e ∈ L_ep ↔ (e ∈ E_b ∧ e ⊆ V_p) :=
      fun e => List.mem_dedup.trans (hLp_iff e)
    have hDedupConn : ∀ (V : Finset (Fin M.n)) (L : List (Finset (Fin M.n))),
        IsSimpleGraphConn V L → IsSimpleGraphConn V L.dedup := by
      intro V L ⟨hV_ne, hWalk⟩
      refine ⟨hV_ne, fun a ha b hb => ?_⟩
      have hw := hWalk a ha b hb
      clear ha hb
      induction hw with
      | refl => exact .refl
      | tail _ hstep ih =>
        rcases hstep with ⟨c, hc, hx, hy⟩
        exact Relation.ReflTransGen.tail ih ⟨c, List.mem_dedup.mpr hc, hx, hy⟩
    have hConn_m : IsSimpleGraphConn V_m L_em := hDedupConn V_m L_m hConn_Lm
    have hConn_p : IsSimpleGraphConn V_p L_ep := hDedupConn V_p L_p hConn_Lp
    let old : Fin M.n → Fin (M.n + 2) := Fin.castAdd 2
    let v_m : Fin (M.n + 2) := ⟨M.n, by omega⟩
    let v_p : Fin (M.n + 2) := ⟨M.n + 1, by omega⟩
    let C_hat : Finset (Fin (M.n + 2)) := C.image old ∪ {v_m, v_p}
    let tris_hat : List (Finset (Fin (M.n + 2))) :=
      trisC.map (fun f => f.image old) ++
      L_em.map (fun e => insert v_m (e.image old)) ++
      L_ep.map (fun e => insert v_p (e.image old))
    obtain ⟨hChat_ne, hClosed_hat, hVerts_hat, hConn_hat, hChi_hat⟩ :=
      hS2 M.n C V_m V_p trisC L_em L_ep
        hC_ne htrisC_ne htrisC_nodup htrisC_card3 hVertsC hConnC hMultC hLkC
        hVm_ne hVp_ne hDisj_mp hUnion_mp hSub_mp hLem_nodup hLep_nodup
        hLem_iff hLep_iff hConn_m hConn_p
    obtain ⟨oriTris_hat, hMap_hat, hNoDup_hat⟩ :=
      hS3 M.n C V_m V_p trisC L_em L_ep oriTrisC
        htrisC_nodup htrisC_card3 hVertsC hMultC
        (fun v hvC hex => ((hLkC v hvC).2.1 hex).1)
        hMapC hNoDupC hDisj_mp hUnion_mp hLem_iff hLep_iff
    exact ⟨C_hat, tris_hat,
      ⟨hChat_ne, hClosed_hat, hVerts_hat, hConn_hat, oriTris_hat, hMap_hat, hNoDup_hat⟩,
      hChi_hat⟩

