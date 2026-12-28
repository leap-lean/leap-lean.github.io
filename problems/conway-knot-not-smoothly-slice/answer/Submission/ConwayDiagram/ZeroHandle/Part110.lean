import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part04
import Submission.ConwayDiagram.ZeroHandle.Part109

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2sh_sd1_links_and_zero_bdry_chords : ((∀ (n m : ℕ) (tris : List (Finset (Fin n))) (g : Fin n → Fin m),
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
              ∃ e ∈ surf2BdryEdges n tris, e' = e.image g)) ∧
      (∀ (m : ℕ) (p_a p_b : Fin m) (C : List (Finset (Fin m))),
        p_a ≠ p_b →
        C ≠ [] →
        C.Nodup →
        (∀ s ∈ C, s.card = 2 ∧ p_a ∉ s ∧ p_b ∉ s) →
        let V_C := Finset.univ.filter (fun u : Fin m => ∃ s ∈ C, u ∈ s)
        let tris_susp := C.flatMap (fun s => [insert p_a s, insert p_b s])
        IsSimpleGraphConn V_C C →
        (∀ u ∈ V_C, (C.filter (fun s => decide (u ∈ s))).length = 2) →
        IsClosedCombSurf2 m tris_susp ∧
        IsSimpleGraphConn (surf2Verts m tris_susp) tris_susp ∧
        ((surf2Verts m tris_susp).card : ℤ) - ((surf2Edges m tris_susp).card : ℤ) +
          (tris_susp.length : ℤ) = 2)) →
    (∀ (N m : ℕ) (tris : List (Finset (Fin N))) (bOf : Finset (Fin N) → Fin m)
        (tris_sd : List (Finset (Fin m))),
      tris.Nodup →
      (∀ f ∈ tris, f.card = 3) →
      Set.InjOn bOf {s : Finset (Fin N) | s.Nonempty ∧ ∃ f ∈ tris, s ⊆ f} →
      tris_sd.Nodup →
      (∀ F : Finset (Fin m),
        F ∈ tris_sd ↔
          ∃ f ∈ tris, ∃ x₀ x₁ x₂ : Fin N,
            x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₁ ≠ x₂ ∧
            f = {x₀, x₁, x₂} ∧
            F = {bOf {x₀}, bOf {x₀, x₁}, bOf f}) →
      ((IsClosedCombSurf2 N tris ∧
        IsSimpleGraphConn (surf2Verts N tris) tris ∧
        ((surf2Verts N tris).card : ℤ) - ((surf2Edges N tris).card : ℤ) + (tris.length : ℤ) = 2) →
        IsClosedCombSurf2 m tris_sd ∧
        IsSimpleGraphConn (surf2Verts m tris_sd) tris_sd ∧
        ((surf2Verts m tris_sd).card : ℤ) - ((surf2Edges m tris_sd).card : ℤ) +
          (tris_sd.length : ℤ) = 2) ∧
      (IsCombDisk2 N tris →
        IsCombDisk2 m tris_sd ∧
        ∀ E' : Finset (Fin m),
          E' ∈ surf2BdryEdges m tris_sd ↔
            ∃ e ∈ surf2BdryEdges N tris, ∃ v ∈ e, E' = {bOf {v}, bOf e})) →
    ((∀ (m : ℕ) (tris₁ tris₂ : List (Finset (Fin m))),
        tris₁.Perm tris₂ →
        (((IsClosedCombSurf2 m tris₁ ∧
            IsSimpleGraphConn (surf2Verts m tris₁) tris₁ ∧
            ((surf2Verts m tris₁).card : ℤ) - ((surf2Edges m tris₁).card : ℤ) +
              (tris₁.length : ℤ) = 2) →
            IsClosedCombSurf2 m tris₂ ∧
            IsSimpleGraphConn (surf2Verts m tris₂) tris₂ ∧
            ((surf2Verts m tris₂).card : ℤ) - ((surf2Edges m tris₂).card : ℤ) +
              (tris₂.length : ℤ) = 2) ∧
          (IsCombDisk2 m tris₁ → IsCombDisk2 m tris₂))) ∧
      (let tris_tet4 : List (Finset (Fin 4)) := [{1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}]
       IsClosedCombSurf2 4 tris_tet4 ∧
       IsSimpleGraphConn (surf2Verts 4 tris_tet4) tris_tet4 ∧
       ((surf2Verts 4 tris_tet4).card : ℤ) - ((surf2Edges 4 tris_tet4).card : ℤ) +
         (tris_tet4.length : ℤ) = 2) ∧
      (∀ (m : ℕ) (p_a : Fin m) (C : List (Finset (Fin m))),
        C ≠ [] →
        C.Nodup →
        (∀ s ∈ C, s.card = 2 ∧ p_a ∉ s) →
        let V_C := Finset.univ.filter (fun u : Fin m => ∃ s ∈ C, u ∈ s)
        let tris_cone := C.map (fun s => insert p_a s)
        IsSimpleGraphConn V_C C →
        (∀ u ∈ V_C, (C.filter (fun s => decide (u ∈ s))).length = 2) →
        IsCombDisk2 m tris_cone) ∧
      (∀ (m : ℕ) (p_a p_b : Fin m) (P : List (Finset (Fin m))),
        p_a ≠ p_b →
        P ≠ [] →
        P.Nodup →
        (∀ s ∈ P, s.card = 2 ∧ p_a ∉ s ∧ p_b ∉ s) →
        let V_P := Finset.univ.filter (fun u : Fin m => ∃ s ∈ P, u ∈ s)
        let tris_susp := P.flatMap (fun s => [insert p_a s, insert p_b s])
        IsSimpleGraphConn V_P P →
        (V_P.filter (fun u => (P.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 →
        (∀ u ∈ V_P,
          (P.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (P.filter (fun s => decide (u ∈ s))).length = 2) →
        IsCombDisk2 m tris_susp)) →
    ∀ (K K_sd : ZHCombMan3) (sOf : Fin K_sd.n → Finset (Fin K.n)),
      IsFC1CombMan3 K →
      (K_sd.tets.map zhTetFinset).Nodup →
      (∀ t_sd ∈ K_sd.tets, (zhTetFinset t_sd).card = 4) →
      Function.Injective sOf →
      (∀ u : Fin K_sd.n, (sOf u).Nonempty ∧ ∃ t ∈ K.tets, sOf u ⊆ zhTetFinset t) →
      (∀ s : Finset (Fin K.n),
        s.Nonempty → (∃ t ∈ K.tets, s ⊆ zhTetFinset t) → ∃ u : Fin K_sd.n, sOf u = s) →
      (∀ S : Finset (Fin K_sd.n),
        (∃ t_sd ∈ K_sd.tets, S ⊆ zhTetFinset t_sd) ↔
          (∃ t ∈ K.tets,
            (∀ u ∈ S, sOf u ⊆ zhTetFinset t) ∧
            (∀ u ∈ S, ∀ v ∈ S, sOf u ⊆ sOf v ∨ sOf v ⊆ sOf u))) →
      (∀ F_sd : Finset (Fin K_sd.n),
        K_sd.isBdryFace F_sd ↔
          ∃ f_b : Finset (Fin K.n), K.isBdryFace f_b ∧
            ∃ x₀ x₁ : Fin K.n, x₀ ∈ f_b ∧ x₁ ∈ f_b ∧ x₀ ≠ x₁ ∧
              F_sd.image sOf = {{x₀}, {x₀, x₁}, f_b}) →
      ∀ u : Fin K_sd.n,
        let lkTris := (K_sd.tets.filter (fun t_sd => decide (u ∈ zhTetFinset t_sd))).map
          (fun t_sd => zhTetFinset t_sd \ {u})
        ((∀ F_b : Finset (Fin K_sd.n), K_sd.isBdryFace F_b → u ∉ F_b) →
          IsClosedCombSurf2 K_sd.n lkTris ∧
          IsSimpleGraphConn (surf2Verts K_sd.n lkTris) lkTris ∧
          ((surf2Verts K_sd.n lkTris).card : ℤ) - ((surf2Edges K_sd.n lkTris).card : ℤ) +
            (lkTris.length : ℤ) = 2) ∧
        ((∃ F_b : Finset (Fin K_sd.n), K_sd.isBdryFace F_b ∧ u ∈ F_b) →
          IsCombDisk2 K_sd.n lkTris ∧
          (∀ e : Finset (Fin K_sd.n),
            e ∈ surf2BdryEdges K_sd.n lkTris ↔
              (e.card = 2 ∧ u ∉ e ∧ K_sd.isBdryFace (insert u e))) ∧
          K_sd.closedStar u ∩ K_sd.bdryCarrier =
            {w : Fin K_sd.n → ℝ | ∃ F_b : Finset (Fin K_sd.n),
              K_sd.isBdryFace F_b ∧ u ∈ F_b ∧ w ∈ zhSimplexCarrier K_sd.n F_b}) :=
by
  rintro ⟨hRelabel, hCycleSusp⟩ hSurfSd1 ⟨hPermSurf, hTet4, hConeDisk, hPathSuspDisk⟩
    K K_sd sOf hFC1 hNodup_sd hCard4_sd hInj_sOf hu_props hSurj_sOf hChain hBdry_iff

  
  have hRTGSymm : ∀ {α : Type} {R : α → α → Prop},
      (∀ a b, R a b → R b a) → ∀ {x y : α},
        Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := by
    clear * -
    intro α R hsym x y hxy
    induction hxy using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head a b hstep _ ih => exact ih.tail (hsym a b hstep)

  
  have hPerm3_3 : ∀ {α : Type} [DecidableEq α] (a b c : α),
      ({a, b, c} : Finset α) = insert c {a, b} := by
    clear * -; intro α _ a b c; ext z; simp; tauto
  have hPerm3_bac : ∀ {α : Type} [DecidableEq α] (a b c : α),
      ({a, b, c} : Finset α) = {b, a, c} := by
    clear * -; intro α _ a b c; ext z; simp; tauto
  have hPerm3_bca : ∀ {α : Type} [DecidableEq α] (a b c : α),
      ({a, b, c} : Finset α) = {b, c, a} := by
    clear * -; intro α _ a b c; ext z; simp; tauto
  have hPerm3_cba : ∀ {α : Type} [DecidableEq α] (a b c : α),
      ({a, b, c} : Finset α) = {c, b, a} := by
    clear * -; intro α _ a b c; ext z; simp; tauto
  have hPerm3_cab : ∀ {α : Type} [DecidableEq α] (a b c : α),
      ({a, b, c} : Finset α) = {c, a, b} := by
    clear * -; intro α _ a b c; ext z; simp; tauto
  have hPerm3_acb : ∀ {α : Type} [DecidableEq α] (a b c : α),
      ({a, b, c} : Finset α) = {a, c, b} := by
    clear * -; intro α _ a b c; ext z; simp; tauto
  have hIns3_ba : ∀ {α : Type} [DecidableEq α] (a b w : α),
      ({b, a, w} : Finset α) = insert w {a, b} := by
    clear * -; intro α _ a b w; ext z; simp; tauto
  have hPerm4_2 : ∀ {α : Type} [DecidableEq α] (a b c d : α),
      ({a, b, c, d} : Finset α) = insert b {a, c, d} := by
    clear * -; intro α _ a b c d; ext z; simp; tauto
  have hPerm4_3 : ∀ {α : Type} [DecidableEq α] (a b c d : α),
      ({a, b, c, d} : Finset α) = insert c {a, b, d} := by
    clear * -; intro α _ a b c d; ext z; simp; tauto
  have hPerm4_4 : ∀ {α : Type} [DecidableEq α] (a b c d : α),
      ({a, b, c, d} : Finset α) = insert d {a, b, c} := by
    clear * -; intro α _ a b c d; ext z; simp; tauto
  have hFlip4 : ∀ {α : Type} [DecidableEq α] (a b c d : α),
      ({d, c, b, a} : Finset α) = {a, b, c, d} := by
    clear * -; intro α _ a b c d; ext z; simp; tauto
  have hUn1_2 : ∀ {α : Type} [DecidableEq α] (a b c : α),
      ({c} : Finset α) ∪ {a, b} = {a, b, c} := by
    clear * -; intro α _ a b c; ext z; simp; tauto
  have hUn1_3 : ∀ {α : Type} [DecidableEq α] (a b c d : α),
      ({d} : Finset α) ∪ {a, b, c} = {a, b, c, d} := by
    clear * -; intro α _ a b c d; ext z; simp; tauto
  have hUn2_2a : ∀ {α : Type} [DecidableEq α] (a b w x₃ : α),
      ({w, x₃} : Finset α) ∪ {a, b} = {a, b, w, x₃} := by
    clear * -; intro α _ a b w x₃; ext z; simp; tauto
  have hUn2_2b : ∀ {α : Type} [DecidableEq α] (a b w x₃ : α),
      ({w, x₃} : Finset α) ∪ {a, b} = {b, a, w, x₃} := by
    clear * -; intro α _ a b w x₃; ext z; simp; tauto
  have hSdiffPair : ∀ {α : Type} [DecidableEq α] (T : Finset α) (a b : α),
      (T \ {a}) \ {b} = T \ {a, b} := by
    clear * -; intro α _ T a b; ext z; simp; tauto
  have hSub2_3ab : ∀ {α : Type} [DecidableEq α] (a b c : α),
      ({a, b} : Finset α) ⊆ {a, b, c} := by
    clear * -; intro α _ a b c z hz; simp at hz ⊢; tauto
  have hSub2_3bc : ∀ {α : Type} [DecidableEq α] (a b c : α),
      ({b, c} : Finset α) ⊆ {a, b, c} := by
    clear * -; intro α _ a b c z hz; simp at hz ⊢; tauto
  have hSub2_3ca : ∀ {α : Type} [DecidableEq α] (a b c : α),
      ({c, a} : Finset α) ⊆ {a, b, c} := by
    clear * -; intro α _ a b c z hz; simp at hz ⊢; tauto
  have hSub2_4 : ∀ {α : Type} [DecidableEq α] (a b c d : α),
      ({a, b} : Finset α) ⊆ {a, b, c, d} := by
    clear * -; intro α _ a b c d z hz; simp at hz ⊢; tauto
  have hSub3_4 : ∀ {α : Type} [DecidableEq α] (a b c d : α),
      ({a, b, c} : Finset α) ⊆ {a, b, c, d} := by
    clear * -; intro α _ a b c d z hz; simp at hz ⊢; tauto
  have hChain4 : ∀ {α : Type} [DecidableEq α] (x₀ x₁ x₂ x₃ : α) (A B : Finset α),
      (A = {x₀} ∨ A = {x₀, x₁} ∨ A = {x₀, x₁, x₂} ∨ A = {x₀, x₁, x₂, x₃}) →
      (B = {x₀} ∨ B = {x₀, x₁} ∨ B = {x₀, x₁, x₂} ∨ B = {x₀, x₁, x₂, x₃}) →
      A ⊆ B ∨ B ⊆ A := by
    clear * -
    intro α _ x₀ x₁ x₂ x₃ A B hA hB
    rcases hA with rfl | rfl | rfl | rfl <;>
      rcases hB with rfl | rfl | rfl | rfl <;>
      first
        | (left; intro z hz; simp at hz ⊢; tauto)
        | (right; intro z hz; simp at hz ⊢; tauto)
  have hErase4 : ∀ {α : Type} [DecidableEq α] (u : α) (F : Finset α) (a b c : α),
      u ∉ F → u ∉ ({a, b, c} : Finset α) → insert u F = insert u ({a, b, c} : Finset α) →
      F = {a, b, c} := by
    clear * -
    intro α _ u F a b c huF huabc hEq
    calc F = (insert u F).erase u := (Finset.erase_insert huF).symm
      _ = (insert u ({a, b, c} : Finset α)).erase u := congrArg (fun S => Finset.erase S u) hEq
      _ = {a, b, c} := Finset.erase_insert huabc

  
  have hGraphSub1D : ∀ (N m : ℕ) (E : List (Finset (Fin N)))
      (vMap : Fin N → Fin m) (eMap : Finset (Fin N) → Fin m),
      E ≠ [] →
      E.Nodup →
      (∀ s ∈ E, s.card = 2) →
      let V := Finset.univ.filter (fun w : Fin N => ∃ s ∈ E, w ∈ s)
      Set.InjOn vMap (V : Set (Fin N)) →
      Set.InjOn eMap {s : Finset (Fin N) | s ∈ E} →
      (∀ w ∈ V, ∀ s ∈ E, vMap w ≠ eMap s) →
      IsSimpleGraphConn V E →
      let E_sd := E.flatMap (fun s =>
        ((List.finRange N).filter (fun w => decide (w ∈ s))).map
          (fun w => ({vMap w, eMap s} : Finset (Fin m))))
      let V_sd := Finset.univ.filter (fun q : Fin m => ∃ E' ∈ E_sd, q ∈ E')
      E_sd ≠ [] ∧
      E_sd.Nodup ∧
      (∀ E' ∈ E_sd, E'.card = 2 ∧ ∀ q ∈ E', (∃ w ∈ V, q = vMap w) ∨ (∃ s ∈ E, q = eMap s)) ∧
      IsSimpleGraphConn V_sd E_sd ∧
      ((∀ w ∈ V, (E.filter (fun s => decide (w ∈ s))).length = 2) →
        ∀ q ∈ V_sd, (E_sd.filter (fun E' => decide (q ∈ E'))).length = 2) ∧
      (((V.filter (fun w => (E.filter (fun s => decide (w ∈ s))).length = 1)).card = 2 ∧
        ∀ w ∈ V, (E.filter (fun s => decide (w ∈ s))).length = 1 ∨
          (E.filter (fun s => decide (w ∈ s))).length = 2) →
        (V_sd.filter (fun q => (E_sd.filter (fun E' => decide (q ∈ E'))).length = 1)).card = 2 ∧
        ∀ q ∈ V_sd, (E_sd.filter (fun E' => decide (q ∈ E'))).length = 1 ∨
          (E_sd.filter (fun E' => decide (q ∈ E'))).length = 2) := by
    clear * - hRTGSymm
    intro N m E vMap eMap hE_ne hE_nd hE_card V hv_inj he_inj hve_disj hConn E_sd V_sd
    have hMemV : ∀ {w : Fin N} {s : Finset (Fin N)}, s ∈ E → w ∈ s → w ∈ V :=
      fun {w} {s} hs hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, s, hs, hw⟩
    have hMemEsd : ∀ E' : Finset (Fin m),
        E' ∈ E_sd ↔ ∃ s ∈ E, ∃ w ∈ s, E' = {vMap w, eMap s} := by
      intro E'
      simp only [E_sd, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
        true_and, decide_eq_true_eq]
      exact ⟨fun ⟨s, hs, w, hw, hEq⟩ => ⟨s, hs, w, hw, hEq.symm⟩,
             fun ⟨s, hs, w, hw, hEq⟩ => ⟨s, hs, w, hw, hEq.symm⟩⟩
    have hPairRec : ∀ {s₁ s₂ : Finset (Fin N)} {w₁ w₂ : Fin N},
        s₁ ∈ E → w₁ ∈ s₁ → s₂ ∈ E → w₂ ∈ s₂ →
        ({vMap w₁, eMap s₁} : Finset (Fin m)) = {vMap w₂, eMap s₂} →
        s₁ = s₂ ∧ w₁ = w₂ := by
      intro s₁ s₂ w₁ w₂ hs₁ hw₁ hs₂ hw₂ hEq
      have hw₁V : w₁ ∈ V := hMemV hs₁ hw₁
      have hw₂V : w₂ ∈ V := hMemV hs₂ hw₂
      have he_mem : eMap s₁ ∈ ({vMap w₂, eMap s₂} : Finset (Fin m)) := by rw [← hEq]; simp
      have hv_mem : vMap w₁ ∈ ({vMap w₂, eMap s₂} : Finset (Fin m)) := by rw [← hEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at he_mem hv_mem
      have hs_eq : s₁ = s₂ := by
        rcases he_mem with hbad | heq
        · exact absurd hbad.symm (hve_disj w₂ hw₂V s₁ hs₁)
        · exact he_inj hs₁ hs₂ heq
      have hw_eq : w₁ = w₂ := by
        rcases hv_mem with hvq | hbad
        · exact hv_inj hw₁V hw₂V hvq
        · exact absurd hbad (hve_disj w₁ hw₁V s₂ hs₂)
      exact ⟨hs_eq, hw_eq⟩
    have hEsd_ne : E_sd ≠ [] := by
      obtain ⟨s₀, hs₀⟩ := List.exists_mem_of_ne_nil E hE_ne
      obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by rw [hE_card s₀ hs₀]; decide : 0 < s₀.card)
      intro hNil
      have hMem : ({vMap w₀, eMap s₀} : Finset (Fin m)) ∈ E_sd :=
        (hMemEsd _).mpr ⟨s₀, hs₀, w₀, hw₀, rfl⟩
      rw [hNil] at hMem
      exact List.not_mem_nil hMem
    have hEsd_nd : E_sd.Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro s hs
        refine ((List.nodup_finRange N).filter _).map_on ?_
        intro w₁ hw₁ w₂ hw₂ hEq
        have hw₁s : w₁ ∈ s := of_decide_eq_true (List.mem_filter.mp hw₁).2
        have hw₂s : w₂ ∈ s := of_decide_eq_true (List.mem_filter.mp hw₂).2
        exact (hPairRec hs hw₁s hs hw₂s hEq).2
      · refine hE_nd.pairwise_of_forall_ne fun s₁ hs₁ s₂ hs₂ hne E' h1 h2 => ?_
        simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] at h1 h2
        obtain ⟨w₁, hw₁, rfl⟩ := h1
        obtain ⟨w₂, hw₂, hEq⟩ := h2
        exact hne (hPairRec hs₂ hw₂ hs₁ hw₁ hEq).1.symm
    have hEsd_props : ∀ E' ∈ E_sd,
        E'.card = 2 ∧ ∀ q ∈ E', (∃ w ∈ V, q = vMap w) ∨ (∃ s ∈ E, q = eMap s) := by
      intro E' hE'
      obtain ⟨s, hs, w, hw, rfl⟩ := (hMemEsd E').mp hE'
      have hwV : w ∈ V := hMemV hs hw
      refine ⟨Finset.card_pair (hve_disj w hwV s hs), ?_⟩
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact Or.inl ⟨w, hwV, rfl⟩
      · exact Or.inr ⟨s, hs, rfl⟩
    have hMemVsd : ∀ q : Fin m,
        q ∈ V_sd ↔ (∃ w ∈ V, q = vMap w) ∨ (∃ s ∈ E, q = eMap s) := by
      intro q
      simp only [V_sd, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨E', hE', hq⟩
        exact (hEsd_props E' hE').2 q hq
      · rintro (⟨w, hwV, rfl⟩ | ⟨s, hs, rfl⟩)
        · obtain ⟨_, s, hs, hw⟩ := Finset.mem_filter.mp hwV
          exact ⟨{vMap w, eMap s}, (hMemEsd _).mpr ⟨s, hs, w, hw, rfl⟩, by simp⟩
        · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [hE_card s hs]; decide : 0 < s.card)
          exact ⟨{vMap w, eMap s}, (hMemEsd _).mpr ⟨s, hs, w, hw, rfl⟩, by simp⟩
    have hDegMid : ∀ s₀ ∈ E,
        (E_sd.filter (fun E' => decide (eMap s₀ ∈ E'))).length = 2 := by
      intro s₀ hs₀
      rw [← List.toFinset_card_of_nodup (hEsd_nd.filter _)]
      have hEqSet : (E_sd.filter (fun E' => decide (eMap s₀ ∈ E'))).toFinset =
          s₀.image (fun w => ({vMap w, eMap s₀} : Finset (Fin m))) := by
        ext E'
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_image,
          hMemEsd]
        constructor
        · rintro ⟨⟨s, hs, w, hw, rfl⟩, hmem⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with hbad | heq
          · exact absurd hbad.symm (hve_disj w (hMemV hs hw) s₀ hs₀)
          · have hs_eq : s = s₀ := he_inj hs hs₀ heq.symm
            subst hs_eq
            exact ⟨w, hw, rfl⟩
        · rintro ⟨w, hw, rfl⟩
          exact ⟨⟨s₀, hs₀, w, hw, rfl⟩, by simp⟩
      rw [hEqSet, Finset.card_image_of_injOn]
      · exact hE_card s₀ hs₀
      · intro w₁ hw₁ w₂ hw₂ hEq
        exact (hPairRec hs₀ hw₁ hs₀ hw₂ hEq).2
    have hDegVert : ∀ w₀ ∈ V,
        (E_sd.filter (fun E' => decide (vMap w₀ ∈ E'))).length =
        (E.filter (fun s => decide (w₀ ∈ s))).length := by
      intro w₀ hw₀
      rw [← List.toFinset_card_of_nodup (hEsd_nd.filter _),
          ← List.toFinset_card_of_nodup (hE_nd.filter _)]
      have hEqSet : (E_sd.filter (fun E' => decide (vMap w₀ ∈ E'))).toFinset =
          ((E.filter (fun s => decide (w₀ ∈ s))).toFinset).image
            (fun s => ({vMap w₀, eMap s} : Finset (Fin m))) := by
        ext E'
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_image,
          hMemEsd]
        constructor
        · rintro ⟨⟨s, hs, w, hw, rfl⟩, hmem⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with hvq | hbad
          · have hw_eq : w = w₀ := hv_inj (hMemV hs hw) hw₀ hvq.symm
            subst hw_eq
            exact ⟨s, ⟨hs, hw⟩, rfl⟩
          · exact absurd hbad (hve_disj w₀ hw₀ s hs)
        · rintro ⟨s, ⟨hs, hw⟩, rfl⟩
          exact ⟨⟨s, hs, w₀, hw, rfl⟩, by simp⟩
      rw [hEqSet, Finset.card_image_of_injOn]
      intro s₁ hs₁ s₂ hs₂ hEq
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hs₁ hs₂
      exact (hPairRec hs₁.1 hs₁.2 hs₂.1 hs₂.2 hEq).1
    have hConn_Esd : IsSimpleGraphConn V_sd E_sd := by
      let R_sd : Fin m → Fin m → Prop := fun a b => ∃ E' ∈ E_sd, a ∈ E' ∧ b ∈ E'
      have hWalkLift : ∀ {w₁ w₂ : Fin N},
          Relation.ReflTransGen (fun a b => ∃ s ∈ E, a ∈ s ∧ b ∈ s) w₁ w₂ →
          Relation.ReflTransGen R_sd (vMap w₁) (vMap w₂) := by
        intro w₁ w₂ hW
        induction hW using Relation.ReflTransGen.head_induction_on with
        | refl => exact Relation.ReflTransGen.refl
        | @head a b hstep _ ih =>
          obtain ⟨s, hs, ha, hb⟩ := hstep
          have h1 : R_sd (vMap a) (eMap s) :=
            ⟨{vMap a, eMap s}, (hMemEsd _).mpr ⟨s, hs, a, ha, rfl⟩, by simp, by simp⟩
          have h2 : R_sd (eMap s) (vMap b) :=
            ⟨{vMap b, eMap s}, (hMemEsd _).mpr ⟨s, hs, b, hb, rfl⟩, by simp, by simp⟩
          exact (Relation.ReflTransGen.single h1).trans
            ((Relation.ReflTransGen.single h2).trans ih)
      have hToV : ∀ q ∈ V_sd, ∃ w ∈ V, Relation.ReflTransGen R_sd q (vMap w) := by
        intro q hq
        rcases (hMemVsd q).mp hq with ⟨w, hw, rfl⟩ | ⟨s, hs, rfl⟩
        · exact ⟨w, hw, Relation.ReflTransGen.refl⟩
        · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [hE_card s hs]; decide : 0 < s.card)
          refine ⟨w, hMemV hs hw, Relation.ReflTransGen.single ?_⟩
          exact ⟨{vMap w, eMap s}, (hMemEsd _).mpr ⟨s, hs, w, hw, rfl⟩, by simp, by simp⟩
      obtain ⟨w₀, hw₀⟩ := hConn.1
      refine ⟨⟨vMap w₀, (hMemVsd _).mpr (Or.inl ⟨w₀, hw₀, rfl⟩)⟩, ?_⟩
      intro q₁ hq₁ q₂ hq₂
      obtain ⟨w₁, hw₁, hq₁_w₁⟩ := hToV q₁ hq₁
      obtain ⟨w₂, hw₂, hq₂_w₂⟩ := hToV q₂ hq₂
      have hSym2 : Relation.ReflTransGen R_sd (vMap w₂) q₂ :=
        hRTGSymm (fun _ _ ⟨E', hE', ha, hb⟩ => ⟨E', hE', hb, ha⟩) hq₂_w₂
      exact hq₁_w₁.trans ((hWalkLift (hConn.2 w₁ hw₁ w₂ hw₂)).trans hSym2)
    refine ⟨hEsd_ne, hEsd_nd, hEsd_props, hConn_Esd, ?_, ?_⟩
    · intro hAll2 q hq
      rcases (hMemVsd q).mp hq with ⟨w, hw, rfl⟩ | ⟨s, hs, rfl⟩
      · rw [hDegVert w hw]; exact hAll2 w hw
      · exact hDegMid s hs
    · rintro ⟨hCard1, hDeg12⟩
      refine ⟨?_, ?_⟩
      · have hFilterEq :
            V_sd.filter (fun q => (E_sd.filter (fun E' => decide (q ∈ E'))).length = 1) =
            (V.filter (fun w => (E.filter (fun s => decide (w ∈ s))).length = 1)).image vMap := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨hq, hdeg1⟩
            rcases (hMemVsd q).mp hq with ⟨w, hw, rfl⟩ | ⟨s, hs, rfl⟩
            · rw [hDegVert w hw] at hdeg1
              exact ⟨w, ⟨hw, hdeg1⟩, rfl⟩
            · rw [hDegMid s hs] at hdeg1
              omega
          · rintro ⟨w, ⟨hw, hdeg1⟩, rfl⟩
            refine ⟨(hMemVsd _).mpr (Or.inl ⟨w, hw, rfl⟩), ?_⟩
            rw [hDegVert w hw]
            exact hdeg1
        rw [hFilterEq, Finset.card_image_of_injOn, hCard1]
        exact hv_inj.mono (Finset.filter_subset _ V)
      · intro q hq
        rcases (hMemVsd q).mp hq with ⟨w, hw, rfl⟩ | ⟨s, hs, rfl⟩
        · rw [hDegVert w hw]; exact hDeg12 w hw
        · right; exact hDegMid s hs

  
  have hHex6 : ∀ (m : ℕ) (g : Fin 6 → Fin m),
      Function.Injective g →
      let C_hex := ([({0, 1} : Finset (Fin 6)), {1, 2}, {2, 3}, {3, 4}, {4, 5}, {5, 0}]).map
        (fun s => s.image g)
      let V_hex := Finset.univ.filter (fun q : Fin m => ∃ s ∈ C_hex, q ∈ s)
      C_hex ≠ [] ∧
      C_hex.Nodup ∧
      (∀ s ∈ C_hex, s.card = 2 ∧ ∀ q ∈ s, ∃ i : Fin 6, q = g i) ∧
      IsSimpleGraphConn V_hex C_hex ∧
      (∀ q ∈ V_hex, (C_hex.filter (fun s => decide (q ∈ s))).length = 2) := by
    clear * - hRTGSymm
    intro m g hg C_hex V_hex
    let C₀ : List (Finset (Fin 6)) := [{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}, {5, 0}]
    have hC₀_nd : C₀.Nodup := by decide
    have hC₀_card : ∀ s₀ ∈ C₀, s₀.card = 2 := by decide
    have hC₀_deg : ∀ i : Fin 6, (C₀.filter (fun s₀ => decide (i ∈ s₀))).length = 2 := by decide
    have hC₀_vert : ∀ i : Fin 6, ∃ s₀ ∈ C₀, i ∈ s₀ := by decide
    let R₀ : Fin 6 → Fin 6 → Prop := fun a b => ∃ s₀ ∈ C₀, a ∈ s₀ ∧ b ∈ s₀
    have hR₀_from0 : ∀ i : Fin 6, Relation.ReflTransGen R₀ 0 i := by
      have h01 : Relation.ReflTransGen R₀ 0 1 :=
        Relation.ReflTransGen.single ⟨{0, 1}, by decide, by decide, by decide⟩
      have h02 : Relation.ReflTransGen R₀ 0 2 :=
        h01.tail ⟨{1, 2}, by decide, by decide, by decide⟩
      have h03 : Relation.ReflTransGen R₀ 0 3 :=
        h02.tail ⟨{2, 3}, by decide, by decide, by decide⟩
      have h04 : Relation.ReflTransGen R₀ 0 4 :=
        h03.tail ⟨{3, 4}, by decide, by decide, by decide⟩
      have h05 : Relation.ReflTransGen R₀ 0 5 :=
        h04.tail ⟨{4, 5}, by decide, by decide, by decide⟩
      intro i
      fin_cases i
      · exact Relation.ReflTransGen.refl
      · exact h01
      · exact h02
      · exact h03
      · exact h04
      · exact h05
    have hChex_eq : C_hex = C₀.map (fun s₀ => s₀.image g) := rfl
    have hWalkPush : ∀ {i₁ i₂ : Fin 6},
        Relation.ReflTransGen R₀ i₁ i₂ →
        Relation.ReflTransGen (fun a b => ∃ s ∈ C_hex, a ∈ s ∧ b ∈ s) (g i₁) (g i₂) := by
      intro i₁ i₂ h0
      induction h0 using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | @head a b hstep _ ih =>
        obtain ⟨s₀, hs₀, ha, hb⟩ := hstep
        exact Relation.ReflTransGen.head ⟨s₀.image g, List.mem_map.mpr ⟨s₀, hs₀, rfl⟩,
          Finset.mem_image_of_mem g ha, Finset.mem_image_of_mem g hb⟩ ih
    have hProps : ∀ s ∈ C_hex, s.card = 2 ∧ ∀ q ∈ s, ∃ i : Fin 6, q = g i := by
      intro s hs
      obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
      refine ⟨(Finset.card_image_of_injective s₀ hg).trans (hC₀_card s₀ hs₀), ?_⟩
      intro q hq
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨i, rfl⟩
    have hMemV : ∀ q : Fin m, q ∈ V_hex ↔ ∃ i : Fin 6, q = g i := by
      intro q
      simp only [V_hex, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨s, hs, hq⟩
        exact (hProps s hs).2 q hq
      · rintro ⟨i, rfl⟩
        obtain ⟨s₀, hs₀, hi⟩ := hC₀_vert i
        exact ⟨s₀.image g, List.mem_map.mpr ⟨s₀, hs₀, rfl⟩, Finset.mem_image_of_mem g hi⟩
    refine ⟨by simp [hChex_eq, C₀], hC₀_nd.map (Finset.image_injective hg), hProps, ?_, ?_⟩
    · refine ⟨⟨g 0, (hMemV _).mpr ⟨0, rfl⟩⟩, ?_⟩
      intro q₁ hq₁ q₂ hq₂
      obtain ⟨i₁, rfl⟩ := (hMemV q₁).mp hq₁
      obtain ⟨i₂, rfl⟩ := (hMemV q₂).mp hq₂
      have hSym_i1 : Relation.ReflTransGen R₀ i₁ 0 :=
        hRTGSymm (fun _ _ ⟨s₀, hs₀, ha, hb⟩ => ⟨s₀, hs₀, hb, ha⟩) (hR₀_from0 i₁)
      exact hWalkPush (hSym_i1.trans (hR₀_from0 i₂))
    · intro q hq
      obtain ⟨i, rfl⟩ := (hMemV q).mp hq
      rw [hChex_eq, List.filter_map, List.length_map, ← hC₀_deg i]
      congr 1
      refine List.filter_congr fun s₀ _ => Bool.eq_iff_iff.mpr ?_
      simp only [Function.comp_apply, decide_eq_true_eq, Finset.mem_image]
      exact ⟨fun ⟨j, hj, hgj⟩ => hg hgj ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

  
  have hEx_bOf : ∃ bOf_K : Finset (Fin K.n) → Fin K_sd.n,
      (∀ s : Finset (Fin K.n),
        s.Nonempty → (∃ t ∈ K.tets, s ⊆ zhTetFinset t) → sOf (bOf_K s) = s) ∧
      (∀ q : Fin K_sd.n, bOf_K (sOf q) = q) := by
    obtain ⟨t_def, ht_def⟩ := List.exists_mem_of_ne_nil K.tets hFC1.1
    have h_def_sub : ({t_def.1} : Finset (Fin K.n)) ⊆ zhTetFinset t_def :=
      Finset.singleton_subset_iff.mpr (by simp [zhTetFinset])
    obtain ⟨u_def, _⟩ :=
      hSurj_sOf {t_def.1} (Finset.singleton_nonempty t_def.1) ⟨t_def, ht_def, h_def_sub⟩
    let fn : Finset (Fin K.n) → Fin K_sd.n := fun s =>
      @dite (Fin K_sd.n) (s.Nonempty ∧ ∃ t ∈ K.tets, s ⊆ zhTetFinset t)
        (Classical.propDecidable _)
        (fun hs => Classical.choose (hSurj_sOf s hs.1 hs.2))
        (fun _ => u_def)
    have h1 : ∀ s : Finset (Fin K.n),
        s.Nonempty → (∃ t ∈ K.tets, s ⊆ zhTetFinset t) → sOf (fn s) = s := by
      intro s hs₁ hs₂
      dsimp only [fn]
      split_ifs with hs
      · exact Classical.choose_spec (hSurj_sOf s hs₁ hs₂)
      · exact absurd ⟨hs₁, hs₂⟩ hs
    exact ⟨fn, h1, fun q => hInj_sOf (h1 (sOf q) (hu_props q).1 (hu_props q).2)⟩
  obtain ⟨bOf_K, hsOf_bOf, hbOf_sOf⟩ := hEx_bOf

  have hFlagEval : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (x₀ x₁ x₂ x₃ : Fin K.n),
      t ∈ K.tets →
      x₀ ≠ x₁ → x₀ ≠ x₂ → x₀ ≠ x₃ → x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      zhTetFinset t = {x₀, x₁, x₂, x₃} →
      ({x₀, x₁, x₂} : Finset (Fin K.n)) ⊆ zhTetFinset t ∧
      sOf (bOf_K {x₀}) = {x₀} ∧ (sOf (bOf_K {x₀})).card = 1 ∧
      sOf (bOf_K {x₀, x₁}) = {x₀, x₁} ∧ (sOf (bOf_K {x₀, x₁})).card = 2 ∧
      sOf (bOf_K {x₀, x₁, x₂}) = {x₀, x₁, x₂} ∧ (sOf (bOf_K {x₀, x₁, x₂})).card = 3 ∧
      sOf (bOf_K (zhTetFinset t)) = zhTetFinset t ∧
      (sOf (bOf_K (zhTetFinset t))).card = 4 := by
    intro t x₀ x₁ x₂ x₃ ht h01 h02 h03 h12 h13 h23 hT_eq
    have hsub1 : ({x₀} : Finset (Fin K.n)) ⊆ zhTetFinset t :=
      hT_eq ▸ Finset.singleton_subset_iff.mpr (by simp)
    have hsub2 : ({x₀, x₁} : Finset (Fin K.n)) ⊆ zhTetFinset t :=
      hT_eq ▸ hSub2_4 x₀ x₁ x₂ x₃
    have hsub3 : ({x₀, x₁, x₂} : Finset (Fin K.n)) ⊆ zhTetFinset t :=
      hT_eq ▸ hSub3_4 x₀ x₁ x₂ x₃
    have hs1 : sOf (bOf_K {x₀}) = {x₀} := hsOf_bOf {x₀} ⟨x₀, by simp⟩ ⟨t, ht, hsub1⟩
    have hs2 : sOf (bOf_K {x₀, x₁}) = {x₀, x₁} := hsOf_bOf {x₀, x₁} ⟨x₀, by simp⟩ ⟨t, ht, hsub2⟩
    have hs3 : sOf (bOf_K {x₀, x₁, x₂}) = {x₀, x₁, x₂} :=
      hsOf_bOf {x₀, x₁, x₂} ⟨x₀, by simp⟩ ⟨t, ht, hsub3⟩
    have hs4 : sOf (bOf_K (zhTetFinset t)) = zhTetFinset t :=
      hsOf_bOf (zhTetFinset t) (hT_eq ▸ ⟨x₀, by simp⟩) ⟨t, ht, Finset.Subset.rfl⟩
    refine ⟨hsub3, hs1, by rw [hs1]; simp,
      hs2, by rw [hs2]; simp [h01],
      hs3, by rw [hs3]; simp [h01, h02, h12],
      hs4, by rw [hs4, hT_eq]; simp [h01, h02, h03, h12, h13, h23]⟩

  have hExtBdry : ∀ (f_star : Finset (Fin K.n)) (S : Finset (Fin K_sd.n)),
      K.isBdryFace f_star →
      (∀ p ∈ S, sOf p ⊆ f_star) →
      (∀ p ∈ S, ∀ q ∈ S, sOf p ⊆ sOf q ∨ sOf q ⊆ sOf p) →
      ∃ F_star : Finset (Fin K_sd.n), K_sd.isBdryFace F_star ∧ S ⊆ F_star := by
    intro f_star S hf_star hS_sub hS_comp
    have hf_card : f_star.card = 3 := hf_star.1
    have hf_len : (K.tets.filter (fun t => decide (f_star ⊆ zhTetFinset t))).length = 1 :=
      hf_star.2
    have hEx_t : ∃ t ∈ K.tets, f_star ⊆ zhTetFinset t := by
      cases hfl : K.tets.filter (fun t => decide (f_star ⊆ zhTetFinset t)) with
      | nil => rw [hfl] at hf_len; contradiction
      | cons t rest =>
        have ht_m : t ∈ K.tets.filter (fun t => decide (f_star ⊆ zhTetFinset t)) := by
          rw [hfl]; exact List.mem_cons_self
        obtain ⟨ht_in, hsub_dec⟩ := List.mem_filter.mp ht_m
        exact ⟨t, ht_in, of_decide_eq_true hsub_dec⟩
    obtain ⟨t_star, ht_star, hf_sub_t⟩ := hEx_t
    have hEqRank : ∀ p ∈ S, ∀ q ∈ S, (sOf p).card = (sOf q).card → sOf p = sOf q := by
      intro p hp q hq hEqC
      rcases hS_comp p hp q hq with hsub | hsub
      · exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hEqC.symm)
      · exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hEqC)).symm
    have hEx_s2 : ∃ s₂ : Finset (Fin K.n),
        s₂ ⊆ f_star ∧ s₂.card = 2 ∧ (∀ p ∈ S, (sOf p).card ≤ 2 → sOf p ⊆ s₂) := by
      by_cases h2 : ∃ p₂ ∈ S, (sOf p₂).card = 2
      · obtain ⟨p₂, hp₂, hc2⟩ := h2
        refine ⟨sOf p₂, hS_sub p₂ hp₂, hc2, fun p hp hle => ?_⟩
        rcases hS_comp p hp p₂ hp₂ with hsub | hsub
        · exact hsub
        · exact le_of_eq (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      · by_cases h1 : ∃ p₁ ∈ S, (sOf p₁).card = 1
        · obtain ⟨p₁, hp₁, hc1⟩ := h1
          obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.mp hc1
          have hx₀_f : x₀ ∈ f_star :=
            Finset.singleton_subset_iff.mp (hx₀_eq ▸ hS_sub p₁ hp₁)
          have herase_card : (f_star.erase x₀).card = 2 := by
            rw [Finset.card_erase_of_mem hx₀_f, hf_card]
          obtain ⟨x₁, hx₁_er⟩ :=
            Finset.card_pos.mp (by omega : 0 < (f_star.erase x₀).card)
          have hne01 : x₀ ≠ x₁ := (Finset.mem_erase.mp hx₁_er).1.symm
          have hx₁_f : x₁ ∈ f_star := (Finset.mem_erase.mp hx₁_er).2
          refine ⟨{x₀, x₁}, ?_, Finset.card_pair hne01, fun p hp _ => ?_⟩
          · intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
          · have hp_pos : 0 < (sOf p).card := Finset.card_pos.mpr (hu_props p).1
            have hp_ne2 : (sOf p).card ≠ 2 := fun h => h2 ⟨p, hp, h⟩
            have hp_c1 : (sOf p).card = 1 := by omega
            have hp_eq : sOf p = {x₀} :=
              (hEqRank p hp p₁ hp₁ (hp_c1.trans hc1.symm)).trans hx₀_eq
            rw [hp_eq]
            exact Finset.singleton_subset_iff.mpr (by simp)
        · obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < f_star.card)
          refine ⟨f_star.erase z, Finset.erase_subset z f_star, ?_, fun p hp _ => ?_⟩
          · rw [Finset.card_erase_of_mem hz, hf_card]
          · exfalso
            have hp_pos : 0 < (sOf p).card := Finset.card_pos.mpr (hu_props p).1
            have hp_ne1 : (sOf p).card ≠ 1 := fun h => h1 ⟨p, hp, h⟩
            have hp_ne2 : (sOf p).card ≠ 2 := fun h => h2 ⟨p, hp, h⟩
            omega
    obtain ⟨s₂, hs₂_sub, hs₂_card, hs₂_all⟩ := hEx_s2
    have hEx_x0 : ∃ x₀ ∈ s₂, ∀ p ∈ S, (sOf p).card = 1 → sOf p = {x₀} := by
      by_cases h1 : ∃ p₁ ∈ S, (sOf p₁).card = 1
      · obtain ⟨p₁, hp₁, hc1⟩ := h1
        obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.mp hc1
        have hx₀_s2 : x₀ ∈ s₂ :=
          Finset.singleton_subset_iff.mp (hx₀_eq ▸ hs₂_all p₁ hp₁ (by omega))
        refine ⟨x₀, hx₀_s2, fun p hp hpc1 => ?_⟩
        exact (hEqRank p hp p₁ hp₁ (hpc1.trans hc1.symm)).trans hx₀_eq
      · obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < s₂.card)
        exact ⟨x₀, hx₀, fun p hp hpc1 => absurd ⟨p, hp, hpc1⟩ h1⟩
    obtain ⟨x₀, hx₀_s2, hx₀_all⟩ := hEx_x0
    have her1 : (s₂.erase x₀).card = 1 := by
      rw [Finset.card_erase_of_mem hx₀_s2, hs₂_card]
    obtain ⟨x₁, hx₁_eq⟩ := Finset.card_eq_one.mp her1
    have hx₁_mem : x₁ ∈ s₂.erase x₀ := by rw [hx₁_eq]; simp
    have h01 : x₀ ≠ x₁ := (Finset.mem_erase.mp hx₁_mem).1.symm
    have hx₁_s2 : x₁ ∈ s₂ := (Finset.mem_erase.mp hx₁_mem).2
    have hs₂_eq : s₂ = {x₀, x₁} := by
      calc s₂ = insert x₀ (s₂.erase x₀) := (Finset.insert_erase hx₀_s2).symm
        _ = {x₀, x₁} := by rw [hx₁_eq]
    have hx₀_f : x₀ ∈ f_star := hs₂_sub hx₀_s2
    have hx₁_f : x₁ ∈ f_star := hs₂_sub hx₁_s2
    let u₁ := bOf_K {x₀}
    let u₂ := bOf_K {x₀, x₁}
    let u₃ := bOf_K f_star
    have hs1 : sOf u₁ = {x₀} :=
      hsOf_bOf {x₀} ⟨x₀, by simp⟩
        ⟨t_star, ht_star, (Finset.singleton_subset_iff.mpr hx₀_f).trans hf_sub_t⟩
    have hs2 : sOf u₂ = {x₀, x₁} :=
      hsOf_bOf {x₀, x₁} ⟨x₀, by simp⟩
        ⟨t_star, ht_star, (hs₂_eq ▸ hs₂_sub).trans hf_sub_t⟩
    have hs3 : sOf u₃ = f_star :=
      hsOf_bOf f_star ⟨x₀, hx₀_f⟩ ⟨t_star, ht_star, hf_sub_t⟩
    let F_star : Finset (Fin K_sd.n) := {u₁, u₂, u₃}
    have hBdry_F : K_sd.isBdryFace F_star := by
      refine (hBdry_iff F_star).mpr ⟨f_star, hf_star, x₀, x₁, hx₀_f, hx₁_f, h01, ?_⟩
      change Finset.image sOf {u₁, u₂, u₃} = {{x₀}, {x₀, x₁}, f_star}
      rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton, hs1, hs2, hs3]
    refine ⟨F_star, hBdry_F, fun p hp => ?_⟩
    have hp_pos : 0 < (sOf p).card := Finset.card_pos.mpr (hu_props p).1
    have hp_le3 : (sOf p).card ≤ 3 := hf_card ▸ Finset.card_le_card (hS_sub p hp)
    have hp_cases : (sOf p).card = 1 ∨ (sOf p).card = 2 ∨ (sOf p).card = 3 := by omega
    rcases hp_cases with hc1 | hc2 | hc3
    · have hEq : p = u₁ := hInj_sOf ((hx₀_all p hp hc1).trans hs1.symm)
      simp [F_star, hEq]
    · have hsp_eq : sOf p = s₂ :=
        Finset.eq_of_subset_of_card_le (hs₂_all p hp (by omega)) (by omega)
      have hEq : p = u₂ := hInj_sOf ((hsp_eq.trans hs₂_eq).trans hs2.symm)
      simp [F_star, hEq]
    · have hsp_eq : sOf p = f_star :=
        Finset.eq_of_subset_of_card_le (hS_sub p hp) (by omega)
      have hEq : p = u₃ := hInj_sOf (hsp_eq.trans hs3.symm)
      simp [F_star, hEq]

  
  intro u lkTris
  let L_u := K_sd.tets.filter (fun t_sd => decide (u ∈ zhTetFinset t_sd))
  have hNd_Lu : (L_u.map zhTetFinset).Nodup :=
    hNodup_sd.sublist (List.filter_sublist.map zhTetFinset)
  have hNodup_lk : lkTris.Nodup := by
    have hEqLk : lkTris = (L_u.map zhTetFinset).map (fun T => T \ {u}) := by
      simp [lkTris, L_u, List.map_map]
    rw [hEqLk]
    refine hNd_Lu.map_on fun T₁ hT₁ T₂ hT₂ hEq => ?_
    obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp hT₁
    obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp hT₂
    have hu₁ : u ∈ zhTetFinset t₁ := of_decide_eq_true (List.mem_filter.mp ht₁).2
    have hu₂ : u ∈ zhTetFinset t₂ := of_decide_eq_true (List.mem_filter.mp ht₂).2
    rw [Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase] at hEq
    calc zhTetFinset t₁ = insert u ((zhTetFinset t₁).erase u) := (Finset.insert_erase hu₁).symm
      _ = insert u ((zhTetFinset t₂).erase u) := by rw [hEq]
      _ = zhTetFinset t₂ := Finset.insert_erase hu₂

  have hFlagLk : ∀ F : Finset (Fin K_sd.n),
      F ∈ lkTris ↔
        (u ∉ F ∧
          ∃ t ∈ K.tets, ∃ x₀ x₁ x₂ x₃ : Fin K.n,
            x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₀ ≠ x₃ ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
            zhTetFinset t = {x₀, x₁, x₂, x₃} ∧
            insert u F = {bOf_K {x₀}, bOf_K {x₀, x₁}, bOf_K {x₀, x₁, x₂},
              bOf_K (zhTetFinset t)}) := by
    intro F
    constructor
    · intro hF
      obtain ⟨t_sd, ht_sd_f, rfl⟩ := List.mem_map.mp hF
      obtain ⟨ht_sd, hu_dec⟩ := List.mem_filter.mp ht_sd_f
      have hu_in : u ∈ zhTetFinset t_sd := of_decide_eq_true hu_dec
      have hu_not : u ∉ zhTetFinset t_sd \ {u} := by simp
      let S := zhTetFinset t_sd
      have hInsEq : insert u (zhTetFinset t_sd \ {u}) = S := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hu_in]
      have hS_card : S.card = 4 := hCard4_sd t_sd ht_sd
      obtain ⟨t, ht, hSub_t, hComp_t⟩ := (hChain S).mp ⟨t_sd, ht_sd, Finset.Subset.rfl⟩
      let T := zhTetFinset t
      have hT_card : T.card = 4 := hFC1.2.2.1 t ht
      obtain ⟨q₄, hq₄_mem, hq₄_max⟩ :=
        Finset.exists_max_image S (fun q => (sOf q).card) (Finset.card_pos.mp (by omega))
      let S₃ := S.erase q₄
      have hS₃_card : S₃.card = 3 := by rw [Finset.card_erase_of_mem hq₄_mem, hS_card]
      obtain ⟨q₃, hq₃_mem, hq₃_max⟩ :=
        Finset.exists_max_image S₃ (fun q => (sOf q).card) (Finset.card_pos.mp (by omega))
      let S₂ := S₃.erase q₃
      have hS₂_card : S₂.card = 2 := by rw [Finset.card_erase_of_mem hq₃_mem, hS₃_card]
      obtain ⟨q₂, hq₂_mem, hq₂_max⟩ :=
        Finset.exists_max_image S₂ (fun q => (sOf q).card) (Finset.card_pos.mp (by omega))
      let S₁ := S₂.erase q₂
      have hS₁_card : S₁.card = 1 := by rw [Finset.card_erase_of_mem hq₂_mem, hS₂_card]
      obtain ⟨q₁, hq₁_eq⟩ := Finset.card_eq_one.mp hS₁_card
      have hq₁_mem1 : q₁ ∈ S₁ := by rw [hq₁_eq]; simp
      have hq₁_ne2 : q₁ ≠ q₂ := (Finset.mem_erase.mp hq₁_mem1).1
      have hq₁_mem2 : q₁ ∈ S₂ := (Finset.mem_erase.mp hq₁_mem1).2
      have hq₁_ne3 : q₁ ≠ q₃ := (Finset.mem_erase.mp hq₁_mem2).1
      have hq₁_mem3 : q₁ ∈ S₃ := (Finset.mem_erase.mp hq₁_mem2).2
      have hq₁_ne4 : q₁ ≠ q₄ := (Finset.mem_erase.mp hq₁_mem3).1
      have hq₁_memS : q₁ ∈ S := (Finset.mem_erase.mp hq₁_mem3).2
      have hq₂_ne3 : q₂ ≠ q₃ := (Finset.mem_erase.mp hq₂_mem).1
      have hq₂_mem3 : q₂ ∈ S₃ := (Finset.mem_erase.mp hq₂_mem).2
      have hq₂_ne4 : q₂ ≠ q₄ := (Finset.mem_erase.mp hq₂_mem3).1
      have hq₂_memS : q₂ ∈ S := (Finset.mem_erase.mp hq₂_mem3).2
      have hq₃_ne4 : q₃ ≠ q₄ := (Finset.mem_erase.mp hq₃_mem).1
      have hq₃_memS : q₃ ∈ S := (Finset.mem_erase.mp hq₃_mem).2
      have hS_eq : S = {q₁, q₂, q₃, q₄} := by
        calc S = insert q₄ S₃ := (Finset.insert_erase hq₄_mem).symm
          _ = insert q₄ (insert q₃ S₂) := by rw [Finset.insert_erase hq₃_mem]
          _ = insert q₄ (insert q₃ (insert q₂ S₁)) := by rw [Finset.insert_erase hq₂_mem]
          _ = {q₄, q₃, q₂, q₁} := by rw [hq₁_eq]
          _ = {q₁, q₂, q₃, q₄} := hFlip4 q₁ q₂ q₃ q₄
      have hStrictSub : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (sOf p).card ≤ (sOf q).card →
          sOf p ⊆ sOf q ∧ (sOf p).card < (sOf q).card := by
        intro p hp q hq hpq hle
        have hne_s : sOf p ≠ sOf q := fun h => hpq (hInj_sOf h)
        rcases hComp_t p hp q hq with hsub | hsub
        · refine ⟨hsub, lt_of_le_of_ne hle ?_⟩
          intro hEqC
          exact hne_s (Finset.eq_of_subset_of_card_le hsub (le_of_eq hEqC.symm))
        · exfalso
          exact hne_s (Finset.eq_of_subset_of_card_le hsub hle).symm
      obtain ⟨hsub12, hlt12⟩ := hStrictSub q₁ hq₁_memS q₂ hq₂_memS hq₁_ne2 (hq₂_max q₁ hq₁_mem2)
      obtain ⟨hsub23, hlt23⟩ := hStrictSub q₂ hq₂_memS q₃ hq₃_memS hq₂_ne3 (hq₃_max q₂ hq₂_mem3)
      obtain ⟨hsub34, hlt34⟩ := hStrictSub q₃ hq₃_memS q₄ hq₄_mem hq₃_ne4 (hq₄_max q₃ hq₃_memS)
      have hc1_pos : 0 < (sOf q₁).card := Finset.card_pos.mpr (hu_props q₁).1
      have hc4_le : (sOf q₄).card ≤ 4 := hT_card ▸ Finset.card_le_card (hSub_t q₄ hq₄_mem)
      have hc1 : (sOf q₁).card = 1 := by omega
      have hc2 : (sOf q₂).card = 2 := by omega
      have hc3 : (sOf q₃).card = 3 := by omega
      have hc4 : (sOf q₄).card = 4 := by omega
      have hq4_T : sOf q₄ = T := Finset.eq_of_subset_of_card_le (hSub_t q₄ hq₄_mem) (by omega)
      obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.mp hc1
      have hd2_card : (sOf q₂ \ sOf q₁).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub12, hc2, hc1]
      obtain ⟨x₁, hx₁_eq⟩ := Finset.card_eq_one.mp hd2_card
      have hx₁_not1 : x₁ ∉ sOf q₁ := (Finset.mem_sdiff.mp (by rw [hx₁_eq]; simp)).2
      have h01 : x₀ ≠ x₁ := fun h => hx₁_not1 (by rw [← h, hx₀_eq]; simp)
      have hs2_eq : sOf q₂ = {x₀, x₁} := by
        calc sOf q₂ = sOf q₂ \ sOf q₁ ∪ sOf q₁ := (Finset.sdiff_union_of_subset hsub12).symm
          _ = {x₁} ∪ {x₀} := by rw [hx₁_eq, hx₀_eq]
          _ = {x₀, x₁} := by ext z; simp [or_comm]
      have hd3_card : (sOf q₃ \ sOf q₂).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub23, hc3, hc2]
      obtain ⟨x₂, hx₂_eq⟩ := Finset.card_eq_one.mp hd3_card
      have hx₂_not2 : x₂ ∉ sOf q₂ := (Finset.mem_sdiff.mp (by rw [hx₂_eq]; simp)).2
      have h02 : x₀ ≠ x₂ := fun h => hx₂_not2 (by rw [← h, hs2_eq]; simp)
      have h12 : x₁ ≠ x₂ := fun h => hx₂_not2 (by rw [← h, hs2_eq]; simp)
      have hs3_eq : sOf q₃ = {x₀, x₁, x₂} := by
        calc sOf q₃ = sOf q₃ \ sOf q₂ ∪ sOf q₂ := (Finset.sdiff_union_of_subset hsub23).symm
          _ = {x₂} ∪ {x₀, x₁} := by rw [hx₂_eq, hs2_eq]
          _ = {x₀, x₁, x₂} := hUn1_2 x₀ x₁ x₂
      have hd4_card : (sOf q₄ \ sOf q₃).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub34, hc4, hc3]
      obtain ⟨x₃, hx₃_eq⟩ := Finset.card_eq_one.mp hd4_card
      have hx₃_not3 : x₃ ∉ sOf q₃ := (Finset.mem_sdiff.mp (by rw [hx₃_eq]; simp)).2
      have h03 : x₀ ≠ x₃ := fun h => hx₃_not3 (by rw [← h, hs3_eq]; simp)
      have h13 : x₁ ≠ x₃ := fun h => hx₃_not3 (by rw [← h, hs3_eq]; simp)
      have h23 : x₂ ≠ x₃ := fun h => hx₃_not3 (by rw [← h, hs3_eq]; simp)
      have hs4_eq : sOf q₄ = {x₀, x₁, x₂, x₃} := by
        calc sOf q₄ = sOf q₄ \ sOf q₃ ∪ sOf q₃ := (Finset.sdiff_union_of_subset hsub34).symm
          _ = {x₃} ∪ {x₀, x₁, x₂} := by rw [hx₃_eq, hs3_eq]
          _ = {x₀, x₁, x₂, x₃} := hUn1_3 x₀ x₁ x₂ x₃
      refine ⟨hu_not, t, ht, x₀, x₁, x₂, x₃, h01, h02, h03, h12, h13, h23,
        hq4_T.symm.trans hs4_eq, ?_⟩
      rw [hInsEq, hS_eq, ← hbOf_sOf q₁, ← hbOf_sOf q₂, ← hbOf_sOf q₃, ← hbOf_sOf q₄,
        hx₀_eq, hs2_eq, hs3_eq, hq4_T]
    · rintro ⟨hu_not, t, ht, x₀, x₁, x₂, x₃, h01, h02, h03, h12, h13, h23, hT_eq, hIns⟩
      obtain ⟨hsub3, hs1, hc1, hs2, hc2, hs3, hc3, hs4_T, hc4⟩ :=
        hFlagEval t x₀ x₁ x₂ x₃ ht h01 h02 h03 h12 h13 h23 hT_eq
      have hsub1 : ({x₀} : Finset (Fin K.n)) ⊆ zhTetFinset t :=
        hT_eq ▸ Finset.singleton_subset_iff.mpr (by simp)
      have hsub2 : ({x₀, x₁} : Finset (Fin K.n)) ⊆ zhTetFinset t :=
        hT_eq ▸ hSub2_4 x₀ x₁ x₂ x₃
      let q₁ := bOf_K {x₀}
      let q₂ := bOf_K {x₀, x₁}
      let q₃ := bOf_K {x₀, x₁, x₂}
      let q₄ := bOf_K (zhTetFinset t)
      have hs4 : sOf q₄ = {x₀, x₁, x₂, x₃} := hs4_T.trans hT_eq
      have h12q : q₁ ≠ q₂ := fun h => by dsimp only [q₁, q₂] at h; rw [h] at hc1; omega
      have h13q : q₁ ≠ q₃ := fun h => by dsimp only [q₁, q₃] at h; rw [h] at hc1; omega
      have h14q : q₁ ≠ q₄ := fun h => by dsimp only [q₁, q₄] at h; rw [h] at hc1; omega
      have h23q : q₂ ≠ q₃ := fun h => by dsimp only [q₂, q₃] at h; rw [h] at hc2; omega
      have h24q : q₂ ≠ q₄ := fun h => by dsimp only [q₂, q₄] at h; rw [h] at hc2; omega
      have h34q : q₃ ≠ q₄ := fun h => by dsimp only [q₃, q₄] at h; rw [h] at hc3; omega
      have hCardIns : (insert u F).card = 4 := by
        rw [hIns]
        change ({q₁, q₂, q₃, q₄} : Finset (Fin K_sd.n)).card = 4
        simp [h12q, h13q, h14q, h23q, h24q, h34q]
      have hMem4_sOf : ∀ p ∈ ({q₁, q₂, q₃, q₄} : Finset (Fin K_sd.n)),
          sOf p = {x₀} ∨ sOf p = {x₀, x₁} ∨ sOf p = {x₀, x₁, x₂} ∨ sOf p = {x₀, x₁, x₂, x₃} := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact Or.inl hs1
        · exact Or.inr (Or.inl hs2)
        · exact Or.inr (Or.inr (Or.inl hs3))
        · exact Or.inr (Or.inr (Or.inr hs4))
      obtain ⟨t_sd, ht_sd, hSub_tsd⟩ := (hChain (insert u F)).mpr ⟨t, ht, by
        intro q hq
        rw [hIns] at hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · rw [hs1]; exact hsub1
        · rw [hs2]; exact hsub2
        · rw [hs3]; exact hsub3
        · rw [hs4_T],
        by
        intro p hp q hq
        rw [hIns] at hp hq
        exact hChain4 x₀ x₁ x₂ x₃ (sOf p) (sOf q) (hMem4_sOf p hp) (hMem4_sOf q hq)⟩
      have hEqTsd : insert u F = zhTetFinset t_sd :=
        Finset.eq_of_subset_of_card_le hSub_tsd (by rw [hCard4_sd t_sd ht_sd, hCardIns])
      have hu_tsd : u ∈ zhTetFinset t_sd := by rw [← hEqTsd]; simp
      refine List.mem_map.mpr ⟨t_sd, List.mem_filter.mpr ⟨ht_sd, decide_eq_true hu_tsd⟩, ?_⟩
      rw [← hEqTsd, Finset.sdiff_singleton_eq_erase, Finset.erase_insert hu_not]

  
  have hBdryVert_iff :
      (∃ F_b : Finset (Fin K_sd.n), K_sd.isBdryFace F_b ∧ u ∈ F_b) ↔
        (∃ f_b : Finset (Fin K.n), K.isBdryFace f_b ∧ sOf u ⊆ f_b) := by
    constructor
    · rintro ⟨F_b, hFb, huF⟩
      obtain ⟨f_b, hfb, x₀, x₁, hx₀, hx₁, _, hImg⟩ := (hBdry_iff F_b).mp hFb
      refine ⟨f_b, hfb, ?_⟩
      have hMem : sOf u ∈ ({{x₀}, {x₀, x₁}, f_b} : Finset (Finset (Fin K.n))) := by
        rw [← hImg]; exact Finset.mem_image_of_mem sOf huF
      simp only [Finset.mem_insert, Finset.mem_singleton] at hMem
      rcases hMem with h | h | h
      · rw [h]; exact Finset.singleton_subset_iff.mpr hx₀
      · rw [h]; intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
      · rw [h]
    · rintro ⟨f_b, hfb, hsub⟩
      obtain ⟨F_star, hF_star, hSub_star⟩ := hExtBdry f_b {u} hfb
        (fun p hp => by simp at hp; subst hp; exact hsub)
        (fun p hp q hq => by simp at hp hq; subst hp; subst hq; exact Or.inl Finset.Subset.rfl)
      exact ⟨F_star, hF_star, Finset.singleton_subset_iff.mp hSub_star⟩

  have hBdryEdges_iff : ∀ e : Finset (Fin K_sd.n),
      e ∈ surf2BdryEdges K_sd.n lkTris ↔
        (e.card = 2 ∧ u ∉ e ∧ K_sd.isBdryFace (insert u e)) := by
    intro e
    have hLenEq : u ∉ e →
        (lkTris.filter (fun F => decide (e ⊆ F))).length =
        (K_sd.tets.filter (fun t_sd => decide (insert u e ⊆ zhTetFinset t_sd))).length := by
      intro hu_not_e
      dsimp only [lkTris]
      rw [List.filter_map, List.length_map, List.filter_filter]
      congr 1
      refine List.filter_congr fun t_sd _ => Bool.eq_iff_iff.mpr ?_
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨he_sub, hu_in⟩ z hz
        simp only [Finset.mem_insert] at hz
        rcases hz with rfl | hze
        · exact hu_in
        · exact (Finset.mem_sdiff.mp (he_sub hze)).1
      · intro hIns
        refine ⟨fun z hze => Finset.mem_sdiff.mpr ⟨hIns (Finset.mem_insert_of_mem hze), ?_⟩,
          hIns (Finset.mem_insert_self u e)⟩
        simp only [Finset.mem_singleton]
        rintro rfl
        exact hu_not_e hze
    simp only [surf2BdryEdges, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
      ZHCombMan3.isBdryFace]
    constructor
    · rintro ⟨⟨he_card, F, hF, he_F⟩, hlen1⟩
      have hu_not_F : u ∉ F := ((hFlagLk F).mp hF).1
      have hu_not_e : u ∉ e := fun hue => hu_not_F (he_F hue)
      refine ⟨he_card, hu_not_e, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hu_not_e, he_card]
      · rw [← hLenEq hu_not_e]; exact hlen1
    · rintro ⟨he_card, hu_not_e, _, hlen1⟩
      have hEx_tsd : ∃ t_sd ∈ K_sd.tets, insert u e ⊆ zhTetFinset t_sd := by
        cases hfl : K_sd.tets.filter (fun t_sd => decide (insert u e ⊆ zhTetFinset t_sd)) with
        | nil => rw [hfl] at hlen1; contradiction
        | cons t_sd rest =>
          have hm : t_sd ∈ K_sd.tets.filter
              (fun t_sd => decide (insert u e ⊆ zhTetFinset t_sd)) := by
            rw [hfl]; exact List.mem_cons_self
          obtain ⟨ht_in, hdec⟩ := List.mem_filter.mp hm
          exact ⟨t_sd, ht_in, of_decide_eq_true hdec⟩
      obtain ⟨t_sd, ht_sd, hIns_sub⟩ := hEx_tsd
      have hu_in : u ∈ zhTetFinset t_sd := hIns_sub (Finset.mem_insert_self u e)
      have he_sub : e ⊆ zhTetFinset t_sd \ {u} := by
        intro z hze
        refine Finset.mem_sdiff.mpr ⟨hIns_sub (Finset.mem_insert_of_mem hze), ?_⟩
        simp only [Finset.mem_singleton]
        rintro rfl
        exact hu_not_e hze
      refine ⟨⟨he_card, zhTetFinset t_sd \ {u},
        List.mem_map.mpr ⟨t_sd, List.mem_filter.mpr ⟨ht_sd, decide_eq_true hu_in⟩, rfl⟩,
        he_sub⟩, ?_⟩
      rw [hLenEq hu_not_e]
      exact hlen1

  have hZeroChords :
      (∃ F_b : Finset (Fin K_sd.n), K_sd.isBdryFace F_b ∧ u ∈ F_b) →
      K_sd.closedStar u ∩ K_sd.bdryCarrier =
        {w : Fin K_sd.n → ℝ | ∃ F_b : Finset (Fin K_sd.n),
          K_sd.isBdryFace F_b ∧ u ∈ F_b ∧ w ∈ zhSimplexCarrier K_sd.n F_b} := by
    intro hBu
    obtain ⟨f_bu, hf_bu, hu_fbu⟩ := hBdryVert_iff.mp hBu
    ext w
    constructor
    · rintro ⟨⟨t_sd, ht_sd, hu_tsd, hw_t⟩, ⟨F'_b, hF'_b, hw_F'⟩⟩
      obtain ⟨f'_b, hf'_b, x₀, x₁, hx₀', hx₁', _, hImg'⟩ := (hBdry_iff F'_b).mp hF'_b
      have hSub_F' : ∀ q ∈ F'_b, sOf q ⊆ f'_b := by
        intro q hq
        have hMem : sOf q ∈ ({{x₀}, {x₀, x₁}, f'_b} : Finset (Finset (Fin K.n))) := by
          rw [← hImg']; exact Finset.mem_image_of_mem sOf hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hMem
        rcases hMem with h | h | h
        · rw [h]; exact Finset.singleton_subset_iff.mpr hx₀'
        · rw [h]; intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
        · rw [h]
      let S_pos : Finset (Fin K_sd.n) :=
        @Finset.filter (Fin K_sd.n) (fun q => 0 < w q) (Classical.decPred _) Finset.univ
      have hSpos_mem : ∀ q : Fin K_sd.n, q ∈ S_pos ↔ 0 < w q := by
        intro q; simp [S_pos]
      have hSpos_tsd : S_pos ⊆ zhTetFinset t_sd := by
        intro q hq
        have hwq : 0 < w q := (hSpos_mem q).mp hq
        by_contra hnot
        linarith [hw_t.2.2 q hnot]
      have hSpos_F' : S_pos ⊆ F'_b := by
        intro q hq
        have hwq : 0 < w q := (hSpos_mem q).mp hq
        by_contra hnot
        linarith [hw_F'.2.2 q hnot]
      let S_star : Finset (Fin K_sd.n) := insert u S_pos
      have hStar_tsd : S_star ⊆ zhTetFinset t_sd := Finset.insert_subset hu_tsd hSpos_tsd
      obtain ⟨_, _, _, hComp_star⟩ := (hChain S_star).mp ⟨t_sd, ht_sd, hStar_tsd⟩
      obtain ⟨q_max, hq_max, hMax⟩ :=
        Finset.exists_max_image S_star (fun q => (sOf q).card) ⟨u, Finset.mem_insert_self u S_pos⟩
      have hAllSubMax : ∀ p ∈ S_star, sOf p ⊆ sOf q_max := by
        intro p hp
        rcases hComp_star p hp q_max hq_max with hsub | hsub
        · exact hsub
        · exact le_of_eq (Finset.eq_of_subset_of_card_le hsub (hMax p hp)).symm
      have hEx_fstar : ∃ f_star : Finset (Fin K.n),
          K.isBdryFace f_star ∧ ∀ p ∈ S_star, sOf p ⊆ f_star := by
        rcases Finset.mem_insert.mp hq_max with rfl | hq_pos
        · exact ⟨f_bu, hf_bu, fun p hp => (hAllSubMax p hp).trans hu_fbu⟩
        · exact ⟨f'_b, hf'_b, fun p hp => (hAllSubMax p hp).trans (hSub_F' q_max (hSpos_F' hq_pos))⟩
      obtain ⟨f_star, hf_star, hSub_fstar⟩ := hEx_fstar
      obtain ⟨F_star, hBdry_Fstar, hStar_sub⟩ :=
        hExtBdry f_star S_star hf_star hSub_fstar hComp_star
      refine ⟨F_star, hBdry_Fstar, hStar_sub (Finset.mem_insert_self u S_pos),
        ⟨hw_t.1, hw_t.2.1, ?_⟩⟩
      intro i hi_not
      have hi_not_pos : ¬ (0 < w i) := fun hpos =>
        hi_not (hStar_sub (Finset.mem_insert_of_mem ((hSpos_mem i).mpr hpos)))
      linarith [hw_t.1 i]
    · rintro ⟨F_b, hF_b, hu_Fb, hw_Fb⟩
      have hLen1 : (K_sd.tets.filter (fun t_sd => decide (F_b ⊆ zhTetFinset t_sd))).length = 1 :=
        hF_b.2
      have hEx_tsd : ∃ t_sd ∈ K_sd.tets, F_b ⊆ zhTetFinset t_sd := by
        cases hfl : K_sd.tets.filter (fun t_sd => decide (F_b ⊆ zhTetFinset t_sd)) with
        | nil => rw [hfl] at hLen1; contradiction
        | cons t_sd rest =>
          have hm : t_sd ∈ K_sd.tets.filter (fun t_sd => decide (F_b ⊆ zhTetFinset t_sd)) := by
            rw [hfl]; exact List.mem_cons_self
          obtain ⟨ht_in, hdec⟩ := List.mem_filter.mp hm
          exact ⟨t_sd, ht_in, of_decide_eq_true hdec⟩
      obtain ⟨t_sd, ht_sd, hFb_sub⟩ := hEx_tsd
      refine ⟨⟨t_sd, ht_sd, hFb_sub hu_Fb,
        ⟨hw_Fb.1, hw_Fb.2.1, fun i hi => hw_Fb.2.2 i (fun h => hi (hFb_sub h))⟩⟩,
        ⟨F_b, hF_b, hw_Fb⟩⟩

  
  have hLinkGen : ∀ (lkTris_u : List (Finset (Fin K_sd.n))),
      lkTris_u.Nodup →
      (∀ F : Finset (Fin K_sd.n),
        F ∈ lkTris_u ↔
          (u ∉ F ∧
            ∃ t ∈ K.tets, ∃ x₀ x₁ x₂ x₃ : Fin K.n,
              x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₀ ≠ x₃ ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
              zhTetFinset t = {x₀, x₁, x₂, x₃} ∧
              insert u F = {bOf_K {x₀}, bOf_K {x₀, x₁}, bOf_K {x₀, x₁, x₂},
                bOf_K (zhTetFinset t)})) →
      ((¬ ∃ f_b : Finset (Fin K.n), K.isBdryFace f_b ∧ sOf u ⊆ f_b) →
        IsClosedCombSurf2 K_sd.n lkTris_u ∧
        IsSimpleGraphConn (surf2Verts K_sd.n lkTris_u) lkTris_u ∧
        ((surf2Verts K_sd.n lkTris_u).card : ℤ) - ((surf2Edges K_sd.n lkTris_u).card : ℤ) +
          (lkTris_u.length : ℤ) = 2) ∧
      ((∃ f_b : Finset (Fin K.n), K.isBdryFace f_b ∧ sOf u ⊆ f_b) →
        IsCombDisk2 K_sd.n lkTris_u) := by
    intro lkTris_u hNd_lku hFlagLk_u
    obtain ⟨hu_ne, t_u0, ht_u0, hu_sub0⟩ := hu_props u
    have hu_card_pos : 0 < (sOf u).card := Finset.card_pos.mpr hu_ne
    have hu_card_le : (sOf u).card ≤ 4 :=
      (hFC1.2.2.1 t_u0 ht_u0) ▸ Finset.card_le_card hu_sub0
    have hRankSplit : (sOf u).card = 1 ∨ (sOf u).card = 2 ∨
        (sOf u).card = 3 ∨ (sOf u).card = 4 := by omega
    rcases hRankSplit with hc_u | hc_u | hc_u | hc_u
    · 
      obtain ⟨v, hsOf_u⟩ := Finset.card_eq_one.mp hc_u
      have hbOf_v : bOf_K {v} = u := by rw [← hsOf_u, hbOf_sOf]
      let lk_v := (K.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
        (fun t => zhTetFinset t \ {v})
      have hNd_lkv : lk_v.Nodup := by
        let L_v := K.tets.filter (fun t => decide (v ∈ zhTetFinset t))
        have hNd_Lv : (L_v.map zhTetFinset).Nodup :=
          hFC1.2.1.sublist (List.filter_sublist.map zhTetFinset)
        have hEqLkv : lk_v = (L_v.map zhTetFinset).map (fun T => T \ {v}) := by
          simp [lk_v, L_v, List.map_map]
        rw [hEqLkv]
        refine hNd_Lv.map_on fun T₁ hT₁ T₂ hT₂ hEq => ?_
        obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp hT₁
        obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp hT₂
        have hv₁ : v ∈ zhTetFinset t₁ := of_decide_eq_true (List.mem_filter.mp ht₁).2
        have hv₂ : v ∈ zhTetFinset t₂ := of_decide_eq_true (List.mem_filter.mp ht₂).2
        rw [Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase] at hEq
        calc zhTetFinset t₁ = insert v ((zhTetFinset t₁).erase v) := (Finset.insert_erase hv₁).symm
          _ = insert v ((zhTetFinset t₂).erase v) := by rw [hEq]
          _ = zhTetFinset t₂ := Finset.insert_erase hv₂
      have hf_lkv : ∀ f ∈ lk_v,
          f.card = 3 ∧ v ∉ f ∧ (∃ t ∈ K.tets, insert v f = zhTetFinset t) := by
        intro f hf
        obtain ⟨t, ht_f, rfl⟩ := List.mem_map.mp hf
        obtain ⟨ht, hv_dec⟩ := List.mem_filter.mp ht_f
        have hv : v ∈ zhTetFinset t := of_decide_eq_true hv_dec
        refine ⟨?_, by simp, t, ht, ?_⟩
        · rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hv, hFC1.2.2.1 t ht]
        · rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hv]
      let bOf_v : Finset (Fin K.n) → Fin K_sd.n := fun s => bOf_K (insert v s)
      have hInj_bOfv : Set.InjOn bOf_v
          {s : Finset (Fin K.n) | s.Nonempty ∧ ∃ f ∈ lk_v, s ⊆ f} := by
        rintro s₁ ⟨_, f₁, hf₁, hs₁_f⟩ s₂ ⟨_, f₂, hf₂, hs₂_f⟩ hEq
        obtain ⟨_, hv_not_f₁, t₁, ht₁, hIns₁⟩ := hf_lkv f₁ hf₁
        obtain ⟨_, hv_not_f₂, t₂, ht₂, hIns₂⟩ := hf_lkv f₂ hf₂
        have hv_s₁ : v ∉ s₁ := fun h => hv_not_f₁ (hs₁_f h)
        have hv_s₂ : v ∉ s₂ := fun h => hv_not_f₂ (hs₂_f h)
        have hSub₁ : insert v s₁ ⊆ zhTetFinset t₁ :=
          hIns₁ ▸ Finset.insert_subset_insert v hs₁_f
        have hSub₂ : insert v s₂ ⊆ zhTetFinset t₂ :=
          hIns₂ ▸ Finset.insert_subset_insert v hs₂_f
        have hInsEq : insert v s₁ = insert v s₂ := by
          calc insert v s₁ = sOf (bOf_v s₁) :=
                (hsOf_bOf (insert v s₁) ⟨v, by simp⟩ ⟨t₁, ht₁, hSub₁⟩).symm
            _ = sOf (bOf_v s₂) := congrArg sOf hEq
            _ = insert v s₂ := hsOf_bOf (insert v s₂) ⟨v, by simp⟩ ⟨t₂, ht₂, hSub₂⟩
        calc s₁ = (insert v s₁).erase v := (Finset.erase_insert hv_s₁).symm
          _ = (insert v s₂).erase v := congrArg (fun S => S.erase v) hInsEq
          _ = s₂ := Finset.erase_insert hv_s₂
      have hMem_sd1_v : ∀ F : Finset (Fin K_sd.n),
          F ∈ lkTris_u ↔
            ∃ f ∈ lk_v, ∃ y₀ y₁ y₂ : Fin K.n,
              y₀ ≠ y₁ ∧ y₀ ≠ y₂ ∧ y₁ ≠ y₂ ∧
              f = {y₀, y₁, y₂} ∧
              F = {bOf_v {y₀}, bOf_v {y₀, y₁}, bOf_v f} := by
        intro F
        rw [hFlagLk_u F]
        constructor
        · rintro ⟨hu_not, t, ht, x₀, x₁, x₂, x₃, h01, h02, h03, h12, h13, h23, hT_eq, hIns⟩
          obtain ⟨_, hs1, _, _, hc2, _, hc3, _, hc4⟩ :=
            hFlagEval t x₀ x₁ x₂ x₃ ht h01 h02 h03 h12 h13 h23 hT_eq
          have hu_in_ins : u ∈ ({bOf_K {x₀}, bOf_K {x₀, x₁}, bOf_K {x₀, x₁, x₂},
              bOf_K (zhTetFinset t)} : Finset (Fin K_sd.n)) :=
            hIns ▸ Finset.mem_insert_self u F
          have hu_ne2 : u ≠ bOf_K {x₀, x₁} := fun h => by rw [h] at hc_u; omega
          have hu_ne3 : u ≠ bOf_K {x₀, x₁, x₂} := fun h => by rw [h] at hc_u; omega
          have hu_ne4 : u ≠ bOf_K (zhTetFinset t) := fun h => by rw [h] at hc_u; omega
          have hu_eq1 : u = bOf_K {x₀} := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in_ins
            rcases hu_in_ins with rfl | h | h | h
            · rfl
            · exact absurd h hu_ne2
            · exact absurd h hu_ne3
            · exact absurd h hu_ne4
          have hv_x₀ : v = x₀ := by
            have hSing : ({v} : Finset (Fin K.n)) = {x₀} := by
              rw [← hsOf_u, hu_eq1, hs1]
            exact Finset.singleton_injective hSing
          subst x₀
          have hu_not_rest :
              u ∉ ({bOf_K {v, x₁}, bOf_K {v, x₁, x₂}, bOf_K (zhTetFinset t)} :
                Finset (Fin K_sd.n)) := by
            simp [hu_ne2, hu_ne3, hu_ne4]
          have hIns' :
              insert u F =
                insert u ({bOf_K {v, x₁}, bOf_K {v, x₁, x₂}, bOf_K (zhTetFinset t)} :
                  Finset (Fin K_sd.n)) := by
            rw [hIns, ← hu_eq1]
          have hF_eq : F = {bOf_K {v, x₁}, bOf_K {v, x₁, x₂}, bOf_K (zhTetFinset t)} :=
            hErase4 u F _ _ _ hu_not hu_not_rest hIns'
          let f : Finset (Fin K.n) := {x₁, x₂, x₃}
          have hv_not_f : v ∉ f := by simp [f, h01, h02, h03]
          have hv_in_t : v ∈ zhTetFinset t := by rw [hT_eq]; simp
          have hf_mem : f ∈ lk_v := by
            refine List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hv_in_t⟩, ?_⟩
            rw [hT_eq, Finset.sdiff_singleton_eq_erase]
            exact Finset.erase_insert hv_not_f
          have hIns_vf : insert v f = zhTetFinset t := hT_eq.symm
          refine ⟨f, hf_mem, x₁, x₂, x₃, h12, h13, h23, rfl, ?_⟩
          rw [hF_eq]
          dsimp only [bOf_v]
          rw [hIns_vf]
        · rintro ⟨f, hf, y₀, y₁, y₂, h01, h02, h12, hf_eq, rfl⟩
          obtain ⟨_, hv_not_f, t, ht, hIns_vf⟩ := hf_lkv f hf
          have hvy₀ : v ≠ y₀ := fun h => hv_not_f (by rw [h, hf_eq]; simp)
          have hvy₁ : v ≠ y₁ := fun h => hv_not_f (by rw [h, hf_eq]; simp)
          have hvy₂ : v ≠ y₂ := fun h => hv_not_f (by rw [h, hf_eq]; simp)
          have hT_eq : zhTetFinset t = {v, y₀, y₁, y₂} := by
            rw [← hIns_vf, hf_eq]
          obtain ⟨_, _, _, _, hc2, _, hc3, _, hc4⟩ :=
            hFlagEval t v y₀ y₁ y₂ ht hvy₀ hvy₁ hvy₂ h01 h02 h12 hT_eq
          have hc4' : (sOf (bOf_v f)).card = 4 := by
            dsimp only [bOf_v]; rw [hIns_vf]; exact hc4
          have hu_not : u ∉ ({bOf_v {y₀}, bOf_v {y₀, y₁}, bOf_v f} : Finset (Fin K_sd.n)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl | rfl)
            · dsimp only [bOf_v] at hc_u; omega
            · dsimp only [bOf_v] at hc_u; omega
            · omega
          refine ⟨hu_not, t, ht, v, y₀, y₁, y₂, hvy₀, hvy₁, hvy₂, h01, h02, h12, hT_eq, ?_⟩
          dsimp only [bOf_v]
          rw [hbOf_v, hIns_vf]
      have hSd1_v := hSurfSd1 K.n K_sd.n lk_v bOf_v lkTris_u hNd_lkv
        (fun f hf => (hf_lkv f hf).1) hInj_bOfv hNd_lku hMem_sd1_v
      have hLkK_v := hFC1.2.2.2.2.2.2 v
      dsimp only at hLkK_v
      refine ⟨fun hInt => hSd1_v.1 (hLkK_v.1 fun f_b hfb hvf =>
        hInt ⟨f_b, hfb, hsOf_u ▸ Finset.singleton_subset_iff.mpr hvf⟩),
        fun ⟨f_b, hfb, hsub⟩ => (hSd1_v.2 (hLkK_v.2 ⟨f_b, hfb,
          Finset.singleton_subset_iff.mp (hsOf_u ▸ hsub)⟩).1).1⟩
    · 
      obtain ⟨a, b, hab, hsOf_u⟩ := Finset.card_eq_two.mp hc_u
      let e₀ : Finset (Fin K.n) := {a, b}
      have hsOf_e0 : sOf u = e₀ := hsOf_u
      have hbOf_e0 : bOf_K e₀ = u := by rw [← hsOf_e0, hbOf_sOf]
      have he0_card : e₀.card = 2 := Finset.card_pair hab
      have he0_sub0 : e₀ ⊆ zhTetFinset t_u0 := hsOf_e0 ▸ hu_sub0
      let lk_a := (K.tets.filter (fun t => decide (a ∈ zhTetFinset t))).map
        (fun t => zhTetFinset t \ {a})
      let lkEdges_e := (lk_a.filter (fun f => decide (b ∈ f))).map (fun f => f \ {b})
      let lkVerts_e := Finset.univ.filter (fun w : Fin K.n => ∃ s ∈ lkEdges_e, w ∈ s)
      let L_e := K.tets.filter (fun t => decide (e₀ ⊆ zhTetFinset t))
      have hLkEdges_eq : lkEdges_e = L_e.map (fun t => zhTetFinset t \ e₀) := by
        dsimp only [lkEdges_e, lk_a, L_e]
        rw [List.filter_map, List.map_map, List.filter_filter]
        have hFn : ((fun f : Finset (Fin K.n) => f \ {b}) ∘
            (fun t : Fin K.n × Fin K.n × Fin K.n × Fin K.n => zhTetFinset t \ {a})) =
            (fun t => zhTetFinset t \ e₀) := by
          funext t
          exact hSdiffPair (zhTetFinset t) a b
        rw [hFn]
        congr 1
        refine List.filter_congr fun t _ => Bool.eq_iff_iff.mpr ?_
        simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
          Finset.mem_sdiff, Finset.mem_singleton, hab.symm, not_false_eq_true, and_true]
        exact ⟨fun ⟨hb_in, ha_in⟩ z hz => by
          simp only [e₀, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption,
          fun hsub => ⟨hsub (by simp [e₀]), hsub (by simp [e₀])⟩⟩
      have hb_in_lka : b ∈ surf2Verts K.n lk_a := by
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨zhTetFinset t_u0 \ {a}, List.mem_map.mpr ⟨t_u0,
          List.mem_filter.mpr ⟨ht_u0, decide_eq_true (he0_sub0 (by simp [e₀]))⟩, rfl⟩, ?_⟩
        exact Finset.mem_sdiff.mpr ⟨he0_sub0 (by simp [e₀]), by simp [hab.symm]⟩
      have hLke_ne : lkEdges_e ≠ [] := by
        rw [hLkEdges_eq]
        intro hNil
        have hMem : zhTetFinset t_u0 \ e₀ ∈ L_e.map (fun t => zhTetFinset t \ e₀) :=
          List.mem_map.mpr ⟨t_u0, List.mem_filter.mpr ⟨ht_u0, decide_eq_true he0_sub0⟩, rfl⟩
        rw [hNil] at hMem
        exact List.not_mem_nil hMem
      have hLke_nd : lkEdges_e.Nodup := by
        rw [hLkEdges_eq]
        have hNd_Le : (L_e.map zhTetFinset).Nodup :=
          hFC1.2.1.sublist (List.filter_sublist.map zhTetFinset)
        have hEqMap : L_e.map (fun t => zhTetFinset t \ e₀) =
            (L_e.map zhTetFinset).map (fun T => T \ e₀) := by simp [List.map_map]
        rw [hEqMap]
        refine hNd_Le.map_on fun T₁ hT₁ T₂ hT₂ hEq => ?_
        obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp hT₁
        obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp hT₂
        have hsub₁ : e₀ ⊆ zhTetFinset t₁ := of_decide_eq_true (List.mem_filter.mp ht₁).2
        have hsub₂ : e₀ ⊆ zhTetFinset t₂ := of_decide_eq_true (List.mem_filter.mp ht₂).2
        calc zhTetFinset t₁ = zhTetFinset t₁ \ e₀ ∪ e₀ := (Finset.sdiff_union_of_subset hsub₁).symm
          _ = zhTetFinset t₂ \ e₀ ∪ e₀ := by rw [hEq]
          _ = zhTetFinset t₂ := Finset.sdiff_union_of_subset hsub₂
      have hs_lke : ∀ s ∈ lkEdges_e,
          s.card = 2 ∧ a ∉ s ∧ b ∉ s ∧
            (∃ t ∈ K.tets, e₀ ⊆ zhTetFinset t ∧ s = zhTetFinset t \ e₀) := by
        intro s hs
        rw [hLkEdges_eq] at hs
        obtain ⟨t, ht_f, rfl⟩ := List.mem_map.mp hs
        obtain ⟨ht, he_dec⟩ := List.mem_filter.mp ht_f
        have he_sub : e₀ ⊆ zhTetFinset t := of_decide_eq_true he_dec
        refine ⟨?_, by simp [e₀], by simp [e₀], t, ht, he_sub, rfl⟩
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr he_sub, hFC1.2.2.1 t ht, he0_card]
      let vMap : Fin K.n → Fin K_sd.n := fun w => bOf_K (insert w e₀)
      let eMap : Finset (Fin K.n) → Fin K_sd.n := fun s => bOf_K (s ∪ e₀)
      have hvMap_sOf : ∀ w ∈ lkVerts_e,
          w ∉ e₀ ∧ sOf (vMap w) = insert w e₀ ∧ (sOf (vMap w)).card = 3 := by
        intro w hw
        obtain ⟨_, s, hs, hws⟩ := Finset.mem_filter.mp hw
        obtain ⟨_, ha_s, hb_s, t, ht, he_sub, rfl⟩ := hs_lke s hs
        have hw_not_e0 : w ∉ e₀ := by
          simp only [e₀, Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl) <;> contradiction
        have hIns_sub : insert w e₀ ⊆ zhTetFinset t :=
          Finset.insert_subset (Finset.mem_sdiff.mp hws).1 he_sub
        have hs_eq : sOf (vMap w) = insert w e₀ :=
          hsOf_bOf (insert w e₀) ⟨w, by simp⟩ ⟨t, ht, hIns_sub⟩
        refine ⟨hw_not_e0, hs_eq, ?_⟩
        rw [hs_eq, Finset.card_insert_of_notMem hw_not_e0, he0_card]
      have heMap_sOf : ∀ s ∈ lkEdges_e,
          sOf (eMap s) = s ∪ e₀ ∧ (sOf (eMap s)).card = 4 := by
        intro s hs
        obtain ⟨_, _, _, t, ht, he_sub, rfl⟩ := hs_lke s hs
        have hUn : zhTetFinset t \ e₀ ∪ e₀ = zhTetFinset t := Finset.sdiff_union_of_subset he_sub
        have hs_eq : sOf (eMap (zhTetFinset t \ e₀)) = zhTetFinset t \ e₀ ∪ e₀ := by
          dsimp only [eMap]
          rw [hUn]
          exact hsOf_bOf (zhTetFinset t) ⟨a, he_sub (by simp [e₀])⟩ ⟨t, ht, Finset.Subset.rfl⟩
        exact ⟨hs_eq, by rw [hs_eq, hUn, hFC1.2.2.1 t ht]⟩
      have hv_inj : Set.InjOn vMap (lkVerts_e : Set (Fin K.n)) := by
        intro w₁ hw₁ w₂ hw₂ hEq
        obtain ⟨hw₁_not, hs₁, _⟩ := hvMap_sOf w₁ hw₁
        obtain ⟨hw₂_not, hs₂, _⟩ := hvMap_sOf w₂ hw₂
        have hInsEq : insert w₁ e₀ = insert w₂ e₀ :=
          hs₁.symm.trans ((congrArg sOf hEq).trans hs₂)
        have hMem1 : w₁ ∈ insert w₂ e₀ := hInsEq ▸ Finset.mem_insert_self w₁ e₀
        rcases Finset.mem_insert.mp hMem1 with h | h
        · exact h
        · exact absurd h hw₁_not
      have he_inj : Set.InjOn eMap {s : Finset (Fin K.n) | s ∈ lkEdges_e} := by
        intro s₁ hs₁ s₂ hs₂ hEq
        obtain ⟨hs₁_eq, _⟩ := heMap_sOf s₁ hs₁
        obtain ⟨hs₂_eq, _⟩ := heMap_sOf s₂ hs₂
        obtain ⟨_, ha₁, hb₁, _⟩ := hs_lke s₁ hs₁
        obtain ⟨_, ha₂, hb₂, _⟩ := hs_lke s₂ hs₂
        have hUnEq : s₁ ∪ e₀ = s₂ ∪ e₀ := hs₁_eq.symm.trans ((congrArg sOf hEq).trans hs₂_eq)
        have hDisj₁ : Disjoint s₁ e₀ := by
          rw [Finset.disjoint_right]
          intro z hz; simp only [e₀, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hDisj₂ : Disjoint s₂ e₀ := by
          rw [Finset.disjoint_right]
          intro z hz; simp only [e₀, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        calc s₁ = (s₁ ∪ e₀) \ e₀ := (Finset.union_sdiff_cancel_right hDisj₁).symm
          _ = (s₂ ∪ e₀) \ e₀ := by rw [hUnEq]
          _ = s₂ := Finset.union_sdiff_cancel_right hDisj₂
      have hve_disj : ∀ w ∈ lkVerts_e, ∀ s ∈ lkEdges_e, vMap w ≠ eMap s := by
        intro w hw s hs hEq
        have hc3 := (hvMap_sOf w hw).2.2
        have hc4 := (heMap_sOf s hs).2
        rw [hEq] at hc3
        omega
      let p_a := bOf_K {a}
      let p_b := bOf_K {b}
      have hs_pa : sOf p_a = {a} :=
        hsOf_bOf {a} ⟨a, by simp⟩ ⟨t_u0, ht_u0,
          (Finset.singleton_subset_iff.mpr (by simp [e₀])).trans he0_sub0⟩
      have hs_pb : sOf p_b = {b} :=
        hsOf_bOf {b} ⟨b, by simp⟩ ⟨t_u0, ht_u0,
          (Finset.singleton_subset_iff.mpr (by simp [e₀])).trans he0_sub0⟩
      have hpa_ne_pb : p_a ≠ p_b := fun h => hab (Finset.singleton_injective
        (hs_pa.symm.trans ((congrArg sOf h).trans hs_pb)))
      let E_sd := lkEdges_e.flatMap (fun s =>
        ((List.finRange K.n).filter (fun w => decide (w ∈ s))).map
          (fun w => ({vMap w, eMap s} : Finset (Fin K_sd.n))))
      let tris_susp := E_sd.flatMap (fun E' => [insert p_a E', insert p_b E'])
      have hMem_susp_iff : ∀ F : Finset (Fin K_sd.n), F ∈ tris_susp ↔ F ∈ lkTris_u := by
        intro F
        have hMemEsd : ∀ E' : Finset (Fin K_sd.n),
            E' ∈ E_sd ↔ ∃ s ∈ lkEdges_e, ∃ w ∈ s, E' = {vMap w, eMap s} := by
          intro E'
          simp only [E_sd, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
            true_and, decide_eq_true_eq]
          exact ⟨fun ⟨s, hs, w, hw, hEq⟩ => ⟨s, hs, w, hw, hEq.symm⟩,
                 fun ⟨s, hs, w, hw, hEq⟩ => ⟨s, hs, w, hw, hEq.symm⟩⟩
        rw [hFlagLk_u F]
        constructor
        · intro hFsusp
          simp only [tris_susp, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hFsusp
          obtain ⟨E', hE', hF_cases⟩ := hFsusp
          obtain ⟨s, hs, w, hws, rfl⟩ := (hMemEsd E').mp hE'
          have hw_V : w ∈ lkVerts_e := Finset.mem_filter.mpr ⟨Finset.mem_univ w, s, hs, hws⟩
          obtain ⟨hs_card, ha_s, hb_s, t, ht, he_sub, hs_def⟩ := hs_lke s hs
          have her1 : (s.erase w).card = 1 := by rw [Finset.card_erase_of_mem hws, hs_card]
          obtain ⟨x₃, hx₃_eq⟩ := Finset.card_eq_one.mp her1
          have hx₃_er : x₃ ∈ s.erase w := by rw [hx₃_eq]; simp
          have hw_ne_x3 : w ≠ x₃ := (Finset.mem_erase.mp hx₃_er).1.symm
          have hx₃_s : x₃ ∈ s := (Finset.mem_erase.mp hx₃_er).2
          have hs_pair : s = {w, x₃} := by
            calc s = insert w (s.erase w) := (Finset.insert_erase hws).symm
              _ = {w, x₃} := by rw [hx₃_eq]
          have haw : a ≠ w := fun h => ha_s (h ▸ hws)
          have hbw : b ≠ w := fun h => hb_s (h ▸ hws)
          have hax3 : a ≠ x₃ := fun h => ha_s (h ▸ hx₃_s)
          have hbx3 : b ≠ x₃ := fun h => hb_s (h ▸ hx₃_s)
          have hUn_t : s ∪ e₀ = zhTetFinset t := by
            rw [hs_def]; exact Finset.sdiff_union_of_subset he_sub
          have hc_vw : (sOf (vMap w)).card = 3 := (hvMap_sOf w hw_V).2.2
          have hc_es : (sOf (eMap s)).card = 4 := (heMap_sOf s hs).2
          have hc_pa : (sOf p_a).card = 1 := by rw [hs_pa]; simp
          have hc_pb : (sOf p_b).card = 1 := by rw [hs_pb]; simp
          rcases hF_cases with rfl | rfl
          · have hu_not : u ∉ insert p_a ({vMap w, eMap s} : Finset (Fin K_sd.n)) := by
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rintro (rfl | rfl | rfl) <;> omega
            have hT_eq : zhTetFinset t = {a, b, w, x₃} := by
              rw [← hUn_t, hs_pair]; exact hUn2_2a a b w x₃
            have hIns3 : ({a, b, w} : Finset (Fin K.n)) = insert w e₀ := hPerm3_3 a b w
            refine ⟨hu_not, t, ht, a, b, w, x₃, hab, haw, hax3, hbw, hbx3, hw_ne_x3, hT_eq, ?_⟩
            dsimp only [p_a, vMap, eMap]
            rw [hIns3, hUn_t]
            change insert u {bOf_K {a}, bOf_K (insert w e₀), bOf_K (zhTetFinset t)} =
              {bOf_K {a}, bOf_K e₀, bOf_K (insert w e₀), bOf_K (zhTetFinset t)}
            rw [hbOf_e0]
            exact (hPerm4_2 _ _ _ _).symm
          · have hu_not : u ∉ insert p_b ({vMap w, eMap s} : Finset (Fin K_sd.n)) := by
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rintro (rfl | rfl | rfl) <;> omega
            have hT_eq : zhTetFinset t = {b, a, w, x₃} := by
              rw [← hUn_t, hs_pair]; exact hUn2_2b a b w x₃
            have hIns3 : ({b, a, w} : Finset (Fin K.n)) = insert w e₀ := hIns3_ba a b w
            have hba_e0 : ({b, a} : Finset (Fin K.n)) = e₀ := Finset.pair_comm b a
            refine ⟨hu_not, t, ht, b, a, w, x₃, hab.symm, hbw, hbx3, haw, hax3, hw_ne_x3, hT_eq, ?_⟩
            dsimp only [p_b, vMap, eMap]
            rw [hba_e0, hIns3, hUn_t, hbOf_e0]
            exact (hPerm4_2 _ _ _ _).symm
        · rintro ⟨hu_not, t, ht, x₀, x₁, x₂, x₃, h01, h02, h03, h12, h13, h23, hT_eq, hIns⟩
          obtain ⟨_, _, hc1, hs2, _, _, hc3, _, hc4⟩ :=
            hFlagEval t x₀ x₁ x₂ x₃ ht h01 h02 h03 h12 h13 h23 hT_eq
          let q₁ := bOf_K {x₀}
          let q₂ := bOf_K {x₀, x₁}
          let q₃ := bOf_K {x₀, x₁, x₂}
          let q₄ := bOf_K (zhTetFinset t)
          have hu_in_ins : u ∈ ({q₁, q₂, q₃, q₄} : Finset (Fin K_sd.n)) :=
            hIns ▸ Finset.mem_insert_self u F
          have hu_ne1 : u ≠ q₁ := fun h => by dsimp only [q₁] at h; rw [h] at hc_u; omega
          have hu_ne3 : u ≠ q₃ := fun h => by dsimp only [q₃] at h; rw [h] at hc_u; omega
          have hu_ne4 : u ≠ q₄ := fun h => by dsimp only [q₄] at h; rw [h] at hc_u; omega
          have hu_eq2 : u = q₂ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in_ins
            rcases hu_in_ins with h | rfl | h | h
            · exact absurd h hu_ne1
            · rfl
            · exact absurd h hu_ne3
            · exact absurd h hu_ne4
          have he0_eq : e₀ = {x₀, x₁} := by rw [← hsOf_e0, hu_eq2, hs2]
          have hu_not_rest : u ∉ ({q₁, q₃, q₄} : Finset (Fin K_sd.n)) := by
            simp [hu_ne1, hu_ne3, hu_ne4]
          have hIns' : insert u F = insert u ({q₁, q₃, q₄} : Finset (Fin K_sd.n)) := by
            calc insert u F = {q₁, q₂, q₃, q₄} := hIns
              _ = insert q₂ {q₁, q₃, q₄} := hPerm4_2 q₁ q₂ q₃ q₄
              _ = insert u {q₁, q₃, q₄} := by rw [hu_eq2]
          have hF_eq : F = {q₁, q₃, q₄} := hErase4 u F q₁ q₃ q₄ hu_not hu_not_rest hIns'
          have he_sub_t : e₀ ⊆ zhTetFinset t := by
            rw [he0_eq, hT_eq]; exact hSub2_4 x₀ x₁ x₂ x₃
          let s := zhTetFinset t \ e₀
          have hs_mem : s ∈ lkEdges_e := by
            rw [hLkEdges_eq]
            exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true he_sub_t⟩, rfl⟩
          have hx₂_s : x₂ ∈ s := by
            refine Finset.mem_sdiff.mpr ⟨by rw [hT_eq]; simp, ?_⟩
            rw [he0_eq]; simp [h02.symm, h12.symm]
          have hq3_eq : q₃ = vMap x₂ := by
            dsimp only [q₃, vMap]
            congr 1
            rw [he0_eq]
            exact hPerm3_3 x₀ x₁ x₂
          have hq4_eq : q₄ = eMap s := by
            dsimp only [q₄, eMap]
            congr 1
            exact (Finset.sdiff_union_of_subset he_sub_t).symm
          have hE'_mem : ({q₃, q₄} : Finset (Fin K_sd.n)) ∈ E_sd :=
            (hMemEsd _).mpr ⟨s, hs_mem, x₂, hx₂_s, by rw [hq3_eq, hq4_eq]⟩
          have hx0_ab : x₀ = a ∨ x₀ = b := by
            have hx0_e0 : x₀ ∈ e₀ := by rw [he0_eq]; simp
            simpa [e₀] using hx0_e0
          simp only [tris_susp, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
          refine ⟨{q₃, q₄}, hE'_mem, ?_⟩
          rw [hF_eq]
          rcases hx0_ab with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
      have hLkK_a := hFC1.2.2.2.2.2.2 a
      dsimp only at hLkK_a
      refine ⟨?_, ?_⟩
      · intro hInt_e
        have hIntLk_e : IsSimpleGraphConn lkVerts_e lkEdges_e ∧
            ∀ w ∈ lkVerts_e, (lkEdges_e.filter (fun s => decide (w ∈ s))).length = 2 := by
          by_cases hBa : ∃ f_ba : Finset (Fin K.n), K.isBdryFace f_ba ∧ a ∈ f_ba
          · obtain ⟨hDisk_a, hBdryLk_a, _⟩ := hLkK_a.2 hBa
            have hLk_b := hDisk_a.2.2.2.2.1 b hb_in_lka
            dsimp only at hLk_b
            refine ⟨hLk_b.1, hLk_b.2.2 ?_⟩
            rintro ⟨e', he', hb_e'⟩
            obtain ⟨_, _, hBdry_ins⟩ := (hBdryLk_a e').mp he'
            refine hInt_e ⟨insert a e', hBdry_ins, ?_⟩
            rw [hsOf_e0]
            intro z hz
            simp only [e₀, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_insert_self z e'
            · exact Finset.mem_insert_of_mem hb_e'
          · have hSph_a := (hLkK_a.1 fun f_ba hf_ba ha => hBa ⟨f_ba, hf_ba, ha⟩).1
            exact hSph_a.2.2.2.2 b hb_in_lka
        obtain ⟨hEsd_ne, hEsd_nd, hEsd_props, hConn_Esd, hDeg2_Esd, _⟩ :=
          hGraphSub1D K.n K_sd.n lkEdges_e vMap eMap hLke_ne hLke_nd
            (fun s hs => (hs_lke s hs).1) hv_inj he_inj hve_disj hIntLk_e.1
        have hAvoid_Esd : ∀ E' ∈ E_sd, E'.card = 2 ∧ p_a ∉ E' ∧ p_b ∉ E' := by
          intro E' hE'
          obtain ⟨hc2, hVerts⟩ := hEsd_props E' hE'
          refine ⟨hc2, fun hpa => ?_, fun hpb => ?_⟩
          · rcases hVerts p_a hpa with ⟨w, hw, hEq⟩ | ⟨s, hs, hEq⟩
            · have hc3 := (hvMap_sOf w hw).2.2; rw [← hEq, hs_pa] at hc3; simp at hc3
            · have hc4 := (heMap_sOf s hs).2; rw [← hEq, hs_pa] at hc4; simp at hc4
          · rcases hVerts p_b hpb with ⟨w, hw, hEq⟩ | ⟨s, hs, hEq⟩
            · have hc3 := (hvMap_sOf w hw).2.2; rw [← hEq, hs_pb] at hc3; simp at hc3
            · have hc4 := (heMap_sOf s hs).2; rw [← hEq, hs_pb] at hc4; simp at hc4
        have hSuspSph := hCycleSusp K_sd.n p_a p_b E_sd hpa_ne_pb hEsd_ne hEsd_nd
          hAvoid_Esd hConn_Esd (hDeg2_Esd hIntLk_e.2)
        have hToFinsetEq : tris_susp.toFinset = lkTris_u.toFinset := by
          ext F; simp [hMem_susp_iff F]
        have hPerm : tris_susp.Perm lkTris_u :=
          List.perm_of_nodup_nodup_toFinset_eq hSuspSph.1.2.1 hNd_lku hToFinsetEq
        exact (hPermSurf K_sd.n tris_susp lkTris_u hPerm).1 hSuspSph
      · rintro ⟨f_b, hf_b, hsub_fb⟩
        have he0_fb : e₀ ⊆ f_b := hsOf_e0 ▸ hsub_fb
        have ha_fb : a ∈ f_b := he0_fb (by simp [e₀])
        have hb_fb : b ∈ f_b := he0_fb (by simp [e₀])
        obtain ⟨hDisk_a, hBdryLk_a, _⟩ := hLkK_a.2 ⟨f_b, hf_b, ha_fb⟩
        let e' := f_b \ {a}
        have he'_bdry : e' ∈ surf2BdryEdges K.n lk_a := by
          refine (hBdryLk_a e').mpr ⟨?_, by simp [e'], ?_⟩
          · dsimp only [e']
            rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem ha_fb, hf_b.1]
          · dsimp only [e']
            rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase ha_fb]
            exact hf_b
        have hb_e' : b ∈ e' := Finset.mem_sdiff.mpr ⟨hb_fb, by simp [hab.symm]⟩
        have hLk_b := hDisk_a.2.2.2.2.1 b hb_in_lka
        dsimp only at hLk_b
        have hPath_e := hLk_b.2.1 ⟨e', he'_bdry, hb_e'⟩
        obtain ⟨hEsd_ne, hEsd_nd, hEsd_props, hConn_Esd, _, hPath_Esd⟩ :=
          hGraphSub1D K.n K_sd.n lkEdges_e vMap eMap hLke_ne hLke_nd
            (fun s hs => (hs_lke s hs).1) hv_inj he_inj hve_disj hLk_b.1
        have hAvoid_Esd : ∀ E' ∈ E_sd, E'.card = 2 ∧ p_a ∉ E' ∧ p_b ∉ E' := by
          intro E' hE'
          obtain ⟨hc2, hVerts⟩ := hEsd_props E' hE'
          refine ⟨hc2, fun hpa => ?_, fun hpb => ?_⟩
          · rcases hVerts p_a hpa with ⟨w, hw, hEq⟩ | ⟨s, hs, hEq⟩
            · have hc3 := (hvMap_sOf w hw).2.2; rw [← hEq, hs_pa] at hc3; simp at hc3
            · have hc4 := (heMap_sOf s hs).2; rw [← hEq, hs_pa] at hc4; simp at hc4
          · rcases hVerts p_b hpb with ⟨w, hw, hEq⟩ | ⟨s, hs, hEq⟩
            · have hc3 := (hvMap_sOf w hw).2.2; rw [← hEq, hs_pb] at hc3; simp at hc3
            · have hc4 := (heMap_sOf s hs).2; rw [← hEq, hs_pb] at hc4; simp at hc4
        obtain ⟨hCard1_Esd, hDeg12_Esd⟩ := hPath_Esd hPath_e
        have hSuspDisk := hPathSuspDisk K_sd.n p_a p_b E_sd hpa_ne_pb hEsd_ne hEsd_nd
          hAvoid_Esd hConn_Esd hCard1_Esd hDeg12_Esd
        have hToFinsetEq : tris_susp.toFinset = lkTris_u.toFinset := by
          ext F; simp [hMem_susp_iff F]
        have hPerm : tris_susp.Perm lkTris_u :=
          List.perm_of_nodup_nodup_toFinset_eq hSuspDisk.2.1 hNd_lku hToFinsetEq
        exact (hPermSurf K_sd.n tris_susp lkTris_u hPerm).2 hSuspDisk
    · 
      obtain ⟨a, b, c, hab, hac, hbc, hsOf_u⟩ := Finset.card_eq_three.mp hc_u
      let f₀ : Finset (Fin K.n) := {a, b, c}
      have hsOf_f0 : sOf u = f₀ := hsOf_u
      have hbOf_f0 : bOf_K f₀ = u := by rw [← hsOf_f0, hbOf_sOf]
      have hf0_card : f₀.card = 3 := by rw [← hsOf_f0, hc_u]
      have hf0_sub0 : f₀ ⊆ zhTetFinset t_u0 := hsOf_f0 ▸ hu_sub0
      let g_hex : Fin 6 → Fin K_sd.n :=
        ![bOf_K {a}, bOf_K {a, b}, bOf_K {b}, bOf_K {b, c}, bOf_K {c}, bOf_K {c, a}]
      have hs_a : sOf (bOf_K {a}) = {a} :=
        hsOf_bOf {a} ⟨a, by simp⟩
          ⟨t_u0, ht_u0, (Finset.singleton_subset_iff.mpr (by simp [f₀])).trans hf0_sub0⟩
      have hs_b : sOf (bOf_K {b}) = {b} :=
        hsOf_bOf {b} ⟨b, by simp⟩
          ⟨t_u0, ht_u0, (Finset.singleton_subset_iff.mpr (by simp [f₀])).trans hf0_sub0⟩
      have hs_c : sOf (bOf_K {c}) = {c} :=
        hsOf_bOf {c} ⟨c, by simp⟩
          ⟨t_u0, ht_u0, (Finset.singleton_subset_iff.mpr (by simp [f₀])).trans hf0_sub0⟩
      have hs_ab : sOf (bOf_K {a, b}) = {a, b} :=
        hsOf_bOf {a, b} ⟨a, by simp⟩ ⟨t_u0, ht_u0, (hSub2_3ab a b c).trans hf0_sub0⟩
      have hs_bc : sOf (bOf_K {b, c}) = {b, c} :=
        hsOf_bOf {b, c} ⟨b, by simp⟩ ⟨t_u0, ht_u0, (hSub2_3bc a b c).trans hf0_sub0⟩
      have hs_ca : sOf (bOf_K {c, a}) = {c, a} :=
        hsOf_bOf {c, a} ⟨c, by simp⟩ ⟨t_u0, ht_u0, (hSub2_3ca a b c).trans hf0_sub0⟩
      have hg_hex : Function.Injective g_hex := by
        let sig₀ : Fin 6 → Bool × Bool × Bool :=
          ![(true, false, false), (true, true, false), (false, true, false),
            (false, true, true), (false, false, true), (true, false, true)]
        have hInj_sig0 : Function.Injective sig₀ := by decide
        let readBool : Fin K_sd.n → Bool × Bool × Bool :=
          fun q => (decide (a ∈ sOf q), decide (b ∈ sOf q), decide (c ∈ sOf q))
        have hComp : readBool ∘ g_hex = sig₀ := by
          funext i
          fin_cases i <;>
            simp [Function.comp_apply, readBool, g_hex, sig₀,
              hs_a, hs_b, hs_c, hs_ab, hs_bc, hs_ca,
              hab, hab.symm, hac, hac.symm, hbc, hbc.symm]
        exact Function.Injective.of_comp (f := readBool) (hComp ▸ hInj_sig0)
      obtain ⟨hChex_ne, hChex_nd, hChex_props, hChex_conn, hChex_deg2⟩ :=
        hHex6 K_sd.n g_hex hg_hex
      let C_hex := ([({0, 1} : Finset (Fin 6)), {1, 2}, {2, 3}, {3, 4}, {4, 5}, {5, 0}]).map
        (fun s => s.image g_hex)
      have hCard_ghex : ∀ i : Fin 6, (sOf (g_hex i)).card ≤ 2 := by
        intro i
        fin_cases i <;>
          simp [g_hex, hs_a, hs_b, hs_c, hs_ab, hs_bc, hs_ca, hab, hbc, hac.symm]
      have hMemChex : ∀ s' : Finset (Fin K_sd.n),
          s' ∈ C_hex ↔
            ∃ x₀ x₁ x₂ : Fin K.n,
              x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₁ ≠ x₂ ∧
              f₀ = {x₀, x₁, x₂} ∧ s' = {bOf_K {x₀}, bOf_K {x₀, x₁}} := by
        intro s'
        have hChex_list : C_hex =
            [{bOf_K {a}, bOf_K {a, b}},
             {bOf_K {a, b}, bOf_K {b}},
             {bOf_K {b}, bOf_K {b, c}},
             {bOf_K {b, c}, bOf_K {c}},
             {bOf_K {c}, bOf_K {c, a}},
             {bOf_K {c, a}, bOf_K {a}}] := by
          simp [C_hex, g_hex]
        rw [hChex_list]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
          · exact ⟨a, b, c, hab, hac, hbc, rfl, rfl⟩
          · refine ⟨b, a, c, hab.symm, hbc, hac, hPerm3_bac a b c, ?_⟩
            rw [Finset.pair_comm b a, Finset.pair_comm (bOf_K {a, b})]
          · exact ⟨b, c, a, hbc, hab.symm, hac.symm, hPerm3_bca a b c, rfl⟩
          · refine ⟨c, b, a, hbc.symm, hac.symm, hab.symm, hPerm3_cba a b c, ?_⟩
            rw [Finset.pair_comm c b, Finset.pair_comm (bOf_K {b, c})]
          · exact ⟨c, a, b, hac.symm, hbc.symm, hab, hPerm3_cab a b c, rfl⟩
          · refine ⟨a, c, b, hac, hab, hbc.symm, hPerm3_acb a b c, ?_⟩
            rw [Finset.pair_comm a c, Finset.pair_comm (bOf_K {c, a})]
        · rintro ⟨x₀, x₁, x₂, h01, _, _, hf_eq, rfl⟩
          have hx₀_f : x₀ ∈ ({a, b, c} : Finset (Fin K.n)) := by
            change x₀ ∈ f₀; rw [hf_eq]; simp
          have hx₁_f : x₁ ∈ ({a, b, c} : Finset (Fin K.n)) := by
            change x₁ ∈ f₀; rw [hf_eq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx₀_f hx₁_f
          rcases hx₀_f with h0 | h0 | h0 <;> rcases hx₁_f with h1 | h1 | h1 <;> rw [h0, h1]
          · exact absurd (h0.trans h1.symm) h01
          · exact Or.inl rfl
          · right; right; right; right; right
            rw [Finset.pair_comm a c, Finset.pair_comm (bOf_K {a})]
          · right; left
            rw [Finset.pair_comm b a, Finset.pair_comm (bOf_K {b})]
          · exact absurd (h0.trans h1.symm) h01
          · right; right; left; rfl
          · right; right; right; right; left; rfl
          · right; right; right; left
            rw [Finset.pair_comm c b, Finset.pair_comm (bOf_K {c})]
          · exact absurd (h0.trans h1.symm) h01
      let L_f := K.tets.filter (fun t => decide (f₀ ⊆ zhTetFinset t))
      have hLf_mult : L_f.length = 1 ∨ L_f.length = 2 :=
        hFC1.2.2.2.2.1 f₀ hf0_card ⟨t_u0, ht_u0, hf0_sub0⟩
      have hNd_Lf : (L_f.map zhTetFinset).Nodup :=
        hFC1.2.1.sublist (List.filter_sublist.map zhTetFinset)
      have hBdry_f0_iff :
          (∃ f_b : Finset (Fin K.n), K.isBdryFace f_b ∧ f₀ ⊆ f_b) ↔ L_f.length = 1 := by
        constructor
        · rintro ⟨f_b, hf_b, hsub⟩
          have hEq : f₀ = f_b := Finset.eq_of_subset_of_card_le hsub (by rw [hf_b.1, hf0_card])
          subst hEq
          exact hf_b.2
        · intro hlen1
          exact ⟨f₀, ⟨hf0_card, hlen1⟩, Finset.Subset.rfl⟩
      have hMemLk_r3 : ∀ F : Finset (Fin K_sd.n),
          F ∈ lkTris_u ↔ ∃ t ∈ L_f, ∃ s' ∈ C_hex, F = insert (bOf_K (zhTetFinset t)) s' := by
        intro F
        rw [hFlagLk_u F]
        constructor
        · rintro ⟨hu_not, t, ht, x₀, x₁, x₂, x₃, h01, h02, h03, h12, h13, h23, hT_eq, hIns⟩
          obtain ⟨hsub3, _, hc1, _, hc2, hs3, _, _, hc4⟩ :=
            hFlagEval t x₀ x₁ x₂ x₃ ht h01 h02 h03 h12 h13 h23 hT_eq
          let q₁ := bOf_K {x₀}
          let q₂ := bOf_K {x₀, x₁}
          let q₃ := bOf_K {x₀, x₁, x₂}
          let q₄ := bOf_K (zhTetFinset t)
          have hu_in_ins : u ∈ ({q₁, q₂, q₃, q₄} : Finset (Fin K_sd.n)) :=
            hIns ▸ Finset.mem_insert_self u F
          have hu_ne1 : u ≠ q₁ := fun h => by dsimp only [q₁] at h; rw [h] at hc_u; omega
          have hu_ne2 : u ≠ q₂ := fun h => by dsimp only [q₂] at h; rw [h] at hc_u; omega
          have hu_ne4 : u ≠ q₄ := fun h => by dsimp only [q₄] at h; rw [h] at hc_u; omega
          have hu_eq3 : u = q₃ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in_ins
            rcases hu_in_ins with h | h | rfl | h
            · exact absurd h hu_ne1
            · exact absurd h hu_ne2
            · rfl
            · exact absurd h hu_ne4
          have hf0_eq : f₀ = {x₀, x₁, x₂} := by rw [← hsOf_f0, hu_eq3, hs3]
          have ht_Lf : t ∈ L_f :=
            List.mem_filter.mpr ⟨ht, decide_eq_true (hf0_eq ▸ hsub3)⟩
          have hu_not_rest : u ∉ ({q₁, q₂, q₄} : Finset (Fin K_sd.n)) := by
            simp [hu_ne1, hu_ne2, hu_ne4]
          have hIns' : insert u F = insert u ({q₁, q₂, q₄} : Finset (Fin K_sd.n)) := by
            calc insert u F = {q₁, q₂, q₃, q₄} := hIns
              _ = insert q₃ {q₁, q₂, q₄} := hPerm4_3 q₁ q₂ q₃ q₄
              _ = insert u {q₁, q₂, q₄} := by rw [hu_eq3]
          have hF_eq : F = insert q₄ {q₁, q₂} :=
            (hErase4 u F q₁ q₂ q₄ hu_not hu_not_rest hIns').trans (hPerm3_3 q₁ q₂ q₄)
          exact ⟨t, ht_Lf, {q₁, q₂}, (hMemChex _).mpr ⟨x₀, x₁, x₂, h01, h02, h12, hf0_eq, rfl⟩,
            hF_eq⟩
        · rintro ⟨t, ht_Lf, s', hs', rfl⟩
          obtain ⟨ht, hf_dec⟩ := List.mem_filter.mp ht_Lf
          have hf_sub_t : f₀ ⊆ zhTetFinset t := of_decide_eq_true hf_dec
          obtain ⟨x₀, x₁, x₂, h01, h02, h12, hf0_eq, rfl⟩ := (hMemChex s').mp hs'
          have hd_card : (zhTetFinset t \ f₀).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hf_sub_t, hFC1.2.2.1 t ht, hf0_card]
          obtain ⟨x₃, hx₃_eq⟩ := Finset.card_eq_one.mp hd_card
          have hx₃_d : x₃ ∈ zhTetFinset t \ f₀ := by rw [hx₃_eq]; simp
          have hx₃_not : x₃ ∉ f₀ := (Finset.mem_sdiff.mp hx₃_d).2
          have h03 : x₀ ≠ x₃ := fun h => hx₃_not (by rw [← h, hf0_eq]; simp)
          have h13 : x₁ ≠ x₃ := fun h => hx₃_not (by rw [← h, hf0_eq]; simp)
          have h23 : x₂ ≠ x₃ := fun h => hx₃_not (by rw [← h, hf0_eq]; simp)
          have hT_eq : zhTetFinset t = {x₀, x₁, x₂, x₃} := by
            calc zhTetFinset t = zhTetFinset t \ f₀ ∪ f₀ :=
                  (Finset.sdiff_union_of_subset hf_sub_t).symm
              _ = {x₃} ∪ {x₀, x₁, x₂} := by rw [hx₃_eq, hf0_eq]
              _ = {x₀, x₁, x₂, x₃} := hUn1_3 x₀ x₁ x₂ x₃
          have hs4 : sOf (bOf_K (zhTetFinset t)) = zhTetFinset t :=
            hsOf_bOf (zhTetFinset t) ⟨x₀, hf_sub_t (by rw [hf0_eq]; simp)⟩
              ⟨t, ht, Finset.Subset.rfl⟩
          have hc4 : (sOf (bOf_K (zhTetFinset t))).card = 4 := by rw [hs4, hFC1.2.2.1 t ht]
          have hs'_props := hChex_props {bOf_K {x₀}, bOf_K {x₀, x₁}} hs'
          have hu_not_s' : u ∉ ({bOf_K {x₀}, bOf_K {x₀, x₁}} : Finset (Fin K_sd.n)) := by
            intro hu_s
            obtain ⟨i, hi_eq⟩ := hs'_props.2 u hu_s
            have hle2 := hCard_ghex i
            rw [← hi_eq] at hle2
            omega
          have hu_not :
              u ∉ insert (bOf_K (zhTetFinset t))
                ({bOf_K {x₀}, bOf_K {x₀, x₁}} : Finset (Fin K_sd.n)) := by
            intro hu_mem
            rcases Finset.mem_insert.mp hu_mem with rfl | h
            · omega
            · exact hu_not_s' h
          refine ⟨hu_not, t, ht, x₀, x₁, x₂, x₃, h01, h02, h03, h12, h13, h23, hT_eq, ?_⟩
          rw [← hf0_eq, hbOf_f0, ← hPerm3_3 (bOf_K {x₀}) (bOf_K {x₀, x₁}) (bOf_K (zhTetFinset t))]
          exact (hPerm4_3 _ _ _ _).symm
      refine ⟨?_, ?_⟩
      · intro hInt_f
        have hNot1 : L_f.length ≠ 1 := fun h1 =>
          hInt_f (hsOf_f0 ▸ hBdry_f0_iff.mpr h1)
        have hLen2 : L_f.length = 2 := by omega
        obtain ⟨t₁, t₂, hLf_eq⟩ := List.length_eq_two.mp hLen2
        have ht₁_in : t₁ ∈ K.tets := (List.mem_filter.mp (by rw [hLf_eq]; simp : t₁ ∈ L_f)).1
        have ht₂_in : t₂ ∈ K.tets := (List.mem_filter.mp (by rw [hLf_eq]; simp : t₂ ∈ L_f)).1
        have hT1_ne_T2 : zhTetFinset t₁ ≠ zhTetFinset t₂ := by
          rw [hLf_eq] at hNd_Lf
          simpa using hNd_Lf
        let p_a := bOf_K (zhTetFinset t₁)
        let p_b := bOf_K (zhTetFinset t₂)
        have hs_pa : sOf p_a = zhTetFinset t₁ :=
          hsOf_bOf (zhTetFinset t₁)
            (Finset.card_pos.mp (by rw [hFC1.2.2.1 t₁ ht₁_in]; decide))
            ⟨t₁, ht₁_in, Finset.Subset.rfl⟩
        have hs_pb : sOf p_b = zhTetFinset t₂ :=
          hsOf_bOf (zhTetFinset t₂)
            (Finset.card_pos.mp (by rw [hFC1.2.2.1 t₂ ht₂_in]; decide))
            ⟨t₂, ht₂_in, Finset.Subset.rfl⟩
        have hpa_ne_pb : p_a ≠ p_b := fun h => hT1_ne_T2
          (hs_pa.symm.trans ((congrArg sOf h).trans hs_pb))
        have hAvoid : ∀ s' ∈ C_hex, s'.card = 2 ∧ p_a ∉ s' ∧ p_b ∉ s' := by
          intro s' hs'
          obtain ⟨hc2, hVerts⟩ := hChex_props s' hs'
          refine ⟨hc2, fun hpa => ?_, fun hpb => ?_⟩
          · obtain ⟨i, hi⟩ := hVerts p_a hpa
            have hle := hCard_ghex i
            have hc4 : (sOf p_a).card = 4 := by rw [hs_pa, hFC1.2.2.1 t₁ ht₁_in]
            rw [← hi] at hle; omega
          · obtain ⟨i, hi⟩ := hVerts p_b hpb
            have hle := hCard_ghex i
            have hc4 : (sOf p_b).card = 4 := by rw [hs_pb, hFC1.2.2.1 t₂ ht₂_in]
            rw [← hi] at hle; omega
        let tris_susp := C_hex.flatMap (fun s' => [insert p_a s', insert p_b s'])
        have hSuspSph := hCycleSusp K_sd.n p_a p_b C_hex hpa_ne_pb hChex_ne hChex_nd
          hAvoid hChex_conn hChex_deg2
        have hToFinsetEq : tris_susp.toFinset = lkTris_u.toFinset := by
          ext F
          simp only [List.mem_toFinset, hMemLk_r3 F, hLf_eq, tris_susp, List.mem_flatMap,
            List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨fun ⟨s', hs', hcases⟩ => by
            rcases hcases with rfl | rfl
            · exact ⟨t₁, Or.inl rfl, s', hs', rfl⟩
            · exact ⟨t₂, Or.inr rfl, s', hs', rfl⟩,
            fun ⟨t, ht_cases, s', hs', hEq⟩ => by
              rcases ht_cases with rfl | rfl
              · exact ⟨s', hs', Or.inl hEq⟩
              · exact ⟨s', hs', Or.inr hEq⟩⟩
        have hPerm : tris_susp.Perm lkTris_u :=
          List.perm_of_nodup_nodup_toFinset_eq hSuspSph.1.2.1 hNd_lku hToFinsetEq
        exact (hPermSurf K_sd.n tris_susp lkTris_u hPerm).1 hSuspSph
      · intro hBdry_f
        have hLen1 : L_f.length = 1 := hBdry_f0_iff.mp (hsOf_f0 ▸ hBdry_f)
        obtain ⟨t₁, hLf_eq⟩ := List.length_eq_one_iff.mp hLen1
        have ht₁_in : t₁ ∈ K.tets := (List.mem_filter.mp (by rw [hLf_eq]; simp : t₁ ∈ L_f)).1
        let p_a := bOf_K (zhTetFinset t₁)
        have hs_pa : sOf p_a = zhTetFinset t₁ :=
          hsOf_bOf (zhTetFinset t₁)
            (Finset.card_pos.mp (by rw [hFC1.2.2.1 t₁ ht₁_in]; decide))
            ⟨t₁, ht₁_in, Finset.Subset.rfl⟩
        have hAvoid : ∀ s' ∈ C_hex, s'.card = 2 ∧ p_a ∉ s' := by
          intro s' hs'
          obtain ⟨hc2, hVerts⟩ := hChex_props s' hs'
          refine ⟨hc2, fun hpa => ?_⟩
          obtain ⟨i, hi⟩ := hVerts p_a hpa
          have hle := hCard_ghex i
          have hc4 : (sOf p_a).card = 4 := by rw [hs_pa, hFC1.2.2.1 t₁ ht₁_in]
          rw [← hi] at hle; omega
        let tris_cone := C_hex.map (fun s' => insert p_a s')
        have hConeD := hConeDisk K_sd.n p_a C_hex hChex_ne hChex_nd hAvoid hChex_conn hChex_deg2
        have hToFinsetEq : tris_cone.toFinset = lkTris_u.toFinset := by
          ext F
          simp only [List.mem_toFinset, hMemLk_r3 F, hLf_eq, tris_cone, List.mem_map,
            List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨fun ⟨s', hs', hEq⟩ => ⟨t₁, rfl, s', hs', hEq.symm⟩,
                 fun ⟨_, rfl, s', hs', hEq⟩ => ⟨s', hs', hEq.symm⟩⟩
        have hPerm : tris_cone.Perm lkTris_u :=
          List.perm_of_nodup_nodup_toFinset_eq hConeD.2.1 hNd_lku hToFinsetEq
        exact (hPermSurf K_sd.n tris_cone lkTris_u hPerm).2 hConeD
    · 
      refine ⟨?_, ?_⟩
      · intro _
        let T := zhTetFinset t_u0
        have hT_card : T.card = 4 := hFC1.2.2.1 t_u0 ht_u0
        have hsOf_T : sOf u = T :=
          Finset.eq_of_subset_of_card_le hu_sub0 (by rw [hc_u, hT_card])
        have hbOf_T : bOf_K T = u := by rw [← hsOf_T, hbOf_sOf]
        let g_t : Fin 4 → Fin K.n := ![t_u0.1, t_u0.2.1, t_u0.2.2.1, t_u0.2.2.2]
        have hUniv4 : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
        have hImg_gt : (Finset.univ : Finset (Fin 4)).image g_t = T := by
          rw [hUniv4]; simp [g_t, T, zhTetFinset]
        have hInjOn_gt : Set.InjOn g_t ↑(Finset.univ : Finset (Fin 4)) :=
          Finset.injOn_of_card_image_eq (by rw [hImg_gt, hT_card]; decide)
        have hg_t : Function.Injective g_t :=
          fun i j h => hInjOn_gt (Finset.mem_univ i) (Finset.mem_univ j) h
        let tris_tet4 : List (Finset (Fin 4)) := [{1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}]
        let bdryT := tris_tet4.map (fun f₀ => f₀.image g_t)
        have hSph_bdryT := (hRelabel 4 K.n tris_tet4 g_t hg_t).1 hTet4
        have hMem_bdryT : ∀ f : Finset (Fin K.n), f ∈ bdryT ↔ (f ⊆ T ∧ f.card = 3) := by
          intro f
          constructor
          · intro hf
            refine ⟨?_, hSph_bdryT.1.2.2.1 f hf⟩
            obtain ⟨f₀, _, rfl⟩ := List.mem_map.mp hf
            rw [← hImg_gt]
            exact Finset.image_subset_image (Finset.subset_univ f₀)
          · rintro ⟨hf_sub, hf_card⟩
            have hd_card : (T \ f).card = 1 := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hf_sub, hT_card, hf_card]
            obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hd_card
            have hw_d : w ∈ T \ f := by rw [hw_eq]; simp
            have hw_T : w ∈ T := (Finset.mem_sdiff.mp hw_d).1
            have hf_sdiff : f = T \ {w} := by
              ext z
              constructor
              · intro hz
                refine Finset.mem_sdiff.mpr ⟨hf_sub hz, ?_⟩
                simp only [Finset.mem_singleton]
                rintro rfl
                exact (Finset.mem_sdiff.mp hw_d).2 hz
              · intro hz
                obtain ⟨hzT, hzw⟩ := Finset.mem_sdiff.mp hz
                by_contra hzf
                have hzd : z ∈ T \ f := Finset.mem_sdiff.mpr ⟨hzT, hzf⟩
                rw [hw_eq] at hzd
                exact hzw hzd
            rw [← hImg_gt] at hw_T
            obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw_T
            let f₀ := (Finset.univ : Finset (Fin 4)).erase k
            have hf₀_mem : f₀ ∈ tris_tet4 := by fin_cases k <;> decide
            refine List.mem_map.mpr ⟨f₀, hf₀_mem, ?_⟩
            rw [hf_sdiff, ← hImg_gt, Finset.sdiff_singleton_eq_erase]
            exact Finset.image_erase hg_t Finset.univ k
        have hInj_bOfT : Set.InjOn bOf_K
            {s : Finset (Fin K.n) | s.Nonempty ∧ ∃ f ∈ bdryT, s ⊆ f} := by
          rintro s₁ ⟨hs₁_ne, f₁, hf₁, hs₁_f⟩ s₂ ⟨hs₂_ne, f₂, hf₂, hs₂_f⟩ hEq
          have hf₁_T : f₁ ⊆ T := ((hMem_bdryT f₁).mp hf₁).1
          have hf₂_T : f₂ ⊆ T := ((hMem_bdryT f₂).mp hf₂).1
          calc s₁ = sOf (bOf_K s₁) := (hsOf_bOf s₁ hs₁_ne ⟨t_u0, ht_u0, hs₁_f.trans hf₁_T⟩).symm
            _ = sOf (bOf_K s₂) := congrArg sOf hEq
            _ = s₂ := hsOf_bOf s₂ hs₂_ne ⟨t_u0, ht_u0, hs₂_f.trans hf₂_T⟩
        have hMem_sd1_T : ∀ F : Finset (Fin K_sd.n),
            F ∈ lkTris_u ↔
              ∃ f ∈ bdryT, ∃ x₀ x₁ x₂ : Fin K.n,
                x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₁ ≠ x₂ ∧
                f = {x₀, x₁, x₂} ∧
                F = {bOf_K {x₀}, bOf_K {x₀, x₁}, bOf_K f} := by
          intro F
          rw [hFlagLk_u F]
          constructor
          · rintro ⟨hu_not, t, ht, x₀, x₁, x₂, x₃, h01, h02, h03, h12, h13, h23, hT_eq, hIns⟩
            obtain ⟨hsub3, _, hc1, _, hc2, _, hc3, hs4, _⟩ :=
              hFlagEval t x₀ x₁ x₂ x₃ ht h01 h02 h03 h12 h13 h23 hT_eq
            let q₁ := bOf_K {x₀}
            let q₂ := bOf_K {x₀, x₁}
            let q₃ := bOf_K {x₀, x₁, x₂}
            let q₄ := bOf_K (zhTetFinset t)
            have hu_in_ins : u ∈ ({q₁, q₂, q₃, q₄} : Finset (Fin K_sd.n)) :=
              hIns ▸ Finset.mem_insert_self u F
            have hu_ne1 : u ≠ q₁ := fun h => by dsimp only [q₁] at h; rw [h] at hc_u; omega
            have hu_ne2 : u ≠ q₂ := fun h => by dsimp only [q₂] at h; rw [h] at hc_u; omega
            have hu_ne3 : u ≠ q₃ := fun h => by dsimp only [q₃] at h; rw [h] at hc_u; omega
            have hu_eq4 : u = q₄ := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in_ins
              rcases hu_in_ins with h | h | h | rfl
              · exact absurd h hu_ne1
              · exact absurd h hu_ne2
              · exact absurd h hu_ne3
              · rfl
            have hTt_eq : zhTetFinset t = T := by
              have hu_eq4' : u = bOf_K (zhTetFinset t) := hu_eq4
              rw [← hs4, ← hu_eq4', hsOf_T]
            have hu_not_rest : u ∉ ({q₁, q₂, q₃} : Finset (Fin K_sd.n)) := by
              simp [hu_ne1, hu_ne2, hu_ne3]
            have hIns' : insert u F = insert u ({q₁, q₂, q₃} : Finset (Fin K_sd.n)) := by
              calc insert u F = {q₁, q₂, q₃, q₄} := hIns
                _ = insert q₄ {q₁, q₂, q₃} := hPerm4_4 q₁ q₂ q₃ q₄
                _ = insert u {q₁, q₂, q₃} := by rw [hu_eq4]
            have hF_eq : F = {q₁, q₂, q₃} := hErase4 u F q₁ q₂ q₃ hu_not hu_not_rest hIns'
            have hf_mem : ({x₀, x₁, x₂} : Finset (Fin K.n)) ∈ bdryT :=
              (hMem_bdryT _).mpr ⟨hTt_eq ▸ hsub3, by simp [h01, h02, h12]⟩
            exact ⟨{x₀, x₁, x₂}, hf_mem, x₀, x₁, x₂, h01, h02, h12, rfl, hF_eq⟩
          · rintro ⟨f, hf, x₀, x₁, x₂, h01, h02, h12, hf_eq, rfl⟩
            obtain ⟨hf_sub, hf_card⟩ := (hMem_bdryT f).mp hf
            have hd_card : (T \ f).card = 1 := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hf_sub, hT_card, hf_card]
            obtain ⟨x₃, hx₃_eq⟩ := Finset.card_eq_one.mp hd_card
            have hx₃_not : x₃ ∉ f := (Finset.mem_sdiff.mp (by rw [hx₃_eq]; simp)).2
            have h03 : x₀ ≠ x₃ := fun h => hx₃_not (by rw [← h, hf_eq]; simp)
            have h13 : x₁ ≠ x₃ := fun h => hx₃_not (by rw [← h, hf_eq]; simp)
            have h23 : x₂ ≠ x₃ := fun h => hx₃_not (by rw [← h, hf_eq]; simp)
            have hT_eq : zhTetFinset t_u0 = {x₀, x₁, x₂, x₃} := by
              calc T = T \ f ∪ f := (Finset.sdiff_union_of_subset hf_sub).symm
                _ = {x₃} ∪ {x₀, x₁, x₂} := by rw [hx₃_eq, hf_eq]
                _ = {x₀, x₁, x₂, x₃} := hUn1_3 x₀ x₁ x₂ x₃
            obtain ⟨_, _, hc1, _, hc2, _, hc3, _, _⟩ :=
              hFlagEval t_u0 x₀ x₁ x₂ x₃ ht_u0 h01 h02 h03 h12 h13 h23 hT_eq
            have hc3' : (sOf (bOf_K f)).card = 3 := by rw [hf_eq]; exact hc3
            have hu_not :
                u ∉ ({bOf_K {x₀}, bOf_K {x₀, x₁}, bOf_K f} : Finset (Fin K_sd.n)) := by
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rintro (rfl | rfl | rfl) <;> omega
            refine ⟨hu_not, t_u0, ht_u0, x₀, x₁, x₂, x₃, h01, h02, h03, h12, h13, h23,
              hT_eq, ?_⟩
            change insert u {bOf_K {x₀}, bOf_K {x₀, x₁}, bOf_K f} =
              {bOf_K {x₀}, bOf_K {x₀, x₁}, bOf_K {x₀, x₁, x₂}, bOf_K T}
            rw [← hf_eq, hbOf_T]
            exact (hPerm4_4 _ _ _ _).symm
        exact (hSurfSd1 K.n K_sd.n bdryT bOf_K lkTris_u hSph_bdryT.1.2.1 hSph_bdryT.1.2.2.1
          hInj_bOfT hNd_lku hMem_sd1_T).1 hSph_bdryT
      · rintro ⟨f_b, hf_b, hsub⟩
        have hle : (sOf u).card ≤ f_b.card := Finset.card_le_card hsub
        rw [hc_u, hf_b.1] at hle
        omega

  
  have hLinkByRank := hLinkGen lkTris hNodup_lk hFlagLk
  refine ⟨fun hInt_sd => hLinkByRank.1 fun hEx_f => ?_,
    fun hBu => ⟨hLinkByRank.2 (hBdryVert_iff.mp hBu), hBdryEdges_iff, hZeroChords hBu⟩⟩
  obtain ⟨F_b, hFb, huFb⟩ := hBdryVert_iff.mpr hEx_f
  exact hInt_sd F_b hFb huFb


theorem cut2sh_combman3_full_sd1_fc1_and_carrier : ((∀ (n m : ℕ) (tris : List (Finset (Fin n))) (g : Fin n → Fin m),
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
              ∃ e ∈ surf2BdryEdges n tris, e' = e.image g)) ∧
      (∀ (m : ℕ) (p_a p_b : Fin m) (C : List (Finset (Fin m))),
        p_a ≠ p_b →
        C ≠ [] →
        C.Nodup →
        (∀ s ∈ C, s.card = 2 ∧ p_a ∉ s ∧ p_b ∉ s) →
        let V_C := Finset.univ.filter (fun u : Fin m => ∃ s ∈ C, u ∈ s)
        let tris_susp := C.flatMap (fun s => [insert p_a s, insert p_b s])
        IsSimpleGraphConn V_C C →
        (∀ u ∈ V_C, (C.filter (fun s => decide (u ∈ s))).length = 2) →
        IsClosedCombSurf2 m tris_susp ∧
        IsSimpleGraphConn (surf2Verts m tris_susp) tris_susp ∧
        ((surf2Verts m tris_susp).card : ℤ) - ((surf2Edges m tris_susp).card : ℤ) +
          (tris_susp.length : ℤ) = 2)) →
    (∀ (N m : ℕ) (tris : List (Finset (Fin N))) (bOf : Finset (Fin N) → Fin m)
        (tris_sd : List (Finset (Fin m))),
      tris.Nodup →
      (∀ f ∈ tris, f.card = 3) →
      Set.InjOn bOf {s : Finset (Fin N) | s.Nonempty ∧ ∃ f ∈ tris, s ⊆ f} →
      tris_sd.Nodup →
      (∀ F : Finset (Fin m),
        F ∈ tris_sd ↔
          ∃ f ∈ tris, ∃ x₀ x₁ x₂ : Fin N,
            x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₁ ≠ x₂ ∧
            f = {x₀, x₁, x₂} ∧
            F = {bOf {x₀}, bOf {x₀, x₁}, bOf f}) →
      ((IsClosedCombSurf2 N tris ∧
        IsSimpleGraphConn (surf2Verts N tris) tris ∧
        ((surf2Verts N tris).card : ℤ) - ((surf2Edges N tris).card : ℤ) + (tris.length : ℤ) = 2) →
        IsClosedCombSurf2 m tris_sd ∧
        IsSimpleGraphConn (surf2Verts m tris_sd) tris_sd ∧
        ((surf2Verts m tris_sd).card : ℤ) - ((surf2Edges m tris_sd).card : ℤ) +
          (tris_sd.length : ℤ) = 2) ∧
      (IsCombDisk2 N tris →
        IsCombDisk2 m tris_sd ∧
        ∀ E' : Finset (Fin m),
          E' ∈ surf2BdryEdges m tris_sd ↔
            ∃ e ∈ surf2BdryEdges N tris, ∃ v ∈ e, E' = {bOf {v}, bOf e})) →
    ∀ (K : ZHCombMan3),
      IsFC1CombMan3 K →
      let D_K : CombMan3 := { n := K.n, pos := fun _ => 0, tets := K.tets, oldBdry := [] }
      let K_sd : ZHCombMan3 := { n := sdVertCard D_K, tets := sdTets D_K }
      let π_sd : (Fin K_sd.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) := sdInclusion D_K
      let sOf : Fin K_sd.n → Finset (Fin K.n) := sdSimplexDef D_K
      Function.Injective sOf ∧
      (∀ u : Fin K_sd.n,
        (sOf u).Nonempty ∧
        (∃ t ∈ K.tets, sOf u ⊆ zhTetFinset t) ∧
        π_sd (Pi.single u 1) = simpBarycenter K.n (sOf u)) ∧
      (∀ s : Finset (Fin K.n),
        s.Nonempty → (∃ t ∈ K.tets, s ⊆ zhTetFinset t) → ∃ u : Fin K_sd.n, sOf u = s) ∧
      (∀ S : Finset (Fin K_sd.n),
        (∃ t_sd ∈ K_sd.tets, S ⊆ zhTetFinset t_sd) ↔
          (∃ t ∈ K.tets,
            (∀ u ∈ S, sOf u ⊆ zhTetFinset t) ∧
            (∀ u ∈ S, ∀ v ∈ S, sOf u ⊆ sOf v ∨ sOf v ⊆ sOf u))) ∧
      (∀ F_sd : Finset (Fin K_sd.n),
        K_sd.isBdryFace F_sd ↔
          ∃ f_b : Finset (Fin K.n), K.isBdryFace f_b ∧
            ∃ x₀ x₁ : Fin K.n, x₀ ∈ f_b ∧ x₁ ∈ f_b ∧ x₀ ≠ x₁ ∧
              F_sd.image sOf = {{x₀}, {x₀, x₁}, f_b}) ∧
      IsFC1CombMan3 K_sd ∧
      (∀ w ∈ K_sd.carrier, sdPsi D_K (π_sd w) = w) ∧
      (∀ z ∈ K.carrier, sdPsi D_K z ∈ K_sd.carrier ∧ π_sd (sdPsi D_K z) = z) ∧
      Set.InjOn π_sd K_sd.carrier ∧
      π_sd '' K_sd.carrier = K.carrier ∧
      π_sd '' K_sd.bdryCarrier = K.bdryCarrier ∧
      (∀ t_sd ∈ K_sd.tets,
        ∃ t ∈ K.tets,
          (∀ u ∈ zhTetFinset t_sd, sOf u ⊆ zhTetFinset t) ∧
          π_sd '' zhSimplexCarrier K_sd.n (zhTetFinset t_sd) ⊆
            zhSimplexCarrier K.n (zhTetFinset t)) :=
by
  intro hRelabelSusp hSurfSd1 K hFC1 D_K K_sd π_sd sOf

  
  have hInj_sOf : Function.Injective sOf := by
    intro u₁ u₂ hEq
    exact (sdVertEquiv D_K).symm.injective (Subtype.ext hEq)

  have hu_props : ∀ u : Fin K_sd.n,
      (sOf u).Nonempty ∧
      (∃ t ∈ K.tets, sOf u ⊆ zhTetFinset t) ∧
      π_sd (Pi.single u 1) = simpBarycenter K.n (sOf u) := by
    intro u
    have hu_mem : sOf u ∈ sdVertFinset D_K := ((sdVertEquiv D_K).symm u).2
    obtain ⟨_, hs_ne, t, ht, hs_sub⟩ := Finset.mem_filter.mp hu_mem
    refine ⟨hs_ne, ⟨t, ht, hs_sub⟩, ?_⟩
    ext i
    let e_u : Fin K_sd.n → ℝ := Pi.single u 1
    change ∑ v : Fin K_sd.n, e_u v * simpBarycenter K.n (sOf v) i =
      simpBarycenter K.n (sOf u) i
    rw [Finset.sum_eq_single u]
    · simp [e_u, Pi.single_eq_same]
    · intro v _ hvu
      simp [e_u, Pi.single_eq_of_ne hvu]
    · intro hu_univ
      exact absurd (Finset.mem_univ u) hu_univ

  have hSurj_sOf : ∀ s : Finset (Fin K.n),
      s.Nonempty → (∃ t ∈ K.tets, s ⊆ zhTetFinset t) → ∃ u : Fin K_sd.n, sOf u = s := by
    intro s hs_ne hs_ex
    have hs_mem : s ∈ sdVertFinset D_K :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs_ne, hs_ex⟩
    refine ⟨sdVertEquiv D_K ⟨s, hs_mem⟩, ?_⟩
    change ((sdVertEquiv D_K).symm (sdVertEquiv D_K ⟨s, hs_mem⟩)).1 = s
    rw [Equiv.symm_apply_apply]

  
  have hGraphPerm : ∀ {m : ℕ} (V : Finset (Fin m)) {L₁ L₂ : List (Finset (Fin m))},
      L₁.Perm L₂ → (IsSimpleGraphConn V L₁ ↔ IsSimpleGraphConn V L₂) := by
    intro m V L₁ L₂ hP
    have hRel : (fun a b : Fin m => ∃ c ∈ L₁, a ∈ c ∧ b ∈ c) =
        (fun a b : Fin m => ∃ c ∈ L₂, a ∈ c ∧ b ∈ c) := by
      funext a b
      exact propext ⟨fun ⟨c, hc, ha, hb⟩ => ⟨c, hP.mem_iff.mp hc, ha, hb⟩,
        fun ⟨c, hc, ha, hb⟩ => ⟨c, hP.mem_iff.mpr hc, ha, hb⟩⟩
    dsimp [IsSimpleGraphConn]
    rw [hRel]

  have hSurfVertsPerm : ∀ {m : ℕ} {tris₁ tris₂ : List (Finset (Fin m))},
      tris₁.Perm tris₂ → surf2Verts m tris₁ = surf2Verts m tris₂ := by
    intro m tris₁ tris₂ hP
    ext v
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨f, hf, hv⟩ => ⟨f, hP.mem_iff.mp hf, hv⟩,
           fun ⟨f, hf, hv⟩ => ⟨f, hP.mem_iff.mpr hf, hv⟩⟩

  have hSurfEdgesPerm : ∀ {m : ℕ} {tris₁ tris₂ : List (Finset (Fin m))},
      tris₁.Perm tris₂ → surf2Edges m tris₁ = surf2Edges m tris₂ := by
    intro m tris₁ tris₂ hP
    ext e
    simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hc, f, hf, he⟩ => ⟨hc, f, hP.mem_iff.mp hf, he⟩,
           fun ⟨hc, f, hf, he⟩ => ⟨hc, f, hP.mem_iff.mpr hf, he⟩⟩

  have hSurfBdryPerm : ∀ {m : ℕ} {tris₁ tris₂ : List (Finset (Fin m))},
      tris₁.Perm tris₂ → surf2BdryEdges m tris₁ = surf2BdryEdges m tris₂ := by
    intro m tris₁ tris₂ hP
    ext e
    simp only [surf2BdryEdges, Finset.mem_filter, hSurfEdgesPerm hP,
      (hP.filter (fun f => decide (e ⊆ f))).length_eq]

  have hGraphConnEq : ∀ {m : ℕ} {V₁ V₂ : Finset (Fin m)} {L₁ L₂ : List (Finset (Fin m))},
      (∀ u : Fin m, u ∈ V₁ ↔ u ∈ V₂) → L₁.Perm L₂ →
      IsSimpleGraphConn V₁ L₁ → IsSimpleGraphConn V₂ L₂ := by
    intro m V₁ V₂ L₁ L₂ hV hLP hC
    have hVEq : V₁ = V₂ := Finset.ext hV
    rw [← hVEq]
    exact (hGraphPerm V₁ hLP).mp hC

  have hPermSurf : ∀ (m : ℕ) (tris₁ tris₂ : List (Finset (Fin m))),
      tris₁.Perm tris₂ →
      (((IsClosedCombSurf2 m tris₁ ∧
          IsSimpleGraphConn (surf2Verts m tris₁) tris₁ ∧
          ((surf2Verts m tris₁).card : ℤ) - ((surf2Edges m tris₁).card : ℤ) +
            (tris₁.length : ℤ) = 2) →
          IsClosedCombSurf2 m tris₂ ∧
          IsSimpleGraphConn (surf2Verts m tris₂) tris₂ ∧
          ((surf2Verts m tris₂).card : ℤ) - ((surf2Edges m tris₂).card : ℤ) +
            (tris₂.length : ℤ) = 2) ∧
        (IsCombDisk2 m tris₁ → IsCombDisk2 m tris₂)) := by
    intro m tris₁ tris₂ hP
    have hNe : tris₁ ≠ [] → tris₂ ≠ [] := by
      intro h₁ h₂
      subst h₂
      exact h₁ hP.eq_nil
    constructor
    · rintro ⟨⟨hNe₁, hNd₁, hCard₁, hMult₁, hLk₁⟩, hConn₁, hChi₁⟩
      refine ⟨⟨hNe hNe₁, hP.nodup_iff.mp hNd₁,
        fun f hf => hCard₁ f (hP.mem_iff.mpr hf), ?_, ?_⟩, ?_, ?_⟩
      · intro e he
        rw [← (hP.filter (fun f => decide (e ⊆ f))).length_eq]
        exact hMult₁ e (hSurfEdgesPerm hP ▸ he)
      · intro v hv
        obtain ⟨hLkConn, hLkDeg⟩ := hLk₁ v (hSurfVertsPerm hP ▸ hv)
        have hLkP :
            ((tris₁.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})).Perm
              ((tris₂.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})) :=
          (hP.filter _).map _
        refine ⟨hGraphConnEq ?_ hLkP hLkConn, fun u hu => ?_⟩
        · intro u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨s, hs, hu'⟩ => ⟨s, hLkP.mem_iff.mp hs, hu'⟩,
                 fun ⟨s, hs, hu'⟩ => ⟨s, hLkP.mem_iff.mpr hs, hu'⟩⟩
        · rw [← (hLkP.filter (fun s => decide (u ∈ s))).length_eq]
          refine hLkDeg u ?_
          obtain ⟨_, s, hs, hu'⟩ := Finset.mem_filter.mp hu
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, s, hLkP.mem_iff.mpr hs, hu'⟩
      · rw [← hSurfVertsPerm hP]
        exact (hGraphPerm _ hP).mp hConn₁
      · rw [← hSurfVertsPerm hP, ← hSurfEdgesPerm hP, ← hP.length_eq]
        exact hChi₁
    · rintro ⟨hNe₁, hNd₁, hCard₁, hMult₁, hLk₁, hConn₁, hBdryNe₁, hBdryConn₁, hChi₁⟩
      refine ⟨hNe hNe₁, hP.nodup_iff.mp hNd₁,
        fun f hf => hCard₁ f (hP.mem_iff.mpr hf), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he
        rw [← (hP.filter (fun f => decide (e ⊆ f))).length_eq]
        exact hMult₁ e (hSurfEdgesPerm hP ▸ he)
      · intro v hv
        obtain ⟨hLkConn, hLkBdry, hLkInt⟩ := hLk₁ v (hSurfVertsPerm hP ▸ hv)
        have hLkP :
            ((tris₁.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})).Perm
              ((tris₂.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})) :=
          (hP.filter _).map _
        have hDegEq : ∀ u : Fin m,
            (((tris₁.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})).filter
              (fun s => decide (u ∈ s))).length =
            (((tris₂.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})).filter
              (fun s => decide (u ∈ s))).length :=
          fun u => (hLkP.filter _).length_eq
        refine ⟨hGraphConnEq ?_ hLkP hLkConn, ?_, ?_⟩
        · intro u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨s, hs, hu'⟩ => ⟨s, hLkP.mem_iff.mp hs, hu'⟩,
                 fun ⟨s, hs, hu'⟩ => ⟨s, hLkP.mem_iff.mpr hs, hu'⟩⟩
        · intro hvB
          have hvB₁ : ∃ e ∈ surf2BdryEdges m tris₁, v ∈ e := by
            rwa [hSurfBdryPerm hP]
          obtain ⟨hCard2, hDeg12⟩ := hLkBdry hvB₁
          refine ⟨?_, fun u hu => ?_⟩
          · rw [← hCard2]
            refine congrArg Finset.card (Finset.ext fun u => ?_)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hDegEq u]
            exact ⟨fun ⟨⟨s, hs, hu'⟩, hd⟩ => ⟨⟨s, hLkP.mem_iff.mpr hs, hu'⟩, hd⟩,
                   fun ⟨⟨s, hs, hu'⟩, hd⟩ => ⟨⟨s, hLkP.mem_iff.mp hs, hu'⟩, hd⟩⟩
          · rw [← hDegEq u]
            refine hDeg12 u ?_
            obtain ⟨_, s, hs, hu'⟩ := Finset.mem_filter.mp hu
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, s, hLkP.mem_iff.mpr hs, hu'⟩
        · intro hvInt u hu
          have hvInt₁ : ¬ ∃ e ∈ surf2BdryEdges m tris₁, v ∈ e := by
            rwa [hSurfBdryPerm hP]
          rw [← hDegEq u]
          refine hLkInt hvInt₁ u ?_
          obtain ⟨_, s, hs, hu'⟩ := Finset.mem_filter.mp hu
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, s, hLkP.mem_iff.mpr hs, hu'⟩
      · rw [← hSurfVertsPerm hP]
        exact (hGraphPerm _ hP).mp hConn₁
      · rwa [← hSurfBdryPerm hP]
      · simp only [← hSurfBdryPerm hP]
        exact hBdryConn₁
      · rw [← hSurfVertsPerm hP, ← hSurfEdgesPerm hP, ← hP.length_eq]
        exact hChi₁

  have hTet4 :
      let tris_tet4 : List (Finset (Fin 4)) := [{1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}]
      IsClosedCombSurf2 4 tris_tet4 ∧
      IsSimpleGraphConn (surf2Verts 4 tris_tet4) tris_tet4 ∧
      ((surf2Verts 4 tris_tet4).card : ℤ) - ((surf2Edges 4 tris_tet4).card : ℤ) +
        (tris_tet4.length : ℤ) = 2 := by
    intro tris_tet4
    have hFaceMem4 : ∀ u v : Fin 4, u ≠ v → ∃ c ∈ tris_tet4, u ∈ c ∧ v ∈ c := by decide
    refine ⟨⟨by decide, by decide, by decide, by decide, ?_⟩, ?_, by decide⟩
    · intro v _
      fin_cases v <;> refine ⟨⟨by decide, fun a ha b hb => ?_⟩, by decide⟩ <;>
        (by_cases hab : a = b
         · subst hab; exact Relation.ReflTransGen.refl
         · fin_cases a <;> fin_cases b <;>
             first
               | exact absurd rfl hab
               | exact absurd ha (by decide)
               | exact absurd hb (by decide)
               | exact Relation.ReflTransGen.single ⟨{0, 1}, by decide, by decide, by decide⟩
               | exact Relation.ReflTransGen.single ⟨{0, 2}, by decide, by decide, by decide⟩
               | exact Relation.ReflTransGen.single ⟨{0, 3}, by decide, by decide, by decide⟩
               | exact Relation.ReflTransGen.single ⟨{1, 2}, by decide, by decide, by decide⟩
               | exact Relation.ReflTransGen.single ⟨{1, 3}, by decide, by decide, by decide⟩
               | exact Relation.ReflTransGen.single ⟨{2, 3}, by decide, by decide, by decide⟩)
    · refine ⟨⟨0, by decide⟩, fun u _ v _ => ?_⟩
      by_cases huv : u = v
      · subst huv
        exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single (hFaceMem4 u v huv)

  
  obtain ⟨hConeDisk, hPathSuspDisk⟩ := cut2sh_sd1_surf2_cone_and_path_susp
  have hFlags :
      (∀ S : Finset (Fin K_sd.n),
        (∃ t_sd ∈ K_sd.tets, S ⊆ zhTetFinset t_sd) ↔
          (∃ t ∈ K.tets,
            (∀ u ∈ S, sOf u ⊆ zhTetFinset t) ∧
            (∀ u ∈ S, ∀ v ∈ S, sOf u ⊆ sOf v ∨ sOf v ⊆ sOf u))) ∧
      (∀ F_sd : Finset (Fin K_sd.n),
        K_sd.isBdryFace F_sd ↔
          ∃ f_b : Finset (Fin K.n), K.isBdryFace f_b ∧
            ∃ x₀ x₁ : Fin K.n, x₀ ∈ f_b ∧ x₁ ∈ f_b ∧ x₀ ≠ x₁ ∧
              F_sd.image sOf = {{x₀}, {x₀, x₁}, f_b}) ∧
      K_sd.tets ≠ [] ∧
      (K_sd.tets.map zhTetFinset).Nodup ∧
      (∀ t_sd ∈ K_sd.tets, (zhTetFinset t_sd).card = 4) ∧
      (∀ u : Fin K_sd.n, ∃ t_sd ∈ K_sd.tets, u ∈ zhTetFinset t_sd) ∧
      (∀ F_sd : Finset (Fin K_sd.n),
        F_sd.card = 3 →
        (∃ t_sd ∈ K_sd.tets, F_sd ⊆ zhTetFinset t_sd) →
        (K_sd.tets.filter (fun t_sd => decide (F_sd ⊆ zhTetFinset t_sd))).length = 1 ∨
        (K_sd.tets.filter (fun t_sd => decide (F_sd ⊆ zhTetFinset t_sd))).length = 2) ∧
      (∀ t₁ ∈ K_sd.tets, ∀ t₂ ∈ K_sd.tets, t₁ ≠ t₂ →
        ∀ a b c : Fin K_sd.n,
          ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true)) :=
    cut2sh_sd1_flags_facets_and_orient K hFC1
  obtain ⟨hChain, hBdry_iff, hNe_sd, hNodup_sd, hCard4_sd, hCov_sd, hMult_sd, hOrient_sd⟩ :=
    hFlags
  have hLinks_sd :=
    cut2sh_sd1_links_and_zero_bdry_chords hRelabelSusp hSurfSd1
      ⟨hPermSurf, hTet4, hConeDisk, hPathSuspDisk⟩
      K K_sd sOf hFC1 hNodup_sd hCard4_sd hInj_sOf
      (fun u => ⟨(hu_props u).1, (hu_props u).2.1⟩)
      hSurj_sOf hChain hBdry_iff
  have hFC1_sd : IsFC1CombMan3 K_sd :=
    ⟨hNe_sd, hNodup_sd, hCard4_sd, hCov_sd, hMult_sd, hOrient_sd, hLinks_sd⟩

  
  have hBaryNonneg : ∀ (s : Finset (Fin K.n)) (i : Fin K.n),
      0 ≤ simpBarycenter K.n s i := by
    intro s i
    dsimp [simpBarycenter]
    split_ifs
    · positivity
    · exact le_rfl

  have hBarySum : ∀ (s : Finset (Fin K.n)), s.Nonempty →
      ∑ i : Fin K.n, simpBarycenter K.n s i = 1 := by
    intro s hs
    have hcard_pos : 0 < s.card := Finset.card_pos.mpr hs
    have hcard_ne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcard_pos)
    calc ∑ i : Fin K.n, simpBarycenter K.n s i
        = ∑ i ∈ s, simpBarycenter K.n s i := by
            refine (Finset.sum_subset (Finset.subset_univ s) ?_).symm
            intro i _ hi
            simp [simpBarycenter, hi]
      _ = ∑ _i ∈ s, (1 : ℝ) / (s.card : ℝ) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            simp [simpBarycenter, hi]
      _ = (s.card : ℝ) * ((1 : ℝ) / (s.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := mul_one_div_cancel hcard_ne

  have hSimpImg : ∀ (S : Finset (Fin K_sd.n)) (A : Finset (Fin K.n)),
      (∀ u ∈ S, sOf u ⊆ A) →
      ∀ w ∈ zhSimplexCarrier K_sd.n S, π_sd w ∈ zhSimplexCarrier K.n A := by
    intro S A hSub w ⟨hw_nonneg, hw_sum, hw_supp⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      change 0 ≤ ∑ u : Fin K_sd.n, w u * simpBarycenter K.n (sOf u) i
      exact Finset.sum_nonneg fun u _ => mul_nonneg (hw_nonneg u) (hBaryNonneg (sOf u) i)
    · change (∑ i : Fin K.n, ∑ u : Fin K_sd.n, w u * simpBarycenter K.n (sOf u) i) = 1
      rw [Finset.sum_comm]
      calc ∑ u : Fin K_sd.n, ∑ i : Fin K.n, w u * simpBarycenter K.n (sOf u) i
          = ∑ u : Fin K_sd.n, w u * (∑ i : Fin K.n, simpBarycenter K.n (sOf u) i) := by
              refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ u : Fin K_sd.n, w u * 1 := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [hBarySum (sOf u) (hu_props u).1]
        _ = ∑ u : Fin K_sd.n, w u := by simp
        _ = 1 := hw_sum
    · intro i hiA
      change (∑ u : Fin K_sd.n, w u * simpBarycenter K.n (sOf u) i) = 0
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases huS : u ∈ S
      · have hi_not : i ∉ sOf u := fun his => hiA (hSub u huS his)
        simp [simpBarycenter, hi_not]
      · rw [hw_supp u huS, zero_mul]

  have hTet_carr : ∀ t_sd ∈ K_sd.tets,
      ∃ t ∈ K.tets,
        (∀ u ∈ zhTetFinset t_sd, sOf u ⊆ zhTetFinset t) ∧
        π_sd '' zhSimplexCarrier K_sd.n (zhTetFinset t_sd) ⊆
          zhSimplexCarrier K.n (zhTetFinset t) := by
    intro t_sd ht_sd
    obtain ⟨t, ht, hSub_t, _⟩ := (hChain (zhTetFinset t_sd)).mp ⟨t_sd, ht_sd, Finset.Subset.rfl⟩
    refine ⟨t, ht, hSub_t, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hSimpImg (zhTetFinset t_sd) (zhTetFinset t) hSub_t w hw

  have hOutMax_nonneg : ∀ (s : Finset (Fin K.n)) (z : Fin K.n → ℝ),
      0 ≤ sdOutMax K.n s z := by
    intro s z
    unfold sdOutMax
    split_ifs with h
    · exact le_max_left 0 _
    · exact le_rfl

  have hOutMax_ge : ∀ (s : Finset (Fin K.n)) (z : Fin K.n → ℝ) (y : Fin K.n),
      y ∉ s → z y ≤ sdOutMax K.n s z := by
    intro s z y hy
    have hy_mem : y ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
    have hne : (Finset.univ \ s).Nonempty := ⟨y, hy_mem⟩
    unfold sdOutMax
    rw [dif_pos hne]
    exact le_trans (Finset.le_sup' z hy_mem) (le_max_right 0 _)

  have hOutMax_le : ∀ (s : Finset (Fin K.n)) (z : Fin K.n → ℝ) (B : ℝ),
      0 ≤ B → (∀ y : Fin K.n, y ∉ s → z y ≤ B) → sdOutMax K.n s z ≤ B := by
    intro s z B hB hAll
    unfold sdOutMax
    split_ifs with h
    · refine max_le hB (Finset.sup'_le h z ?_)
      intro y hy
      exact hAll y (Finset.mem_sdiff.mp hy).2
    · exact hB

  have hSdPsi_eq : ∀ (z : Fin K.n → ℝ) (u : Fin K_sd.n)
      (s : Finset (Fin K.n)) (hs : s.Nonempty),
      sOf u = s →
      sdPsi D_K z u = (s.card : ℝ) * max (0 : ℝ) (s.inf' hs z - sdOutMax K.n s z) := by
    intro z u s hs hEq
    change (sdSimplexDef D_K u).card *
      max (0 : ℝ) ((sdSimplexDef D_K u).inf' _ z - sdOutMax D_K.n (sdSimplexDef D_K u) z) = _
    change sdSimplexDef D_K u = s at hEq
    subst hEq
    rfl

  have hSdPsiEval : ∀ (x₀ x₁ x₂ x₃ : Fin K.n) (u₁ u₂ u₃ u₄ : Fin K_sd.n) (z : Fin K.n → ℝ),
      x₀ ≠ x₁ → x₀ ≠ x₂ → x₀ ≠ x₃ → x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      sOf u₁ = {x₀} →
      sOf u₂ = {x₀, x₁} →
      sOf u₃ = {x₀, x₁, x₂} →
      sOf u₄ = {x₀, x₁, x₂, x₃} →
      z x₁ ≤ z x₀ → z x₂ ≤ z x₁ → z x₃ ≤ z x₂ → 0 ≤ z x₃ →
      (∀ y : Fin K.n, y ∉ ({x₀, x₁, x₂, x₃} : Finset (Fin K.n)) → z y = 0) →
      sdPsi D_K z u₁ = z x₀ - z x₁ ∧
      sdPsi D_K z u₂ = 2 * (z x₁ - z x₂) ∧
      sdPsi D_K z u₃ = 3 * (z x₂ - z x₃) ∧
      sdPsi D_K z u₄ = 4 * z x₃ ∧
      (∀ u : Fin K_sd.n, u ∉ ({u₁, u₂, u₃, u₄} : Finset (Fin K_sd.n)) → sdPsi D_K z u = 0) := by
    intro x₀ x₁ x₂ x₃ u₁ u₂ u₃ u₄ z
      h01 h02 h03 h12 h13 h23 hu₁ hu₂ hu₃ hu₄ hz10 hz21 hz32 hz3_nn hz_out
    let s₁ : Finset (Fin K.n) := {x₀}
    let s₂ : Finset (Fin K.n) := {x₀, x₁}
    let s₃ : Finset (Fin K.n) := {x₀, x₁, x₂}
    let s₄ : Finset (Fin K.n) := {x₀, x₁, x₂, x₃}
    have hs₁_ne : s₁.Nonempty := ⟨x₀, by simp [s₁]⟩
    have hs₂_ne : s₂.Nonempty := ⟨x₀, by simp [s₂]⟩
    have hs₃_ne : s₃.Nonempty := ⟨x₀, by simp [s₃]⟩
    have hs₄_ne : s₄.Nonempty := ⟨x₀, by simp [s₄]⟩
    have hs₁_card : s₁.card = 1 := by simp [s₁]
    have hs₂_card : s₂.card = 2 := by simp [s₂, h01]
    have hs₃_card : s₃.card = 3 := by simp [s₃, h01, h02, h12]
    have hs₄_card : s₄.card = 4 := by simp [s₄, h01, h02, h03, h12, h13, h23]
    have hinf₁ : s₁.inf' hs₁_ne z = z x₀ := by
      refine le_antisymm (Finset.inf'_le z (by simp [s₁])) (Finset.le_inf' hs₁_ne z ?_)
      intro y hy; simp [s₁] at hy; subst hy; exact le_rfl
    have hinf₂ : s₂.inf' hs₂_ne z = z x₁ := by
      refine le_antisymm (Finset.inf'_le z (by simp [s₂])) (Finset.le_inf' hs₂_ne z ?_)
      intro y hy; simp [s₂] at hy; rcases hy with rfl | rfl <;> linarith
    have hinf₃ : s₃.inf' hs₃_ne z = z x₂ := by
      refine le_antisymm (Finset.inf'_le z (by simp [s₃])) (Finset.le_inf' hs₃_ne z ?_)
      intro y hy; simp [s₃] at hy; rcases hy with rfl | rfl | rfl <;> linarith
    have hinf₄ : s₄.inf' hs₄_ne z = z x₃ := by
      refine le_antisymm (Finset.inf'_le z (by simp [s₄])) (Finset.le_inf' hs₄_ne z ?_)
      intro y hy; simp [s₄] at hy; rcases hy with rfl | rfl | rfl | rfl <;> linarith
    have hout₁ : sdOutMax K.n s₁ z = z x₁ := by
      refine le_antisymm (hOutMax_le s₁ z (z x₁) (by linarith) ?_)
        (hOutMax_ge s₁ z x₁ (by simp [s₁, h01.symm]))
      intro y hy
      by_cases hy4 : y ∈ s₄
      · simp [s₄] at hy4; simp [s₁] at hy
        rcases hy4 with rfl | rfl | rfl | rfl
        · contradiction
        · exact le_rfl
        · linarith
        · linarith
      · rw [hz_out y hy4]; linarith
    have hout₂ : sdOutMax K.n s₂ z = z x₂ := by
      refine le_antisymm (hOutMax_le s₂ z (z x₂) (by linarith) ?_)
        (hOutMax_ge s₂ z x₂ (by simp [s₂, h02.symm, h12.symm]))
      intro y hy
      by_cases hy4 : y ∈ s₄
      · simp [s₄] at hy4; simp [s₂] at hy
        rcases hy4 with rfl | rfl | rfl | rfl
        · exact absurd trivial (by simp at hy)
        · exact absurd trivial (by simp at hy)
        · exact le_rfl
        · linarith
      · rw [hz_out y hy4]; linarith
    have hout₃ : sdOutMax K.n s₃ z = z x₃ := by
      refine le_antisymm (hOutMax_le s₃ z (z x₃) hz3_nn ?_)
        (hOutMax_ge s₃ z x₃ (by simp [s₃, h03.symm, h13.symm, h23.symm]))
      intro y hy
      by_cases hy4 : y ∈ s₄
      · simp [s₄] at hy4; simp [s₃] at hy
        rcases hy4 with rfl | rfl | rfl | rfl
        · exact absurd trivial (by simp at hy)
        · exact absurd trivial (by simp at hy)
        · exact absurd trivial (by simp at hy)
        · exact le_rfl
      · rw [hz_out y hy4]; exact hz3_nn
    have hout₄ : sdOutMax K.n s₄ z = 0 :=
      le_antisymm (hOutMax_le s₄ z 0 le_rfl (fun y hy => le_of_eq (hz_out y hy)))
        (hOutMax_nonneg s₄ z)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hSdPsi_eq z u₁ s₁ hs₁_ne hu₁, hs₁_card, hinf₁, hout₁,
        max_eq_right (by linarith)]
      ring
    · rw [hSdPsi_eq z u₂ s₂ hs₂_ne hu₂, hs₂_card, hinf₂, hout₂,
        max_eq_right (by linarith)]
      norm_num
    · rw [hSdPsi_eq z u₃ s₃ hs₃_ne hu₃, hs₃_card, hinf₃, hout₃,
        max_eq_right (by linarith)]
      norm_num
    · rw [hSdPsi_eq z u₄ s₄ hs₄_ne hu₄, hs₄_card, hinf₄, hout₄, sub_zero,
        max_eq_right hz3_nn]
      norm_num
    · intro u hu_not
      have hs_ne : (sOf u).Nonempty := (hu_props u).1
      have hne₁ : sOf u ≠ s₁ := fun h => hu_not (by
        have : u = u₁ := hInj_sOf (h.trans hu₁.symm); simp [this])
      have hne₂ : sOf u ≠ s₂ := fun h => hu_not (by
        have : u = u₂ := hInj_sOf (h.trans hu₂.symm); simp [this])
      have hne₃ : sOf u ≠ s₃ := fun h => hu_not (by
        have : u = u₃ := hInj_sOf (h.trans hu₃.symm); simp [this])
      have hne₄ : sOf u ≠ s₄ := fun h => hu_not (by
        have : u = u₄ := hInj_sOf (h.trans hu₄.symm); simp [this])
      have hle_out : (sOf u).inf' hs_ne z ≤ sdOutMax K.n (sOf u) z := by
        by_cases hsub4 : sOf u ⊆ s₄
        · by_cases hx3 : x₃ ∈ sOf u
          · have hnsub : ¬ (s₄ ⊆ sOf u) := fun h => hne₄ (Finset.Subset.antisymm hsub4 h)
            obtain ⟨y, hy4, hys⟩ := Finset.not_subset.mp hnsub
            have hz_le : z x₃ ≤ z y := by
              simp [s₄] at hy4; rcases hy4 with rfl | rfl | rfl | rfl <;> linarith
            exact le_trans (Finset.inf'_le z hx3) (le_trans hz_le (hOutMax_ge (sOf u) z y hys))
          · have hsub3 : sOf u ⊆ s₃ := by
              intro y hys
              have hy4 := hsub4 hys
              simp [s₄] at hy4; simp [s₃]
              rcases hy4 with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · exact absurd hys hx3
            by_cases hx2 : x₂ ∈ sOf u
            · have hnsub : ¬ (s₃ ⊆ sOf u) := fun h => hne₃ (Finset.Subset.antisymm hsub3 h)
              obtain ⟨y, hy3, hys⟩ := Finset.not_subset.mp hnsub
              have hz_le : z x₂ ≤ z y := by
                simp [s₃] at hy3; rcases hy3 with rfl | rfl | rfl <;> linarith
              exact le_trans (Finset.inf'_le z hx2) (le_trans hz_le (hOutMax_ge (sOf u) z y hys))
            · have hsub2 : sOf u ⊆ s₂ := by
                intro y hys
                have hy3 := hsub3 hys
                simp [s₃] at hy3; simp [s₂]
                rcases hy3 with rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr rfl
                · exact absurd hys hx2
              by_cases hx1 : x₁ ∈ sOf u
              · have hnsub : ¬ (s₂ ⊆ sOf u) := fun h => hne₂ (Finset.Subset.antisymm hsub2 h)
                obtain ⟨y, hy2, hys⟩ := Finset.not_subset.mp hnsub
                have hz_le : z x₁ ≤ z y := by
                  simp [s₂] at hy2; rcases hy2 with rfl | rfl <;> linarith
                exact le_trans (Finset.inf'_le z hx1) (le_trans hz_le (hOutMax_ge (sOf u) z y hys))
              · exfalso
                obtain ⟨y, hys⟩ := hs_ne
                have hy2 := hsub2 hys
                simp [s₂] at hy2
                rcases hy2 with rfl | rfl
                · apply hne₁
                  refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hys)
                  intro q hq
                  have hq2 := hsub2 hq
                  simp [s₂] at hq2; simp [s₁]
                  rcases hq2 with rfl | rfl
                  · rfl
                  · exact absurd hq hx1
                · exact hx1 hys
        · obtain ⟨y, hys, hy4⟩ := Finset.not_subset.mp hsub4
          calc (sOf u).inf' hs_ne z ≤ z y := Finset.inf'_le z hys
            _ = 0 := hz_out y hy4
            _ ≤ sdOutMax K.n (sOf u) z := hOutMax_nonneg (sOf u) z
      rw [hSdPsi_eq z u (sOf u) hs_ne rfl, max_eq_left (by linarith), mul_zero]

  have hSum4 : ∀ {α : Type} [Fintype α] [DecidableEq α] (a b c d : α) (f : α → ℝ),
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (∀ u : α, u ∉ ({a, b, c, d} : Finset α) → f u = 0) →
      ∑ u : α, f u = f a + f b + f c + f d := by
    intro α _ _ a b c d f hab hac had hbc hbd hcd hzero
    calc ∑ u : α, f u
        = ∑ u ∈ ({a, b, c, d} : Finset α), f u :=
            (Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => hzero u hu)).symm
      _ = f a + f b + f c + f d := by
            simp [hab, hac, had, hbc, hbd, hcd, add_assoc]

  have hFlagExtract : ∀ t_sd ∈ K_sd.tets,
      ∃ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
        (x₀ x₁ x₂ x₃ : Fin K.n) (u₁ u₂ u₃ u₄ : Fin K_sd.n),
        t ∈ K.tets ∧
        x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₀ ≠ x₃ ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
        u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₁ ≠ u₄ ∧ u₂ ≠ u₃ ∧ u₂ ≠ u₄ ∧ u₃ ≠ u₄ ∧
        zhTetFinset t = {x₀, x₁, x₂, x₃} ∧
        zhTetFinset t_sd = {u₁, u₂, u₃, u₄} ∧
        sOf u₁ = {x₀} ∧
        sOf u₂ = {x₀, x₁} ∧
        sOf u₃ = {x₀, x₁, x₂} ∧
        sOf u₄ = {x₀, x₁, x₂, x₃} := by
    intro t_sd ht_sd
    let S := zhTetFinset t_sd
    have hS_card : S.card = 4 := hCard4_sd t_sd ht_sd
    obtain ⟨t, ht, hSub_t, hComp_t⟩ := (hChain S).mp ⟨t_sd, ht_sd, Finset.Subset.rfl⟩
    let T := zhTetFinset t
    have hT_card : T.card = 4 := hFC1.2.2.1 t ht
    obtain ⟨u₄, hu₄_mem, hu₄_max⟩ :=
      Finset.exists_max_image S (fun u => (sOf u).card)
        (Finset.card_pos.mp (by omega))
    let S₃ := S.erase u₄
    have hS₃_card : S₃.card = 3 := by
      rw [Finset.card_erase_of_mem hu₄_mem, hS_card]
    obtain ⟨u₃, hu₃_mem, hu₃_max⟩ :=
      Finset.exists_max_image S₃ (fun u => (sOf u).card)
        (Finset.card_pos.mp (by omega))
    let S₂ := S₃.erase u₃
    have hS₂_card : S₂.card = 2 := by
      rw [Finset.card_erase_of_mem hu₃_mem, hS₃_card]
    obtain ⟨u₂, hu₂_mem, hu₂_max⟩ :=
      Finset.exists_max_image S₂ (fun u => (sOf u).card)
        (Finset.card_pos.mp (by omega))
    let S₁ := S₂.erase u₂
    have hS₁_card : S₁.card = 1 := by
      rw [Finset.card_erase_of_mem hu₂_mem, hS₂_card]
    obtain ⟨u₁, hu₁_eq⟩ := Finset.card_eq_one.mp hS₁_card
    have hu₁_mem1 : u₁ ∈ S₁ := by rw [hu₁_eq]; simp
    have hu₁_ne2 : u₁ ≠ u₂ := (Finset.mem_erase.mp hu₁_mem1).1
    have hu₁_mem2 : u₁ ∈ S₂ := (Finset.mem_erase.mp hu₁_mem1).2
    have hu₁_ne3 : u₁ ≠ u₃ := (Finset.mem_erase.mp hu₁_mem2).1
    have hu₁_mem3 : u₁ ∈ S₃ := (Finset.mem_erase.mp hu₁_mem2).2
    have hu₁_ne4 : u₁ ≠ u₄ := (Finset.mem_erase.mp hu₁_mem3).1
    have hu₁_mem : u₁ ∈ S := (Finset.mem_erase.mp hu₁_mem3).2
    have hu₂_ne3 : u₂ ≠ u₃ := (Finset.mem_erase.mp hu₂_mem).1
    have hu₂_mem3 : u₂ ∈ S₃ := (Finset.mem_erase.mp hu₂_mem).2
    have hu₂_ne4 : u₂ ≠ u₄ := (Finset.mem_erase.mp hu₂_mem3).1
    have hu₂_memS : u₂ ∈ S := (Finset.mem_erase.mp hu₂_mem3).2
    have hu₃_ne4 : u₃ ≠ u₄ := (Finset.mem_erase.mp hu₃_mem).1
    have hu₃_memS : u₃ ∈ S := (Finset.mem_erase.mp hu₃_mem).2
    have hS_eq : S = {u₁, u₂, u₃, u₄} := by
      calc S = insert u₄ S₃ := (Finset.insert_erase hu₄_mem).symm
        _ = insert u₄ (insert u₃ S₂) := by rw [Finset.insert_erase hu₃_mem]
        _ = insert u₄ (insert u₃ (insert u₂ S₁)) := by rw [Finset.insert_erase hu₂_mem]
        _ = {u₄, u₃, u₂, u₁} := by rw [hu₁_eq]
        _ = {u₁, u₂, u₃, u₄} := by ext z; simp; tauto
    have hStrictSub : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (sOf p).card ≤ (sOf q).card →
        sOf p ⊆ sOf q ∧ (sOf p).card < (sOf q).card := by
      intro p hp q hq hpq hle
      have hne_s : sOf p ≠ sOf q := fun h => hpq (hInj_sOf h)
      rcases hComp_t p hp q hq with hsub | hsub
      · refine ⟨hsub, lt_of_le_of_ne hle ?_⟩
        intro hEqC
        exact hne_s (Finset.eq_of_subset_of_card_le hsub (le_of_eq hEqC.symm))
      · exfalso
        exact hne_s (Finset.eq_of_subset_of_card_le hsub hle).symm
    obtain ⟨hsub12, hlt12⟩ := hStrictSub u₁ hu₁_mem u₂ hu₂_memS hu₁_ne2 (hu₂_max u₁ hu₁_mem2)
    obtain ⟨hsub23, hlt23⟩ := hStrictSub u₂ hu₂_memS u₃ hu₃_memS hu₂_ne3 (hu₃_max u₂ hu₂_mem3)
    obtain ⟨hsub34, hlt34⟩ := hStrictSub u₃ hu₃_memS u₄ hu₄_mem hu₃_ne4 (hu₄_max u₃ hu₃_memS)
    have hc1_pos : 0 < (sOf u₁).card := Finset.card_pos.mpr (hu_props u₁).1
    have hc4_le : (sOf u₄).card ≤ 4 := hT_card ▸ Finset.card_le_card (hSub_t u₄ hu₄_mem)
    have hc1 : (sOf u₁).card = 1 := by omega
    have hc2 : (sOf u₂).card = 2 := by omega
    have hc3 : (sOf u₃).card = 3 := by omega
    have hc4 : (sOf u₄).card = 4 := by omega
    have hu4_T : sOf u₄ = T :=
      Finset.eq_of_subset_of_card_le (hSub_t u₄ hu₄_mem) (by omega)
    obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.mp hc1
    have hd2_card : (sOf u₂ \ sOf u₁).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub12, hc2, hc1]
    obtain ⟨x₁, hx₁_eq⟩ := Finset.card_eq_one.mp hd2_card
    have hx₁_mem_d : x₁ ∈ sOf u₂ \ sOf u₁ := by rw [hx₁_eq]; simp
    have hx₁_not1 : x₁ ∉ sOf u₁ := (Finset.mem_sdiff.mp hx₁_mem_d).2
    have h01 : x₀ ≠ x₁ := fun h => hx₁_not1 (by rw [← h, hx₀_eq]; simp)
    have hs2_eq : sOf u₂ = {x₀, x₁} := by
      calc sOf u₂ = sOf u₂ \ sOf u₁ ∪ sOf u₁ := (Finset.sdiff_union_of_subset hsub12).symm
        _ = {x₁} ∪ {x₀} := by rw [hx₁_eq, hx₀_eq]
        _ = {x₀, x₁} := by ext z; simp [or_comm]
    have hd3_card : (sOf u₃ \ sOf u₂).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub23, hc3, hc2]
    obtain ⟨x₂, hx₂_eq⟩ := Finset.card_eq_one.mp hd3_card
    have hx₂_mem_d : x₂ ∈ sOf u₃ \ sOf u₂ := by rw [hx₂_eq]; simp
    have hx₂_not2 : x₂ ∉ sOf u₂ := (Finset.mem_sdiff.mp hx₂_mem_d).2
    have h02 : x₀ ≠ x₂ := fun h => hx₂_not2 (by rw [← h, hs2_eq]; simp)
    have h12 : x₁ ≠ x₂ := fun h => hx₂_not2 (by rw [← h, hs2_eq]; simp)
    have hs3_eq : sOf u₃ = {x₀, x₁, x₂} := by
      calc sOf u₃ = sOf u₃ \ sOf u₂ ∪ sOf u₂ := (Finset.sdiff_union_of_subset hsub23).symm
        _ = {x₂} ∪ {x₀, x₁} := by rw [hx₂_eq, hs2_eq]
        _ = {x₀, x₁, x₂} := by ext z; simp; tauto
    have hd4_card : (sOf u₄ \ sOf u₃).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub34, hc4, hc3]
    obtain ⟨x₃, hx₃_eq⟩ := Finset.card_eq_one.mp hd4_card
    have hx₃_mem_d : x₃ ∈ sOf u₄ \ sOf u₃ := by rw [hx₃_eq]; simp
    have hx₃_not3 : x₃ ∉ sOf u₃ := (Finset.mem_sdiff.mp hx₃_mem_d).2
    have h03 : x₀ ≠ x₃ := fun h => hx₃_not3 (by rw [← h, hs3_eq]; simp)
    have h13 : x₁ ≠ x₃ := fun h => hx₃_not3 (by rw [← h, hs3_eq]; simp)
    have h23 : x₂ ≠ x₃ := fun h => hx₃_not3 (by rw [← h, hs3_eq]; simp)
    have hs4_eq : sOf u₄ = {x₀, x₁, x₂, x₃} := by
      calc sOf u₄ = sOf u₄ \ sOf u₃ ∪ sOf u₃ := (Finset.sdiff_union_of_subset hsub34).symm
        _ = {x₃} ∪ {x₀, x₁, x₂} := by rw [hx₃_eq, hs3_eq]
        _ = {x₀, x₁, x₂, x₃} := by ext z; simp; tauto
    exact ⟨t, x₀, x₁, x₂, x₃, u₁, u₂, u₃, u₄, ht,
      h01, h02, h03, h12, h13, h23,
      hu₁_ne2, hu₁_ne3, hu₁_ne4, hu₂_ne3, hu₂_ne4, hu₃_ne4,
      hu4_T.symm.trans hs4_eq, hS_eq, hx₀_eq, hs2_eq, hs3_eq, hs4_eq⟩

  have hPsi_left : ∀ w ∈ K_sd.carrier, sdPsi D_K (π_sd w) = w := by
    rintro w ⟨t_sd, ht_sd, hw_nonneg, _hw_sum, hw_supp⟩
    obtain ⟨t, x₀, x₁, x₂, x₃, u₁, u₂, u₃, u₄, _ht,
      h01, h02, h03, h12, h13, h23,
      hu12, hu13, hu14, hu23, hu24, hu34,
      _hT_eq, hS_eq, hs1, hs2, hs3, hs4⟩ := hFlagExtract t_sd ht_sd
    let z := π_sd w
    have hPiFormula : ∀ i : Fin K.n,
        z i = w u₁ * simpBarycenter K.n (sOf u₁) i +
              w u₂ * simpBarycenter K.n (sOf u₂) i +
              w u₃ * simpBarycenter K.n (sOf u₃) i +
              w u₄ * simpBarycenter K.n (sOf u₄) i := by
      intro i
      refine hSum4 u₁ u₂ u₃ u₄ (fun u => w u * simpBarycenter K.n (sOf u) i)
        hu12 hu13 hu14 hu23 hu24 hu34 ?_
      intro u hu_not
      rw [hw_supp u (hS_eq ▸ hu_not), zero_mul]
    have hzx0 : z x₀ = w u₁ + w u₂ * (1 / 2) + w u₃ * (1 / 3) + w u₄ * (1 / 4) := by
      rw [hPiFormula x₀, hs1, hs2, hs3, hs4]
      simp [simpBarycenter, h01, h02, h03, h12, h13, h23]
    have hzx1 : z x₁ = w u₂ * (1 / 2) + w u₃ * (1 / 3) + w u₄ * (1 / 4) := by
      rw [hPiFormula x₁, hs1, hs2, hs3, hs4]
      simp [simpBarycenter, h01, h01.symm, h02, h03, h12, h13, h23]
    have hzx2 : z x₂ = w u₃ * (1 / 3) + w u₄ * (1 / 4) := by
      rw [hPiFormula x₂, hs1, hs2, hs3, hs4]
      simp [simpBarycenter, h01, h02, h02.symm, h03, h12, h12.symm, h13, h23]
    have hzx3 : z x₃ = w u₄ * (1 / 4) := by
      rw [hPiFormula x₃, hs1, hs2, hs3, hs4]
      simp [simpBarycenter, h01, h02, h03, h03.symm, h12, h13, h13.symm, h23, h23.symm]
    have hz_out : ∀ y : Fin K.n, y ∉ ({x₀, x₁, x₂, x₃} : Finset (Fin K.n)) → z y = 0 := by
      intro y hy
      rw [hPiFormula y, hs1, hs2, hs3, hs4]
      have hy0 : y ≠ x₀ := fun h => hy (by simp [h])
      have hy1 : y ≠ x₁ := fun h => hy (by simp [h])
      have hy2 : y ≠ x₂ := fun h => hy (by simp [h])
      have hy3 : y ≠ x₃ := fun h => hy (by simp [h])
      simp [simpBarycenter, hy0, hy1, hy2, hy3]
    have hw1_nn := hw_nonneg u₁
    have hw2_nn := hw_nonneg u₂
    have hw3_nn := hw_nonneg u₃
    have hw4_nn := hw_nonneg u₄
    obtain ⟨hp1, hp2, hp3, hp4, hp_out⟩ :=
      hSdPsiEval x₀ x₁ x₂ x₃ u₁ u₂ u₃ u₄ z h01 h02 h03 h12 h13 h23 hs1 hs2 hs3 hs4
        (by linarith) (by linarith) (by linarith) (by linarith) hz_out
    change (sdPsi D_K z : Fin K_sd.n → ℝ) = w
    ext (u : Fin K_sd.n)
    by_cases hu_in : u ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K_sd.n))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
      rcases hu_in with rfl | rfl | rfl | rfl
      · linarith
      · linarith
      · linarith
      · linarith
    · rw [hp_out u hu_in, hw_supp u (hS_eq ▸ hu_in)]

  have hSortRecover : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
      (x₀ x₁ x₂ x₃ : Fin K.n) (z : Fin K.n → ℝ),
      t ∈ K.tets →
      x₀ ≠ x₁ → x₀ ≠ x₂ → x₀ ≠ x₃ → x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      zhTetFinset t = {x₀, x₁, x₂, x₃} →
      z ∈ zhSimplexCarrier K.n (zhTetFinset t) →
      z x₁ ≤ z x₀ → z x₂ ≤ z x₁ → z x₃ ≤ z x₂ →
      ∃ u₁ u₂ u₃ u₄ : Fin K_sd.n,
        u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₁ ≠ u₄ ∧ u₂ ≠ u₃ ∧ u₂ ≠ u₄ ∧ u₃ ≠ u₄ ∧
        sOf u₁ = {x₀} ∧ sOf u₂ = {x₀, x₁} ∧ sOf u₃ = {x₀, x₁, x₂} ∧
        sOf u₄ = {x₀, x₁, x₂, x₃} ∧
        (∃ t_sd ∈ K_sd.tets, ({u₁, u₂, u₃, u₄} : Finset (Fin K_sd.n)) ⊆ zhTetFinset t_sd) ∧
        sdPsi D_K z ∈ zhSimplexCarrier K_sd.n {u₁, u₂, u₃, u₄} ∧
        sdPsi D_K z u₄ = 4 * z x₃ ∧
        π_sd (sdPsi D_K z) = z := by
    intro t x₀ x₁ x₂ x₃ z ht h01 h02 h03 h12 h13 h23 hT_eq ⟨hz_nn, hz_sum, hz_supp⟩
      hz10 hz21 hz32
    have hsub1 : ({x₀} : Finset (Fin K.n)) ⊆ zhTetFinset t := by
      rw [hT_eq]; intro y hy; simp at hy ⊢; exact Or.inl hy
    have hsub2 : ({x₀, x₁} : Finset (Fin K.n)) ⊆ zhTetFinset t := by
      rw [hT_eq]; intro y hy; simp at hy ⊢; tauto
    have hsub3 : ({x₀, x₁, x₂} : Finset (Fin K.n)) ⊆ zhTetFinset t := by
      rw [hT_eq]; intro y hy; simp at hy ⊢; tauto
    have hsub4 : ({x₀, x₁, x₂, x₃} : Finset (Fin K.n)) ⊆ zhTetFinset t := by
      rw [hT_eq]
    obtain ⟨u₁, hu₁⟩ := hSurj_sOf {x₀} ⟨x₀, by simp⟩ ⟨t, ht, hsub1⟩
    obtain ⟨u₂, hu₂⟩ := hSurj_sOf {x₀, x₁} ⟨x₀, by simp⟩ ⟨t, ht, hsub2⟩
    obtain ⟨u₃, hu₃⟩ := hSurj_sOf {x₀, x₁, x₂} ⟨x₀, by simp⟩ ⟨t, ht, hsub3⟩
    obtain ⟨u₄, hu₄⟩ := hSurj_sOf {x₀, x₁, x₂, x₃} ⟨x₀, by simp⟩ ⟨t, ht, hsub4⟩
    have hc1 : (sOf u₁).card = 1 := by rw [hu₁]; simp
    have hc2 : (sOf u₂).card = 2 := by rw [hu₂]; simp [h01]
    have hc3 : (sOf u₃).card = 3 := by rw [hu₃]; simp [h01, h02, h12]
    have hc4 : (sOf u₄).card = 4 := by rw [hu₄]; simp [h01, h02, h03, h12, h13, h23]
    have hu12 : u₁ ≠ u₂ := fun h => by rw [h] at hc1; omega
    have hu13 : u₁ ≠ u₃ := fun h => by rw [h] at hc1; omega
    have hu14 : u₁ ≠ u₄ := fun h => by rw [h] at hc1; omega
    have hu23 : u₂ ≠ u₃ := fun h => by rw [h] at hc2; omega
    have hu24 : u₂ ≠ u₄ := fun h => by rw [h] at hc2; omega
    have hu34 : u₃ ≠ u₄ := fun h => by rw [h] at hc3; omega
    have hEx_tsd : ∃ t_sd ∈ K_sd.tets,
        ({u₁, u₂, u₃, u₄} : Finset (Fin K_sd.n)) ⊆ zhTetFinset t_sd := by
      refine (hChain {u₁, u₂, u₃, u₄}).mpr ⟨t, ht, ?_, ?_⟩
      · intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · rw [hu₁]; exact hsub1
        · rw [hu₂]; exact hsub2
        · rw [hu₃]; exact hsub3
        · rw [hu₄]; exact hsub4
      · intro u hu v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl | rfl <;>
          rcases hv with rfl | rfl | rfl | rfl <;>
          simp only [hu₁, hu₂, hu₃, hu₄] <;>
          first
            | (left; intro y hy; simp at hy ⊢; tauto)
            | (right; intro y hy; simp at hy ⊢; tauto)
    have hz_out : ∀ y : Fin K.n, y ∉ ({x₀, x₁, x₂, x₃} : Finset (Fin K.n)) → z y = 0 :=
      fun y hy => hz_supp y (hT_eq ▸ hy)
    obtain ⟨hp1, hp2, hp3, hp4, hp_out⟩ :=
      hSdPsiEval x₀ x₁ x₂ x₃ u₁ u₂ u₃ u₄ z h01 h02 h03 h12 h13 h23 hu₁ hu₂ hu₃ hu₄
        hz10 hz21 hz32 (hz_nn x₃) hz_out
    have hz_sum4 : z x₀ + z x₁ + z x₂ + z x₃ = 1 := by
      rw [← hSum4 x₀ x₁ x₂ x₃ z h01 h02 h03 h12 h13 h23 hz_out]
      exact hz_sum
    have hw_carr : sdPsi D_K z ∈ zhSimplexCarrier K_sd.n {u₁, u₂, u₃, u₄} := by
      refine ⟨?_, ?_, hp_out⟩
      · intro u
        by_cases hu_in : u ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K_sd.n))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
          rcases hu_in with rfl | rfl | rfl | rfl
          · linarith
          · linarith
          · linarith
          · linarith [hz_nn x₃]
        · rw [hp_out u hu_in]
      · rw [hSum4 u₁ u₂ u₃ u₄ (sdPsi D_K z) hu12 hu13 hu14 hu23 hu24 hu34 hp_out,
          hp1, hp2, hp3, hp4]
        linarith
    have hPiRec : π_sd (sdPsi D_K z) = z := by
      ext i
      have hExp : (π_sd (sdPsi D_K z)) i =
          sdPsi D_K z u₁ * simpBarycenter K.n (sOf u₁) i +
          sdPsi D_K z u₂ * simpBarycenter K.n (sOf u₂) i +
          sdPsi D_K z u₃ * simpBarycenter K.n (sOf u₃) i +
          sdPsi D_K z u₄ * simpBarycenter K.n (sOf u₄) i :=
        hSum4 u₁ u₂ u₃ u₄ (fun u => sdPsi D_K z u * simpBarycenter K.n (sOf u) i)
          hu12 hu13 hu14 hu23 hu24 hu34 (fun u hu => by rw [hp_out u hu, zero_mul])
      rw [hExp, hp1, hp2, hp3, hp4, hu₁, hu₂, hu₃, hu₄]
      by_cases hi : i ∈ ({x₀, x₁, x₂, x₃} : Finset (Fin K.n))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · simp [simpBarycenter, h01, h02, h03, h12, h13, h23]; ring
        · simp [simpBarycenter, h01, h01.symm, h02, h03, h12, h13, h23]; ring
        · simp [simpBarycenter, h01, h02, h02.symm, h03, h12, h12.symm, h13, h23]; ring
        · simp [simpBarycenter, h01, h02, h03, h03.symm, h12, h13, h13.symm, h23, h23.symm]
          ring
      · have hi0 : i ≠ x₀ := fun h => hi (by simp [h])
        have hi1 : i ≠ x₁ := fun h => hi (by simp [h])
        have hi2 : i ≠ x₂ := fun h => hi (by simp [h])
        have hi3 : i ≠ x₃ := fun h => hi (by simp [h])
        rw [hz_out i hi]
        simp [simpBarycenter, hi0, hi1, hi2, hi3]
    exact ⟨u₁, u₂, u₃, u₄, hu12, hu13, hu14, hu23, hu24, hu34,
      hu₁, hu₂, hu₃, hu₄, hEx_tsd, hw_carr, hp4, hPiRec⟩

  have hPsi_right : ∀ z ∈ K.carrier,
      sdPsi D_K z ∈ K_sd.carrier ∧ π_sd (sdPsi D_K z) = z := by
    rintro z ⟨t, ht, hz_carr⟩
    let T := zhTetFinset t
    have hT_card : T.card = 4 := hFC1.2.2.1 t ht
    obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
      Finset.exists_max_image T z (Finset.card_pos.mp (by omega))
    let T₃ := T.erase x₀
    have hT₃_card : T₃.card = 3 := by rw [Finset.card_erase_of_mem hx₀_mem, hT_card]
    obtain ⟨x₁, hx₁_mem, hx₁_max⟩ :=
      Finset.exists_max_image T₃ z (Finset.card_pos.mp (by omega))
    let T₂ := T₃.erase x₁
    have hT₂_card : T₂.card = 2 := by rw [Finset.card_erase_of_mem hx₁_mem, hT₃_card]
    obtain ⟨x₂, hx₂_mem, hx₂_max⟩ :=
      Finset.exists_max_image T₂ z (Finset.card_pos.mp (by omega))
    let T₁ := T₂.erase x₂
    have hT₁_card : T₁.card = 1 := by rw [Finset.card_erase_of_mem hx₂_mem, hT₂_card]
    obtain ⟨x₃, hx₃_eq⟩ := Finset.card_eq_one.mp hT₁_card
    have hx₃_mem1 : x₃ ∈ T₁ := by rw [hx₃_eq]; simp
    have h23 : x₂ ≠ x₃ := (Finset.mem_erase.mp hx₃_mem1).1.symm
    have hx₃_mem2 : x₃ ∈ T₂ := (Finset.mem_erase.mp hx₃_mem1).2
    have h13 : x₁ ≠ x₃ := (Finset.mem_erase.mp hx₃_mem2).1.symm
    have hx₃_mem3 : x₃ ∈ T₃ := (Finset.mem_erase.mp hx₃_mem2).2
    have h03 : x₀ ≠ x₃ := (Finset.mem_erase.mp hx₃_mem3).1.symm
    have h12 : x₁ ≠ x₂ := (Finset.mem_erase.mp hx₂_mem).1.symm
    have hx₂_mem3 : x₂ ∈ T₃ := (Finset.mem_erase.mp hx₂_mem).2
    have h02 : x₀ ≠ x₂ := (Finset.mem_erase.mp hx₂_mem3).1.symm
    have h01 : x₀ ≠ x₁ := (Finset.mem_erase.mp hx₁_mem).1.symm
    have hx₁_memT : x₁ ∈ T := (Finset.mem_erase.mp hx₁_mem).2
    have hT_eq : zhTetFinset t = {x₀, x₁, x₂, x₃} := by
      calc T = insert x₀ T₃ := (Finset.insert_erase hx₀_mem).symm
        _ = insert x₀ (insert x₁ T₂) := by rw [Finset.insert_erase hx₁_mem]
        _ = insert x₀ (insert x₁ (insert x₂ T₁)) := by rw [Finset.insert_erase hx₂_mem]
        _ = {x₀, x₁, x₂, x₃} := by rw [hx₃_eq]
    obtain ⟨u₁, u₂, u₃, u₄, _, _, _, _, _, _, _, _, _, _,
      ⟨t_sd, ht_sd, hsub_tsd⟩, hw_carr4, _, hPiRec⟩ :=
      hSortRecover t x₀ x₁ x₂ x₃ z ht h01 h02 h03 h12 h13 h23 hT_eq hz_carr
        (hx₀_max x₁ hx₁_memT) (hx₁_max x₂ hx₂_mem3) (hx₂_max x₃ hx₃_mem2)
    refine ⟨⟨t_sd, ht_sd, hw_carr4.1, hw_carr4.2.1, ?_⟩, hPiRec⟩
    intro u hu
    exact hw_carr4.2.2 u (fun hu4 => hu (hsub_tsd hu4))

  have hInj_pisd : Set.InjOn π_sd K_sd.carrier := by
    intro w₁ hw₁ w₂ hw₂ hEq
    rw [← hPsi_left w₁ hw₁, hEq, hPsi_left w₂ hw₂]

  have hImg_carr : π_sd '' K_sd.carrier = K.carrier := by
    ext z
    constructor
    · rintro ⟨w, ⟨t_sd, ht_sd, hw⟩, rfl⟩
      obtain ⟨t, ht, _, hImg_t⟩ := hTet_carr t_sd ht_sd
      exact ⟨t, ht, hImg_t ⟨w, hw, rfl⟩⟩
    · intro hz
      exact ⟨sdPsi D_K z, (hPsi_right z hz).1, (hPsi_right z hz).2⟩

  have hImg_bdry : π_sd '' K_sd.bdryCarrier = K.bdryCarrier := by
    ext z
    constructor
    · rintro ⟨w, ⟨F_sd, hBdry_F, hw_F⟩, rfl⟩
      obtain ⟨f_b, hf_b, x₀, x₁, hx₀_fb, hx₁_fb, _, hImg_sOf⟩ := (hBdry_iff F_sd).mp hBdry_F
      refine ⟨f_b, hf_b, hSimpImg F_sd f_b ?_ w hw_F⟩
      intro u hu
      have hs_mem : sOf u ∈ ({{x₀}, {x₀, x₁}, f_b} : Finset (Finset (Fin K.n))) := by
        rw [← hImg_sOf]
        exact Finset.mem_image_of_mem sOf hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
      rcases hs_mem with h | h | h
      · rw [h]; exact Finset.singleton_subset_iff.mpr hx₀_fb
      · rw [h]; intro y hy; simp at hy; rcases hy with rfl | rfl <;> assumption
      · rw [h]
    · rintro ⟨f_b, hf_b, hz_fb⟩
      have ⟨hfb_card, hfb_len⟩ := hf_b
      have hEx_t : ∃ t ∈ K.tets, f_b ⊆ zhTetFinset t := by
        cases hfl : K.tets.filter (fun t => decide (f_b ⊆ zhTetFinset t)) with
        | nil => rw [hfl] at hfb_len; contradiction
        | cons t rest =>
          have ht_m : t ∈ K.tets.filter (fun t => decide (f_b ⊆ zhTetFinset t)) := by
            rw [hfl]; exact List.mem_cons_self
          obtain ⟨ht_in, hsub_dec⟩ := List.mem_filter.mp ht_m
          exact ⟨t, ht_in, of_decide_eq_true hsub_dec⟩
      obtain ⟨t, ht, hfb_sub⟩ := hEx_t
      let T := zhTetFinset t
      have hT_card : T.card = 4 := hFC1.2.2.1 t ht
      have hDiff_card : (T \ f_b).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hfb_sub, hT_card, hfb_card]
      obtain ⟨x₃, hx₃_eq⟩ := Finset.card_eq_one.mp hDiff_card
      have hx₃_mem_d : x₃ ∈ T \ f_b := by rw [hx₃_eq]; simp
      have hx₃_not_fb : x₃ ∉ f_b := (Finset.mem_sdiff.mp hx₃_mem_d).2
      have hzx3_zero : z x₃ = 0 := hz_fb.2.2 x₃ hx₃_not_fb
      obtain ⟨x₀, hx₀_fb, hx₀_max⟩ :=
        Finset.exists_max_image f_b z (Finset.card_pos.mp (by omega))
      let F₂ := f_b.erase x₀
      have hF₂_card : F₂.card = 2 := by rw [Finset.card_erase_of_mem hx₀_fb, hfb_card]
      obtain ⟨x₁, hx₁_F2, hx₁_max⟩ :=
        Finset.exists_max_image F₂ z (Finset.card_pos.mp (by omega))
      let F₁ := F₂.erase x₁
      have hF₁_card : F₁.card = 1 := by rw [Finset.card_erase_of_mem hx₁_F2, hF₂_card]
      obtain ⟨x₂, hx₂_eq⟩ := Finset.card_eq_one.mp hF₁_card
      have hx₂_mem1 : x₂ ∈ F₁ := by rw [hx₂_eq]; simp
      have h12 : x₁ ≠ x₂ := (Finset.mem_erase.mp hx₂_mem1).1.symm
      have hx₂_mem2 : x₂ ∈ F₂ := (Finset.mem_erase.mp hx₂_mem1).2
      have h02 : x₀ ≠ x₂ := (Finset.mem_erase.mp hx₂_mem2).1.symm
      have hx₂_fb : x₂ ∈ f_b := (Finset.mem_erase.mp hx₂_mem2).2
      have h01 : x₀ ≠ x₁ := (Finset.mem_erase.mp hx₁_F2).1.symm
      have hx₁_fb : x₁ ∈ f_b := (Finset.mem_erase.mp hx₁_F2).2
      have h03 : x₀ ≠ x₃ := fun h => hx₃_not_fb (h ▸ hx₀_fb)
      have h13 : x₁ ≠ x₃ := fun h => hx₃_not_fb (h ▸ hx₁_fb)
      have h23 : x₂ ≠ x₃ := fun h => hx₃_not_fb (h ▸ hx₂_fb)
      have hfb_eq : f_b = {x₀, x₁, x₂} := by
        calc f_b = insert x₀ F₂ := (Finset.insert_erase hx₀_fb).symm
          _ = insert x₀ (insert x₁ F₁) := by rw [Finset.insert_erase hx₁_F2]
          _ = {x₀, x₁, x₂} := by rw [hx₂_eq]
      have hT_eq : zhTetFinset t = {x₀, x₁, x₂, x₃} := by
        calc T = T \ f_b ∪ f_b := (Finset.sdiff_union_of_subset hfb_sub).symm
          _ = {x₃} ∪ {x₀, x₁, x₂} := by rw [hx₃_eq, hfb_eq]
          _ = {x₀, x₁, x₂, x₃} := by ext y; simp; tauto
      have hz_carrT : z ∈ zhSimplexCarrier K.n (zhTetFinset t) :=
        ⟨hz_fb.1, hz_fb.2.1, fun y hy => hz_fb.2.2 y (fun h => hy (hfb_sub h))⟩
      obtain ⟨u₁, u₂, u₃, u₄, _, _, _, _, _, _, hu₁, hu₂, hu₃, _hu₄, _,
        hw_carr4, hp4, hPiRec⟩ :=
        hSortRecover t x₀ x₁ x₂ x₃ z ht h01 h02 h03 h12 h13 h23 hT_eq hz_carrT
          (hx₀_max x₁ hx₁_fb) (hx₁_max x₂ hx₂_mem2)
          (by rw [hzx3_zero]; exact hz_fb.1 x₂)
      let F_sd : Finset (Fin K_sd.n) := {u₁, u₂, u₃}
      have hBdry_Fsd : K_sd.isBdryFace F_sd := by
        refine (hBdry_iff F_sd).mpr ⟨f_b, hf_b, x₀, x₁, hx₀_fb, hx₁_fb, h01, ?_⟩
        change Finset.image sOf {u₁, u₂, u₃} = {{x₀}, {x₀, x₁}, f_b}
        rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton,
          hu₁, hu₂, hu₃, ← hfb_eq]
      have hw_Fsd : sdPsi D_K z ∈ zhSimplexCarrier K_sd.n F_sd := by
        refine ⟨hw_carr4.1, hw_carr4.2.1, ?_⟩
        intro u hu_notF
        by_cases hu_eq4 : u = u₄
        · rw [hu_eq4, hp4, hzx3_zero, mul_zero]
        · refine hw_carr4.2.2 u ?_
          intro hu_in4
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in4
          rcases hu_in4 with rfl | rfl | rfl | rfl
          · exact hu_notF (by simp [F_sd])
          · exact hu_notF (by simp [F_sd])
          · exact hu_notF (by simp [F_sd])
          · exact hu_eq4 rfl
      exact ⟨sdPsi D_K z, ⟨F_sd, hBdry_Fsd, hw_Fsd⟩, hPiRec⟩

  exact ⟨hInj_sOf, hu_props, hSurj_sOf, hChain, hBdry_iff, hFC1_sd,
    hPsi_left, hPsi_right, hInj_pisd, hImg_carr, hImg_bdry, hTet_carr⟩


theorem cut2sh_sd1_slice_fullness_and_direct_split_base : (∀ (n m : ℕ) (tris : List (Finset (Fin n))) (g : Fin n → Fin m),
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
            ∃ e ∈ surf2BdryEdges n tris, e' = e.image g)) →
    ∀ (W₁₁ M₁_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ : ℝ)
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (T_K_m T_K_p S_mid_K : Set (Fin K.n → ℝ))
      (v_r2_K v_r3_K : Fin 4 → Fin K.n)
      (X₀ : Finset (Fin K.n))
      (ψ_K y₂_K : (Fin K.n → ℝ) → AddCircle (1 : ℝ))
      (h_K : Fin K.n → ℝ),
      IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K →
      (∀ v ∈ X₀, h_K v = c₁) →
      (∀ t ∈ K.tets, (zhTetFinset t ∩ X₀).Nonempty →
        (∀ v ∈ zhTetFinset t, |h_K v - c₁| < 1 / 8 ∧ (h_K v = c₁ ↔ v ∈ X₀)) ∧
        (∀ w ∈ zhSimplexCarrier K.n (zhTetFinset t),
          ψ_K w = QuotientAddGroup.mk (∑ i : Fin K.n, w i * h_K i)) ∧
        ((∀ v ∈ zhTetFinset t \ X₀, h_K v < c₁) ∨
         (∀ v ∈ zhTetFinset t \ X₀, c₁ < h_K v))) →
      (∀ f ∈ fc1SurfTris K X₀,
        ¬ K.isBdryFace f ∧
        (∃ t_neg ∈ K.tets, f ⊆ zhTetFinset t_neg ∧
          ∀ v ∈ zhTetFinset t_neg \ f, h_K v < c₁) ∧
        (∃ t_pos ∈ K.tets, f ⊆ zhTetFinset t_pos ∧
          ∀ v ∈ zhTetFinset t_pos \ f, c₁ < h_K v)) →
      let D_K : CombMan3 := { n := K.n, pos := fun _ => 0, tets := K.tets, oldBdry := [] }
      let K_sd : ZHCombMan3 := { n := sdVertCard D_K, tets := sdTets D_K }
      let π_sd : (Fin K_sd.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) := sdInclusion D_K
      let sOf : Fin K_sd.n → Finset (Fin K.n) := sdSimplexDef D_K
      let X₀_sd : Finset (Fin K_sd.n) := Finset.univ.filter (fun u => sOf u ⊆ X₀)
      let σ_sd : Fin K_sd.n → ℤ := fun u =>
        @ite ℤ (c₁ < ∑ i : Fin K.n, (π_sd (Pi.single u 1)) i * h_K i)
          (Classical.propDecidable _) 1 (-1)
      let C_sd_of : Finset (Fin K.n) → Finset (Fin K_sd.n) := fun C =>
        X₀_sd.filter (fun u => sOf u ⊆ C)
      let M_split := fc1s1BuildSplitMan K_sd X₀_sd σ_sd
      let π_split := fc1s1SplitPi K_sd X₀_sd
      let emb_neg := fc1s1EmbNeg K_sd X₀_sd
      let emb_pos := fc1s1EmbPos K_sd X₀_sd
      let X_neg := X₀_sd.image emb_neg
      let X_pos := X₀_sd.image emb_pos
      let tris_neg := (fc1SurfTris K_sd X₀_sd).map (fun f => f.image emb_neg)
      let tris_pos := (fc1SurfTris K_sd X₀_sd).map (fun f => f.image emb_pos)
      let S_sd_all := surf2Carrier K_sd.n (fc1SurfTris K_sd X₀_sd)
      let S_neg_all := surf2Carrier M_split.n tris_neg
      let S_pos_all := surf2Carrier M_split.n tris_pos
      (Function.Injective sOf ∧
        (∀ u : Fin K_sd.n,
          (sOf u).Nonempty ∧
          (∃ t ∈ K.tets, sOf u ⊆ zhTetFinset t) ∧
          π_sd (Pi.single u 1) = simpBarycenter K.n (sOf u)) ∧
        (∀ s : Finset (Fin K.n),
          s.Nonempty → (∃ t ∈ K.tets, s ⊆ zhTetFinset t) → ∃ u : Fin K_sd.n, sOf u = s) ∧
        (∀ S : Finset (Fin K_sd.n),
          (∃ t_sd ∈ K_sd.tets, S ⊆ zhTetFinset t_sd) ↔
            (∃ t ∈ K.tets,
              (∀ u ∈ S, sOf u ⊆ zhTetFinset t) ∧
              (∀ u ∈ S, ∀ v ∈ S, sOf u ⊆ sOf v ∨ sOf v ⊆ sOf u))) ∧
        (∀ F_sd : Finset (Fin K_sd.n),
          K_sd.isBdryFace F_sd ↔
            ∃ f_b : Finset (Fin K.n), K.isBdryFace f_b ∧
              ∃ x₀ x₁ : Fin K.n, x₀ ∈ f_b ∧ x₁ ∈ f_b ∧ x₀ ≠ x₁ ∧
                F_sd.image sOf = {{x₀}, {x₀, x₁}, f_b}) ∧
        IsFC1CombMan3 K_sd ∧
        (∀ w ∈ K_sd.carrier, sdPsi D_K (π_sd w) = w) ∧
        (∀ z ∈ K.carrier, sdPsi D_K z ∈ K_sd.carrier ∧ π_sd (sdPsi D_K z) = z) ∧
        (∀ t_sd ∈ K_sd.tets,
          ∃ t ∈ K.tets,
            (∀ u ∈ zhTetFinset t_sd, sOf u ⊆ zhTetFinset t) ∧
            π_sd '' zhSimplexCarrier K_sd.n (zhTetFinset t_sd) ⊆
              zhSimplexCarrier K.n (zhTetFinset t))) →
      ((∀ x ∈ X₀_sd,
          IsCombDisk2 M_split.n (fc1s1LkTris M_split (emb_neg x)) ∧
          IsCombDisk2 M_split.n (fc1s1LkTris M_split (emb_pos x))) →
        IsFC1CombMan3 M_split) ∧
      (∀ F : Finset (Fin K_sd.n),
        F ∈ fc1SurfTris K_sd X₀_sd ↔
          ∃ f ∈ fc1SurfTris K X₀, ∃ x₀ x₁ x₂ : Fin K.n,
            x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₁ ≠ x₂ ∧
            f = {x₀, x₁, x₂} ∧
            F.image sOf = {{x₀}, {x₀, x₁}, f}) ∧
      surf2Verts K_sd.n (fc1SurfTris K_sd X₀_sd) = X₀_sd ∧
      (∀ u ∈ X₀_sd,
        (∃ F_b : Finset (Fin K_sd.n), K_sd.isBdryFace F_b ∧ u ∈ F_b) ↔
          ((sOf u).card = 1 ∧ ∃ e ∈ surf2BdryEdges K.n (fc1SurfTris K X₀), sOf u ⊆ e) ∨
          ((sOf u).card = 2 ∧ sOf u ∈ surf2BdryEdges K.n (fc1SurfTris K X₀))) ∧
      (∀ e : Finset (Fin K_sd.n), e.card = 2 → e ⊆ X₀_sd →
        ((∃ F_b : Finset (Fin K_sd.n), K_sd.isBdryFace F_b ∧ e ⊆ F_b) ↔
          ∃ e₀ ∈ surf2BdryEdges K.n (fc1SurfTris K X₀), ∃ v ∈ e₀,
            e.image sOf = {{v}, e₀})) ∧
      (∃ α_safe : ℝ,
        r₃ < α_safe ∧ α_safe < 1 / 2 ∧
        Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_safe) ∧
        (∀ t ∈ K.tets, (zhTetFinset t ∩ X₀).Nonempty →
          Disjoint (ι_K '' zhSimplexCarrier K.n (zhTetFinset t))
            (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_safe)) ∧
        (∀ t_sd ∈ K_sd.tets, (zhTetFinset t_sd ∩ X₀_sd).Nonempty →
          Disjoint (ι_K '' (π_sd '' zhSimplexCarrier K_sd.n (zhTetFinset t_sd)))
            (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_safe))) ∧
      (∀ t_sd ∈ K_sd.tets, ∃ t ∈ K.tets,
        π_sd '' zhSimplexCarrier K_sd.n (zhTetFinset t_sd) ⊆ zhSimplexCarrier K.n (zhTetFinset t) ∧
        ((zhTetFinset t_sd ∩ X₀_sd).Nonempty → (zhTetFinset t ∩ X₀).Nonempty)) ∧
      (∀ t_sd ∈ K_sd.tets, ¬ (zhTetFinset t_sd ⊆ X₀_sd)) ∧
      (∀ e : Finset (Fin K_sd.n), e.card = 2 → e ⊆ X₀_sd →
        (∃ t_sd ∈ K_sd.tets, e ⊆ zhTetFinset t_sd) →
          e ∈ surf2Edges K_sd.n (fc1SurfTris K_sd X₀_sd)) ∧
      (∀ f : Finset (Fin K_sd.n), f.card = 3 → f ⊆ X₀_sd →
        (∃ t_sd ∈ K_sd.tets, f ⊆ zhTetFinset t_sd) →
          f ∈ fc1SurfTris K_sd X₀_sd) ∧
      (∀ f ∈ fc1SurfTris K_sd X₀_sd,
        ¬ K_sd.isBdryFace f ∧
        (∃ t_neg ∈ K_sd.tets, f ⊆ zhTetFinset t_neg ∧
          ∀ u ∈ zhTetFinset t_neg \ X₀_sd, σ_sd u = -1) ∧
        (∃ t_pos ∈ K_sd.tets, f ⊆ zhTetFinset t_pos ∧
          ∀ u ∈ zhTetFinset t_pos \ X₀_sd, σ_sd u = 1)) ∧
      (∀ w_sd ∈ K_sd.carrier,
        fc1sMu K_sd X₀_sd w_sd ≤ 1 ∧
        (fc1sMu K_sd X₀_sd w_sd = 1 ↔ w_sd ∈ S_sd_all) ∧
        (w_sd ∈ S_sd_all ↔ π_sd w_sd ∈ surf2Carrier K.n (fc1SurfTris K X₀))) ∧
      (∀ C ∈ fc1SurfComps K X₀,
        C_sd_of C ∈ fc1SurfComps K_sd X₀_sd ∧
        C_sd_of C ⊆ X₀_sd ∧
        π_sd '' surf2Carrier K_sd.n
            ((fc1SurfTris K_sd X₀_sd).filter (fun f => decide (f ⊆ C_sd_of C))) =
          surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C)))) ∧
      (∀ C_sd ∈ fc1SurfComps K_sd X₀_sd, ∃ C ∈ fc1SurfComps K X₀, C_sd = C_sd_of C) ∧
      ((∀ u ∈ X₀_sd, ∑ i : Fin K.n, (π_sd (Pi.single u 1)) i * h_K i = c₁) ∧
       (∀ t_sd ∈ K_sd.tets, (zhTetFinset t_sd ∩ X₀_sd).Nonempty →
         ((∀ u ∈ zhTetFinset t_sd \ X₀_sd,
             σ_sd u = -1 ∧ ∑ i : Fin K.n, (π_sd (Pi.single u 1)) i * h_K i < c₁) ∨
          (∀ u ∈ zhTetFinset t_sd \ X₀_sd,
             σ_sd u = 1 ∧ c₁ < ∑ i : Fin K.n, (π_sd (Pi.single u 1)) i * h_K i)))) ∧
      Function.Injective emb_neg ∧
      Function.Injective emb_pos ∧
      Disjoint X_neg X_pos ∧
      (∀ x ∈ X₀_sd,
        π_split (Pi.single (emb_neg x) 1) = Pi.single x 1 ∧
        π_split (Pi.single (emb_pos x) 1) = Pi.single x 1) ∧
      (∀ z : Fin M_split.n → ℝ,
        fc1sMu K_sd X₀_sd (π_split z) =
          (∑ x ∈ X₀_sd, z (emb_neg x)) + (∑ x ∈ X₀_sd, z (emb_pos x))) ∧
      π_split '' M_split.carrier = K_sd.carrier ∧
      π_split '' M_split.bdryCarrier = K_sd.bdryCarrier ∪ S_sd_all ∧
      π_split '' S_neg_all = S_sd_all ∧
      π_split '' S_pos_all = S_sd_all ∧
      Set.InjOn π_split S_neg_all ∧
      Set.InjOn π_split S_pos_all ∧
      Set.InjOn π_split (M_split.carrier \ (S_neg_all ∪ S_pos_all)) ∧
      π_split '' (M_split.carrier \ (S_neg_all ∪ S_pos_all)) = K_sd.carrier \ S_sd_all ∧
      (∀ t' ∈ M_split.tets, ∃ t_sd ∈ K_sd.tets,
        π_split '' zhSimplexCarrier M_split.n (zhTetFinset t') =
          zhSimplexCarrier K_sd.n (zhTetFinset t_sd) ∧
        (zhTetFinset t' ∩ X_neg = ∅ ∨
         zhTetFinset t' ∩ X_neg = (zhTetFinset t_sd ∩ X₀_sd).image emb_neg) ∧
        (zhTetFinset t' ∩ X_pos = ∅ ∨
         zhTetFinset t' ∩ X_pos = (zhTetFinset t_sd ∩ X₀_sd).image emb_pos)) ∧
      (∀ f' : Finset (Fin M_split.n),
        (f' ∈ tris_neg ∨ f' ∈ tris_pos) → M_split.isBdryFace f') ∧
      (∀ f' : Finset (Fin M_split.n),
        M_split.isBdryFace f' →
          (f' ∈ tris_neg ∨ f' ∈ tris_pos ∨
           (∃ f_b : Finset (Fin K_sd.n), K_sd.isBdryFace f_b ∧
             (f' = f_b.image emb_neg ∨ f' = f_b.image emb_pos)))) ∧
      (∀ z ∈ M_split.carrier,
        z ∈ M_split.bdryCarrier ↔ π_split z ∈ K_sd.bdryCarrier ∪ S_sd_all) ∧
      (∀ z ∈ M_split.carrier, π_split z ∉ S_sd_all → ∀ x ∈ X₀_sd,
        (0 < z (emb_neg x) →
          ∀ t_sd ∈ K_sd.tets, π_split z ∈ zhSimplexCarrier K_sd.n (zhTetFinset t_sd) →
            ∀ u ∈ zhTetFinset t_sd \ X₀_sd, σ_sd u = -1) ∧
        (0 < z (emb_pos x) →
          ∀ t_sd ∈ K_sd.tets, π_split z ∈ zhSimplexCarrier K_sd.n (zhTetFinset t_sd) →
            ∀ u ∈ zhTetFinset t_sd \ X₀_sd, σ_sd u = 1)) :=
by
  intro hRelabel
    W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
    K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K h_K
    hSlice hhK_X0 hhK_tet hhK_surf
    D_K K_sd π_sd sOf X₀_sd σ_sd C_sd_of M_split π_split
    emb_neg emb_pos X_neg X_pos tris_neg tris_pos S_sd_all S_neg_all S_pos_all
    hSd3
  obtain ⟨_, _, _, _, _, hFC1_K, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hAlpha_K, _, _, _, _, _, _, _, _, _,
    hSurfVerts_K, _, hNoSub_K, hEdgeFull_K, hBdryVert_K, hBdryEdge_K, _,
    _, _, _⟩ := hSlice
  obtain ⟨hSd_inj, hSd_u, hSd_surj, hSd_chain, hSd_bdry, hFC1_Ksd,
    _hSdPsi_left, hSdPsi_right, hSd_tet⟩ := hSd3

  
  
  
  have hChainCardInj : ∀ (S : Finset (Fin K_sd.n)),
      (∀ u ∈ S, ∀ v ∈ S, sOf u ⊆ sOf v ∨ sOf v ⊆ sOf u) →
      Set.InjOn (fun u => (sOf u).card) (S : Set (Fin K_sd.n)) := by
    intro S hComp u hu v hv hCardEq
    rcases hComp u hu v hv with huv | hvu
    · exact hSd_inj (Finset.eq_of_subset_of_card_le huv (le_of_eq hCardEq.symm))
    · exact hSd_inj (Finset.eq_of_subset_of_card_le hvu (le_of_eq hCardEq)).symm

  have hBdryHasTet_K : ∀ f_b : Finset (Fin K.n),
      K.isBdryFace f_b → f_b.card = 3 ∧ ∃ t ∈ K.tets, f_b ⊆ zhTetFinset t := by
    intro f_b ⟨hcard, hlen⟩
    refine ⟨hcard, ?_⟩
    have hpos : 0 < (K.tets.filter (fun t => decide (f_b ⊆ zhTetFinset t))).length := by omega
    obtain ⟨t, ht⟩ := List.length_pos_iff_exists_mem.mp hpos
    obtain ⟨ht_mem, hdec⟩ := List.mem_filter.mp ht
    exact ⟨t, ht_mem, of_decide_eq_true hdec⟩

  have hBdryHasTet_Ksd : ∀ F_b : Finset (Fin K_sd.n),
      K_sd.isBdryFace F_b → F_b.card = 3 ∧ ∃ t_sd ∈ K_sd.tets, F_b ⊆ zhTetFinset t_sd := by
    intro F_b ⟨hcard, hlen⟩
    refine ⟨hcard, ?_⟩
    have hpos : 0 < (K_sd.tets.filter (fun t => decide (F_b ⊆ zhTetFinset t))).length := by omega
    obtain ⟨t_sd, ht⟩ := List.length_pos_iff_exists_mem.mp hpos
    obtain ⟨ht_mem, hdec⟩ := List.mem_filter.mp ht
    exact ⟨t_sd, ht_mem, of_decide_eq_true hdec⟩

  have hSurfTriProps_K : ∀ f ∈ fc1SurfTris K X₀,
      f ⊆ X₀ ∧ f.card = 3 ∧ ∃ t ∈ K.tets, f ⊆ zhTetFinset t := by
    intro f hf
    obtain ⟨hf_pow, hf_dec⟩ := List.mem_filter.mp hf
    obtain ⟨hf_sub, hf_card⟩ := Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf_pow)
    exact ⟨hf_sub, hf_card, of_decide_eq_true hf_dec⟩

  
  have hTetParent_sd : ∀ t_sd ∈ K_sd.tets, ∃ t ∈ K.tets,
      π_sd '' zhSimplexCarrier K_sd.n (zhTetFinset t_sd) ⊆ zhSimplexCarrier K.n (zhTetFinset t) ∧
      ((zhTetFinset t_sd ∩ X₀_sd).Nonempty → (zhTetFinset t ∩ X₀).Nonempty) := by
    intro t_sd ht_sd
    obtain ⟨t, ht, hSub_u, hImg_sub⟩ := hSd_tet t_sd ht_sd
    refine ⟨t, ht, hImg_sub, ?_⟩
    rintro ⟨u₀, hu₀⟩
    obtain ⟨hu₀_tet, hu₀_X0⟩ := Finset.mem_inter.mp hu₀
    have hs_X0 : sOf u₀ ⊆ X₀ := (Finset.mem_filter.mp hu₀_X0).2
    obtain ⟨x₀, hx₀⟩ := (hSd_u u₀).1
    exact ⟨x₀, Finset.mem_inter.mpr ⟨hSub_u u₀ hu₀_tet hx₀, hs_X0 hx₀⟩⟩

  
  have hAlphaSafe : ∃ α_safe : ℝ,
      r₃ < α_safe ∧ α_safe < 1 / 2 ∧
      Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_safe) ∧
      (∀ t ∈ K.tets, (zhTetFinset t ∩ X₀).Nonempty →
        Disjoint (ι_K '' zhSimplexCarrier K.n (zhTetFinset t))
          (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_safe)) ∧
      (∀ t_sd ∈ K_sd.tets, (zhTetFinset t_sd ∩ X₀_sd).Nonempty →
        Disjoint (ι_K '' (π_sd '' zhSimplexCarrier K_sd.n (zhTetFinset t_sd)))
          (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_safe)) := by
    obtain ⟨α_safe, hα_lo, hα_hi, hDisj_X1, hDisj_K⟩ := hAlpha_K
    refine ⟨α_safe, hα_lo, hα_hi, hDisj_X1, hDisj_K, ?_⟩
    intro t_sd ht_sd hne_sd
    obtain ⟨t, ht, hImg_sub, hne_imp⟩ := hTetParent_sd t_sd ht_sd
    exact Disjoint.mono_left (Set.image_mono hImg_sub) (hDisj_K t ht (hne_imp hne_sd))

  
  have hNoSub_sd : ∀ t_sd ∈ K_sd.tets, ¬ (zhTetFinset t_sd ⊆ X₀_sd) := by
    intro t_sd ht_sd hSub
    have hcard_tsd : (zhTetFinset t_sd).card = 4 := hFC1_Ksd.2.2.1 t_sd ht_sd
    obtain ⟨t, ht, hSub_t, hComp⟩ :=
      (hSd_chain (zhTetFinset t_sd)).mp ⟨t_sd, ht_sd, Finset.Subset.rfl⟩
    have hcard_t : (zhTetFinset t).card = 4 := hFC1_K.2.2.1 t ht
    have hInj := hChainCardInj (zhTetFinset t_sd) hComp
    have hImgCard : ((zhTetFinset t_sd).image (fun u => (sOf u).card)).card = 4 := by
      rw [Finset.card_image_of_injOn hInj, hcard_tsd]
    have hEx4 : ∃ u₄ ∈ zhTetFinset t_sd, ¬ ((sOf u₄).card ≤ 3) := by
      by_contra hAllLe3
      push_neg at hAllLe3
      have hSub123 : (zhTetFinset t_sd).image (fun u => (sOf u).card) ⊆ ({1, 2, 3} : Finset ℕ) := by
        intro c hc
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hc
        have hpos : 1 ≤ (sOf u).card := Finset.card_pos.mpr (hSd_u u).1
        have hle3 : (sOf u).card ≤ 3 := hAllLe3 u hu
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hle : ((zhTetFinset t_sd).image (fun u => (sOf u).card)).card ≤
          (({1, 2, 3} : Finset ℕ)).card := Finset.card_le_card hSub123
      have h123 : (({1, 2, 3} : Finset ℕ)).card = 3 := by decide
      omega
    obtain ⟨u₄, hu₄, hnot3⟩ := hEx4
    have hle4 : (sOf u₄).card ≤ 4 := hcard_t ▸ Finset.card_le_card (hSub_t u₄ hu₄)
    have heq4 : (sOf u₄).card = 4 := by omega
    have hs_eq : sOf u₄ = zhTetFinset t :=
      Finset.eq_of_subset_of_card_le (hSub_t u₄ hu₄) (by omega)
    have hu₄_X0 : sOf u₄ ⊆ X₀ := (Finset.mem_filter.mp (hSub hu₄)).2
    rw [hs_eq] at hu₄_X0
    exact hNoSub_K t ht hu₄_X0

  
  have hChainExt3 : ∀ (f₀ : Finset (Fin K.n)) (S : Finset (Fin K_sd.n)),
      f₀.card = 3 →
      (∃ t ∈ K.tets, f₀ ⊆ zhTetFinset t) →
      (∀ u ∈ S, sOf u ⊆ f₀) →
      (∀ u ∈ S, ∀ v ∈ S, sOf u ⊆ sOf v ∨ sOf v ⊆ sOf u) →
      ∃ (x₀ x₁ x₂ : Fin K.n) (F : Finset (Fin K_sd.n)),
        x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₁ ≠ x₂ ∧
        f₀ = {x₀, x₁, x₂} ∧
        F.card = 3 ∧
        S ⊆ F ∧
        F.image sOf = {{x₀}, {x₀, x₁}, f₀} := by
    intro f₀ S hf₀_card ⟨t, ht, hf₀_t⟩ hS_sub hS_comp
    have hEx_x0 : ∃ x₀ ∈ f₀, ∀ u ∈ S, x₀ ∈ sOf u := by
      by_cases h1 : ∃ u₁ ∈ S, (sOf u₁).card = 1
      · obtain ⟨u₁, hu₁, hc1⟩ := h1
        obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.mp hc1
        have hx₀_f0 : x₀ ∈ f₀ := hS_sub u₁ hu₁ (hx₀_eq ▸ Finset.mem_singleton_self x₀)
        refine ⟨x₀, hx₀_f0, ?_⟩
        intro u hu
        rcases hS_comp u₁ hu₁ u hu with hsub | hsup
        · exact hsub (hx₀_eq ▸ Finset.mem_singleton_self x₀)
        · have hpos : 1 ≤ (sOf u).card := Finset.card_pos.mpr (hSd_u u).1
          have heq : sOf u = sOf u₁ := Finset.eq_of_subset_of_card_le hsup (by omega)
          rw [heq, hx₀_eq]
          exact Finset.mem_singleton_self x₀
      · push_neg at h1
        by_cases h2 : ∃ u₂ ∈ S, (sOf u₂).card = 2
        · obtain ⟨u₂, hu₂, hc2⟩ := h2
          obtain ⟨x₀, hx₀_u2⟩ := (hSd_u u₂).1
          refine ⟨x₀, hS_sub u₂ hu₂ hx₀_u2, ?_⟩
          intro u hu
          rcases hS_comp u₂ hu₂ u hu with hsub | hsup
          · exact hsub hx₀_u2
          · have hpos : 1 ≤ (sOf u).card := Finset.card_pos.mpr (hSd_u u).1
            have hne1 : (sOf u).card ≠ 1 := h1 u hu
            have heq : sOf u = sOf u₂ := Finset.eq_of_subset_of_card_le hsup (by omega)
            rwa [heq]
        · push_neg at h2
          have hf0_ne : f₀.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨x₀, hx₀⟩ := hf0_ne
          refine ⟨x₀, hx₀, ?_⟩
          intro u hu
          have hpos : 1 ≤ (sOf u).card := Finset.card_pos.mpr (hSd_u u).1
          have hle3 : (sOf u).card ≤ 3 := hf₀_card ▸ Finset.card_le_card (hS_sub u hu)
          have hne1 := h1 u hu
          have hne2 := h2 u hu
          have heq : sOf u = f₀ := Finset.eq_of_subset_of_card_le (hS_sub u hu) (by omega)
          rwa [heq]
    obtain ⟨x₀, hx₀_f0, hx₀_all⟩ := hEx_x0
    have hEx_x1 : ∃ x₁ ∈ f₀, x₁ ≠ x₀ ∧ ∀ u ∈ S, (sOf u).card = 2 → sOf u = {x₀, x₁} := by
      by_cases h2 : ∃ u₂ ∈ S, (sOf u₂).card = 2
      · obtain ⟨u₂, hu₂, hc2⟩ := h2
        have hx₀_u2 : x₀ ∈ sOf u₂ := hx₀_all u₂ hu₂
        have hc_er : ((sOf u₂).erase x₀).card = 1 := by
          rw [Finset.card_erase_of_mem hx₀_u2, hc2]
        obtain ⟨x₁, hx₁_eq⟩ := Finset.card_eq_one.mp hc_er
        have hx₁_mem_er : x₁ ∈ (sOf u₂).erase x₀ := hx₁_eq ▸ Finset.mem_singleton_self x₁
        have hx₁_ne : x₁ ≠ x₀ := (Finset.mem_erase.mp hx₁_mem_er).1
        have hx₁_u2 : x₁ ∈ sOf u₂ := (Finset.mem_erase.mp hx₁_mem_er).2
        have hu₂_eq : sOf u₂ = {x₀, x₁} := by
          rw [← Finset.insert_erase hx₀_u2, hx₁_eq]
        refine ⟨x₁, hS_sub u₂ hu₂ hx₁_u2, hx₁_ne, ?_⟩
        intro u hu hcu2
        rcases hS_comp u hu u₂ hu₂ with hsub | hsup
        · rw [Finset.eq_of_subset_of_card_le hsub (by omega), hu₂_eq]
        · rw [← Finset.eq_of_subset_of_card_le hsup (by omega), hu₂_eq]
      · push_neg at h2
        have hc_er : (f₀.erase x₀).card = 2 := by
          rw [Finset.card_erase_of_mem hx₀_f0, hf₀_card]
        obtain ⟨x₁, hx₁_er⟩ := Finset.card_pos.mp (by omega : 0 < (f₀.erase x₀).card)
        exact ⟨x₁, (Finset.mem_erase.mp hx₁_er).2, (Finset.mem_erase.mp hx₁_er).1,
          fun u hu hcu2 => False.elim (h2 u hu hcu2)⟩
    obtain ⟨x₁, hx₁_f0, hx₁_ne0, hx₁_c2⟩ := hEx_x1
    have hx₁_er0 : x₁ ∈ f₀.erase x₀ := Finset.mem_erase.mpr ⟨hx₁_ne0, hx₁_f0⟩
    have hc_er2 : ((f₀.erase x₀).erase x₁).card = 1 := by
      rw [Finset.card_erase_of_mem hx₁_er0, Finset.card_erase_of_mem hx₀_f0, hf₀_card]
    obtain ⟨x₂, hx₂_eq⟩ := Finset.card_eq_one.mp hc_er2
    have hx₂_mem_er2 : x₂ ∈ (f₀.erase x₀).erase x₁ := hx₂_eq ▸ Finset.mem_singleton_self x₂
    have hx₂_ne1 : x₂ ≠ x₁ := (Finset.mem_erase.mp hx₂_mem_er2).1
    have hx₂_er0 : x₂ ∈ f₀.erase x₀ := (Finset.mem_erase.mp hx₂_mem_er2).2
    have hx₂_ne0 : x₂ ≠ x₀ := (Finset.mem_erase.mp hx₂_er0).1
    have hx₂_f0 : x₂ ∈ f₀ := (Finset.mem_erase.mp hx₂_er0).2
    have h01 : x₀ ≠ x₁ := hx₁_ne0.symm
    have h02 : x₀ ≠ x₂ := hx₂_ne0.symm
    have h12 : x₁ ≠ x₂ := hx₂_ne1.symm
    have hf₀_eq : f₀ = {x₀, x₁, x₂} := by
      apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hx₀_f0
        · exact hx₁_f0
        · exact hx₂_f0
      · have hc3 : ({x₀, x₁, x₂} : Finset (Fin K.n)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
              Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
        omega
    obtain ⟨w₁, hw₁⟩ := hSd_surj {x₀} (Finset.singleton_nonempty x₀)
      ⟨t, ht, (Finset.singleton_subset_iff.mpr hx₀_f0).trans hf₀_t⟩
    obtain ⟨w₂, hw₂⟩ := hSd_surj {x₀, x₁} ⟨x₀, by simp⟩
      ⟨t, ht, (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption :
        ({x₀, x₁} : Finset (Fin K.n)) ⊆ f₀).trans hf₀_t⟩
    obtain ⟨w₃, hw₃⟩ := hSd_surj f₀ ⟨x₀, hx₀_f0⟩ ⟨t, ht, hf₀_t⟩
    have hw12 : w₁ ≠ w₂ := by
      intro h; have hc := congrArg (fun u => (sOf u).card) h
      rw [hw₁, hw₂, Finset.card_singleton, Finset.card_pair h01] at hc; omega
    have hw13 : w₁ ≠ w₃ := by
      intro h; have hc := congrArg (fun u => (sOf u).card) h
      rw [hw₁, hw₃, Finset.card_singleton, hf₀_card] at hc; omega
    have hw23 : w₂ ≠ w₃ := by
      intro h; have hc := congrArg (fun u => (sOf u).card) h
      rw [hw₂, hw₃, Finset.card_pair h01, hf₀_card] at hc; omega
    let F : Finset (Fin K_sd.n) := {w₁, w₂, w₃}
    have hF_card : F.card = 3 := by
      dsimp [F]
      rw [Finset.card_insert_of_notMem (by simp [hw12, hw13]),
          Finset.card_insert_of_notMem (by simp [hw23]), Finset.card_singleton]
    have hF_img : F.image sOf = {{x₀}, {x₀, x₁}, f₀} := by
      dsimp [F]
      simp only [Finset.image_insert, Finset.image_singleton, hw₁, hw₂, hw₃]
    have hS_F : S ⊆ F := by
      intro u hu
      have hpos : 1 ≤ (sOf u).card := Finset.card_pos.mpr (hSd_u u).1
      have hle3 : (sOf u).card ≤ 3 := hf₀_card ▸ Finset.card_le_card (hS_sub u hu)
      have hcases : (sOf u).card = 1 ∨ (sOf u).card = 2 ∨ (sOf u).card = 3 := by omega
      dsimp [F]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hcases with hc1 | hc2 | hc3
      · left
        have hsub1 : ({x₀} : Finset (Fin K.n)) ⊆ sOf u :=
          Finset.singleton_subset_iff.mpr (hx₀_all u hu)
        have heq1 : {x₀} = sOf u := Finset.eq_of_subset_of_card_le hsub1 (by simp [hc1])
        exact hSd_inj (heq1.symm.trans hw₁.symm)
      · right; left
        exact hSd_inj ((hx₁_c2 u hu hc2).trans hw₂.symm)
      · right; right
        have heq3 : sOf u = f₀ := Finset.eq_of_subset_of_card_le (hS_sub u hu) (by omega)
        exact hSd_inj (heq3.trans hw₃.symm)
    exact ⟨x₀, x₁, x₂, F, h01, h02, h12, hf₀_eq, hF_card, hS_F, hF_img⟩

  
  have hTrisSd_iff : ∀ F : Finset (Fin K_sd.n),
      F ∈ fc1SurfTris K_sd X₀_sd ↔
        ∃ f ∈ fc1SurfTris K X₀, ∃ x₀ x₁ x₂ : Fin K.n,
          x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₁ ≠ x₂ ∧
          f = {x₀, x₁, x₂} ∧
          F.image sOf = {{x₀}, {x₀, x₁}, f} := by
    intro F
    constructor
    · intro hF
      obtain ⟨hF_pow, hF_dec⟩ := List.mem_filter.mp hF
      obtain ⟨hF_subX, hF_card⟩ := Finset.mem_powersetCard.mp (Finset.mem_toList.mp hF_pow)
      obtain ⟨t_sd, ht_sd, hF_tet⟩ := of_decide_eq_true hF_dec
      obtain ⟨t, ht, hSub_t, hComp⟩ := (hSd_chain F).mp ⟨t_sd, ht_sd, hF_tet⟩
      have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u_max, hu_max, hMax⟩ := Finset.exists_max_image F (fun u => (sOf u).card) hF_ne
      have hSub_max : ∀ u ∈ F, sOf u ⊆ sOf u_max := by
        intro u hu
        rcases hComp u hu u_max hu_max with hsub | hsup
        · exact hsub
        · exact le_of_eq (Finset.eq_of_subset_of_card_le hsup (hMax u hu)).symm
      have hInj := hChainCardInj F hComp
      have hImgCard : (F.image (fun u => (sOf u).card)).card = 3 := by
        rw [Finset.card_image_of_injOn hInj, hF_card]
      have hGe3 : 3 ≤ (sOf u_max).card := by
        by_contra hlt3
        have hSub12 : F.image (fun u => (sOf u).card) ⊆ ({1, 2} : Finset ℕ) := by
          intro c hc
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hc
          have hpos : 1 ≤ (sOf u).card := Finset.card_pos.mpr (hSd_u u).1
          have hle_m := hMax u hu
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        have hle2 := Finset.card_le_card hSub12
        have hc12 : (({1, 2} : Finset ℕ)).card = 2 := by decide
        omega
      have hcard_t : (zhTetFinset t).card = 4 := hFC1_K.2.2.1 t ht
      have hLe4 : (sOf u_max).card ≤ 4 := hcard_t ▸ Finset.card_le_card (hSub_t u_max hu_max)
      have hNe4 : (sOf u_max).card ≠ 4 := by
        intro heq4
        have hs_eq : sOf u_max = zhTetFinset t :=
          Finset.eq_of_subset_of_card_le (hSub_t u_max hu_max) (by omega)
        have hX : sOf u_max ⊆ X₀ := (Finset.mem_filter.mp (hF_subX hu_max)).2
        rw [hs_eq] at hX
        exact hNoSub_K t ht hX
      have hCardMax3 : (sOf u_max).card = 3 := by omega
      let f := sOf u_max
      have hf_X0 : f ⊆ X₀ := (Finset.mem_filter.mp (hF_subX hu_max)).2
      have hf_mem : f ∈ fc1SurfTris K X₀ := by
        dsimp [fc1SurfTris]
        exact List.mem_filter.mpr ⟨Finset.mem_toList.mpr
          (Finset.mem_powersetCard.mpr ⟨hf_X0, hCardMax3⟩),
          decide_eq_true ⟨t, ht, hSub_t u_max hu_max⟩⟩
      obtain ⟨x₀, x₁, x₂, F', h01, h02, h12, hf_eq, hF'_card, hFF', hF'_img⟩ :=
        hChainExt3 f F hCardMax3 ⟨t, ht, hSub_t u_max hu_max⟩ hSub_max hComp
      have hF_eq : F = F' := Finset.eq_of_subset_of_card_le hFF' (by omega)
      rw [hF_eq]
      exact ⟨f, hf_mem, x₀, x₁, x₂, h01, h02, h12, hf_eq, hF'_img⟩
    · rintro ⟨f, hf_mem, x₀, x₁, x₂, h01, h02, h12, hf_eq, hImg⟩
      obtain ⟨hf_X0, hf_card, t, ht, hf_t⟩ := hSurfTriProps_K f hf_mem
      have h_s12 : ({x₀} : Finset (Fin K.n)) ≠ {x₀, x₁} := by
        intro h; have hc := congrArg Finset.card h
        rw [Finset.card_singleton, Finset.card_pair h01] at hc; omega
      have h_s13 : ({x₀} : Finset (Fin K.n)) ≠ f := by
        intro h; have hc := congrArg Finset.card h
        rw [Finset.card_singleton, hf_card] at hc; omega
      have h_s23 : ({x₀, x₁} : Finset (Fin K.n)) ≠ f := by
        intro h; have hc := congrArg Finset.card h
        rw [Finset.card_pair h01, hf_card] at hc; omega
      have hImg_card : (({{x₀}, {x₀, x₁}, f} : Finset (Finset (Fin K.n)))).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h_s12, h_s13]),
            Finset.card_insert_of_notMem (by simp [h_s23]), Finset.card_singleton]
      have hF_card : F.card = 3 := by
        have hc := Finset.card_image_of_injective F hSd_inj
        rw [hImg, hImg_card] at hc
        exact hc.symm
      have hSub_f : ∀ u ∈ F, sOf u = {x₀} ∨ sOf u = {x₀, x₁} ∨ sOf u = f := by
        intro u hu
        have hm : sOf u ∈ F.image sOf := Finset.mem_image_of_mem sOf hu
        rw [hImg] at hm
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
      have hSub_f_set : ∀ u ∈ F, sOf u ⊆ f := by
        intro u hu
        rcases hSub_f u hu with h1 | h2 | h3
        · rw [h1, hf_eq]; intro z hz; simp at hz ⊢; left; exact hz
        · rw [h2, hf_eq]; intro z hz; simp at hz ⊢; rcases hz with rfl | rfl
          · left; rfl
          · right; left; rfl
        · rw [h3]
      have hF_subX : F ⊆ X₀_sd := by
        intro u hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (hSub_f_set u hu).trans hf_X0⟩
      have h1_sub_2 : ({x₀} : Finset (Fin K.n)) ⊆ {x₀, x₁} := by
        intro z hz; simp at hz ⊢; left; exact hz
      have h2_sub_f : ({x₀, x₁} : Finset (Fin K.n)) ⊆ f := by
        rw [hf_eq]; intro z hz; simp at hz ⊢; rcases hz with rfl | rfl
        · left; rfl
        · right; left; rfl
      have hComp_F : ∀ u ∈ F, ∀ v ∈ F, sOf u ⊆ sOf v ∨ sOf v ⊆ sOf u := by
        intro u hu v hv
        rcases hSub_f u hu with hu1 | hu2 | hu3 <;>
          rcases hSub_f v hv with hv1 | hv2 | hv3
        · rw [hu1, hv1]; exact Or.inl Finset.Subset.rfl
        · rw [hu1, hv2]; exact Or.inl h1_sub_2
        · rw [hu1, hv3]; exact Or.inl (h1_sub_2.trans h2_sub_f)
        · rw [hu2, hv1]; exact Or.inr h1_sub_2
        · rw [hu2, hv2]; exact Or.inl Finset.Subset.rfl
        · rw [hu2, hv3]; exact Or.inl h2_sub_f
        · rw [hu3, hv1]; exact Or.inr (h1_sub_2.trans h2_sub_f)
        · rw [hu3, hv2]; exact Or.inr h2_sub_f
        · rw [hu3, hv3]; exact Or.inl Finset.Subset.rfl
      obtain ⟨t_sd, ht_sd, hF_tet⟩ :=
        (hSd_chain F).mpr ⟨t, ht, fun u hu => (hSub_f_set u hu).trans hf_t, hComp_F⟩
      dsimp [fc1SurfTris]
      exact List.mem_filter.mpr ⟨Finset.mem_toList.mpr
        (Finset.mem_powersetCard.mpr ⟨hF_subX, hF_card⟩),
        decide_eq_true ⟨t_sd, ht_sd, hF_tet⟩⟩

  
  have hFullChain_sd : ∀ S : Finset (Fin K_sd.n),
      S.Nonempty → S ⊆ X₀_sd →
      (∃ t_sd ∈ K_sd.tets, S ⊆ zhTetFinset t_sd) →
      ∃ F ∈ fc1SurfTris K_sd X₀_sd, S ⊆ F := by
    intro S hS_ne hS_X0 ⟨t_sd, ht_sd, hS_tet⟩
    obtain ⟨t, ht, hSub_t, hComp⟩ := (hSd_chain S).mp ⟨t_sd, ht_sd, hS_tet⟩
    obtain ⟨u_max, hu_max, hMax⟩ := Finset.exists_max_image S (fun u => (sOf u).card) hS_ne
    have hSub_max : ∀ u ∈ S, sOf u ⊆ sOf u_max := by
      intro u hu
      rcases hComp u hu u_max hu_max with hsub | hsup
      · exact hsub
      · exact le_of_eq (Finset.eq_of_subset_of_card_le hsup (hMax u hu)).symm
    let s_max := sOf u_max
    have hs_X0 : s_max ⊆ X₀ := (Finset.mem_filter.mp (hS_X0 hu_max)).2
    have hs_t : s_max ⊆ zhTetFinset t := hSub_t u_max hu_max
    have hs_pos : 1 ≤ s_max.card := Finset.card_pos.mpr (hSd_u u_max).1
    have hcard_t : (zhTetFinset t).card = 4 := hFC1_K.2.2.1 t ht
    have hs_le4 : s_max.card ≤ 4 := hcard_t ▸ Finset.card_le_card hs_t
    have hs_ne4 : s_max.card ≠ 4 := by
      intro heq4
      have hs_eq : s_max = zhTetFinset t := Finset.eq_of_subset_of_card_le hs_t (by omega)
      rw [hs_eq] at hs_X0
      exact hNoSub_K t ht hs_X0
    have hEx_f : ∃ f ∈ fc1SurfTris K X₀, s_max ⊆ f := by
      have hcases : s_max.card = 1 ∨ s_max.card = 2 ∨ s_max.card = 3 := by omega
      rcases hcases with hc1 | hc2 | hc3
      · obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hc1
        have hv_X0 : v ∈ surf2Verts K.n (fc1SurfTris K X₀) := by
          rw [hSurfVerts_K]
          exact hs_X0 (hv_eq ▸ Finset.mem_singleton_self v)
        obtain ⟨_, f, hf, hv_f⟩ := Finset.mem_filter.mp hv_X0
        exact ⟨f, hf, hv_eq ▸ Finset.singleton_subset_iff.mpr hv_f⟩
      · have he_mem := hEdgeFull_K s_max hc2 hs_X0 ⟨t, ht, hs_t⟩
        obtain ⟨_, _, f, hf, hs_f⟩ := Finset.mem_filter.mp he_mem
        exact ⟨f, hf, hs_f⟩
      · refine ⟨s_max, ?_, Finset.Subset.rfl⟩
        dsimp [fc1SurfTris]
        exact List.mem_filter.mpr ⟨Finset.mem_toList.mpr
          (Finset.mem_powersetCard.mpr ⟨hs_X0, hc3⟩),
          decide_eq_true ⟨t, ht, hs_t⟩⟩
    obtain ⟨f, hf, hs_f⟩ := hEx_f
    obtain ⟨_, hf_card, t_f, ht_f, hf_tf⟩ := hSurfTriProps_K f hf
    obtain ⟨x₀, x₁, x₂, F, h01, h02, h12, hf_eq, _, hS_F, hF_img⟩ :=
      hChainExt3 f S hf_card ⟨t_f, ht_f, hf_tf⟩
        (fun u hu => (hSub_max u hu).trans hs_f) hComp
    exact ⟨F, (hTrisSd_iff F).mpr ⟨f, hf, x₀, x₁, x₂, h01, h02, h12, hf_eq, hF_img⟩, hS_F⟩

  
  have hSurfVerts_sd : surf2Verts K_sd.n (fc1SurfTris K_sd X₀_sd) = X₀_sd := by
    ext u
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨F, hF, huF⟩
      obtain ⟨hF_pow, _⟩ := List.mem_filter.mp hF
      exact (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hF_pow)).1 huF
    · intro hu
      obtain ⟨t_sd, ht_sd, hu_tet⟩ := hFC1_Ksd.2.2.2.1 u
      obtain ⟨F, hF, huF⟩ := hFullChain_sd {u} (Finset.singleton_nonempty u)
        (Finset.singleton_subset_iff.mpr hu) ⟨t_sd, ht_sd, Finset.singleton_subset_iff.mpr hu_tet⟩
      exact ⟨F, hF, huF (Finset.mem_singleton_self u)⟩

  
  have hEdgeFull_sd : ∀ e : Finset (Fin K_sd.n), e.card = 2 → e ⊆ X₀_sd →
      (∃ t_sd ∈ K_sd.tets, e ⊆ zhTetFinset t_sd) →
        e ∈ surf2Edges K_sd.n (fc1SurfTris K_sd X₀_sd) := by
    intro e he_card he_X0 he_tet
    have he_ne : e.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨F, hF, heF⟩ := hFullChain_sd e he_ne he_X0 he_tet
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_card, F, hF, heF⟩

  
  have hTriFull_sd : ∀ f : Finset (Fin K_sd.n), f.card = 3 → f ⊆ X₀_sd →
      (∃ t_sd ∈ K_sd.tets, f ⊆ zhTetFinset t_sd) →
        f ∈ fc1SurfTris K_sd X₀_sd := by
    intro f hf_card hf_X0 hf_tet
    dsimp [fc1SurfTris]
    exact List.mem_filter.mpr ⟨Finset.mem_toList.mpr
      (Finset.mem_powersetCard.mpr ⟨hf_X0, hf_card⟩),
      decide_eq_true hf_tet⟩

  
  have hBdryChainExt : ∀ (f_b : Finset (Fin K.n)) (S : Finset (Fin K_sd.n)),
      K.isBdryFace f_b →
      (∀ u ∈ S, sOf u ⊆ f_b) →
      (∀ u ∈ S, ∀ v ∈ S, sOf u ⊆ sOf v ∨ sOf v ⊆ sOf u) →
      ∃ F_sd : Finset (Fin K_sd.n), K_sd.isBdryFace F_sd ∧ S ⊆ F_sd := by
    intro f_b S hfb hS_sub hS_comp
    obtain ⟨hfb_card, hfb_tet⟩ := hBdryHasTet_K f_b hfb
    obtain ⟨x₀, x₁, x₂, F_sd, h01, _, _, hfb_eq, _, hS_F, hF_img⟩ :=
      hChainExt3 f_b S hfb_card hfb_tet hS_sub hS_comp
    have hx₀ : x₀ ∈ f_b := by rw [hfb_eq]; simp
    have hx₁ : x₁ ∈ f_b := by rw [hfb_eq]; simp
    exact ⟨F_sd, (hSd_bdry F_sd).mpr ⟨f_b, hfb, x₀, x₁, hx₀, hx₁, h01, hF_img⟩, hS_F⟩

  have hBdryFaceSub_sd : ∀ F_b : Finset (Fin K_sd.n), K_sd.isBdryFace F_b →
      ∃ f_b : Finset (Fin K.n), K.isBdryFace f_b ∧ ∀ q ∈ F_b, sOf q ⊆ f_b := by
    intro F_b hFb
    obtain ⟨f_b, hfb, x₀, x₁, hx₀, hx₁, _, hImg⟩ := (hSd_bdry F_b).mp hFb
    refine ⟨f_b, hfb, ?_⟩
    intro q hq
    have hm : sOf q ∈ F_b.image sOf := Finset.mem_image_of_mem sOf hq
    rw [hImg] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2 | h3
    · rw [h1]; exact Finset.singleton_subset_iff.mpr hx₀
    · rw [h2]; intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
    · rw [h3]

  have hNoX0EqBdry_sd : ∀ u ∈ X₀_sd, ∀ f_b : Finset (Fin K.n),
      K.isBdryFace f_b → sOf u ≠ f_b := by
    intro u hu f_b hfb heq
    obtain ⟨hfb_card, hfb_tet⟩ := hBdryHasTet_K f_b hfb
    have hfb_X0 : f_b ⊆ X₀ := heq ▸ (Finset.mem_filter.mp hu).2
    have hfb_surf : f_b ∈ fc1SurfTris K X₀ := by
      dsimp [fc1SurfTris]
      exact List.mem_filter.mpr ⟨Finset.mem_toList.mpr
        (Finset.mem_powersetCard.mpr ⟨hfb_X0, hfb_card⟩),
        decide_eq_true hfb_tet⟩
    exact (hhK_surf f_b hfb_surf).1 hfb

  
  have hBdryVert_sd : ∀ u ∈ X₀_sd,
      (∃ F_b : Finset (Fin K_sd.n), K_sd.isBdryFace F_b ∧ u ∈ F_b) ↔
        ((sOf u).card = 1 ∧ ∃ e ∈ surf2BdryEdges K.n (fc1SurfTris K X₀), sOf u ⊆ e) ∨
        ((sOf u).card = 2 ∧ sOf u ∈ surf2BdryEdges K.n (fc1SurfTris K X₀)) := by
    intro u hu
    have hu_X0 : sOf u ⊆ X₀ := (Finset.mem_filter.mp hu).2
    constructor
    · rintro ⟨F_b, hFb, hu_Fb⟩
      obtain ⟨f_b, hfb, hSub_fb⟩ := hBdryFaceSub_sd F_b hFb
      have hu_fb : sOf u ⊆ f_b := hSub_fb u hu_Fb
      have hfb_card : f_b.card = 3 := hfb.1
      have hpos : 1 ≤ (sOf u).card := Finset.card_pos.mpr (hSd_u u).1
      have hle3 : (sOf u).card ≤ 3 := hfb_card ▸ Finset.card_le_card hu_fb
      have hne3 : (sOf u).card ≠ 3 := by
        intro hc3
        exact hNoX0EqBdry_sd u hu f_b hfb (Finset.eq_of_subset_of_card_le hu_fb (by omega))
      have h12 : (sOf u).card = 1 ∨ (sOf u).card = 2 := by omega
      rcases h12 with hc1 | hc2
      · left
        obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hc1
        have hv_X0 : v ∈ X₀ := hu_X0 (hv_eq ▸ Finset.mem_singleton_self v)
        have hv_fb : v ∈ f_b := hu_fb (hv_eq ▸ Finset.mem_singleton_self v)
        obtain ⟨e, he, hv_e⟩ := (hBdryVert_K v hv_X0).mp ⟨f_b, hfb, hv_fb⟩
        exact ⟨hc1, e, he, hv_eq ▸ Finset.singleton_subset_iff.mpr hv_e⟩
      · right
        exact ⟨hc2, (hBdryEdge_K (sOf u) hc2 hu_X0).mp ⟨f_b, hfb, hu_fb⟩⟩
    · rintro (⟨hc1, e, he, hu_e⟩ | ⟨hc2, he⟩)
      · have he_edge : e ∈ surf2Edges K.n (fc1SurfTris K X₀) := (Finset.mem_filter.mp he).1
        obtain ⟨_, he_card, f₀, hf₀, he_f₀⟩ := Finset.mem_filter.mp he_edge
        have he_X0 : e ⊆ X₀ := he_f₀.trans (hSurfTriProps_K f₀ hf₀).1
        obtain ⟨f_b, hfb, he_fb⟩ := (hBdryEdge_K e he_card he_X0).mpr he
        obtain ⟨F_b, hFb, hsub⟩ := hBdryChainExt f_b {u} hfb
          (fun q hq => (Finset.mem_singleton.mp hq ▸ hu_e).trans he_fb)
          (fun q hq r hr => by
            rw [Finset.mem_singleton.mp hq, Finset.mem_singleton.mp hr]
            exact Or.inl Finset.Subset.rfl)
        exact ⟨F_b, hFb, hsub (Finset.mem_singleton_self u)⟩
      · obtain ⟨f_b, hfb, hu_fb⟩ := (hBdryEdge_K (sOf u) hc2 hu_X0).mpr he
        obtain ⟨F_b, hFb, hsub⟩ := hBdryChainExt f_b {u} hfb
          (fun q hq => Finset.mem_singleton.mp hq ▸ hu_fb)
          (fun q hq r hr => by
            rw [Finset.mem_singleton.mp hq, Finset.mem_singleton.mp hr]
            exact Or.inl Finset.Subset.rfl)
        exact ⟨F_b, hFb, hsub (Finset.mem_singleton_self u)⟩

  
  have hBdryEdge_sd : ∀ e : Finset (Fin K_sd.n), e.card = 2 → e ⊆ X₀_sd →
      ((∃ F_b : Finset (Fin K_sd.n), K_sd.isBdryFace F_b ∧ e ⊆ F_b) ↔
        ∃ e₀ ∈ surf2BdryEdges K.n (fc1SurfTris K X₀), ∃ v ∈ e₀,
          e.image sOf = {{v}, e₀}) := by
    intro e he_card he_X0
    constructor
    · rintro ⟨F_b, hFb, he_Fb⟩
      obtain ⟨f_b, hfb, x₀, x₁, hx₀, hx₁, h01, hImg_Fb⟩ := (hSd_bdry F_b).mp hFb
      have hSub_img : e.image sOf ⊆ {{x₀}, {x₀, x₁}} := by
        intro s hs
        obtain ⟨u, hu_e, rfl⟩ := Finset.mem_image.mp hs
        have hm : sOf u ∈ F_b.image sOf := Finset.mem_image_of_mem sOf (he_Fb hu_e)
        rw [hImg_Fb] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr h2
        · exact False.elim (hNoX0EqBdry_sd u (he_X0 hu_e) f_b hfb h3)
      have hImg_card : (e.image sOf).card = 2 := by
        rw [Finset.card_image_of_injective e hSd_inj, he_card]
      have hTgt_le2 : (({{x₀}, {x₀, x₁}} : Finset (Finset (Fin K.n)))).card ≤ 2 :=
        Finset.card_le_two
      have hImg_eq : e.image sOf = {{x₀}, {x₀, x₁}} :=
        Finset.eq_of_subset_of_card_le hSub_img (by omega)
      let e₀ : Finset (Fin K.n) := {x₀, x₁}
      have he₀_in : e₀ ∈ e.image sOf := by rw [hImg_eq]; simp [e₀]
      obtain ⟨u₂, hu₂_e, hu₂_eq⟩ := Finset.mem_image.mp he₀_in
      have he₀_X0 : e₀ ⊆ X₀ := hu₂_eq ▸ (Finset.mem_filter.mp (he_X0 hu₂_e)).2
      have he₀_card : e₀.card = 2 := Finset.card_pair h01
      have he₀_fb : e₀ ⊆ f_b := by
        intro z hz; simp [e₀] at hz; rcases hz with rfl | rfl <;> assumption
      have he₀_bdry : e₀ ∈ surf2BdryEdges K.n (fc1SurfTris K X₀) :=
        (hBdryEdge_K e₀ he₀_card he₀_X0).mp ⟨f_b, hfb, he₀_fb⟩
      exact ⟨e₀, he₀_bdry, x₀, by simp [e₀], hImg_eq⟩
    · rintro ⟨e₀, he₀, v, hv_e₀, hImg_e⟩
      have he₀_edge : e₀ ∈ surf2Edges K.n (fc1SurfTris K X₀) := (Finset.mem_filter.mp he₀).1
      obtain ⟨_, he₀_card, f₀, hf₀, he₀_f₀⟩ := Finset.mem_filter.mp he₀_edge
      have he₀_X0 : e₀ ⊆ X₀ := he₀_f₀.trans (hSurfTriProps_K f₀ hf₀).1
      obtain ⟨f_b, hfb, he₀_fb⟩ := (hBdryEdge_K e₀ he₀_card he₀_X0).mpr he₀
      have hv_sub : ({v} : Finset (Fin K.n)) ⊆ e₀ := Finset.singleton_subset_iff.mpr hv_e₀
      have he_cases : ∀ q ∈ e, sOf q = {v} ∨ sOf q = e₀ := by
        intro q hq
        have hm : sOf q ∈ e.image sOf := Finset.mem_image_of_mem sOf hq
        rw [hImg_e] at hm
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
      exact hBdryChainExt f_b e hfb
        (fun q hq => by
          rcases he_cases q hq with h1 | h2
          · rw [h1]; exact hv_sub.trans he₀_fb
          · rw [h2]; exact he₀_fb)
        (fun q hq r hr => by
          rcases he_cases q hq with hq1 | hq2 <;> rcases he_cases r hr with hr1 | hr2
          · rw [hq1, hr1]; exact Or.inl Finset.Subset.rfl
          · rw [hq1, hr2]; exact Or.inl hv_sub
          · rw [hq2, hr1]; exact Or.inr hv_sub
          · rw [hq2, hr2]; exact Or.inl Finset.Subset.rfl)

  
  have hChord1 : ∀ (v : Fin K_sd.n) (S_w : Finset (Fin K_sd.n)),
      v ∉ X₀_sd →
      (∃ F_b0 : Finset (Fin K_sd.n), K_sd.isBdryFace F_b0 ∧ v ∈ F_b0) →
      S_w ⊆ X₀_sd →
      (∃ t_sd ∈ K_sd.tets, insert v S_w ⊆ zhTetFinset t_sd) →
      ∃ F_sd : Finset (Fin K_sd.n), K_sd.isBdryFace F_sd ∧ insert v S_w ⊆ F_sd := by
    intro v S_w hv_not ⟨F_b0, hFb0, hv_Fb0⟩ hSw_X0 hIns_tet
    obtain ⟨f_b0, hfb0, hSub_fb0⟩ := hBdryFaceSub_sd F_b0 hFb0
    have hv_fb0 : sOf v ⊆ f_b0 := hSub_fb0 v hv_Fb0
    have hv_notX0 : ¬ (sOf v ⊆ X₀) := fun h => hv_not (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
    obtain ⟨_, _, _, hComp⟩ := (hSd_chain (insert v S_w)).mp hIns_tet
    refine hBdryChainExt f_b0 (insert v S_w) hfb0 ?_ hComp
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq_Sw
    · exact hv_fb0
    · have hq_X0 : sOf q ⊆ X₀ := (Finset.mem_filter.mp (hSw_X0 hq_Sw)).2
      rcases hComp q hq v (Finset.mem_insert_self v S_w) with hqv | hvq
      · exact hqv.trans hv_fb0
      · exact False.elim (hv_notX0 (hvq.trans hq_X0))

  have hChord2 : ∀ (x : Fin K_sd.n) (S_w : Finset (Fin K_sd.n)),
      x ∈ X₀_sd →
      (∃ F_b : Finset (Fin K_sd.n), K_sd.isBdryFace F_b ∧ S_w ⊆ F_b) →
      (S_w \ X₀_sd).Nonempty →
      (∃ t_sd ∈ K_sd.tets, insert x S_w ⊆ zhTetFinset t_sd) →
      ∃ F_sd : Finset (Fin K_sd.n), K_sd.isBdryFace F_sd ∧ insert x S_w ⊆ F_sd := by
    intro x S_w hx ⟨F_b, hFb, hSw_Fb⟩ ⟨q_star, hq_star⟩ hIns_tet
    obtain ⟨f_b, hfb, hSub_fb⟩ := hBdryFaceSub_sd F_b hFb
    obtain ⟨hq_Sw, hq_not⟩ := Finset.mem_sdiff.mp hq_star
    have hx_X0 : sOf x ⊆ X₀ := (Finset.mem_filter.mp hx).2
    have hq_notX0 : ¬ (sOf q_star ⊆ X₀) :=
      fun h => hq_not (Finset.mem_filter.mpr ⟨Finset.mem_univ q_star, h⟩)
    obtain ⟨_, _, _, hComp⟩ := (hSd_chain (insert x S_w)).mp hIns_tet
    refine hBdryChainExt f_b (insert x S_w) hfb ?_ hComp
    intro q hq
    rcases Finset.mem_insert.mp hq with hqx_eq | hq_in
    · rw [hqx_eq]
      rcases hComp x (Finset.mem_insert_self x S_w) q_star (Finset.mem_insert_of_mem hq_Sw) with hxq | hqx
      · exact hxq.trans (hSub_fb q_star (hSw_Fb hq_Sw))
      · exact False.elim (hq_notX0 (hqx.trans hx_X0))
    · exact hSub_fb q (hSw_Fb hq_in)

  
  have hBaryEval : ∀ u : Fin K_sd.n,
      ∑ i : Fin K.n, (π_sd (Pi.single u 1)) i * h_K i =
        ((sOf u).card : ℝ)⁻¹ * ∑ i ∈ sOf u, h_K i := by
    intro u
    rw [(hSd_u u).2.2]
    have hstep : ∀ i : Fin K.n,
        simpBarycenter K.n (sOf u) i * h_K i =
          if i ∈ sOf u then ((sOf u).card : ℝ)⁻¹ * h_K i else 0 := by
      intro i
      dsimp [simpBarycenter]
      split_ifs <;> ring
    simp_rw [hstep, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun i : Fin K.n => i ∈ sOf u) = sOf u := by
      ext i; simp
    rw [hfilt, ← Finset.mul_sum]

  
  have hhK_X0sd : ∀ u ∈ X₀_sd, ∑ i : Fin K.n, (π_sd (Pi.single u 1)) i * h_K i = c₁ := by
    intro u hu
    rw [hBaryEval u]
    have hu_X0 : sOf u ⊆ X₀ := (Finset.mem_filter.mp hu).2
    have hsum : ∑ i ∈ sOf u, h_K i = ∑ _i ∈ sOf u, c₁ :=
      Finset.sum_congr rfl (fun i hi => hhK_X0 i (hu_X0 hi))
    have hpos : (0 : ℝ) < ((sOf u).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (hSd_u u).1)
    rw [hsum, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ (ne_of_gt hpos)]

  have hBaryLt : ∀ u : Fin K_sd.n,
      (∀ i ∈ sOf u, h_K i ≤ c₁) → (∃ i₀ ∈ sOf u, h_K i₀ < c₁) →
      σ_sd u = -1 ∧ ∑ i : Fin K.n, (π_sd (Pi.single u 1)) i * h_K i < c₁ := by
    intro u hle hex
    have hpos : (0 : ℝ) < ((sOf u).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (hSd_u u).1)
    have hsum_lt : ∑ i ∈ sOf u, h_K i < ((sOf u).card : ℝ) * c₁ := by
      calc ∑ i ∈ sOf u, h_K i < ∑ _i ∈ sOf u, c₁ := Finset.sum_lt_sum hle hex
        _ = ((sOf u).card : ℝ) * c₁ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hlt : ∑ i : Fin K.n, (π_sd (Pi.single u 1)) i * h_K i < c₁ := by
      rw [hBaryEval u]
      calc ((sOf u).card : ℝ)⁻¹ * ∑ i ∈ sOf u, h_K i
          < ((sOf u).card : ℝ)⁻¹ * (((sOf u).card : ℝ) * c₁) :=
            mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hpos)
        _ = c₁ := inv_mul_cancel_left₀ (ne_of_gt hpos) c₁
    refine ⟨?_, hlt⟩
    dsimp only [σ_sd]
    exact if_neg (not_lt.mpr (le_of_lt hlt))

  have hBaryGt : ∀ u : Fin K_sd.n,
      (∀ i ∈ sOf u, c₁ ≤ h_K i) → (∃ i₀ ∈ sOf u, c₁ < h_K i₀) →
      σ_sd u = 1 ∧ c₁ < ∑ i : Fin K.n, (π_sd (Pi.single u 1)) i * h_K i := by
    intro u hge hex
    have hpos : (0 : ℝ) < ((sOf u).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (hSd_u u).1)
    have hsum_gt : ((sOf u).card : ℝ) * c₁ < ∑ i ∈ sOf u, h_K i := by
      calc ((sOf u).card : ℝ) * c₁ = ∑ _i ∈ sOf u, c₁ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ i ∈ sOf u, h_K i := Finset.sum_lt_sum hge hex
    have hgt : c₁ < ∑ i : Fin K.n, (π_sd (Pi.single u 1)) i * h_K i := by
      rw [hBaryEval u]
      calc c₁ = ((sOf u).card : ℝ)⁻¹ * (((sOf u).card : ℝ) * c₁) :=
            (inv_mul_cancel_left₀ (ne_of_gt hpos) c₁).symm
        _ < ((sOf u).card : ℝ)⁻¹ * ∑ i ∈ sOf u, h_K i :=
            mul_lt_mul_of_pos_left hsum_gt (inv_pos.mpr hpos)
    refine ⟨?_, hgt⟩
    dsimp only [σ_sd]
    exact if_pos hgt

  have hhK_tetsd : ∀ t_sd ∈ K_sd.tets, (zhTetFinset t_sd ∩ X₀_sd).Nonempty →
      ((∀ u ∈ zhTetFinset t_sd \ X₀_sd,
          σ_sd u = -1 ∧ ∑ i : Fin K.n, (π_sd (Pi.single u 1)) i * h_K i < c₁) ∨
       (∀ u ∈ zhTetFinset t_sd \ X₀_sd,
          σ_sd u = 1 ∧ c₁ < ∑ i : Fin K.n, (π_sd (Pi.single u 1)) i * h_K i)) := by
    intro t_sd ht_sd hne_sd
    obtain ⟨t, ht, hSub_u, _⟩ := hSd_tet t_sd ht_sd
    obtain ⟨u₀, hu₀⟩ := hne_sd
    obtain ⟨x₀, hx₀⟩ := (hSd_u u₀).1
    have hne_K : (zhTetFinset t ∩ X₀).Nonempty :=
      ⟨x₀, Finset.mem_inter.mpr ⟨hSub_u u₀ (Finset.mem_inter.mp hu₀).1 hx₀,
        (Finset.mem_filter.mp (Finset.mem_inter.mp hu₀).2).2 hx₀⟩⟩
    rcases (hhK_tet t ht hne_K).2.2 with hNeg | hPos
    · left
      intro u hu
      obtain ⟨hu_tet, hu_notX0⟩ := Finset.mem_sdiff.mp hu
      have hnot_sub : ¬ (sOf u ⊆ X₀) :=
        fun h => hu_notX0 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
      obtain ⟨i₀, hi₀⟩ := Finset.sdiff_nonempty.mpr hnot_sub
      obtain ⟨hi₀_u, hi₀_not⟩ := Finset.mem_sdiff.mp hi₀
      refine hBaryLt u (fun i hi => ?_) ⟨i₀, hi₀_u, hNeg i₀ (Finset.mem_sdiff.mpr ⟨hSub_u u hu_tet hi₀_u, hi₀_not⟩)⟩
      by_cases hiX : i ∈ X₀
      · exact le_of_eq (hhK_X0 i hiX)
      · exact le_of_lt (hNeg i (Finset.mem_sdiff.mpr ⟨hSub_u u hu_tet hi, hiX⟩))
    · right
      intro u hu
      obtain ⟨hu_tet, hu_notX0⟩ := Finset.mem_sdiff.mp hu
      have hnot_sub : ¬ (sOf u ⊆ X₀) :=
        fun h => hu_notX0 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
      obtain ⟨i₀, hi₀⟩ := Finset.sdiff_nonempty.mpr hnot_sub
      obtain ⟨hi₀_u, hi₀_not⟩ := Finset.mem_sdiff.mp hi₀
      refine hBaryGt u (fun i hi => ?_) ⟨i₀, hi₀_u, hPos i₀ (Finset.mem_sdiff.mpr ⟨hSub_u u hu_tet hi₀_u, hi₀_not⟩)⟩
      by_cases hiX : i ∈ X₀
      · exact le_of_eq (hhK_X0 i hiX).symm
      · exact le_of_lt (hPos i (Finset.mem_sdiff.mpr ⟨hSub_u u hu_tet hi, hiX⟩))

  
  have hSurf2Side_sd : ∀ F ∈ fc1SurfTris K_sd X₀_sd,
      ¬ K_sd.isBdryFace F ∧
      (∃ t_neg ∈ K_sd.tets, F ⊆ zhTetFinset t_neg ∧
        ∀ u ∈ zhTetFinset t_neg \ X₀_sd, σ_sd u = -1) ∧
      (∃ t_pos ∈ K_sd.tets, F ⊆ zhTetFinset t_pos ∧
        ∀ u ∈ zhTetFinset t_pos \ X₀_sd, σ_sd u = 1) := by
    intro F hF
    obtain ⟨hF_pow, _⟩ := List.mem_filter.mp hF
    obtain ⟨hF_subX, hF_card⟩ := Finset.mem_powersetCard.mp (Finset.mem_toList.mp hF_pow)
    obtain ⟨f, hf, x₀, x₁, x₂, _, _, _, hf_eq, hImg⟩ := (hTrisSd_iff F).mp hF
    obtain ⟨hf_X0, hf_card, _⟩ := hSurfTriProps_K f hf
    obtain ⟨hNotBdry_f, ⟨t_neg, ht_neg, hf_tneg, hh_neg⟩, ⟨t_pos, ht_pos, hf_tpos, hh_pos⟩⟩ :=
      hhK_surf f hf
    have hSub_F_f : ∀ q ∈ F, sOf q ⊆ f := by
      intro q hq
      have hm : sOf q ∈ F.image sOf := Finset.mem_image_of_mem sOf hq
      rw [hImg] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2 | h3
      · rw [h1, hf_eq]; intro z hz; simp at hz ⊢; left; exact hz
      · rw [h2, hf_eq]; intro z hz; simp at hz ⊢; rcases hz with rfl | rfl
        · left; rfl
        · right; left; rfl
      · rw [h3]
    have hComp_F : ∀ q ∈ F, ∀ r ∈ F, sOf q ⊆ sOf r ∨ sOf r ⊆ sOf q := by
      obtain ⟨_, hF_dec⟩ := List.mem_filter.mp hF
      obtain ⟨t_sd, ht_sd, hF_tet⟩ := of_decide_eq_true hF_dec
      exact ((hSd_chain F).mp ⟨t_sd, ht_sd, hF_tet⟩).choose_spec.2.2
    have hNotBdry_F : ¬ K_sd.isBdryFace F := by
      intro hFb
      obtain ⟨f_b, hfb, hSub_fb⟩ := hBdryFaceSub_sd F hFb
      have hf_in_img : f ∈ F.image sOf := by rw [hImg]; simp
      obtain ⟨u_f, hu_f, hs_uf⟩ := Finset.mem_image.mp hf_in_img
      exact hNoX0EqBdry_sd u_f (hF_subX hu_f) f_b hfb
        (Finset.eq_of_subset_of_card_le (hSub_fb u_f hu_f) (by rw [hs_uf, hf_card, hfb.1]))
    
    have hc_tneg : (zhTetFinset t_neg).card = 4 := hFC1_K.2.2.1 t_neg ht_neg
    obtain ⟨u_neg, hu_neg_eq⟩ := hSd_surj (zhTetFinset t_neg)
      (Finset.card_pos.mp (by omega)) ⟨t_neg, ht_neg, Finset.Subset.rfl⟩
    have hu_neg_notX0 : u_neg ∉ X₀_sd := by
      intro hm
      have hsub := (Finset.mem_filter.mp hm).2
      rw [hu_neg_eq] at hsub
      exact hNoSub_K t_neg ht_neg hsub
    have hu_neg_notF : u_neg ∉ F := fun hm => hu_neg_notX0 (hF_subX hm)
    obtain ⟨t_sd_neg, ht_sd_neg, hSub_sd_neg⟩ :=
      (hSd_chain (insert u_neg F)).mpr ⟨t_neg, ht_neg,
        fun q hq => by
          rcases Finset.mem_insert.mp hq with rfl | hqF
          · rw [hu_neg_eq]
          · exact (hSub_F_f q hqF).trans hf_tneg,
        fun q hq r hr => by
          rcases Finset.mem_insert.mp hq with rfl | hqF <;>
            rcases Finset.mem_insert.mp hr with rfl | hrF
          · exact Or.inl Finset.Subset.rfl
          · rw [hu_neg_eq]; exact Or.inr ((hSub_F_f r hrF).trans hf_tneg)
          · rw [hu_neg_eq]; exact Or.inl ((hSub_F_f q hqF).trans hf_tneg)
          · exact hComp_F q hqF r hrF⟩
    have hEq_sd_neg : insert u_neg F = zhTetFinset t_sd_neg := by
      refine Finset.eq_of_subset_of_card_le hSub_sd_neg ?_
      rw [hFC1_Ksd.2.2.1 t_sd_neg ht_sd_neg, Finset.card_insert_of_notMem hu_neg_notF, hF_card]
    have hNotSub_neg : ¬ (zhTetFinset t_neg ⊆ f) := by
      intro h; have hc := Finset.card_le_card h; omega
    obtain ⟨v_neg, hv_neg⟩ := Finset.sdiff_nonempty.mpr hNotSub_neg
    have hσ_uneg : σ_sd u_neg = -1 := by
      refine (hBaryLt u_neg (fun i hi => ?_) ?_).1
      · rw [hu_neg_eq] at hi
        by_cases hif : i ∈ f
        · exact le_of_eq (hhK_X0 i (hf_X0 hif))
        · exact le_of_lt (hh_neg i (Finset.mem_sdiff.mpr ⟨hi, hif⟩))
      · exact ⟨v_neg, by rw [hu_neg_eq]; exact (Finset.mem_sdiff.mp hv_neg).1, hh_neg v_neg hv_neg⟩
    
    have hc_tpos : (zhTetFinset t_pos).card = 4 := hFC1_K.2.2.1 t_pos ht_pos
    obtain ⟨u_pos, hu_pos_eq⟩ := hSd_surj (zhTetFinset t_pos)
      (Finset.card_pos.mp (by omega)) ⟨t_pos, ht_pos, Finset.Subset.rfl⟩
    have hu_pos_notX0 : u_pos ∉ X₀_sd := by
      intro hm
      have hsub := (Finset.mem_filter.mp hm).2
      rw [hu_pos_eq] at hsub
      exact hNoSub_K t_pos ht_pos hsub
    have hu_pos_notF : u_pos ∉ F := fun hm => hu_pos_notX0 (hF_subX hm)
    obtain ⟨t_sd_pos, ht_sd_pos, hSub_sd_pos⟩ :=
      (hSd_chain (insert u_pos F)).mpr ⟨t_pos, ht_pos,
        fun q hq => by
          rcases Finset.mem_insert.mp hq with rfl | hqF
          · rw [hu_pos_eq]
          · exact (hSub_F_f q hqF).trans hf_tpos,
        fun q hq r hr => by
          rcases Finset.mem_insert.mp hq with rfl | hqF <;>
            rcases Finset.mem_insert.mp hr with rfl | hrF
          · exact Or.inl Finset.Subset.rfl
          · rw [hu_pos_eq]; exact Or.inr ((hSub_F_f r hrF).trans hf_tpos)
          · rw [hu_pos_eq]; exact Or.inl ((hSub_F_f q hqF).trans hf_tpos)
          · exact hComp_F q hqF r hrF⟩
    have hEq_sd_pos : insert u_pos F = zhTetFinset t_sd_pos := by
      refine Finset.eq_of_subset_of_card_le hSub_sd_pos ?_
      rw [hFC1_Ksd.2.2.1 t_sd_pos ht_sd_pos, Finset.card_insert_of_notMem hu_pos_notF, hF_card]
    have hNotSub_pos : ¬ (zhTetFinset t_pos ⊆ f) := by
      intro h; have hc := Finset.card_le_card h; omega
    obtain ⟨v_pos, hv_pos⟩ := Finset.sdiff_nonempty.mpr hNotSub_pos
    have hσ_upos : σ_sd u_pos = 1 := by
      refine (hBaryGt u_pos (fun i hi => ?_) ?_).1
      · rw [hu_pos_eq] at hi
        by_cases hif : i ∈ f
        · exact le_of_eq (hhK_X0 i (hf_X0 hif)).symm
        · exact le_of_lt (hh_pos i (Finset.mem_sdiff.mpr ⟨hi, hif⟩))
      · exact ⟨v_pos, by rw [hu_pos_eq]; exact (Finset.mem_sdiff.mp hv_pos).1, hh_pos v_pos hv_pos⟩
    refine ⟨hNotBdry_F,
      ⟨t_sd_neg, ht_sd_neg, (Finset.subset_insert u_neg F).trans hSub_sd_neg, ?_⟩,
      ⟨t_sd_pos, ht_sd_pos, (Finset.subset_insert u_pos F).trans hSub_sd_pos, ?_⟩⟩
    · intro u hu
      obtain ⟨hu_tet, hu_not⟩ := Finset.mem_sdiff.mp hu
      rw [← hEq_sd_neg] at hu_tet
      rcases Finset.mem_insert.mp hu_tet with rfl | huF
      · exact hσ_uneg
      · exact False.elim (hu_not (hF_subX huF))
    · intro u hu
      obtain ⟨hu_tet, hu_not⟩ := Finset.mem_sdiff.mp hu
      rw [← hEq_sd_pos] at hu_tet
      rcases Finset.mem_insert.mp hu_tet with rfl | huF
      · exact hσ_upos
      · exact False.elim (hu_not (hF_subX huF))

  
  
  
  have hBaryNonneg : ∀ (u : Fin K_sd.n) (i : Fin K.n),
      0 ≤ simpBarycenter K.n (sOf u) i := by
    intro u i
    dsimp [simpBarycenter]
    split_ifs
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · exact le_refl 0

  have hBarySumOne : ∀ u : Fin K_sd.n,
      ∑ i : Fin K.n, simpBarycenter K.n (sOf u) i = 1 := by
    intro u
    dsimp [simpBarycenter]
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun i : Fin K.n => i ∈ sOf u) = sOf u := by
      ext i; simp
    have hpos : (0 : ℝ) < ((sOf u).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (hSd_u u).1)
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hpos)]

  have hPiSdApply : ∀ (w_sd : Fin K_sd.n → ℝ) (i : Fin K.n),
      (π_sd w_sd) i = ∑ u : Fin K_sd.n, w_sd u * simpBarycenter K.n (sOf u) i :=
    fun _ _ => rfl

  have hPiPosSupp : ∀ (w_sd : Fin K_sd.n → ℝ) (s : Finset (Fin K.n)),
      (∀ u : Fin K_sd.n, 0 ≤ w_sd u) →
      π_sd w_sd ∈ zhSimplexCarrier K.n s →
      ∀ u : Fin K_sd.n, 0 < w_sd u → sOf u ⊆ s := by
    intro w_sd s hw_nonneg hpi_s u hu_pos i hi_u
    by_contra hi_not
    have hzero : (π_sd w_sd) i = 0 := hpi_s.2.2 i hi_not
    have hcard_pos : (0 : ℝ) < ((sOf u).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (hSd_u u).1)
    have hbary_pos : 0 < simpBarycenter K.n (sOf u) i := by
      dsimp [simpBarycenter]
      rw [if_pos hi_u]
      exact one_div_pos.mpr hcard_pos
    have hterm_pos : 0 < w_sd u * simpBarycenter K.n (sOf u) i :=
      mul_pos hu_pos hbary_pos
    have hle : w_sd u * simpBarycenter K.n (sOf u) i ≤ (π_sd w_sd) i := by
      rw [hPiSdApply]
      exact Finset.single_le_sum
        (fun q _ => mul_nonneg (hw_nonneg q) (hBaryNonneg q i))
        (Finset.mem_univ u)
    linarith

  have hPiMapSimplex : ∀ (F : Finset (Fin K_sd.n)) (s : Finset (Fin K.n)),
      (∀ u ∈ F, sOf u ⊆ s) →
      ∀ w_sd ∈ zhSimplexCarrier K_sd.n F, π_sd w_sd ∈ zhSimplexCarrier K.n s := by
    intro F s hSub w_sd ⟨hw_nonneg, hw_sum, hw_supp⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [hPiSdApply]
      exact Finset.sum_nonneg (fun u _ => mul_nonneg (hw_nonneg u) (hBaryNonneg u i))
    · simp_rw [hPiSdApply]
      rw [Finset.sum_comm]
      have hmul : ∀ u : Fin K_sd.n,
          ∑ i : Fin K.n, w_sd u * simpBarycenter K.n (sOf u) i = w_sd u := by
        intro u
        rw [← Finset.mul_sum, hBarySumOne u, mul_one]
      simp_rw [hmul]
      exact hw_sum
    · intro i hi_not
      rw [hPiSdApply]
      refine Finset.sum_eq_zero (fun u _ => ?_)
      by_cases huF : u ∈ F
      · have hi_not_u : i ∉ sOf u := fun hiu => hi_not (hSub u huF hiu)
        have hb0 : simpBarycenter K.n (sOf u) i = 0 := by
          dsimp [simpBarycenter]; exact if_neg hi_not_u
        rw [hb0, mul_zero]
      · rw [hw_supp u huF, zero_mul]

  have hSubF_of_memTrisSd : ∀ F ∈ fc1SurfTris K_sd X₀_sd,
      ∃ f ∈ fc1SurfTris K X₀, (∃ u_f ∈ F, sOf u_f = f) ∧ (∀ u ∈ F, sOf u ⊆ f) := by
    intro F hF
    obtain ⟨f, hf, x₀, x₁, x₂, _, _, _, hf_eq, hImg⟩ := (hTrisSd_iff F).mp hF
    have hf_in : f ∈ F.image sOf := by rw [hImg]; simp
    obtain ⟨u_f, huf_F, huf_eq⟩ := Finset.mem_image.mp hf_in
    refine ⟨f, hf, ⟨u_f, huf_F, huf_eq⟩, ?_⟩
    intro u hu
    have hm : sOf u ∈ F.image sOf := Finset.mem_image_of_mem sOf hu
    rw [hImg] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2 | h3
    · rw [h1, hf_eq]; intro z hz; simp at hz ⊢; left; exact hz
    · rw [h2, hf_eq]; intro z hz; simp at hz ⊢; rcases hz with rfl | rfl
      · left; rfl
      · right; left; rfl
    · rw [h3]

  
  have hMu_sd : ∀ w_sd ∈ K_sd.carrier,
      fc1sMu K_sd X₀_sd w_sd ≤ 1 ∧
      (fc1sMu K_sd X₀_sd w_sd = 1 ↔ w_sd ∈ S_sd_all) ∧
      (w_sd ∈ S_sd_all ↔ π_sd w_sd ∈ surf2Carrier K.n (fc1SurfTris K X₀)) := by
    intro w_sd ⟨t_sd, ht_sd, hw_tet⟩
    obtain ⟨hw_nonneg, hw_sum, hw_supp⟩ := hw_tet
    have hle1 : fc1sMu K_sd X₀_sd w_sd ≤ 1 := by
      dsimp [fc1sMu]
      calc ∑ x ∈ X₀_sd, w_sd x ≤ ∑ x : Fin K_sd.n, w_sd x :=
            Finset.sum_le_univ_sum_of_nonneg hw_nonneg
        _ = 1 := hw_sum
    have hIff1 : fc1sMu K_sd X₀_sd w_sd = 1 ↔ w_sd ∈ S_sd_all := by
      constructor
      · intro hmu1
        have hsdiff := Finset.sum_sdiff (f := w_sd) (Finset.subset_univ X₀_sd)
        dsimp [fc1sMu] at hmu1
        rw [hmu1, hw_sum] at hsdiff
        have hsum_out : ∑ x ∈ Finset.univ \ X₀_sd, w_sd x = 0 := by linarith
        have hzero_out : ∀ u : Fin K_sd.n, u ∉ X₀_sd → w_sd u = 0 := by
          intro u hu_not
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => hw_nonneg q)).mp hsum_out u
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_not⟩)
        classical
        let S_pos := (zhTetFinset t_sd).filter (fun u => 0 < w_sd u)
        have hS_ne : S_pos.Nonempty := by
          by_contra hEmpty
          rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
          have hall0 : ∀ u : Fin K_sd.n, w_sd u = 0 := by
            intro u
            by_cases hut : u ∈ zhTetFinset t_sd
            · by_contra hne0
              have hpos : 0 < w_sd u := lt_of_le_of_ne (hw_nonneg u) (Ne.symm hne0)
              have hm : u ∈ S_pos := Finset.mem_filter.mpr ⟨hut, hpos⟩
              rw [hEmpty] at hm
              exact Finset.notMem_empty u hm
            · exact hw_supp u hut
          have h10 : (1 : ℝ) = 0 := by
            rw [← hw_sum]
            exact Finset.sum_eq_zero (fun u _ => hall0 u)
          norm_num at h10
        have hS_X0 : S_pos ⊆ X₀_sd := by
          intro u hu
          have hpos : 0 < w_sd u := (Finset.mem_filter.mp hu).2
          by_contra hu_not
          linarith [hzero_out u hu_not]
        obtain ⟨F, hF, hS_F⟩ :=
          hFullChain_sd S_pos hS_ne hS_X0 ⟨t_sd, ht_sd, Finset.filter_subset _ _⟩
        refine ⟨F, hF, hw_nonneg, hw_sum, ?_⟩
        intro u hu_notF
        by_cases hut : u ∈ zhTetFinset t_sd
        · have hu_notS : u ∉ S_pos := fun hm => hu_notF (hS_F hm)
          have hnot_pos : ¬ (0 < w_sd u) :=
            fun hp => hu_notS (Finset.mem_filter.mpr ⟨hut, hp⟩)
          linarith [hw_nonneg u]
        · exact hw_supp u hut
      · rintro ⟨F, hF, _, _, hw_F⟩
        obtain ⟨hF_pow, _⟩ := List.mem_filter.mp hF
        have hF_X0 : F ⊆ X₀_sd := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hF_pow)).1
        dsimp [fc1sMu]
        rw [← hw_sum]
        exact Finset.sum_subset (Finset.subset_univ X₀_sd)
          (fun u _ hu_notX => hw_F u (fun huF => hu_notX (hF_X0 huF)))
    refine ⟨hle1, hIff1, ?_⟩
    constructor
    · rintro ⟨F, hF, hw_F⟩
      obtain ⟨f, hf, _, hSub_f⟩ := hSubF_of_memTrisSd F hF
      exact ⟨f, hf, hPiMapSimplex F f hSub_f w_sd hw_F⟩
    · rintro ⟨f, hf, hpi_f⟩
      have hf_X0 : f ⊆ X₀ := (hSurfTriProps_K f hf).1
      have hsupp_X0 : ∀ u : Fin K_sd.n, u ∉ X₀_sd → w_sd u = 0 := by
        intro u hu_not
        by_contra hne0
        have hpos : 0 < w_sd u := lt_of_le_of_ne (hw_nonneg u) (Ne.symm hne0)
        have hsub : sOf u ⊆ f := hPiPosSupp w_sd f hw_nonneg hpi_f u hpos
        exact hu_not (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hsub.trans hf_X0⟩)
      apply hIff1.mp
      dsimp [fc1sMu]
      rw [← hw_sum]
      exact Finset.sum_subset (Finset.subset_univ X₀_sd) (fun u _ hu_not => hsupp_X0 u hu_not)

  
  have hAdjSymm_sd : ∀ {a b : Fin K_sd.n},
      Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K_sd X₀_sd)) a b →
      Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K_sd X₀_sd)) b a := by
    intro a b h
    refine Relation.ReflTransGen.head_induction_on h Relation.ReflTransGen.refl ?_
    rintro x y ⟨F, hF, hx, hy⟩ _ ih
    exact ih.tail ⟨F, hF, hy, hx⟩

  have hExSing_sd : ∀ x ∈ X₀, ∃ u_x ∈ X₀_sd, sOf u_x = {x} := by
    intro x hx
    have hx_v : x ∈ surf2Verts K.n (fc1SurfTris K X₀) := by rw [hSurfVerts_K]; exact hx
    obtain ⟨_, f, hf, hx_f⟩ := Finset.mem_filter.mp hx_v
    obtain ⟨_, _, t, ht, hf_t⟩ := hSurfTriProps_K f hf
    obtain ⟨u_x, hux⟩ := hSd_surj {x} (Finset.singleton_nonempty x)
      ⟨t, ht, (Finset.singleton_subset_iff.mpr hx_f).trans hf_t⟩
    exact ⟨u_x, Finset.mem_filter.mpr ⟨Finset.mem_univ u_x,
      hux ▸ Finset.singleton_subset_iff.mpr hx⟩, hux⟩

  have hFlagAdj_sd : ∀ (f : Finset (Fin K.n)) (x : Fin K.n) (u_x u_f : Fin K_sd.n),
      f ∈ fc1SurfTris K X₀ → x ∈ f → sOf u_x = {x} → sOf u_f = f →
      fc1SurfAdj (fc1SurfTris K_sd X₀_sd) u_x u_f := by
    intro f x u_x u_f hf hx_f hux huf
    obtain ⟨_, hf_card, t, ht, hf_t⟩ := hSurfTriProps_K f hf
    have hc_er : (f.erase x).card = 2 := by
      rw [Finset.card_erase_of_mem hx_f, hf_card]
    obtain ⟨y, z, hyz, h_er_eq⟩ := Finset.card_eq_two.mp hc_er
    have hy_er : y ∈ f.erase x := h_er_eq ▸ Finset.mem_insert_self y {z}
    have hz_er : z ∈ f.erase x := h_er_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
    have hxy : x ≠ y := (Finset.mem_erase.mp hy_er).1.symm
    have hxz : x ≠ z := (Finset.mem_erase.mp hz_er).1.symm
    have hy_f : y ∈ f := (Finset.mem_erase.mp hy_er).2
    have hf_xyz : f = {x, y, z} := by
      rw [← Finset.insert_erase hx_f, h_er_eq]
    obtain ⟨u_xy, huxy⟩ := hSd_surj {x, y} ⟨x, by simp⟩
      ⟨t, ht, (by intro q hq; simp at hq; rcases hq with rfl | rfl <;> assumption :
        ({x, y} : Finset (Fin K.n)) ⊆ f).trans hf_t⟩
    let F : Finset (Fin K_sd.n) := {u_x, u_xy, u_f}
    have hF_img : F.image sOf = {{x}, {x, y}, f} := by
      dsimp [F]
      simp only [Finset.image_insert, Finset.image_singleton, hux, huxy, huf]
    have hF_mem : F ∈ fc1SurfTris K_sd X₀_sd :=
      (hTrisSd_iff F).mpr ⟨f, hf, x, y, z, hxy, hxz, hyz, hf_xyz, hF_img⟩
    exact ⟨F, hF_mem, by simp [F], by simp [F]⟩

  have hReachSing_sd : ∀ (u u_x : Fin K_sd.n) (x : Fin K.n),
      u ∈ X₀_sd → x ∈ sOf u → sOf u_x = {x} →
      Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K_sd X₀_sd)) u u_x := by
    intro u u_x x hu hx_u hux
    have hu_v : u ∈ surf2Verts K_sd.n (fc1SurfTris K_sd X₀_sd) := by rw [hSurfVerts_sd]; exact hu
    obtain ⟨_, F, hF, hu_F⟩ := Finset.mem_filter.mp hu_v
    obtain ⟨f, hf, ⟨u_f, huf_F, huf_eq⟩, hSub_f⟩ := hSubF_of_memTrisSd F hF
    have hstep1 : fc1SurfAdj (fc1SurfTris K_sd X₀_sd) u u_f := ⟨F, hF, hu_F, huf_F⟩
    have hstep2 : fc1SurfAdj (fc1SurfTris K_sd X₀_sd) u_x u_f :=
      hFlagAdj_sd f x u_x u_f hf (hSub_f u hu_F hx_u) hux huf_eq
    rcases hstep2 with ⟨F₂, hF₂, hux2, huf2⟩
    exact (Relation.ReflTransGen.single hstep1).tail ⟨F₂, hF₂, huf2, hux2⟩

  have hLiftPath_sd : ∀ {x y : Fin K.n},
      Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K X₀)) x y →
      ∀ (u_x u_y : Fin K_sd.n), sOf u_x = {x} → sOf u_y = {y} →
        Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K_sd X₀_sd)) u_x u_y := by
    intro x y hpath
    refine Relation.ReflTransGen.head_induction_on hpath ?_ ?_
    · intro u_x u_y hux huy
      have heq : u_x = u_y := hSd_inj (hux.trans huy.symm)
      subst heq
      exact Relation.ReflTransGen.refl
    · rintro a c ⟨f, hf, ha_f, hc_f⟩ _ ih u_a u_y hua huy
      obtain ⟨hf_X0, _, t, ht, hf_t⟩ := hSurfTriProps_K f hf
      obtain ⟨u_c, _, huc⟩ := hExSing_sd c (hf_X0 hc_f)
      obtain ⟨u_f, huf⟩ := hSd_surj f ⟨a, ha_f⟩ ⟨t, ht, hf_t⟩
      have h1 := hFlagAdj_sd f a u_a u_f hf ha_f hua huf
      obtain ⟨F₂, hF₂, huc_F2, huf_F2⟩ := hFlagAdj_sd f c u_c u_f hf hc_f huc huf
      have h12 : Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K_sd X₀_sd)) u_a u_c :=
        (Relation.ReflTransGen.single h1).tail ⟨F₂, hF₂, huf_F2, huc_F2⟩
      exact h12.trans (ih u_c u_y huc huy)

  have hProjPath_sd : ∀ {u v : Fin K_sd.n},
      Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K_sd X₀_sd)) u v →
      u ∈ X₀_sd →
      ∀ x ∈ sOf u, ∀ y ∈ sOf v,
        Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K X₀)) x y := by
    intro u v hpath
    refine Relation.ReflTransGen.head_induction_on hpath ?_ ?_
    · intro hv x hx y hy
      have hv_v : v ∈ surf2Verts K_sd.n (fc1SurfTris K_sd X₀_sd) := by rw [hSurfVerts_sd]; exact hv
      obtain ⟨_, F, hF, hv_F⟩ := Finset.mem_filter.mp hv_v
      obtain ⟨f, hf, _, hSub_f⟩ := hSubF_of_memTrisSd F hF
      exact Relation.ReflTransGen.single ⟨f, hf, hSub_f v hv_F hx, hSub_f v hv_F hy⟩
    · rintro a c ⟨F, hF, ha_F, hc_F⟩ _ ih _ha x hx y hy
      obtain ⟨hF_pow, _⟩ := List.mem_filter.mp hF
      have hF_X0 : F ⊆ X₀_sd := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hF_pow)).1
      obtain ⟨f, hf, _, hSub_f⟩ := hSubF_of_memTrisSd F hF
      obtain ⟨z, hz⟩ := (hSd_u c).1
      have hstep : fc1SurfAdj (fc1SurfTris K X₀) x z :=
        ⟨f, hf, hSub_f a ha_F hx, hSub_f c hc_F hz⟩
      exact (Relation.ReflTransGen.single hstep).trans (ih (hF_X0 hc_F) z hz y hy)

  have hCompEq_sd : ∀ (v₀ : Fin K.n) (u₀ : Fin K_sd.n),
      v₀ ∈ X₀ → u₀ ∈ X₀_sd → sOf u₀ = {v₀} →
      C_sd_of (fc1CompVerts K X₀ v₀) = fc1CompVerts K_sd X₀_sd u₀ := by
    intro v₀ u₀ hv₀ hu₀ hs_u0
    ext u
    simp only [C_sd_of, fc1CompVerts, Finset.mem_filter]
    constructor
    · rintro ⟨hu_X0, hSub_C⟩
      refine ⟨hu_X0, ?_⟩
      obtain ⟨x, hx_u⟩ := (hSd_u u).1
      have hx_mem := hSub_C hx_u
      simp only [fc1CompVerts, Finset.mem_filter] at hx_mem
      obtain ⟨hx_X0, hpath_K⟩ := hx_mem
      obtain ⟨u_x, _, hux⟩ := hExSing_sd x hx_X0
      have hp1 := hLiftPath_sd hpath_K u₀ u_x hs_u0 hux
      have hp2 := hAdjSymm_sd (hReachSing_sd u u_x x hu_X0 hx_u hux)
      exact hp1.trans hp2
    · rintro ⟨hu_X0, hpath_sd⟩
      refine ⟨hu_X0, ?_⟩
      intro y hy_u
      simp only [fc1CompVerts, Finset.mem_filter]
      exact ⟨(Finset.mem_filter.mp hu_X0).2 hy_u,
        hProjPath_sd hpath_sd hu₀ v₀ (hs_u0 ▸ Finset.mem_singleton_self v₀) y hy_u⟩

  
  have hCompFwd_sd : ∀ C ∈ fc1SurfComps K X₀,
      C_sd_of C ∈ fc1SurfComps K_sd X₀_sd ∧
      C_sd_of C ⊆ X₀_sd ∧
      π_sd '' surf2Carrier K_sd.n
          ((fc1SurfTris K_sd X₀_sd).filter (fun f => decide (f ⊆ C_sd_of C))) =
        surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C))) := by
    intro C hC
    obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨u₀, hu₀, hs_u0⟩ := hExSing_sd v₀ hv₀
    have hMem_comps : C_sd_of (fc1CompVerts K X₀ v₀) ∈ fc1SurfComps K_sd X₀_sd := by
      rw [hCompEq_sd v₀ u₀ hv₀ hu₀ hs_u0]
      exact Finset.mem_image_of_mem _ hu₀
    have hSub_X0 : C_sd_of (fc1CompVerts K X₀ v₀) ⊆ X₀_sd := Finset.filter_subset _ _
    refine ⟨hMem_comps, hSub_X0, ?_⟩
    ext z
    simp only [Set.mem_image, surf2Carrier, Set.mem_setOf_eq]
    constructor
    · rintro ⟨w_sd, ⟨F, hF_filt, hw_F⟩, rfl⟩
      obtain ⟨hF, hF_dec⟩ := List.mem_filter.mp hF_filt
      have hF_subC : F ⊆ C_sd_of (fc1CompVerts K X₀ v₀) := of_decide_eq_true hF_dec
      obtain ⟨f, hf, ⟨u_f, huf_F, huf_eq⟩, hSub_f⟩ := hSubF_of_memTrisSd F hF
      have hf_subC : f ⊆ fc1CompVerts K X₀ v₀ :=
        huf_eq ▸ (Finset.mem_filter.mp (hF_subC huf_F)).2
      exact ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true hf_subC⟩,
        hPiMapSimplex F f hSub_f w_sd hw_F⟩
    · rintro ⟨f, hf_filt, hz_f⟩
      obtain ⟨hf, hf_dec⟩ := List.mem_filter.mp hf_filt
      have hf_subC : f ⊆ fc1CompVerts K X₀ v₀ := of_decide_eq_true hf_dec
      obtain ⟨hf_X0, hf_card, t, ht, hf_t⟩ := hSurfTriProps_K f hf
      have hz_carr : z ∈ K.carrier :=
        ⟨t, ht, hz_f.1, hz_f.2.1, fun i hi => hz_f.2.2 i (fun hif => hi (hf_t hif))⟩
      let w_sd := sdPsi D_K z
      obtain ⟨⟨t_sd, ht_sd, hw_tet⟩, hpi_w⟩ := hSdPsi_right z hz_carr
      have hpi_wf : π_sd w_sd ∈ zhSimplexCarrier K.n f := hpi_w.symm ▸ hz_f
      classical
      let S_pos := (zhTetFinset t_sd).filter (fun u => 0 < w_sd u)
      have hS_sub_f : ∀ u ∈ S_pos, sOf u ⊆ f :=
        fun u hu => hPiPosSupp w_sd f hw_tet.1 hpi_wf u (Finset.mem_filter.mp hu).2
      obtain ⟨_, _, _, hComp_S⟩ :=
        (hSd_chain S_pos).mp ⟨t_sd, ht_sd, Finset.filter_subset _ _⟩
      obtain ⟨x₀, x₁, x₂, F, h01, h02, h12, hf_eq, _, hS_F, hF_img⟩ :=
        hChainExt3 f S_pos hf_card ⟨t, ht, hf_t⟩ hS_sub_f hComp_S
      have hF_mem : F ∈ fc1SurfTris K_sd X₀_sd :=
        (hTrisSd_iff F).mpr ⟨f, hf, x₀, x₁, x₂, h01, h02, h12, hf_eq, hF_img⟩
      obtain ⟨_, _, _, hSub_Ff⟩ := hSubF_of_memTrisSd F hF_mem
      
      have hSub_Ff_exact : ∀ u ∈ F, sOf u ⊆ f := by
        intro u hu
        have hm : sOf u ∈ F.image sOf := Finset.mem_image_of_mem sOf hu
        rw [hF_img] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2 | h3
        · rw [h1, hf_eq]; intro q hq; simp at hq ⊢; left; exact hq
        · rw [h2, hf_eq]; intro q hq; simp at hq ⊢; rcases hq with rfl | rfl
          · left; rfl
          · right; left; rfl
        · rw [h3]
      have hF_subC : F ⊆ C_sd_of (fc1CompVerts K X₀ v₀) := by
        intro u hu
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, (hSub_Ff_exact u hu).trans hf_X0⟩,
           (hSub_Ff_exact u hu).trans hf_subC⟩
      have hw_F : w_sd ∈ simplexCarrier K_sd.n F := by
        refine ⟨hw_tet.1, hw_tet.2.1, ?_⟩
        intro u hu_notF
        by_cases hut : u ∈ zhTetFinset t_sd
        · have hu_notS : u ∉ S_pos := fun hm => hu_notF (hS_F hm)
          have hnot_pos : ¬ (0 < w_sd u) :=
            fun hp => hu_notS (Finset.mem_filter.mpr ⟨hut, hp⟩)
          linarith [hw_tet.1 u]
        · exact hw_tet.2.2 u hut
      exact ⟨w_sd, ⟨F, List.mem_filter.mpr ⟨hF_mem, decide_eq_true hF_subC⟩, hw_F⟩, hpi_w⟩

  
  have hCompBwd_sd : ∀ C_sd ∈ fc1SurfComps K_sd X₀_sd,
      ∃ C ∈ fc1SurfComps K X₀, C_sd = C_sd_of C := by
    intro C_sd hCsd
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hCsd
    obtain ⟨v₀, hv₀_u1⟩ := (hSd_u u₁).1
    have hv₀_X0 : v₀ ∈ X₀ := (Finset.mem_filter.mp hu₁).2 hv₀_u1
    obtain ⟨u₀, hu₀, hs_u0⟩ := hExSing_sd v₀ hv₀_X0
    have hreach10 : Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K_sd X₀_sd)) u₁ u₀ :=
      hReachSing_sd u₁ u₀ v₀ hu₁ hv₀_u1 hs_u0
    have hreach01 := hAdjSymm_sd hreach10
    have hEq_comp : fc1CompVerts K_sd X₀_sd u₁ = fc1CompVerts K_sd X₀_sd u₀ := by
      ext q
      simp only [fc1CompVerts, Finset.mem_filter]
      exact ⟨fun ⟨hq, hp⟩ => ⟨hq, hreach01.trans hp⟩,
             fun ⟨hq, hp⟩ => ⟨hq, hreach10.trans hp⟩⟩
    refine ⟨fc1CompVerts K X₀ v₀, Finset.mem_image_of_mem _ hv₀_X0, ?_⟩
    rw [hEq_comp, hCompEq_sd v₀ u₀ hv₀_X0 hu₀ hs_u0]

  
  
  
  have hTetSign_sd : ∀ t_sd ∈ K_sd.tets, (zhTetFinset t_sd ∩ X₀_sd).Nonempty →
      (∀ u ∈ zhTetFinset t_sd \ X₀_sd, σ_sd u = -1) ∨
      (∀ u ∈ zhTetFinset t_sd \ X₀_sd, σ_sd u = 1) := by
    intro t_sd ht_sd hne
    rcases hhK_tetsd t_sd ht_sd hne with hNeg | hPos
    · exact Or.inl (fun u hu => (hNeg u hu).1)
    · exact Or.inr (fun u hu => (hPos u hu).1)

  let M₀ : ZHCombMan3 :=
    { n := K_sd.n + X₀_sd.card, tets := K_sd.tets.map (fc1s1SplitTet K_sd X₀_sd σ_sd) }
  let proj : Fin (K_sd.n + X₀_sd.card) → Fin K_sd.n := fc1s1ProjVert K_sd X₀_sd
  let g_of : Fin K_sd.n → (Fin K_sd.n → Fin (K_sd.n + X₀_sd.card)) :=
    fun v => if σ_sd v = 1 then emb_pos else emb_neg

  have hGof_cases : ∀ v : Fin K_sd.n,
      (σ_sd v = 1 ∧ g_of v = emb_pos) ∨ (σ_sd v ≠ 1 ∧ g_of v = emb_neg) := by
    intro v
    dsimp [g_of]
    by_cases h : σ_sd v = 1
    · exact Or.inl ⟨h, if_pos h⟩
    · exact Or.inr ⟨h, if_neg h⟩

  have hProj_neg : ∀ w : Fin K_sd.n, proj (emb_neg w) = w := by
    intro w
    dsimp [proj, emb_neg, fc1s1ProjVert, fc1s1EmbNeg]
    simp [Fin.addCases_left]

  have hProj_pos : ∀ w : Fin K_sd.n, proj (emb_pos w) = w := by
    intro w
    dsimp [proj, emb_pos, fc1s1ProjVert, fc1s1EmbPos]
    split_ifs with hw
    · simp [Fin.addCases_right]
    · simp [Fin.addCases_left]

  have hProj_gof : ∀ (v i : Fin K_sd.n), proj (g_of v i) = i := by
    intro v i
    rcases hGof_cases v with ⟨_, hg⟩ | ⟨_, hg⟩ <;> rw [hg]
    · exact hProj_pos i
    · exact hProj_neg i

  
  have hInj_neg : Function.Injective emb_neg := by
    intro a b hab
    have h := congrArg proj hab
    rwa [hProj_neg, hProj_neg] at h

  have hInj_pos : Function.Injective emb_pos := by
    intro a b hab
    have h := congrArg proj hab
    rwa [hProj_pos, hProj_pos] at h

  have hInj_of_proj : ∀ (g : Fin K_sd.n → Fin (K_sd.n + X₀_sd.card)),
      (∀ i : Fin K_sd.n, proj (g i) = i) → Function.Injective g := by
    intro g hpg a b hab
    have h := congrArg proj hab
    rwa [hpg, hpg] at h

  have hEmbPos_off : ∀ w : Fin K_sd.n, w ∉ X₀_sd → emb_pos w = emb_neg w := by
    intro w hw
    dsimp [emb_pos, emb_neg, fc1s1EmbPos, fc1s1EmbNeg]
    exact dif_neg hw

  have hEmbNe : ∀ x ∈ X₀_sd, ∀ w : Fin K_sd.n, emb_neg w ≠ emb_pos x := by
    intro x hx w heq
    have hv := congrArg Fin.val heq
    dsimp [emb_neg, emb_pos, fc1s1EmbNeg, fc1s1EmbPos] at hv
    rw [dif_pos hx] at hv
    dsimp [Fin.castAdd, Fin.natAdd] at hv
    have hw_lt : w.val < K_sd.n := w.isLt
    omega

  
  have hDisj_X : Disjoint X_neg X_pos := by
    refine Finset.disjoint_left.mpr (fun u hu_neg hu_pos => ?_)
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hu_neg
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hu_pos
    exact hEmbNe x hx w heq.symm

  have hImgNeg_disj_Xpos : ∀ s : Finset (Fin K_sd.n), s.image emb_neg ∩ X_pos = ∅ := by
    intro s
    refine Finset.eq_empty_iff_forall_notMem.mpr (fun u hu => ?_)
    obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hu1
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hu2
    exact hEmbNe x hx w heq.symm

  have hImgPos_disj_Xneg : ∀ s : Finset (Fin K_sd.n), s.image emb_pos ∩ X_neg = ∅ := by
    intro s
    refine Finset.eq_empty_iff_forall_notMem.mpr (fun u hu => ?_)
    obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hu1
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hu2
    have hwx : x = w := by
      have hp := congrArg proj heq
      rwa [hProj_neg, hProj_pos] at hp
    subst hwx
    exact hEmbNe x hx x heq

  have hVertDecomp : ∀ u : Fin (K_sd.n + X₀_sd.card),
      u = emb_neg (proj u) ∨ (proj u ∈ X₀_sd ∧ u = emb_pos (proj u)) := by
    intro u
    by_cases hlt : u.val < K_sd.n
    · left
      have hu_eq : u = emb_neg ⟨u.val, hlt⟩ := Fin.ext rfl
      rw [hu_eq, hProj_neg]
    · right
      have hu_lt : u.val < K_sd.n + X₀_sd.card := u.isLt
      let j : Fin X₀_sd.card := ⟨u.val - K_sd.n, by omega⟩
      let x_sub := X₀_sd.equivFin.symm j
      have hu_eq : u = emb_pos x_sub.1 := by
        dsimp [emb_pos, fc1s1EmbPos]
        split_ifs with hx_in
        · have heq_j : X₀_sd.equivFin ⟨x_sub.1, hx_in⟩ = j :=
            Equiv.apply_symm_apply X₀_sd.equivFin j
          rw [heq_j]
          apply Fin.ext
          dsimp [Fin.natAdd, j]
          omega
        · exact False.elim (hx_in x_sub.2)
      rw [hu_eq, hProj_pos]
      exact ⟨x_sub.2, rfl⟩

  
  have hPi_single_all : ∀ u : Fin (K_sd.n + X₀_sd.card),
      π_split (Pi.single u 1) = Pi.single (proj u) 1 := by
    intro u
    dsimp [π_split, fc1s1SplitPi, proj]
    rw [Finset.sum_eq_single u]
    · simp
    · intro b _ hbu; simp [Pi.single_eq_of_ne hbu]
    · intro hu; exact False.elim (hu (Finset.mem_univ u))

  
  have hPi_single : ∀ x ∈ X₀_sd,
      π_split (Pi.single (emb_neg x) 1) = Pi.single x 1 ∧
      π_split (Pi.single (emb_pos x) 1) = Pi.single x 1 := by
    intro x _
    exact ⟨by rw [hPi_single_all, hProj_neg], by rw [hPi_single_all, hProj_pos]⟩

  have hPiSplit_eval_sum : ∀ (z : Fin (K_sd.n + X₀_sd.card) → ℝ) (i : Fin K_sd.n),
      (π_split z) i = ∑ u ∈ Finset.univ.filter (fun u => proj u = i), z u := by
    intro z i
    change (∑ u : Fin (K_sd.n + X₀_sd.card), z u • Pi.single (proj u) (1 : ℝ)) i = _
    rw [Finset.sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    dsimp only [Pi.smul_apply, smul_eq_mul]
    by_cases h : proj u = i
    · rw [if_pos h, h, Pi.single_eq_same, mul_one]
    · rw [if_neg h, Pi.single_eq_of_ne (Ne.symm h), mul_zero]

  have hPiSplit_coord : ∀ (z : Fin (K_sd.n + X₀_sd.card) → ℝ) (i : Fin K_sd.n),
      (π_split z) i = if i ∈ X₀_sd then z (emb_neg i) + z (emb_pos i) else z (emb_neg i) := by
    intro z i
    rw [hPiSplit_eval_sum z i]
    split_ifs with hi
    · have hfilt : Finset.univ.filter (fun u : Fin (K_sd.n + X₀_sd.card) => proj u = i) =
          {emb_neg i, emb_pos i} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hp
          rcases hVertDecomp u with h1 | ⟨_, h2⟩
          · exact Or.inl (hp ▸ h1)
          · exact Or.inr (hp ▸ h2)
        · rintro (rfl | rfl)
          · exact hProj_neg i
          · exact hProj_pos i
      rw [hfilt, Finset.sum_pair (hEmbNe i hi i)]
    · have hfilt : Finset.univ.filter (fun u : Fin (K_sd.n + X₀_sd.card) => proj u = i) =
          {emb_neg i} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hp
          rcases hVertDecomp u with h1 | ⟨hpX, _⟩
          · exact hp ▸ h1
          · exact False.elim (hi (hp ▸ hpX))
        · rintro rfl
          exact hProj_neg i
      rw [hfilt, Finset.sum_singleton]

  
  have hMu_split : ∀ z : Fin M_split.n → ℝ,
      fc1sMu K_sd X₀_sd (π_split z) =
        (∑ x ∈ X₀_sd, z (emb_neg x)) + (∑ x ∈ X₀_sd, z (emb_pos x)) := by
    intro z
    dsimp [fc1sMu]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [hPiSplit_coord z x, if_pos hx]

  have hPiSplit_sum : ∀ z : Fin (K_sd.n + X₀_sd.card) → ℝ,
      ∑ i : Fin K_sd.n, (π_split z) i = ∑ u : Fin (K_sd.n + X₀_sd.card), z u := by
    intro z
    change ∑ i : Fin K_sd.n,
      (∑ u : Fin (K_sd.n + X₀_sd.card), z u • Pi.single (proj u) (1 : ℝ)) i = _
    simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← Finset.mul_sum, Finset.sum_eq_single (proj u)]
    · simp
    · intro b _ hbu; simp [Pi.single_eq_of_ne hbu]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))

  let L_g : (Fin K_sd.n → Fin (K_sd.n + X₀_sd.card)) →
      (Fin K_sd.n → ℝ) → (Fin (K_sd.n + X₀_sd.card) → ℝ) :=
    fun g w => ∑ i : Fin K_sd.n, w i • Pi.single (g i) (1 : ℝ)

  have hLg_apply_img : ∀ (g : Fin K_sd.n → Fin (K_sd.n + X₀_sd.card)),
      (∀ i : Fin K_sd.n, proj (g i) = i) →
      ∀ (w : Fin K_sd.n → ℝ) (j : Fin K_sd.n), L_g g w (g j) = w j := by
    intro g hpg w j
    have hgi := hInj_of_proj g hpg
    dsimp [L_g]
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne (fun h => hij (hgi.eq_iff.mp h.symm))]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))

  have hLg_apply_notMem : ∀ (g : Fin K_sd.n → Fin (K_sd.n + X₀_sd.card))
      (s : Finset (Fin K_sd.n)) (w : Fin K_sd.n → ℝ),
      (∀ i : Fin K_sd.n, i ∉ s → w i = 0) →
      ∀ u : Fin (K_sd.n + X₀_sd.card), u ∉ s.image g → L_g g w u = 0 := by
    intro g s w hw_supp u hu_not
    dsimp [L_g]
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    dsimp only [Pi.smul_apply, smul_eq_mul]
    by_cases his : i ∈ s
    · have hne : u ≠ g i := fun h => hu_not (h ▸ Finset.mem_image_of_mem g his)
      rw [Pi.single_eq_of_ne hne, mul_zero]
    · rw [hw_supp i his, zero_mul]

  have hSectionSimplex : ∀ (g : Fin K_sd.n → Fin (K_sd.n + X₀_sd.card)),
      (∀ i : Fin K_sd.n, proj (g i) = i) →
      ∀ (s : Finset (Fin K_sd.n)),
        (∀ z ∈ zhSimplexCarrier (K_sd.n + X₀_sd.card) (s.image g),
          π_split z ∈ zhSimplexCarrier K_sd.n s ∧ L_g g (π_split z) = z ∧
          ∀ i : Fin K_sd.n, (π_split z) i = z (g i)) ∧
        (∀ w ∈ zhSimplexCarrier K_sd.n s,
          L_g g w ∈ zhSimplexCarrier (K_sd.n + X₀_sd.card) (s.image g) ∧
            π_split (L_g g w) = w) := by
    intro g hpg s
    have hgi := hInj_of_proj g hpg
    constructor
    · intro z ⟨hz_nn, hz_sum, hz_supp⟩
      have hcoord : ∀ i : Fin K_sd.n, (π_split z) i = z (g i) := by
        intro i
        rw [hPiSplit_eval_sum z i, Finset.sum_eq_single (g i)]
        · intro u hu hne
          have hpu : proj u = i := (Finset.mem_filter.mp hu).2
          refine hz_supp u (fun hm => ?_)
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
          exact hne (by rw [← hpu, hpg j])
        · intro hnot
          exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpg i⟩))
      have hpi_supp : ∀ i : Fin K_sd.n, i ∉ s → (π_split z) i = 0 := by
        intro i his
        rw [hcoord i]
        refine hz_supp (g i) (fun hm => ?_)
        obtain ⟨j, hj, hgj⟩ := Finset.mem_image.mp hm
        exact his (hgi hgj ▸ hj)
      have hpi_mem : π_split z ∈ zhSimplexCarrier K_sd.n s :=
        ⟨fun i => by rw [hcoord i]; exact hz_nn (g i),
         by rw [hPiSplit_sum z, hz_sum],
         hpi_supp⟩
      refine ⟨hpi_mem, ?_, hcoord⟩
      ext u
      by_cases hum : u ∈ s.image g
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hum
        rw [hLg_apply_img g hpg (π_split z) j, hcoord j]
      · rw [hLg_apply_notMem g s (π_split z) hpi_supp u hum, hz_supp u hum]
    · intro w ⟨hw_nn, hw_sum, hw_supp⟩
      have hLg_nn : ∀ u : Fin (K_sd.n + X₀_sd.card), 0 ≤ L_g g w u := by
        intro u
        dsimp [L_g]
        rw [Finset.sum_apply]
        refine Finset.sum_nonneg (fun i _ => ?_)
        dsimp only [Pi.smul_apply, smul_eq_mul]
        by_cases h : u = g i
        · rw [h, Pi.single_eq_same, mul_one]; exact hw_nn i
        · rw [Pi.single_eq_of_ne h, mul_zero]
      have hLg_pi : π_split (L_g g w) = w := by
        dsimp [L_g]
        rw [map_sum]
        ext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · rw [map_smul, hPi_single_all, hpg j, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        · intro i _ hij
          rw [map_smul, hPi_single_all, hpg i, Pi.smul_apply,
            Pi.single_eq_of_ne hij.symm, smul_eq_mul, mul_zero]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      have hLg_sum : ∑ u : Fin (K_sd.n + X₀_sd.card), L_g g w u = 1 := by
        rw [← hPiSplit_sum (L_g g w), hLg_pi, hw_sum]
      exact ⟨⟨hLg_nn, hLg_sum, hLg_apply_notMem g s w hw_supp⟩, hLg_pi⟩

  have hPiSimpImg : ∀ (g : Fin K_sd.n → Fin (K_sd.n + X₀_sd.card)),
      (∀ i : Fin K_sd.n, proj (g i) = i) →
      ∀ s : Finset (Fin K_sd.n),
        π_split '' zhSimplexCarrier (K_sd.n + X₀_sd.card) (s.image g) =
          zhSimplexCarrier K_sd.n s := by
    intro g hpg s
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ((hSectionSimplex g hpg s).1 z hz).1
    · intro hw
      exact ⟨L_g g w, ((hSectionSimplex g hpg s).2 w hw).1, ((hSectionSimplex g hpg s).2 w hw).2⟩

  
  have hMapTetFinset : ∀ {m₁ m₂ : ℕ} (f : Fin m₁ → Fin m₂)
      (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
      zhTetFinset (fc1iMapTet4 f t) = (zhTetFinset t).image f := by
    intro m₁ m₂ f t
    simp [zhTetFinset, fc1iMapTet4]

  have hMapTetCongr : ∀ {m₁ m₂ : ℕ} (f₁ f₂ : Fin m₁ → Fin m₂)
      (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
      (∀ u ∈ zhTetFinset t, f₁ u = f₂ u) → fc1iMapTet4 f₁ t = fc1iMapTet4 f₂ t := by
    intro m₁ m₂ f₁ f₂ t h
    dsimp [fc1iMapTet4]
    rw [h t.1 (by simp [zhTetFinset]), h t.2.1 (by simp [zhTetFinset]),
      h t.2.2.1 (by simp [zhTetFinset]), h t.2.2.2 (by simp [zhTetFinset])]

  have hSplitTetCases_any : ∀ t_sd : Fin K_sd.n × Fin K_sd.n × Fin K_sd.n × Fin K_sd.n,
      fc1s1SplitTet K_sd X₀_sd σ_sd t_sd = fc1iMapTet4 emb_neg t_sd ∨
      fc1s1SplitTet K_sd X₀_sd σ_sd t_sd = fc1iMapTet4 emb_pos t_sd := by
    intro t_sd
    dsimp [fc1s1SplitTet, emb_neg, emb_pos]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

  have hSplitTetDichot : ∀ t_sd ∈ K_sd.tets,
      (fc1s1SplitTet K_sd X₀_sd σ_sd t_sd = fc1iMapTet4 emb_neg t_sd ∧
        ((zhTetFinset t_sd ∩ X₀_sd).Nonempty →
          ∀ u ∈ zhTetFinset t_sd \ X₀_sd, σ_sd u = -1)) ∨
      (fc1s1SplitTet K_sd X₀_sd σ_sd t_sd = fc1iMapTet4 emb_pos t_sd ∧
        (zhTetFinset t_sd ∩ X₀_sd).Nonempty ∧
        (∀ u ∈ zhTetFinset t_sd \ X₀_sd, σ_sd u = 1)) := by
    intro t_sd ht_sd
    dsimp [fc1s1SplitTet, emb_neg, emb_pos]
    split_ifs with hdec
    · obtain ⟨hne, v, hv, hσv⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hdec
      rcases hTetSign_sd t_sd ht_sd hne with hNeg | hPos
      · have := hNeg v hv; omega
      · exact Or.inr ⟨rfl, hne, hPos⟩
    · refine Or.inl ⟨rfl, fun hne => ?_⟩
      rcases hTetSign_sd t_sd ht_sd hne with hNeg | hPos
      · exact hNeg
      · obtain ⟨v, hv⟩ := Finset.sdiff_nonempty.mpr (hNoSub_sd t_sd ht_sd)
        exact False.elim (hdec (@decide_eq_true _ (Classical.propDecidable _)
          ⟨hne, v, hv, hPos v hv⟩))

  have hSplitTetUnif : ∀ t_sd ∈ K_sd.tets, ∀ v ∈ zhTetFinset t_sd \ X₀_sd,
      fc1s1SplitTet K_sd X₀_sd σ_sd t_sd = fc1iMapTet4 (g_of v) t_sd := by
    intro t_sd ht_sd v hv
    by_cases hne : (zhTetFinset t_sd ∩ X₀_sd).Nonempty
    · rcases hSplitTetDichot t_sd ht_sd with ⟨hEq, hImp⟩ | ⟨hEq, _, hPos⟩
      · have hσ : σ_sd v = -1 := hImp hne v hv
        have hg : g_of v = emb_neg := if_neg (by omega)
        rw [hEq, hg]
      · have hσ : σ_sd v = 1 := hPos v hv
        have hg : g_of v = emb_pos := if_pos hσ
        rw [hEq, hg]
    · have hEmpty : ∀ u ∈ zhTetFinset t_sd, u ∉ X₀_sd :=
        fun u hu huX => hne ⟨u, Finset.mem_inter.mpr ⟨hu, huX⟩⟩
      have hEq : fc1s1SplitTet K_sd X₀_sd σ_sd t_sd = fc1iMapTet4 emb_neg t_sd := by
        dsimp [fc1s1SplitTet, emb_neg]
        exact if_neg (fun hd => hne (@of_decide_eq_true _ (Classical.propDecidable _) hd).1)
      rw [hEq]
      refine hMapTetCongr emb_neg (g_of v) t_sd (fun u hu => ?_)
      rcases hGof_cases v with ⟨_, hg⟩ | ⟨_, hg⟩ <;> rw [hg]
      exact (hEmbPos_off u (hEmpty u hu)).symm

  have hImgProj_map : ∀ (g : Fin K_sd.n → Fin (K_sd.n + X₀_sd.card)),
      (∀ i : Fin K_sd.n, proj (g i) = i) →
      ∀ (s : Finset (Fin K_sd.n)), (s.image g).image proj = s := by
    intro g hpg s
    ext i
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨u, ⟨j, hj, rfl⟩, rfl⟩
      rwa [hpg j]
    · intro hi
      exact ⟨g i, ⟨i, hi, rfl⟩, hpg i⟩

  have hSubImgRecover : ∀ (g : Fin K_sd.n → Fin (K_sd.n + X₀_sd.card)),
      (∀ i : Fin K_sd.n, proj (g i) = i) →
      ∀ (T : Finset (Fin K_sd.n)) (S' : Finset (Fin (K_sd.n + X₀_sd.card))),
        S' ⊆ T.image g → S'.image proj ⊆ T ∧ S' = (S'.image proj).image g := by
    intro g hpg T S' hSub
    have hSubT : S'.image proj ⊆ T := by
      have h := Finset.image_subset_image (f := proj) hSub
      rwa [hImgProj_map g hpg T] at h
    refine ⟨hSubT, ?_⟩
    ext u
    simp only [Finset.mem_image]
    constructor
    · intro hu
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hSub hu)
      exact ⟨i, ⟨g i, hu, hpg i⟩, rfl⟩
    · rintro ⟨i, ⟨u', hu', rfl⟩, rfl⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hSub hu')
      rw [hpg j]
      exact hu'

  have hSubSplitTetOff : ∀ (S' : Finset (Fin (K_sd.n + X₀_sd.card)))
      (u₀ : Fin (K_sd.n + X₀_sd.card)),
      u₀ ∈ S' → proj u₀ ∉ X₀_sd →
      ∀ t_sd ∈ K_sd.tets,
        (S' ⊆ zhTetFinset (fc1s1SplitTet K_sd X₀_sd σ_sd t_sd) ↔
          (S'.image proj ⊆ zhTetFinset t_sd ∧ S' = (S'.image proj).image (g_of (proj u₀)))) := by
    intro S' u₀ hu₀ hv₀_not t_sd ht_sd
    let v₀ := proj u₀
    constructor
    · intro hSub
      have hProj_tet : (zhTetFinset (fc1s1SplitTet K_sd X₀_sd σ_sd t_sd)).image proj =
          zhTetFinset t_sd := by
        rcases hSplitTetCases_any t_sd with hEq | hEq <;> rw [hEq, hMapTetFinset]
        · exact hImgProj_map emb_neg hProj_neg _
        · exact hImgProj_map emb_pos hProj_pos _
      have hSub_tsd : S'.image proj ⊆ zhTetFinset t_sd := by
        rw [← hProj_tet]
        exact Finset.image_subset_image hSub
      have hv₀_mem : v₀ ∈ zhTetFinset t_sd \ X₀_sd :=
        Finset.mem_sdiff.mpr ⟨hSub_tsd (Finset.mem_image_of_mem proj hu₀), hv₀_not⟩
      rw [hSplitTetUnif t_sd ht_sd v₀ hv₀_mem, hMapTetFinset] at hSub
      exact hSubImgRecover (g_of v₀) (hProj_gof v₀) (zhTetFinset t_sd) S' hSub
    · rintro ⟨hSub_tsd, hEq_S'⟩
      have hv₀_mem : v₀ ∈ zhTetFinset t_sd \ X₀_sd :=
        Finset.mem_sdiff.mpr ⟨hSub_tsd (Finset.mem_image_of_mem proj hu₀), hv₀_not⟩
      rw [hSplitTetUnif t_sd ht_sd v₀ hv₀_mem, hMapTetFinset, hEq_S']
      exact Finset.image_subset_image hSub_tsd

  have hOffMultEq : ∀ (S : Finset (Fin K_sd.n)) (v₀ : Fin K_sd.n),
      v₀ ∈ S \ X₀_sd →
      (M₀.tets.filter (fun t' => decide (S.image (g_of v₀) ⊆ zhTetFinset t'))).length =
        (K_sd.tets.filter (fun t_sd => decide (S ⊆ zhTetFinset t_sd))).length := by
    intro S v₀ hv₀
    obtain ⟨hv₀_S, hv₀_not⟩ := Finset.mem_sdiff.mp hv₀
    let g := g_of v₀
    let S' := S.image g
    have hu₀ : g v₀ ∈ S' := Finset.mem_image_of_mem g hv₀_S
    have hpu₀ : proj (g v₀) = v₀ := hProj_gof v₀ v₀
    have hS'_proj : S'.image proj = S := hImgProj_map g (hProj_gof v₀) S
    dsimp [M₀]
    rw [List.filter_map, List.length_map]
    congr 1
    refine List.filter_congr (fun t_sd ht_sd => ?_)
    dsimp only [Function.comp_apply]
    rw [decide_eq_decide]
    rw [hSubSplitTetOff S' (g v₀) hu₀ (hpu₀.symm ▸ hv₀_not) t_sd ht_sd]
    rw [hS'_proj, hpu₀]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩

  have hNodupOfMap : ∀ {α β : Type} (f : α → β) (l : List α), (l.map f).Nodup → l.Nodup := by
    intro α β f l
    induction l with
    | nil => intro _; exact List.nodup_nil
    | cons a l ih =>
      rw [List.map_cons, List.nodup_cons, List.nodup_cons]
      rintro ⟨hnot, hnd⟩
      exact ⟨fun ha => hnot (List.mem_map_of_mem ha), ih hnd⟩

  have hMsplit_nodup_finset : (M_split.tets.map zhTetFinset).Nodup := by
    dsimp only [M_split, fc1s1BuildSplitMan]
    refine hNodupOfMap (Finset.image proj) _ ?_
    have hEqList :
        ((K_sd.tets.map (fc1s1SplitTet K_sd X₀_sd σ_sd)).map zhTetFinset).map (Finset.image proj) =
          K_sd.tets.map zhTetFinset := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left (fun t_sd _ => ?_)
      dsimp only [Function.comp_apply]
      rcases hSplitTetCases_any t_sd with hEq | hEq <;> rw [hEq, hMapTetFinset]
      · exact hImgProj_map emb_neg hProj_neg _
      · exact hImgProj_map emb_pos hProj_pos _
    rw [hEqList]
    exact hFC1_Ksd.2.1

  have hListLen2 : ∀ {α : Type} (l : List α) (a b : α),
      l.Nodup → l.length = 2 → a ∈ l → b ∈ l → a ≠ b →
      ∀ x ∈ l, x = a ∨ x = b := by
    intro α l a b hnd hlen ha hb hab x hx
    rcases l with _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩
    · simp at hlen
    · simp at hlen
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd ha hb hx
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact False.elim (hab rfl)
      · exact hx
      · exact hx.symm
      · exact False.elim (hab rfl)
    · simp at hlen

  have hListUniqueLen1 : ∀ {α : Type} (l : List α) (a : α),
      l.Nodup → a ∈ l → (∀ x ∈ l, x = a) → l.length = 1 := by
    intro α l a hnd ha hall
    rcases l with _ | ⟨x₁, _ | ⟨x₂, tl⟩⟩
    · simp at ha
    · rfl
    · rw [List.nodup_cons] at hnd
      have hx1 : x₁ = a := hall x₁ (by simp)
      have hx2 : x₂ = a := hall x₂ (by simp)
      exact False.elim (hnd.1 (by simp [hx1, hx2]))

  
  have hBdry_if : ∀ f' : Finset (Fin M_split.n),
      (f' ∈ tris_neg ∨ f' ∈ tris_pos) → M_split.isBdryFace f' := by
    dsimp only [M_split, fc1s1BuildSplitMan, tris_neg, tris_pos]
    intro f' hf'_or
    have hKsd_tets_nd : K_sd.tets.Nodup := hNodupOfMap zhTetFinset K_sd.tets hFC1_Ksd.2.1
    have hM_tets_nd : (K_sd.tets.map (fc1s1SplitTet K_sd X₀_sd σ_sd)).Nodup :=
      hNodupOfMap zhTetFinset _ hMsplit_nodup_finset
    have hCore : ∀ f ∈ fc1SurfTris K_sd X₀_sd,
        M₀.isBdryFace (f.image emb_neg) ∧ M₀.isBdryFace (f.image emb_pos) := by
      intro f hf
      obtain ⟨hf_pow, _⟩ := List.mem_filter.mp hf
      obtain ⟨hf_X0, hf_card⟩ := Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf_pow)
      obtain ⟨x₀, hx₀_f⟩ := Finset.card_pos.mp (show 0 < f.card by omega)
      have hx₀_X : x₀ ∈ X₀_sd := hf_X0 hx₀_f
      obtain ⟨hNotBdry_f, ⟨t_neg, ht_neg, hf_tneg, hσ_neg⟩, ⟨t_pos, ht_pos, hf_tpos, hσ_pos⟩⟩ :=
        hSurf2Side_sd f hf
      have hlen_f : (K_sd.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 := by
        rcases hFC1_Ksd.2.2.2.2.1 f hf_card ⟨t_neg, ht_neg, hf_tneg⟩ with h1 | h2
        · exact False.elim (hNotBdry_f ⟨hf_card, h1⟩)
        · exact h2
      have ht_ne : t_neg ≠ t_pos := by
        intro heq; subst heq
        obtain ⟨u, hu⟩ := Finset.sdiff_nonempty.mpr (hNoSub_sd t_neg ht_neg)
        have h1 := hσ_neg u hu; have h2 := hσ_pos u hu; omega
      have hTwoTets : ∀ t_sd ∈ K_sd.tets, f ⊆ zhTetFinset t_sd → t_sd = t_neg ∨ t_sd = t_pos := by
        intro t_sd ht_sd hf_tsd
        exact hListLen2 _ t_neg t_pos (hKsd_tets_nd.filter _) hlen_f
          (List.mem_filter.mpr ⟨ht_neg, decide_eq_true hf_tneg⟩)
          (List.mem_filter.mpr ⟨ht_pos, decide_eq_true hf_tpos⟩)
          ht_ne t_sd (List.mem_filter.mpr ⟨ht_sd, decide_eq_true hf_tsd⟩)
      have hSplit_tneg : fc1s1SplitTet K_sd X₀_sd σ_sd t_neg = fc1iMapTet4 emb_neg t_neg := by
        dsimp [fc1s1SplitTet, emb_neg]
        refine if_neg (fun hd => ?_)
        obtain ⟨_, v, hv, hv1⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hd
        have := hσ_neg v hv; omega
      have hSplit_tpos : fc1s1SplitTet K_sd X₀_sd σ_sd t_pos = fc1iMapTet4 emb_pos t_pos := by
        obtain ⟨v_p, hv_p⟩ := Finset.sdiff_nonempty.mpr (hNoSub_sd t_pos ht_pos)
        dsimp [fc1s1SplitTet, emb_pos]
        exact if_pos (@decide_eq_true _ (Classical.propDecidable _)
          ⟨⟨x₀, Finset.mem_inter.mpr ⟨hf_tpos hx₀_f, hx₀_X⟩⟩, v_p, hv_p, hσ_pos v_p hv_p⟩)
      constructor
      · refine ⟨by rw [Finset.card_image_of_injective f hInj_neg, hf_card], ?_⟩
        refine hListUniqueLen1 _ (fc1s1SplitTet K_sd X₀_sd σ_sd t_neg) (hM_tets_nd.filter _) ?_ ?_
        · refine List.mem_filter.mpr ⟨List.mem_map_of_mem ht_neg, decide_eq_true ?_⟩
          rw [hSplit_tneg, hMapTetFinset]
          exact Finset.image_subset_image hf_tneg
        · intro t' ht'
          obtain ⟨ht'_mem, hdec⟩ := List.mem_filter.mp ht'
          obtain ⟨t_sd, ht_sd, rfl⟩ := List.mem_map.mp ht'_mem
          have hSub' : f.image emb_neg ⊆ zhTetFinset (fc1s1SplitTet K_sd X₀_sd σ_sd t_sd) :=
            of_decide_eq_true hdec
          have hf_tsd : f ⊆ zhTetFinset t_sd := by
            have h := Finset.image_subset_image (f := proj) hSub'
            rw [hImgProj_map emb_neg hProj_neg f] at h
            rcases hSplitTetCases_any t_sd with hEq | hEq <;>
              rw [hEq, hMapTetFinset, hImgProj_map _ (by first | exact hProj_neg | exact hProj_pos)] at h <;>
              exact h
          rcases hTwoTets t_sd ht_sd hf_tsd with rfl | rfl
          · rfl
          · rw [hSplit_tpos, hMapTetFinset] at hSub'
            obtain ⟨w, _, heq⟩ := Finset.mem_image.mp (hSub' (Finset.mem_image_of_mem emb_neg hx₀_f))
            have hwx : w = x₀ := by
              have hp := congrArg proj heq
              rwa [hProj_pos, hProj_neg] at hp
            rw [hwx] at heq
            exact False.elim (hEmbNe x₀ hx₀_X x₀ heq.symm)
      · refine ⟨by rw [Finset.card_image_of_injective f hInj_pos, hf_card], ?_⟩
        refine hListUniqueLen1 _ (fc1s1SplitTet K_sd X₀_sd σ_sd t_pos) (hM_tets_nd.filter _) ?_ ?_
        · refine List.mem_filter.mpr ⟨List.mem_map_of_mem ht_pos, decide_eq_true ?_⟩
          rw [hSplit_tpos, hMapTetFinset]
          exact Finset.image_subset_image hf_tpos
        · intro t' ht'
          obtain ⟨ht'_mem, hdec⟩ := List.mem_filter.mp ht'
          obtain ⟨t_sd, ht_sd, rfl⟩ := List.mem_map.mp ht'_mem
          have hSub' : f.image emb_pos ⊆ zhTetFinset (fc1s1SplitTet K_sd X₀_sd σ_sd t_sd) :=
            of_decide_eq_true hdec
          have hf_tsd : f ⊆ zhTetFinset t_sd := by
            have h := Finset.image_subset_image (f := proj) hSub'
            rw [hImgProj_map emb_pos hProj_pos f] at h
            rcases hSplitTetCases_any t_sd with hEq | hEq <;>
              rw [hEq, hMapTetFinset, hImgProj_map _ (by first | exact hProj_neg | exact hProj_pos)] at h <;>
              exact h
          rcases hTwoTets t_sd ht_sd hf_tsd with rfl | rfl
          · rw [hSplit_tneg, hMapTetFinset] at hSub'
            obtain ⟨w, _, heq⟩ := Finset.mem_image.mp (hSub' (Finset.mem_image_of_mem emb_pos hx₀_f))
            exact False.elim (hEmbNe x₀ hx₀_X w heq)
          · rfl
    rcases hf'_or with hf_neg | hf_pos
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf_neg
      exact (hCore f hf).1
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf_pos
      exact (hCore f hf).2

  have hBdryLift : ∀ (F_b : Finset (Fin K_sd.n)) (v₀ : Fin K_sd.n),
      K_sd.isBdryFace F_b → v₀ ∈ F_b \ X₀_sd →
      M_split.isBdryFace (F_b.image (g_of v₀)) := by
    change ∀ (F_b : Finset (Fin K_sd.n)) (v₀ : Fin K_sd.n),
      K_sd.isBdryFace F_b → v₀ ∈ F_b \ X₀_sd →
      M₀.isBdryFace (F_b.image (g_of v₀))
    intro F_b v₀ ⟨hFb_card, hFb_len⟩ hv₀
    refine ⟨by rw [Finset.card_image_of_injective F_b (hInj_of_proj _ (hProj_gof v₀)), hFb_card], ?_⟩
    rw [hOffMultEq F_b v₀ hv₀]
    exact hFb_len

  have hBdryNotSubX0_sd : ∀ F_b : Finset (Fin K_sd.n), K_sd.isBdryFace F_b → ¬ (F_b ⊆ X₀_sd) := by
    intro F_b hFb hSub
    obtain ⟨hcard, ht⟩ := hBdryHasTet_Ksd F_b hFb
    exact (hSurf2Side_sd F_b (hTriFull_sd F_b hcard hSub ht)).1 hFb

  
  have hFaceClass_Msplit : ∀ f' : Finset (Fin M_split.n),
      f'.card = 3 → (∃ t' ∈ M_split.tets, f' ⊆ zhTetFinset t') →
      ((M_split.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 ∨
       (M_split.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2) ∧
      (M_split.isBdryFace f' →
        (f' ∈ tris_neg ∨ f' ∈ tris_pos ∨
         (∃ f_b : Finset (Fin K_sd.n), K_sd.isBdryFace f_b ∧
           (f' = f_b.image emb_neg ∨ f' = f_b.image emb_pos)))) := by
    change ∀ f' : Finset (Fin M₀.n),
      f'.card = 3 → (∃ t' ∈ M₀.tets, f' ⊆ zhTetFinset t') →
      ((M₀.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 ∨
       (M₀.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2) ∧
      (M₀.isBdryFace f' →
        (f' ∈ (fc1SurfTris K_sd X₀_sd).map (fun q => q.image emb_neg) ∨
         f' ∈ (fc1SurfTris K_sd X₀_sd).map (fun q => q.image emb_pos) ∨
         (∃ f_b : Finset (Fin K_sd.n), K_sd.isBdryFace f_b ∧
           (f' = f_b.image emb_neg ∨ f' = f_b.image emb_pos))))
    intro f' hf'_card ⟨t', ht'_mem, hf'_sub⟩
    obtain ⟨t_sd, ht_sd, rfl⟩ := List.mem_map.mp ht'_mem
    let f := f'.image proj
    have hf_recover : (f ⊆ zhTetFinset t_sd ∧ f' = f.image emb_neg) ∨
        (f ⊆ zhTetFinset t_sd ∧ f' = f.image emb_pos) := by
      rcases hSplitTetCases_any t_sd with hEq | hEq <;> rw [hEq, hMapTetFinset] at hf'_sub
      · exact Or.inl (hSubImgRecover emb_neg hProj_neg (zhTetFinset t_sd) f' hf'_sub)
      · exact Or.inr (hSubImgRecover emb_pos hProj_pos (zhTetFinset t_sd) f' hf'_sub)
    have hf_card : f.card = 3 := by
      rcases hf_recover with ⟨_, hEq⟩ | ⟨_, hEq⟩
      · rw [hEq, Finset.card_image_of_injective f hInj_neg] at hf'_card
        exact hf'_card
      · rw [hEq, Finset.card_image_of_injective f hInj_pos] at hf'_card
        exact hf'_card
    have hf_tsd : f ⊆ zhTetFinset t_sd := hf_recover.elim And.left And.left
    by_cases hf_X0 : f ⊆ X₀_sd
    · have hf_surf : f ∈ fc1SurfTris K_sd X₀_sd := hTriFull_sd f hf_card hf_X0 ⟨t_sd, ht_sd, hf_tsd⟩
      have htris_or : f' ∈ (fc1SurfTris K_sd X₀_sd).map (fun q => q.image emb_neg) ∨
          f' ∈ (fc1SurfTris K_sd X₀_sd).map (fun q => q.image emb_pos) := by
        rcases hf_recover with ⟨_, hEq⟩ | ⟨_, hEq⟩
        · exact Or.inl (hEq ▸ List.mem_map_of_mem hf_surf)
        · exact Or.inr (hEq ▸ List.mem_map_of_mem hf_surf)
      have hbdry : M₀.isBdryFace f' := hBdry_if f' htris_or
      exact ⟨Or.inl hbdry.2, fun _ => htris_or.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
    · obtain ⟨v₀, hv₀⟩ := Finset.sdiff_nonempty.mpr hf_X0
      obtain ⟨hv₀_f, hv₀_not⟩ := Finset.mem_sdiff.mp hv₀
      obtain ⟨u₀, hu₀_f', hpu₀⟩ := Finset.mem_image.mp hv₀_f
      have hEq_gof : f' = f.image (g_of v₀) := by
        have h := ((hSubSplitTetOff f' u₀ hu₀_f' (hpu₀.symm ▸ hv₀_not) t_sd ht_sd).mp hf'_sub).2
        rwa [hpu₀] at h
      have hLenEq :
          (M₀.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length =
            (K_sd.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
        rw [hEq_gof]
        exact hOffMultEq f v₀ hv₀
      constructor
      · rw [hLenEq]
        exact hFC1_Ksd.2.2.2.2.1 f hf_card ⟨t_sd, ht_sd, hf_tsd⟩
      · intro ⟨_, hlen1⟩
        rw [hLenEq] at hlen1
        refine Or.inr (Or.inr ⟨f, ⟨hf_card, hlen1⟩, ?_⟩)
        rcases hGof_cases v₀ with ⟨_, hg⟩ | ⟨_, hg⟩ <;> rw [hg] at hEq_gof
        · exact Or.inr hEq_gof
        · exact Or.inl hEq_gof

  
  have hBdry_onlyif : ∀ f' : Finset (Fin M_split.n),
      M_split.isBdryFace f' →
        (f' ∈ tris_neg ∨ f' ∈ tris_pos ∨
         (∃ f_b : Finset (Fin K_sd.n), K_sd.isBdryFace f_b ∧
           (f' = f_b.image emb_neg ∨ f' = f_b.image emb_pos))) := by
    intro f' hf'
    have hpos : 0 < (M_split.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length := by
      have := hf'.2; omega
    obtain ⟨t', ht'⟩ := List.length_pos_iff_exists_mem.mp hpos
    obtain ⟨ht'_mem, hdec⟩ := List.mem_filter.mp ht'
    exact (hFaceClass_Msplit f' hf'.1 ⟨t', ht'_mem, of_decide_eq_true hdec⟩).2 hf'

  
  have hFilterMapFilterLen : ∀ {α β : Type} (l : List α) (p : α → Bool) (h : α → β)
      (q : β → Bool) (r : α → Bool),
      (∀ a ∈ l, (p a = true ∧ q (h a) = true) ↔ r a = true) →
      (((l.filter p).map h).filter q).length = (l.filter r).length := by
    intro α β l p h q r hiff
    induction l with
    | nil => rfl
    | cons a tl ih =>
      have ha := hiff a (by simp)
      have htl := ih (fun b hb => hiff b (by simp [hb]))
      cases hp : p a <;> cases hq : q (h a) <;> cases hr : r a <;>
        simp [List.filter, List.map, hp, hq, hr, htl] at ha ⊢

  have hMapFilterMapEq : ∀ {α β γ : Type} (l : List α) (f₁ : α → β) (p₂ : β → Bool)
      (h₂ : β → γ) (p₁ : α → Bool) (h₁ : α → γ),
      (∀ a ∈ l, p₂ (f₁ a) = p₁ a) →
      (∀ a ∈ l, p₁ a = true → h₂ (f₁ a) = h₁ a) →
      (((l.map f₁).filter p₂).map h₂) = (l.filter p₁).map h₁ := by
    intro α β γ l f₁ p₂ h₂ p₁ h₁ hp hh
    induction l with
    | nil => rfl
    | cons a tl ih =>
      have hpa := hp a (by simp)
      have htl := ih (fun b hb => hp b (by simp [hb])) (fun b hb => hh b (by simp [hb]))
      cases hp1 : p₁ a
      · simp [List.map, List.filter, hpa, hp1, htl]
      · simp [List.map, List.filter, hpa, hp1, hh a (by simp) hp1, htl]

  have hUnivLkBdry : ∀ (M : ZHCombMan3) (u : Fin M.n) (e' : Finset (Fin M.n)),
      e' ∈ surf2BdryEdges M.n (fc1s1LkTris M u) ↔
        (e'.card = 2 ∧ u ∉ e' ∧ M.isBdryFace (insert u e')) := by
    intro M u e'
    have hLenRel : u ∉ e' →
        ((fc1s1LkTris M u).filter (fun f => decide (e' ⊆ f))).length =
          (M.tets.filter (fun t => decide (insert u e' ⊆ zhTetFinset t))).length := by
      intro hu_not
      dsimp [fc1s1LkTris]
      refine hFilterMapFilterLen M.tets _ _ _ _ (fun t _ => ?_)
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨hu_t, he_sub⟩
        exact Finset.insert_subset_iff.mpr ⟨hu_t, he_sub.trans (Finset.sdiff_subset)⟩
      · intro hIns
        obtain ⟨hu_t, he_t⟩ := Finset.insert_subset_iff.mp hIns
        exact ⟨hu_t, Finset.subset_sdiff.mpr ⟨he_t, Finset.disjoint_singleton_right.mpr hu_not⟩⟩
    constructor
    · intro he_bdry
      obtain ⟨he_edge, hlen1⟩ := Finset.mem_filter.mp he_bdry
      obtain ⟨_, he_card, f, hf_lk, he_f⟩ := Finset.mem_filter.mp he_edge
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf_lk
      have hu_not : u ∉ e' := fun hu =>
        (Finset.mem_sdiff.mp (he_f hu)).2 (Finset.mem_singleton_self u)
      rw [hLenRel hu_not] at hlen1
      exact ⟨he_card, hu_not, ⟨by rw [Finset.card_insert_of_notMem hu_not, he_card], hlen1⟩⟩
    · rintro ⟨he_card, hu_not, _, hlen1⟩
      have hlen_lk : ((fc1s1LkTris M u).filter (fun f => decide (e' ⊆ f))).length = 1 := by
        rw [hLenRel hu_not]; exact hlen1
      have hpos : 0 < ((fc1s1LkTris M u).filter (fun f => decide (e' ⊆ f))).length := by omega
      obtain ⟨f, hf_filt⟩ := List.length_pos_iff_exists_mem.mp hpos
      obtain ⟨hf_lk, hdec⟩ := List.mem_filter.mp hf_filt
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e', he_card, f, hf_lk, of_decide_eq_true hdec⟩,
         hlen_lk⟩

  have hClosedStarRhsSub : ∀ (M : ZHCombMan3) (u : Fin M.n) (z : Fin M.n → ℝ),
      (∃ f' : Finset (Fin M.n), M.isBdryFace f' ∧ u ∈ f' ∧ z ∈ zhSimplexCarrier M.n f') →
      z ∈ M.closedStar u ∩ M.bdryCarrier := by
    rintro M u z ⟨f', hf', hu_f', hz_f'⟩
    have hpos : 0 < (M.tets.filter (fun t => decide (f' ⊆ zhTetFinset t))).length := by
      have := hf'.2; omega
    obtain ⟨t, ht_filt⟩ := List.length_pos_iff_exists_mem.mp hpos
    obtain ⟨ht_mem, hdec⟩ := List.mem_filter.mp ht_filt
    have hf'_t : f' ⊆ zhTetFinset t := of_decide_eq_true hdec
    refine ⟨⟨t, ht_mem, hf'_t hu_f', hz_f'.1, hz_f'.2.1,
      fun i hi => hz_f'.2.2 i (fun hif => hi (hf'_t hif))⟩, ⟨f', hf', hz_f'⟩⟩

  
  have hEvenCycProj : ∀ (g : Fin K_sd.n → Fin (K_sd.n + X₀_sd.card)),
      (∀ i, proj (g i) = i) →
      ∀ (x y z : Fin K_sd.n) (a b c : Fin (K_sd.n + X₀_sd.card)),
        zhEvenCycle3 (g x) (g y) (g z) a b c = true →
        zhEvenCycle3 x y z (proj a) (proj b) (proj c) = true := by
    intro g hpg x y z a b c h
    dsimp [zhEvenCycle3] at h ⊢
    rw [decide_eq_true_eq] at h ⊢
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl ⟨hpg x, hpg y, hpg z⟩
    · exact Or.inr (Or.inl ⟨hpg y, hpg z, hpg x⟩)
    · exact Or.inr (Or.inr ⟨hpg z, hpg x, hpg y⟩)

  have hOriFaceProj : ∀ (g : Fin K_sd.n → Fin (K_sd.n + X₀_sd.card)),
      (∀ i, proj (g i) = i) →
      ∀ (t : Fin K_sd.n × Fin K_sd.n × Fin K_sd.n × Fin K_sd.n)
        (a b c : Fin (K_sd.n + X₀_sd.card)),
        zhTetHasOrientedFace (fc1iMapTet4 g t) a b c = true →
        zhTetHasOrientedFace t (proj a) (proj b) (proj c) = true := by
    intro g hpg t a b c h
    dsimp [zhTetHasOrientedFace, fc1iMapTet4] at h ⊢
    simp only [Bool.or_eq_true] at h ⊢
    rcases h with ((h1 | h2) | h3) | h4
    · exact Or.inl (Or.inl (Or.inl (hEvenCycProj g hpg _ _ _ a b c h1)))
    · exact Or.inl (Or.inl (Or.inr (hEvenCycProj g hpg _ _ _ a b c h2)))
    · exact Or.inl (Or.inr (hEvenCycProj g hpg _ _ _ a b c h3))
    · exact Or.inr (hEvenCycProj g hpg _ _ _ a b c h4)

  
  have hImp_Msplit :
      (∀ x ∈ X₀_sd,
        IsCombDisk2 M_split.n (fc1s1LkTris M_split (emb_neg x)) ∧
        IsCombDisk2 M_split.n (fc1s1LkTris M_split (emb_pos x))) →
      IsFC1CombMan3 M_split := by
    intro hHalfDisks
    change (∀ x ∈ X₀_sd,
      IsCombDisk2 M₀.n (fc1s1LkTris M₀ (emb_neg x)) ∧
      IsCombDisk2 M₀.n (fc1s1LkTris M₀ (emb_pos x))) at hHalfDisks
    change IsFC1CombMan3 M₀
    refine ⟨?_, hMsplit_nodup_finset, ?_, ?_, ?_, ?_, ?_⟩
    · 
      intro hnil
      exact hFC1_Ksd.1 (List.map_eq_nil_iff.mp hnil)
    · 
      intro t' ht'
      obtain ⟨t_sd, ht_sd, rfl⟩ := List.mem_map.mp ht'
      rcases hSplitTetCases_any t_sd with hEq | hEq <;> rw [hEq, hMapTetFinset]
      · rw [Finset.card_image_of_injective _ hInj_neg]
        exact hFC1_Ksd.2.2.1 t_sd ht_sd
      · rw [Finset.card_image_of_injective _ hInj_pos]
        exact hFC1_Ksd.2.2.1 t_sd ht_sd
    · 
      intro u
      by_cases hx : proj u ∈ X₀_sd
      · have hx_surf : proj u ∈ surf2Verts K_sd.n (fc1SurfTris K_sd X₀_sd) := by
          rw [hSurfVerts_sd]; exact hx
        obtain ⟨_, F, hF, hx_F⟩ := Finset.mem_filter.mp hx_surf
        obtain ⟨_, ⟨t_neg, ht_neg, hF_neg, hσ_neg⟩, ⟨t_pos, ht_pos, hF_pos, hσ_pos⟩⟩ :=
          hSurf2Side_sd F hF
        rcases hVertDecomp u with hu_neg | ⟨_, hu_pos⟩
        · refine ⟨fc1s1SplitTet K_sd X₀_sd σ_sd t_neg, List.mem_map_of_mem ht_neg, ?_⟩
          have hEq : fc1s1SplitTet K_sd X₀_sd σ_sd t_neg = fc1iMapTet4 emb_neg t_neg := by
            dsimp [fc1s1SplitTet, emb_neg]
            refine if_neg (fun hd => ?_)
            obtain ⟨_, v, hv, hv1⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hd
            have := hσ_neg v hv; omega
          rw [hu_neg, hEq, hMapTetFinset]
          exact Finset.mem_image_of_mem emb_neg (hF_neg hx_F)
        · refine ⟨fc1s1SplitTet K_sd X₀_sd σ_sd t_pos, List.mem_map_of_mem ht_pos, ?_⟩
          obtain ⟨v_p, hv_p⟩ := Finset.sdiff_nonempty.mpr (hNoSub_sd t_pos ht_pos)
          have hEq : fc1s1SplitTet K_sd X₀_sd σ_sd t_pos = fc1iMapTet4 emb_pos t_pos := by
            dsimp [fc1s1SplitTet, emb_pos]
            exact if_pos (@decide_eq_true _ (Classical.propDecidable _)
              ⟨⟨proj u, Finset.mem_inter.mpr ⟨hF_pos hx_F, hx⟩⟩, v_p, hv_p, hσ_pos v_p hv_p⟩)
          rw [hu_pos, hEq, hMapTetFinset]
          exact Finset.mem_image_of_mem emb_pos (hF_pos hx_F)
      · obtain ⟨t_sd, ht_sd, hv_t⟩ := hFC1_Ksd.2.2.2.1 (proj u)
        have hu_neg : u = emb_neg (proj u) := by
          rcases hVertDecomp u with h1 | ⟨hpX, _⟩
          · exact h1
          · exact False.elim (hx hpX)
        refine ⟨fc1s1SplitTet K_sd X₀_sd σ_sd t_sd, List.mem_map_of_mem ht_sd, ?_⟩
        rcases hSplitTetCases_any t_sd with hEq | hEq <;> rw [hEq, hMapTetFinset]
        · rw [hu_neg]; exact Finset.mem_image_of_mem emb_neg hv_t
        · rw [hu_neg, ← hEmbPos_off (proj u) hx]
          exact Finset.mem_image_of_mem emb_pos hv_t
    · 
      intro f' hf'_card hf'_tet
      exact (hFaceClass_Msplit f' hf'_card hf'_tet).1
    · 
      intro t₁' ht₁' t₂' ht₂' hne' a b c ⟨ho1, ho2⟩
      obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp ht₁'
      obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp ht₂'
      have ht_ne : t₁ ≠ t₂ := fun h => hne' (congrArg _ h)
      have ho1_sd : zhTetHasOrientedFace t₁ (proj a) (proj b) (proj c) = true := by
        rcases hSplitTetCases_any t₁ with hEq | hEq <;> rw [hEq] at ho1
        · exact hOriFaceProj emb_neg hProj_neg t₁ a b c ho1
        · exact hOriFaceProj emb_pos hProj_pos t₁ a b c ho1
      have ho2_sd : zhTetHasOrientedFace t₂ (proj a) (proj b) (proj c) = true := by
        rcases hSplitTetCases_any t₂ with hEq | hEq <;> rw [hEq] at ho2
        · exact hOriFaceProj emb_neg hProj_neg t₂ a b c ho2
        · exact hOriFaceProj emb_pos hProj_pos t₂ a b c ho2
      exact hFC1_Ksd.2.2.2.2.2.1 t₁ ht₁ t₂ ht₂ ht_ne (proj a) (proj b) (proj c) ⟨ho1_sd, ho2_sd⟩
    · 
      intro u
      change
        ((∀ f' : Finset (Fin M₀.n), M₀.isBdryFace f' → u ∉ f') →
          IsClosedCombSurf2 M₀.n (fc1s1LkTris M₀ u) ∧
          IsSimpleGraphConn (surf2Verts M₀.n (fc1s1LkTris M₀ u)) (fc1s1LkTris M₀ u) ∧
          ((surf2Verts M₀.n (fc1s1LkTris M₀ u)).card : ℤ) -
            ((surf2Edges M₀.n (fc1s1LkTris M₀ u)).card : ℤ) +
            ((fc1s1LkTris M₀ u).length : ℤ) = 2) ∧
        ((∃ f' : Finset (Fin M₀.n), M₀.isBdryFace f' ∧ u ∈ f') →
          IsCombDisk2 M₀.n (fc1s1LkTris M₀ u) ∧
          (∀ e' : Finset (Fin M₀.n),
            e' ∈ surf2BdryEdges M₀.n (fc1s1LkTris M₀ u) ↔
              (e'.card = 2 ∧ u ∉ e' ∧ M₀.isBdryFace (insert u e'))) ∧
          M₀.closedStar u ∩ M₀.bdryCarrier =
            {z : Fin M₀.n → ℝ | ∃ f' : Finset (Fin M₀.n),
              M₀.isBdryFace f' ∧ u ∈ f' ∧ z ∈ zhSimplexCarrier M₀.n f'})
      by_cases hx : proj u ∈ X₀_sd
      · 
        let x := proj u
        have hx_surf : x ∈ surf2Verts K_sd.n (fc1SurfTris K_sd X₀_sd) := by
          rw [hSurfVerts_sd]; exact hx
        obtain ⟨_, F₀, hF₀, hx_F₀⟩ := Finset.mem_filter.mp hx_surf
        have hu_cases : u = emb_neg x ∨ u = emb_pos x := by
          rcases hVertDecomp u with h1 | ⟨_, h2⟩
          · exact Or.inl h1
          · exact Or.inr h2
        have hu_always_bdry : ∃ f₀' : Finset (Fin M₀.n), M₀.isBdryFace f₀' ∧ u ∈ f₀' := by
          rcases hu_cases with hu_n | hu_p
          · exact ⟨F₀.image emb_neg, hBdry_if _ (Or.inl (List.mem_map_of_mem hF₀)),
              hu_n ▸ Finset.mem_image_of_mem emb_neg hx_F₀⟩
          · exact ⟨F₀.image emb_pos, hBdry_if _ (Or.inr (List.mem_map_of_mem hF₀)),
              hu_p ▸ Finset.mem_image_of_mem emb_pos hx_F₀⟩
        refine ⟨fun hNoBdry => by
          obtain ⟨f₀', hf₀', hu_f₀'⟩ := hu_always_bdry
          exact False.elim (hNoBdry f₀' hf₀' hu_f₀'), ?_⟩
        intro _
        have hDisk_u : IsCombDisk2 M₀.n (fc1s1LkTris M₀ u) := by
          rcases hu_cases with hu_n | hu_p
          · rw [hu_n]; exact (hHalfDisks x hx).1
          · rw [hu_p]; exact (hHalfDisks x hx).2
        refine ⟨hDisk_u, hUnivLkBdry M₀ u, ?_⟩
        ext z
        constructor
        · rintro ⟨⟨t', ht'_mem, hu_t', hz_t'⟩, ⟨f₁', hf₁', hz_f₁'⟩⟩
          obtain ⟨t_sd, ht_sd, rfl⟩ := List.mem_map.mp ht'_mem
          let g_u : Fin K_sd.n → Fin (K_sd.n + X₀_sd.card) :=
            if u = emb_neg x then emb_neg else emb_pos
          have hpg_u : ∀ i : Fin K_sd.n, proj (g_u i) = i := by
            intro i; dsimp [g_u]; split_ifs
            · exact hProj_neg i
            · exact hProj_pos i
          have hPin_u : u = g_u x ∧ x ∈ zhTetFinset t_sd ∧
              fc1s1SplitTet K_sd X₀_sd σ_sd t_sd = fc1iMapTet4 g_u t_sd ∧
              (∀ q ∈ zhTetFinset t_sd \ X₀_sd, g_of q = g_u) := by
            rcases hu_cases with hu_n | hu_p
            · have hgu : g_u = emb_neg := by dsimp [g_u]; exact if_pos hu_n
              rcases hSplitTetDichot t_sd ht_sd with ⟨hEq, hImp⟩ | ⟨hEq, _, _⟩
              · rw [hEq, hMapTetFinset, hu_n] at hu_t'
                have hx_t : x ∈ zhTetFinset t_sd := by
                  obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hu_t'
                  exact hInj_neg heq ▸ hw
                have hne_t : (zhTetFinset t_sd ∩ X₀_sd).Nonempty :=
                  ⟨x, Finset.mem_inter.mpr ⟨hx_t, hx⟩⟩
                refine ⟨hu_n.trans (congrFun hgu.symm x), hx_t, hEq.trans (by rw [hgu]), fun q hq => ?_⟩
                have hσ := hImp hne_t q hq
                rw [hgu]; exact if_neg (by omega)
              · rw [hEq, hMapTetFinset, hu_n] at hu_t'
                obtain ⟨w, _, heq⟩ := Finset.mem_image.mp hu_t'
                have hwx : w = x := by
                  have hp := congrArg proj heq
                  rwa [hProj_pos, hProj_neg] at hp
                subst hwx
                exact False.elim (hEmbNe x hx x heq.symm)
            · have hgu : g_u = emb_pos := by
                dsimp [g_u]
                exact if_neg (fun (hn : u = emb_neg x) => hEmbNe x hx x (hn.symm.trans hu_p))
              rcases hSplitTetDichot t_sd ht_sd with ⟨hEq, _⟩ | ⟨hEq, _, hPos⟩
              · rw [hEq, hMapTetFinset, hu_p] at hu_t'
                obtain ⟨w, _, heq⟩ := Finset.mem_image.mp hu_t'
                exact False.elim (hEmbNe x hx w heq)
              · rw [hEq, hMapTetFinset, hu_p] at hu_t'
                have hx_t : x ∈ zhTetFinset t_sd := by
                  obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hu_t'
                  exact hInj_pos heq ▸ hw
                refine ⟨hu_p.trans (congrFun hgu.symm x), hx_t, hEq.trans (by rw [hgu]), fun q hq => ?_⟩
                rw [hgu]; exact if_pos (hPos q hq)
          obtain ⟨hu_eq, hx_t, hTet_eq, hGof_eq⟩ := hPin_u
          rw [hTet_eq, hMapTetFinset] at hz_t'
          obtain ⟨hw_t, hLg_z, _⟩ := (hSectionSimplex g_u hpg_u (zhTetFinset t_sd)).1 z hz_t'
          let w := π_split z
          classical
          let S_w := (zhTetFinset t_sd).filter (fun q => 0 < w q)
          have hIns_tet : insert x S_w ⊆ zhTetFinset t_sd :=
            Finset.insert_subset_iff.mpr ⟨hx_t, Finset.filter_subset _ _⟩
          by_cases hSw_X0 : S_w ⊆ X₀_sd
          · 
            obtain ⟨F, hF, hIns_F⟩ := hFullChain_sd (insert x S_w) (Finset.insert_nonempty x S_w)
              (Finset.insert_subset_iff.mpr ⟨hx, hSw_X0⟩) ⟨t_sd, ht_sd, hIns_tet⟩
            have hw_F : w ∈ zhSimplexCarrier K_sd.n F := by
              refine ⟨hw_t.1, hw_t.2.1, fun q hq_notF => ?_⟩
              by_cases hq_t : q ∈ zhTetFinset t_sd
              · have hnot_pos : ¬ (0 < w q) := fun hp =>
                  hq_notF (hIns_F (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hq_t, hp⟩)))
                linarith [hw_t.1 q]
              · exact hw_t.2.2 q hq_t
            have hf'_bdry : M₀.isBdryFace (F.image g_u) := by
              dsimp [g_u]; split_ifs
              · exact hBdry_if _ (Or.inl (List.mem_map_of_mem hF))
              · exact hBdry_if _ (Or.inr (List.mem_map_of_mem hF))
            refine ⟨F.image g_u, hf'_bdry,
              hu_eq ▸ Finset.mem_image_of_mem g_u (hIns_F (Finset.mem_insert_self x S_w)), ?_⟩
            rw [← hLg_z]
            exact ((hSectionSimplex g_u hpg_u F).2 w hw_F).1
          · 
            obtain ⟨q_star, hq_star⟩ := Finset.sdiff_nonempty.mpr hSw_X0
            obtain ⟨hq_Sw, hq_notX⟩ := Finset.mem_sdiff.mp hq_star
            have hEx_Fb : ∃ F_b : Finset (Fin K_sd.n), K_sd.isBdryFace F_b ∧ S_w ⊆ F_b := by
              rcases hBdry_onlyif f₁' hf₁' with htn | htp | ⟨F_b, hFb, hImg_or⟩
              · obtain ⟨F₁, hF₁, rfl⟩ := List.mem_map.mp htn
                obtain ⟨hF₁_pow, _⟩ := List.mem_filter.mp hF₁
                have hF₁_X : F₁ ⊆ X₀_sd :=
                  (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hF₁_pow)).1
                have hw_F1 : w ∈ zhSimplexCarrier K_sd.n F₁ :=
                  ((hSectionSimplex emb_neg hProj_neg F₁).1 z hz_f₁').1
                have hq_pos : 0 < w q_star := (Finset.mem_filter.mp hq_Sw).2
                have hq_F1 : q_star ∈ F₁ := by
                  by_contra hnot; linarith [hw_F1.2.2 q_star hnot]
                exact False.elim (hq_notX (hF₁_X hq_F1))
              · obtain ⟨F₁, hF₁, rfl⟩ := List.mem_map.mp htp
                obtain ⟨hF₁_pow, _⟩ := List.mem_filter.mp hF₁
                have hF₁_X : F₁ ⊆ X₀_sd :=
                  (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hF₁_pow)).1
                have hw_F1 : w ∈ zhSimplexCarrier K_sd.n F₁ :=
                  ((hSectionSimplex emb_pos hProj_pos F₁).1 z hz_f₁').1
                have hq_pos : 0 < w q_star := (Finset.mem_filter.mp hq_Sw).2
                have hq_F1 : q_star ∈ F₁ := by
                  by_contra hnot; linarith [hw_F1.2.2 q_star hnot]
                exact False.elim (hq_notX (hF₁_X hq_F1))
              · have hw_Fb : w ∈ zhSimplexCarrier K_sd.n F_b := by
                  rcases hImg_or with rfl | rfl
                  · exact ((hSectionSimplex emb_neg hProj_neg F_b).1 z hz_f₁').1
                  · exact ((hSectionSimplex emb_pos hProj_pos F_b).1 z hz_f₁').1
                refine ⟨F_b, hFb, fun q hq => ?_⟩
                have hq_pos : 0 < w q := (Finset.mem_filter.mp hq).2
                by_contra hnot; linarith [hw_Fb.2.2 q hnot]
            obtain ⟨F_sd, hFsd, hIns_Fsd⟩ :=
              hChord2 x S_w hx hEx_Fb ⟨q_star, hq_star⟩ ⟨t_sd, ht_sd, hIns_tet⟩
            have hq_tsd_sdiff : q_star ∈ zhTetFinset t_sd \ X₀_sd :=
              Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hq_Sw).1, hq_notX⟩
            have hq_Fsd_sdiff : q_star ∈ F_sd \ X₀_sd :=
              Finset.mem_sdiff.mpr ⟨hIns_Fsd (Finset.mem_insert_of_mem hq_Sw), hq_notX⟩
            have hw_Fsd : w ∈ zhSimplexCarrier K_sd.n F_sd := by
              refine ⟨hw_t.1, hw_t.2.1, fun q hq_notF => ?_⟩
              by_cases hq_t : q ∈ zhTetFinset t_sd
              · have hnot_pos : ¬ (0 < w q) := fun hp =>
                  hq_notF (hIns_Fsd (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hq_t, hp⟩)))
                linarith [hw_t.1 q]
              · exact hw_t.2.2 q hq_t
            have hf'_bdry : M₀.isBdryFace (F_sd.image g_u) := by
              rw [← hGof_eq q_star hq_tsd_sdiff]
              exact hBdryLift F_sd q_star hFsd hq_Fsd_sdiff
            refine ⟨F_sd.image g_u, hf'_bdry,
              hu_eq ▸ Finset.mem_image_of_mem g_u (hIns_Fsd (Finset.mem_insert_self x S_w)), ?_⟩
            rw [← hLg_z]
            exact ((hSectionSimplex g_u hpg_u F_sd).2 w hw_Fsd).1
        · exact hClosedStarRhsSub M₀ u z
      · 
        let v := proj u
        let g := g_of v
        have hpg : ∀ i : Fin K_sd.n, proj (g i) = i := hProj_gof v
        have hg_inj : Function.Injective g := hInj_of_proj g hpg
        have hu_eq : u = g v := by
          have hu_n : u = emb_neg v := by
            rcases hVertDecomp u with h1 | ⟨hpX, _⟩
            · exact h1
            · exact False.elim (hx hpX)
          rcases hGof_cases v with ⟨_, hg⟩ | ⟨_, hg⟩ <;> dsimp only [g] <;> rw [hg]
          · rw [hEmbPos_off v hx, hu_n]
          · exact hu_n
        have hLkEq : fc1s1LkTris M₀ u = (fc1s1LkTris K_sd v).map (fun f => f.image g) := by
          dsimp [fc1s1LkTris, M₀]
          rw [List.map_map]
          refine hMapFilterMapEq K_sd.tets _ _ _ _ _ (fun t_sd ht_sd => ?_) (fun t_sd ht_sd hdec => ?_)
          · rw [decide_eq_decide]
            constructor
            · intro hu_in
              rcases hSplitTetCases_any t_sd with hEq | hEq <;> rw [hEq, hMapTetFinset] at hu_in
              · obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hu_in
                have hp := congrArg proj heq; rw [hProj_neg] at hp; rw [hp] at hw; exact hw
              · obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hu_in
                have hp := congrArg proj heq; rw [hProj_pos] at hp; rw [hp] at hw; exact hw
            · intro hv_t
              rw [hSplitTetUnif t_sd ht_sd v (Finset.mem_sdiff.mpr ⟨hv_t, hx⟩), hMapTetFinset, hu_eq]
              exact Finset.mem_image_of_mem g hv_t
          · dsimp only [Function.comp_apply]
            have hv_t : v ∈ zhTetFinset t_sd := of_decide_eq_true hdec
            rw [hSplitTetUnif t_sd ht_sd v (Finset.mem_sdiff.mpr ⟨hv_t, hx⟩), hMapTetFinset, hu_eq]
            ext w'
            simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨q, hq_t, rfl⟩, hne⟩
              exact ⟨q, ⟨hq_t, fun hqv => hne (congrArg g hqv)⟩, rfl⟩
            · rintro ⟨q, ⟨hq_t, hqv⟩, rfl⟩
              exact ⟨⟨q, hq_t, rfl⟩, fun hgv => hqv (hg_inj hgv)⟩
        have hBdryVert7A : (∃ f' : Finset (Fin M₀.n), M₀.isBdryFace f' ∧ u ∈ f') ↔
            (∃ F_b : Finset (Fin K_sd.n), K_sd.isBdryFace F_b ∧ v ∈ F_b) := by
          constructor
          · rintro ⟨f', hf', hu_f'⟩
            rcases hBdry_onlyif f' hf' with htn | htp | ⟨F_b, hFb, hImg_or⟩
            · obtain ⟨F, hF, rfl⟩ := List.mem_map.mp htn
              obtain ⟨hF_pow, _⟩ := List.mem_filter.mp hF
              have hF_X : F ⊆ X₀_sd := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hF_pow)).1
              obtain ⟨q, hqF, heq⟩ := Finset.mem_image.mp hu_f'
              have hqv : q = v := by have hp := congrArg proj heq; rwa [hProj_neg] at hp
              rw [hqv] at hqF
              exact False.elim (hx (hF_X hqF))
            · obtain ⟨F, hF, rfl⟩ := List.mem_map.mp htp
              obtain ⟨hF_pow, _⟩ := List.mem_filter.mp hF
              have hF_X : F ⊆ X₀_sd := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hF_pow)).1
              obtain ⟨q, hqF, heq⟩ := Finset.mem_image.mp hu_f'
              have hqv : q = v := by have hp := congrArg proj heq; rwa [hProj_pos] at hp
              rw [hqv] at hqF
              exact False.elim (hx (hF_X hqF))
            · refine ⟨F_b, hFb, ?_⟩
              rcases hImg_or with rfl | rfl
              · obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hu_f'
                have hqv : q = v := by have hp := congrArg proj heq; rwa [hProj_neg] at hp
                exact hqv ▸ hq
              · obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hu_f'
                have hqv : q = v := by have hp := congrArg proj heq; rwa [hProj_pos] at hp
                exact hqv ▸ hq
          · rintro ⟨F_b, hFb, hv_Fb⟩
            exact ⟨F_b.image g, hBdryLift F_b v hFb (Finset.mem_sdiff.mpr ⟨hv_Fb, hx⟩),
              hu_eq ▸ Finset.mem_image_of_mem g hv_Fb⟩
        have hLkKsd := hFC1_Ksd.2.2.2.2.2.2 v
        change
          ((∀ F_b : Finset (Fin K_sd.n), K_sd.isBdryFace F_b → v ∉ F_b) →
            IsClosedCombSurf2 K_sd.n (fc1s1LkTris K_sd v) ∧
            IsSimpleGraphConn (surf2Verts K_sd.n (fc1s1LkTris K_sd v)) (fc1s1LkTris K_sd v) ∧
            ((surf2Verts K_sd.n (fc1s1LkTris K_sd v)).card : ℤ) -
              ((surf2Edges K_sd.n (fc1s1LkTris K_sd v)).card : ℤ) +
              ((fc1s1LkTris K_sd v).length : ℤ) = 2) ∧
          ((∃ F_b : Finset (Fin K_sd.n), K_sd.isBdryFace F_b ∧ v ∈ F_b) →
            IsCombDisk2 K_sd.n (fc1s1LkTris K_sd v) ∧
            (∀ e : Finset (Fin K_sd.n),
              e ∈ surf2BdryEdges K_sd.n (fc1s1LkTris K_sd v) ↔
                (e.card = 2 ∧ v ∉ e ∧ K_sd.isBdryFace (insert v e))) ∧
            K_sd.closedStar v ∩ K_sd.bdryCarrier =
              {w : Fin K_sd.n → ℝ | ∃ F_b : Finset (Fin K_sd.n),
                K_sd.isBdryFace F_b ∧ v ∈ F_b ∧ w ∈ zhSimplexCarrier K_sd.n F_b}) at hLkKsd
        constructor
        · intro hNoBdry_u
          have hNoBdry_v : ∀ F_b : Finset (Fin K_sd.n), K_sd.isBdryFace F_b → v ∉ F_b := by
            intro F_b hFb hv_Fb
            obtain ⟨f', hf', hu_f'⟩ := hBdryVert7A.mpr ⟨F_b, hFb, hv_Fb⟩
            exact hNoBdry_u f' hf' hu_f'
          rw [hLkEq]
          exact (hRelabel K_sd.n M₀.n (fc1s1LkTris K_sd v) g hg_inj).1 (hLkKsd.1 hNoBdry_v)
        · intro hExBdry_u
          have hExBdry_v := hBdryVert7A.mp hExBdry_u
          obtain ⟨hDisk_v, _, hStar_v⟩ := hLkKsd.2 hExBdry_v
          have hDisk_u : IsCombDisk2 M₀.n (fc1s1LkTris M₀ u) := by
            rw [hLkEq]
            exact ((hRelabel K_sd.n M₀.n (fc1s1LkTris K_sd v) g hg_inj).2 hDisk_v).1
          refine ⟨hDisk_u, hUnivLkBdry M₀ u, ?_⟩
          ext z
          constructor
          · rintro ⟨⟨t', ht'_mem, hu_t', hz_t'⟩, ⟨f₁', hf₁', hz_f₁'⟩⟩
            obtain ⟨t_sd, ht_sd, rfl⟩ := List.mem_map.mp ht'_mem
            have hv_t : v ∈ zhTetFinset t_sd := by
              rcases hSplitTetCases_any t_sd with hEq | hEq <;> rw [hEq, hMapTetFinset] at hu_t'
              · obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hu_t'
                have hqv : q = v := by have hp := congrArg proj heq; rwa [hProj_neg] at hp
                exact hqv ▸ hq
              · obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hu_t'
                have hqv : q = v := by have hp := congrArg proj heq; rwa [hProj_pos] at hp
                exact hqv ▸ hq
            have hTet_eq := hSplitTetUnif t_sd ht_sd v (Finset.mem_sdiff.mpr ⟨hv_t, hx⟩)
            rw [hTet_eq, hMapTetFinset] at hz_t'
            obtain ⟨hw_t, hLg_z, _⟩ := (hSectionSimplex g hpg (zhTetFinset t_sd)).1 z hz_t'
            let w := π_split z
            rcases hBdry_onlyif f₁' hf₁' with htn | htp | ⟨F_b1, hFb1, hImg_or⟩
            · 
              obtain ⟨F₁, hF₁, rfl⟩ := List.mem_map.mp htn
              obtain ⟨hF₁_pow, _⟩ := List.mem_filter.mp hF₁
              have hF₁_X : F₁ ⊆ X₀_sd := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hF₁_pow)).1
              have hw_F1 : w ∈ zhSimplexCarrier K_sd.n F₁ :=
                ((hSectionSimplex emb_neg hProj_neg F₁).1 z hz_f₁').1
              classical
              let S_w := (zhTetFinset t_sd).filter (fun q => 0 < w q)
              have hSw_X0 : S_w ⊆ X₀_sd := by
                intro q hq
                have hp : 0 < w q := (Finset.mem_filter.mp hq).2
                have hqF : q ∈ F₁ := by by_contra hnot; linarith [hw_F1.2.2 q hnot]
                exact hF₁_X hqF
              obtain ⟨F_sd, hFsd, hIns_Fsd⟩ := hChord1 v S_w hx hExBdry_v hSw_X0
                ⟨t_sd, ht_sd, Finset.insert_subset_iff.mpr ⟨hv_t, Finset.filter_subset _ _⟩⟩
              have hv_Fsd : v ∈ F_sd := hIns_Fsd (Finset.mem_insert_self v S_w)
              have hw_Fsd : w ∈ zhSimplexCarrier K_sd.n F_sd := by
                refine ⟨hw_t.1, hw_t.2.1, fun q hq_notF => ?_⟩
                by_cases hq_t : q ∈ zhTetFinset t_sd
                · have hnot_pos : ¬ (0 < w q) := fun hp =>
                    hq_notF (hIns_Fsd (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hq_t, hp⟩)))
                  linarith [hw_t.1 q]
                · exact hw_t.2.2 q hq_t
              refine ⟨F_sd.image g, hBdryLift F_sd v hFsd (Finset.mem_sdiff.mpr ⟨hv_Fsd, hx⟩),
                hu_eq ▸ Finset.mem_image_of_mem g hv_Fsd, ?_⟩
              rw [← hLg_z]
              exact ((hSectionSimplex g hpg F_sd).2 w hw_Fsd).1
            · 
              obtain ⟨F₁, hF₁, rfl⟩ := List.mem_map.mp htp
              obtain ⟨hF₁_pow, _⟩ := List.mem_filter.mp hF₁
              have hF₁_X : F₁ ⊆ X₀_sd := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hF₁_pow)).1
              have hw_F1 : w ∈ zhSimplexCarrier K_sd.n F₁ :=
                ((hSectionSimplex emb_pos hProj_pos F₁).1 z hz_f₁').1
              classical
              let S_w := (zhTetFinset t_sd).filter (fun q => 0 < w q)
              have hSw_X0 : S_w ⊆ X₀_sd := by
                intro q hq
                have hp : 0 < w q := (Finset.mem_filter.mp hq).2
                have hqF : q ∈ F₁ := by by_contra hnot; linarith [hw_F1.2.2 q hnot]
                exact hF₁_X hqF
              obtain ⟨F_sd, hFsd, hIns_Fsd⟩ := hChord1 v S_w hx hExBdry_v hSw_X0
                ⟨t_sd, ht_sd, Finset.insert_subset_iff.mpr ⟨hv_t, Finset.filter_subset _ _⟩⟩
              have hv_Fsd : v ∈ F_sd := hIns_Fsd (Finset.mem_insert_self v S_w)
              have hw_Fsd : w ∈ zhSimplexCarrier K_sd.n F_sd := by
                refine ⟨hw_t.1, hw_t.2.1, fun q hq_notF => ?_⟩
                by_cases hq_t : q ∈ zhTetFinset t_sd
                · have hnot_pos : ¬ (0 < w q) := fun hp =>
                    hq_notF (hIns_Fsd (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hq_t, hp⟩)))
                  linarith [hw_t.1 q]
                · exact hw_t.2.2 q hq_t
              refine ⟨F_sd.image g, hBdryLift F_sd v hFsd (Finset.mem_sdiff.mpr ⟨hv_Fsd, hx⟩),
                hu_eq ▸ Finset.mem_image_of_mem g hv_Fsd, ?_⟩
              rw [← hLg_z]
              exact ((hSectionSimplex g hpg F_sd).2 w hw_Fsd).1
            · 
              have hw_Fb1 : w ∈ zhSimplexCarrier K_sd.n F_b1 := by
                rcases hImg_or with rfl | rfl
                · exact ((hSectionSimplex emb_neg hProj_neg F_b1).1 z hz_f₁').1
                · exact ((hSectionSimplex emb_pos hProj_pos F_b1).1 z hz_f₁').1
              have hw_inter : w ∈ K_sd.closedStar v ∩ K_sd.bdryCarrier :=
                ⟨⟨t_sd, ht_sd, hv_t, hw_t⟩, ⟨F_b1, hFb1, hw_Fb1⟩⟩
              rw [hStar_v] at hw_inter
              obtain ⟨F_sd, hFsd, hv_Fsd, hw_Fsd⟩ := hw_inter
              refine ⟨F_sd.image g, hBdryLift F_sd v hFsd (Finset.mem_sdiff.mpr ⟨hv_Fsd, hx⟩),
                hu_eq ▸ Finset.mem_image_of_mem g hv_Fsd, ?_⟩
              rw [← hLg_z]
              exact ((hSectionSimplex g hpg F_sd).2 w hw_Fsd).1
          · exact hClosedStarRhsSub M₀ u z

  
  
  
  
  have hSplit_carr : π_split '' M_split.carrier = K_sd.carrier := by
    change π_split '' M₀.carrier = K_sd.carrier
    ext w
    constructor
    · rintro ⟨z, ⟨t', ht'_mem, hz⟩, rfl⟩
      obtain ⟨t_sd, ht_sd, rfl⟩ := List.mem_map.mp ht'_mem
      rcases hSplitTetCases_any t_sd with hEq | hEq <;> rw [hEq, hMapTetFinset] at hz
      · exact ⟨t_sd, ht_sd, ((hSectionSimplex emb_neg hProj_neg _).1 z hz).1⟩
      · exact ⟨t_sd, ht_sd, ((hSectionSimplex emb_pos hProj_pos _).1 z hz).1⟩
    · rintro ⟨t_sd, ht_sd, hw⟩
      rcases hSplitTetCases_any t_sd with hEq | hEq
      · obtain ⟨hz, hpi⟩ := (hSectionSimplex emb_neg hProj_neg (zhTetFinset t_sd)).2 w hw
        exact ⟨L_g emb_neg w,
          ⟨fc1s1SplitTet K_sd X₀_sd σ_sd t_sd, List.mem_map_of_mem ht_sd,
            by rwa [hEq, hMapTetFinset]⟩, hpi⟩
      · obtain ⟨hz, hpi⟩ := (hSectionSimplex emb_pos hProj_pos (zhTetFinset t_sd)).2 w hw
        exact ⟨L_g emb_pos w,
          ⟨fc1s1SplitTet K_sd X₀_sd σ_sd t_sd, List.mem_map_of_mem ht_sd,
            by rwa [hEq, hMapTetFinset]⟩, hpi⟩

  
  have hSplit_Sneg : π_split '' S_neg_all = S_sd_all := by
    ext w
    constructor
    · rintro ⟨z, ⟨f', hf'_mem, hz⟩, rfl⟩
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'_mem
      exact ⟨f, hf, ((hSectionSimplex emb_neg hProj_neg f).1 z hz).1⟩
    · rintro ⟨f, hf, hw⟩
      obtain ⟨hz, hpi⟩ := (hSectionSimplex emb_neg hProj_neg f).2 w hw
      exact ⟨L_g emb_neg w, ⟨f.image emb_neg, List.mem_map_of_mem hf, hz⟩, hpi⟩

  have hSplit_Spos : π_split '' S_pos_all = S_sd_all := by
    ext w
    constructor
    · rintro ⟨z, ⟨f', hf'_mem, hz⟩, rfl⟩
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'_mem
      exact ⟨f, hf, ((hSectionSimplex emb_pos hProj_pos f).1 z hz).1⟩
    · rintro ⟨f, hf, hw⟩
      obtain ⟨hz, hpi⟩ := (hSectionSimplex emb_pos hProj_pos f).2 w hw
      exact ⟨L_g emb_pos w, ⟨f.image emb_pos, List.mem_map_of_mem hf, hz⟩, hpi⟩

  
  have hInj_Sneg : Set.InjOn π_split S_neg_all := by
    rintro z₁ ⟨f₁', hf₁', hz₁⟩ z₂ ⟨f₂', hf₂', hz₂⟩ hpi_eq
    obtain ⟨f₁, _, rfl⟩ := List.mem_map.mp hf₁'
    obtain ⟨f₂, _, rfl⟩ := List.mem_map.mp hf₂'
    have h1 := ((hSectionSimplex emb_neg hProj_neg f₁).1 z₁ hz₁).2.1
    have h2 := ((hSectionSimplex emb_neg hProj_neg f₂).1 z₂ hz₂).2.1
    rw [← h1, ← h2, hpi_eq]

  have hInj_Spos : Set.InjOn π_split S_pos_all := by
    rintro z₁ ⟨f₁', hf₁', hz₁⟩ z₂ ⟨f₂', hf₂', hz₂⟩ hpi_eq
    obtain ⟨f₁, _, rfl⟩ := List.mem_map.mp hf₁'
    obtain ⟨f₂, _, rfl⟩ := List.mem_map.mp hf₂'
    have h1 := ((hSectionSimplex emb_pos hProj_pos f₁).1 z₁ hz₁).2.1
    have h2 := ((hSectionSimplex emb_pos hProj_pos f₂).1 z₂ hz₂).2.1
    rw [← h1, ← h2, hpi_eq]

  
  have hImgInterEq : ∀ (g : Fin K_sd.n → Fin (K_sd.n + X₀_sd.card)),
      Function.Injective g →
      ∀ (s : Finset (Fin K_sd.n)),
        s.image g ∩ X₀_sd.image g = (s ∩ X₀_sd).image g := by
    intro g hgi s
    ext u
    simp only [Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
      exact ⟨a, ⟨ha, hgi hab ▸ hb⟩, rfl⟩
    · rintro ⟨a, ⟨ha, haX⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, ⟨a, haX, rfl⟩⟩

  have hTet_split : ∀ t' ∈ M_split.tets, ∃ t_sd ∈ K_sd.tets,
      π_split '' zhSimplexCarrier M_split.n (zhTetFinset t') =
        zhSimplexCarrier K_sd.n (zhTetFinset t_sd) ∧
      (zhTetFinset t' ∩ X_neg = ∅ ∨
       zhTetFinset t' ∩ X_neg = (zhTetFinset t_sd ∩ X₀_sd).image emb_neg) ∧
      (zhTetFinset t' ∩ X_pos = ∅ ∨
       zhTetFinset t' ∩ X_pos = (zhTetFinset t_sd ∩ X₀_sd).image emb_pos) := by
    dsimp only [M_split, fc1s1BuildSplitMan]
    intro t' ht'
    obtain ⟨t_sd, ht_sd, rfl⟩ := List.mem_map.mp ht'
    refine ⟨t_sd, ht_sd, ?_⟩
    rcases hSplitTetCases_any t_sd with hEq | hEq <;> rw [hEq, hMapTetFinset]
    · exact ⟨hPiSimpImg emb_neg hProj_neg _,
        Or.inr (hImgInterEq emb_neg hInj_neg _),
        Or.inl (hImgNeg_disj_Xpos _)⟩
    · exact ⟨hPiSimpImg emb_pos hProj_pos _,
        Or.inl (hImgPos_disj_Xneg _),
        Or.inr (hImgInterEq emb_pos hInj_pos _)⟩

  
  have hOffSurfWit : ∀ (s : Finset (Fin K_sd.n))
      (t_sd : Fin K_sd.n × Fin K_sd.n × Fin K_sd.n × Fin K_sd.n) (w : Fin K_sd.n → ℝ),
      t_sd ∈ K_sd.tets → s ⊆ zhTetFinset t_sd →
      w ∈ zhSimplexCarrier K_sd.n s → w ∉ S_sd_all →
      ∃ v_star ∈ s \ X₀_sd, 0 < w v_star := by
    intro s t_sd w ht_sd hs_t ⟨hw_nn, hw_sum, hw_supp⟩ hw_notS
    by_contra hNo
    have hZero_off : ∀ v ∈ s \ X₀_sd, ¬ (0 < w v) := fun v hv hp => hNo ⟨v, hv, hp⟩
    classical
    let S_pos := s.filter (fun q => 0 < w q)
    have hS_ne : S_pos.Nonempty := by
      by_contra hEmp
      rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      have hall0 : ∀ q : Fin K_sd.n, w q = 0 := by
        intro q
        by_cases hqs : q ∈ s
        · by_contra hne0
          have hp : 0 < w q := lt_of_le_of_ne (hw_nn q) (Ne.symm hne0)
          have hm : q ∈ S_pos := Finset.mem_filter.mpr ⟨hqs, hp⟩
          rw [hEmp] at hm
          exact Finset.notMem_empty q hm
        · exact hw_supp q hqs
      have h10 : (1 : ℝ) = 0 := by
        rw [← hw_sum]
        exact Finset.sum_eq_zero (fun q _ => hall0 q)
      norm_num at h10
    have hS_X0 : S_pos ⊆ X₀_sd := by
      intro q hq
      obtain ⟨hqs, hp⟩ := Finset.mem_filter.mp hq
      by_contra hq_notX
      exact hZero_off q (Finset.mem_sdiff.mpr ⟨hqs, hq_notX⟩) hp
    obtain ⟨F, hF, hS_F⟩ := hFullChain_sd S_pos hS_ne hS_X0
      ⟨t_sd, ht_sd, (Finset.filter_subset _ s).trans hs_t⟩
    refine hw_notS ⟨F, hF, hw_nn, hw_sum, fun q hq_notF => ?_⟩
    by_cases hqs : q ∈ s
    · have hnot_p : ¬ (0 < w q) := fun hp => hq_notF (hS_F (Finset.mem_filter.mpr ⟨hqs, hp⟩))
      linarith [hw_nn q]
    · exact hw_supp q hqs

  have hFiberSurfIff : ∀ z ∈ M_split.carrier,
      z ∈ S_neg_all ∪ S_pos_all ↔ π_split z ∈ S_sd_all := by
    change ∀ z ∈ M₀.carrier, z ∈ S_neg_all ∪ S_pos_all ↔ π_split z ∈ S_sd_all
    intro z ⟨t', ht'_mem, hz_t'⟩
    constructor
    · rintro (hz_n | hz_p)
      · rw [← hSplit_Sneg]; exact ⟨z, hz_n, rfl⟩
      · rw [← hSplit_Spos]; exact ⟨z, hz_p, rfl⟩
    · rintro ⟨F₁, hF₁, hw_F1⟩
      dsimp only [S_neg_all, S_pos_all, tris_neg, tris_pos, M_split, fc1s1BuildSplitMan]
      obtain ⟨t_sd, _, rfl⟩ := List.mem_map.mp ht'_mem
      rcases hSplitTetCases_any t_sd with hEq | hEq <;> rw [hEq, hMapTetFinset] at hz_t'
      · have hLg := ((hSectionSimplex emb_neg hProj_neg _).1 z hz_t').2.1
        refine Or.inl ⟨F₁.image emb_neg, List.mem_map_of_mem hF₁, ?_⟩
        rw [← hLg]
        exact ((hSectionSimplex emb_neg hProj_neg F₁).2 (π_split z) hw_F1).1
      · have hLg := ((hSectionSimplex emb_pos hProj_pos _).1 z hz_t').2.1
        refine Or.inr ⟨F₁.image emb_pos, List.mem_map_of_mem hF₁, ?_⟩
        rw [← hLg]
        exact ((hSectionSimplex emb_pos hProj_pos F₁).2 (π_split z) hw_F1).1

  have hPinOffSurf : ∀ z ∈ M_split.carrier, ∀ v_star : Fin K_sd.n,
      v_star ∉ X₀_sd → 0 < (π_split z) v_star →
      z = L_g (g_of v_star) (π_split z) := by
    change ∀ z ∈ M₀.carrier, ∀ v_star : Fin K_sd.n,
      v_star ∉ X₀_sd → 0 < (π_split z) v_star →
      z = L_g (g_of v_star) (π_split z)
    rintro z ⟨t', ht'_mem, hz_t'⟩ v_star hv_notX hv_pos
    obtain ⟨t_sd, ht_sd, rfl⟩ := List.mem_map.mp ht'_mem
    have hw_t : π_split z ∈ zhSimplexCarrier K_sd.n (zhTetFinset t_sd) := by
      rcases hSplitTetCases_any t_sd with hEq | hEq <;> rw [hEq, hMapTetFinset] at hz_t'
      · exact ((hSectionSimplex emb_neg hProj_neg _).1 z hz_t').1
      · exact ((hSectionSimplex emb_pos hProj_pos _).1 z hz_t').1
    have hv_in_t : v_star ∈ zhTetFinset t_sd := by
      by_contra hnot; linarith [hw_t.2.2 v_star hnot]
    have hTet_eq := hSplitTetUnif t_sd ht_sd v_star (Finset.mem_sdiff.mpr ⟨hv_in_t, hv_notX⟩)
    rw [hTet_eq, hMapTetFinset] at hz_t'
    exact (((hSectionSimplex (g_of v_star) (hProj_gof v_star) _).1 z hz_t').2.1).symm

  
  have hImg_off : π_split '' (M_split.carrier \ (S_neg_all ∪ S_pos_all)) =
      K_sd.carrier \ S_sd_all := by
    ext w
    constructor
    · rintro ⟨z, ⟨hz_c, hz_not⟩, rfl⟩
      exact ⟨by rw [← hSplit_carr]; exact ⟨z, hz_c, rfl⟩,
        fun hw_S => hz_not ((hFiberSurfIff z hz_c).mpr hw_S)⟩
    · rintro ⟨hw_c, hw_notS⟩
      rw [← hSplit_carr] at hw_c
      obtain ⟨z, hz_c, rfl⟩ := hw_c
      exact ⟨z, ⟨hz_c, fun hz_S => hw_notS ((hFiberSurfIff z hz_c).mp hz_S)⟩, rfl⟩

  
  have hInj_off : Set.InjOn π_split (M_split.carrier \ (S_neg_all ∪ S_pos_all)) := by
    change Set.InjOn π_split (M₀.carrier \ (S_neg_all ∪ S_pos_all))
    rintro z₁ ⟨hz₁_c, hz₁_not⟩ z₂ ⟨hz₂_c, _⟩ hpi_eq
    have hw_notS : π_split z₁ ∉ S_sd_all :=
      fun hw_S => hz₁_not ((hFiberSurfIff z₁ hz₁_c).mpr hw_S)
    have hw_c : π_split z₁ ∈ K_sd.carrier := by rw [← hSplit_carr]; exact ⟨z₁, hz₁_c, rfl⟩
    obtain ⟨t_sd, ht_sd, hw_t⟩ := hw_c
    obtain ⟨v_star, hv_sdiff, hv_pos⟩ :=
      hOffSurfWit (zhTetFinset t_sd) t_sd (π_split z₁) ht_sd Finset.Subset.rfl hw_t hw_notS
    have hv_notX := (Finset.mem_sdiff.mp hv_sdiff).2
    have h1 := hPinOffSurf z₁ hz₁_c v_star hv_notX hv_pos
    have h2 := hPinOffSurf z₂ hz₂_c v_star hv_notX (hpi_eq ▸ hv_pos)
    rw [h1, h2, hpi_eq]

  
  have hBdry_carr_iff : ∀ z ∈ M_split.carrier,
      z ∈ M_split.bdryCarrier ↔ π_split z ∈ K_sd.bdryCarrier ∪ S_sd_all := by
    change ∀ z ∈ M₀.carrier, z ∈ M₀.bdryCarrier ↔ π_split z ∈ K_sd.bdryCarrier ∪ S_sd_all
    intro z hz_c
    constructor
    · rintro ⟨f', hf', hz_f'⟩
      rcases hBdry_onlyif f' hf' with htn | htp | ⟨f_b, hfb, hImg_or⟩
      · refine Or.inr ?_
        rw [← hSplit_Sneg]; exact ⟨z, ⟨f', htn, hz_f'⟩, rfl⟩
      · refine Or.inr ?_
        rw [← hSplit_Spos]; exact ⟨z, ⟨f', htp, hz_f'⟩, rfl⟩
      · refine Or.inl ⟨f_b, hfb, ?_⟩
        rcases hImg_or with rfl | rfl
        · exact ((hSectionSimplex emb_neg hProj_neg f_b).1 z hz_f').1
        · exact ((hSectionSimplex emb_pos hProj_pos f_b).1 z hz_f').1
    · intro hpi_or
      by_cases hw_S : π_split z ∈ S_sd_all
      · rcases (hFiberSurfIff z hz_c).mpr hw_S with ⟨f', htn, hz_f'⟩ | ⟨f', htp, hz_f'⟩
        · exact ⟨f', hBdry_if f' (Or.inl htn), hz_f'⟩
        · exact ⟨f', hBdry_if f' (Or.inr htp), hz_f'⟩
      · rcases hpi_or with ⟨f_b, hfb, hw_fb⟩ | hw_inS
        · obtain ⟨_, t_b, ht_b, hfb_t⟩ := hBdryHasTet_Ksd f_b hfb
          obtain ⟨v_star, hv_sdiff, hv_pos⟩ :=
            hOffSurfWit f_b t_b (π_split z) ht_b hfb_t hw_fb hw_S
          have hPin := hPinOffSurf z hz_c v_star (Finset.mem_sdiff.mp hv_sdiff).2 hv_pos
          refine ⟨f_b.image (g_of v_star), hBdryLift f_b v_star hfb hv_sdiff, ?_⟩
          rw [hPin]
          exact ((hSectionSimplex (g_of v_star) (hProj_gof v_star) f_b).2 (π_split z) hw_fb).1
        · exact False.elim (hw_S hw_inS)

  
  have hBdrySubCarr_Msplit : M_split.bdryCarrier ⊆ M_split.carrier := by
    rintro z ⟨f', hf', hz_f'⟩
    have hpos : 0 < (M_split.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length := by
      have := hf'.2; omega
    obtain ⟨t', ht'_filt⟩ := List.length_pos_iff_exists_mem.mp hpos
    obtain ⟨ht'_mem, hdec⟩ := List.mem_filter.mp ht'_filt
    have hf'_t : f' ⊆ zhTetFinset t' := of_decide_eq_true hdec
    exact ⟨t', ht'_mem, hz_f'.1, hz_f'.2.1,
      fun u hu => hz_f'.2.2 u (fun huf => hu (hf'_t huf))⟩

  have hSplit_bdry : π_split '' M_split.bdryCarrier = K_sd.bdryCarrier ∪ S_sd_all := by
    ext w
    constructor
    · rintro ⟨z, hz_b, rfl⟩
      exact (hBdry_carr_iff z (hBdrySubCarr_Msplit hz_b)).mp hz_b
    · rintro (⟨f_b, hfb, hw_fb⟩ | hw_S)
      · obtain ⟨v₀, hv₀⟩ := Finset.sdiff_nonempty.mpr (hBdryNotSubX0_sd f_b hfb)
        obtain ⟨hz, hpi⟩ :=
          (hSectionSimplex (g_of v₀) (hProj_gof v₀) f_b).2 w hw_fb
        exact ⟨L_g (g_of v₀) w, ⟨f_b.image (g_of v₀), hBdryLift f_b v₀ hfb hv₀, hz⟩, hpi⟩
      · rw [← hSplit_Sneg] at hw_S
        obtain ⟨z, ⟨f', htn, hz_f'⟩, rfl⟩ := hw_S
        exact ⟨z, ⟨f', hBdry_if f' (Or.inl htn), hz_f'⟩, rfl⟩

  
  have hSign_pin : ∀ z ∈ M_split.carrier, π_split z ∉ S_sd_all → ∀ x ∈ X₀_sd,
      (0 < z (emb_neg x) →
        ∀ t_sd ∈ K_sd.tets, π_split z ∈ zhSimplexCarrier K_sd.n (zhTetFinset t_sd) →
          ∀ u ∈ zhTetFinset t_sd \ X₀_sd, σ_sd u = -1) ∧
      (0 < z (emb_pos x) →
        ∀ t_sd ∈ K_sd.tets, π_split z ∈ zhSimplexCarrier K_sd.n (zhTetFinset t_sd) →
          ∀ u ∈ zhTetFinset t_sd \ X₀_sd, σ_sd u = 1) := by
    change ∀ z ∈ M₀.carrier, π_split z ∉ S_sd_all → ∀ x ∈ X₀_sd,
      (0 < z (emb_neg x) →
        ∀ t_sd ∈ K_sd.tets, π_split z ∈ zhSimplexCarrier K_sd.n (zhTetFinset t_sd) →
          ∀ u ∈ zhTetFinset t_sd \ X₀_sd, σ_sd u = -1) ∧
      (0 < z (emb_pos x) →
        ∀ t_sd ∈ K_sd.tets, π_split z ∈ zhSimplexCarrier K_sd.n (zhTetFinset t_sd) →
          ∀ u ∈ zhTetFinset t_sd \ X₀_sd, σ_sd u = 1)
    intro z hz_c hw_notS x hx
    have hz_nn : ∀ u : Fin (K_sd.n + X₀_sd.card), 0 ≤ z u := by
      rcases hz_c with ⟨_, _, hnn, _, _⟩; exact hnn
    constructor
    · intro hpos_neg t_sd ht_sd hw_t u hu
      obtain ⟨v_star, hv_sdiff, hv_pos⟩ :=
        hOffSurfWit (zhTetFinset t_sd) t_sd (π_split z) ht_sd Finset.Subset.rfl hw_t hw_notS
      have hPin := hPinOffSurf z hz_c v_star (Finset.mem_sdiff.mp hv_sdiff).2 hv_pos
      have hwx_pos : 0 < (π_split z) x := by
        rw [hPiSplit_coord z x, if_pos hx]
        linarith [hz_nn (emb_pos x)]
      have hx_t : x ∈ zhTetFinset t_sd := by
        by_contra hnot; linarith [hw_t.2.2 x hnot]
      have hne_t : (zhTetFinset t_sd ∩ X₀_sd).Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hx_t, hx⟩⟩
      have hσ_vstar_ne1 : σ_sd v_star ≠ 1 := by
        intro hσ1
        have hg_eq : g_of v_star = emb_pos := if_pos hσ1
        rw [hg_eq] at hPin
        have hz0 : z (emb_neg x) = 0 := by
          rw [hPin]
          refine hLg_apply_notMem emb_pos Finset.univ (π_split z)
            (fun i hi => False.elim (hi (Finset.mem_univ i))) (emb_neg x) (fun hm => ?_)
          obtain ⟨q, _, heq⟩ := Finset.mem_image.mp hm
          have hqx : q = x := by
            have hp := congrArg proj heq
            rwa [hProj_pos, hProj_neg] at hp
          subst hqx
          exact hEmbNe q hx q heq.symm
        linarith
      rcases hTetSign_sd t_sd ht_sd hne_t with hNeg | hPos
      · exact hNeg u hu
      · exact False.elim (hσ_vstar_ne1 (hPos v_star hv_sdiff))
    · intro hpos_pos t_sd ht_sd hw_t u hu
      obtain ⟨v_star, hv_sdiff, hv_pos⟩ :=
        hOffSurfWit (zhTetFinset t_sd) t_sd (π_split z) ht_sd Finset.Subset.rfl hw_t hw_notS
      have hPin := hPinOffSurf z hz_c v_star (Finset.mem_sdiff.mp hv_sdiff).2 hv_pos
      have hwx_pos : 0 < (π_split z) x := by
        rw [hPiSplit_coord z x, if_pos hx]
        linarith [hz_nn (emb_neg x)]
      have hx_t : x ∈ zhTetFinset t_sd := by
        by_contra hnot; linarith [hw_t.2.2 x hnot]
      have hne_t : (zhTetFinset t_sd ∩ X₀_sd).Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hx_t, hx⟩⟩
      have hσ_vstar_eq1 : σ_sd v_star = 1 := by
        by_contra hσ_ne1
        have hg_eq : g_of v_star = emb_neg := if_neg hσ_ne1
        rw [hg_eq] at hPin
        have hz0 : z (emb_pos x) = 0 := by
          rw [hPin]
          refine hLg_apply_notMem emb_neg Finset.univ (π_split z)
            (fun i hi => False.elim (hi (Finset.mem_univ i))) (emb_pos x) (fun hm => ?_)
          obtain ⟨q, _, heq⟩ := Finset.mem_image.mp hm
          exact hEmbNe x hx q heq
        linarith
      rcases hTetSign_sd t_sd ht_sd hne_t with hNeg | hPos
      · have := hNeg v_star hv_sdiff; omega
      · exact hPos u hu

  
  
  
  exact ⟨hImp_Msplit, hTrisSd_iff, hSurfVerts_sd, hBdryVert_sd, hBdryEdge_sd,
    hAlphaSafe, hTetParent_sd, hNoSub_sd, hEdgeFull_sd, hTriFull_sd,
    hSurf2Side_sd, hMu_sd, hCompFwd_sd, hCompBwd_sd, ⟨hhK_X0sd, hhK_tetsd⟩,
    hInj_neg, hInj_pos, hDisj_X, hPi_single, hMu_split,
    hSplit_carr, hSplit_bdry, hSplit_Sneg, hSplit_Spos, hInj_Sneg,
    hInj_Spos, hInj_off, hImg_off, hTet_split, hBdry_if,
    hBdry_onlyif, hBdry_carr_iff, hSign_pin⟩

