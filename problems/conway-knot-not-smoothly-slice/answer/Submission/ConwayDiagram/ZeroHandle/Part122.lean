import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part05

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2ad_box_trap_and_sliver_safe_patch_carriers : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    FC1SPSquarePatchToolkit →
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
      surf2Carrier K'.n tris_rem ⊆ K'.carrier ∧
      surf2Carrier K'.n tris_A_left ⊆ K'.carrier ∧
      surf2Carrier K'.n tris_A_right ⊆ K'.carrier ∧
      surf2Carrier K'.n tris_D_neg ⊆ K'.carrier ∧
      surf2Carrier K'.n tris_D_pos ⊆ K'.carrier ∧
      ι_ref '' surf2Carrier K'.n tris_rem = S_Cstar \ A_open ∧
      ι_ref '' surf2Carrier K'.n tris_A_left = E_box₁ '' A_left ∧
      ι_ref '' surf2Carrier K'.n tris_A_right = E_box₁ '' A_right ∧
      ι_ref '' surf2Carrier K'.n tris_D_neg = D_neg ∧
      ι_ref '' surf2Carrier K'.n tris_D_pos = D_pos ∧
      (∀ f' ∈ tris_rem, f' ∈ fc1SurfTris K' X₀') ∧
      List.Perm tris_pre (tris_rem ++ (tris_A_left ++ tris_A_right)) ∧
      List.Perm tris_post_active (tris_rem ++ (tris_D_neg ++ tris_D_pos)) ∧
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
           (∀ w ∈ zhSimplexCarrier K'.n s', 0 ≤ Q_s w 0 + Q_s w 1))) :=
by
  classical
  intro hArr hTk
    W₁₁ t₀ X₁ r₂ r₃ c₁ K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1 X₀₁ C_star₁ ψ_K₁
    σ_attach α_mid δ_surg E_box₁ u_box cells_E₁ t_of_cell₁ M_grid ℒ K' ι_K'
    T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' ι_ref C_star_ref bystanders
    S_all S_Cstar A_open A_left A_right D_neg D_pos X₀_ref X₀'
    tris_pre tris_rem tris_A_left tris_A_right tris_D_neg tris_D_pos tris_post_active
    hMan₁ hV₁ hNoTet₁ hEdges₁ hBdry₁ hNotBdry₁ hMult₁
    hIso hRef hV' hBdry' hMult' hCore
    hCstar_mem hBys_eq hPreVerts hImg_pre hSat_pre hBys_props
  let V_shell : Finset (Fin K₁.n) := Finset.univ.image v_r2_1 ∪ Finset.univ.image v_r3_1
  let T_free : List (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) :=
    K₁.tets.filter (fun t => decide (Disjoint (zhTetFinset t) V_shell))
  have hCard4₁ : ∀ t ∈ K₁.tets, (zhTetFinset t).card = 4 := hMan₁.2.2.1
  have hShellDisj : ∀ t ∈ K₁.tets, (zhTetFinset t ∩ V_shell).Nonempty →
      Disjoint (zhSimplexCarrier K₁.n (zhTetFinset t)) (E_box₁ '' closedCube3 1) :=
    fun t ht hne => (hIso.2.1 t ht hne).2
  rcases hIso.2.2.1 with ⟨_, _, _, _, _, _, _, hContE, hInjE, hSubE_bdry, _, _,
    hObox_ex, hE_Sall, hE_SCstar, _, _⟩
  have hSubE : E_box₁ '' closedCube3 1 ⊆ K₁.carrier := fun _ hz => (hSubE_bdry hz).1
  clear hSubE_bdry
  have hPartE : IsPolyCellPartition (closedCube3 1) cells_E₁ := hIso.2.2.2.1
  have hCellsE : ∀ H ∈ cells_E₁,
      t_of_cell₁ H ∈ K₁.tets ∧
      E_box₁ '' polyCellSet H ⊆ zhSimplexCarrier K₁.n (zhTetFinset (t_of_cell₁ H)) ∧
      ∃ A_H : R3 →ᵃ[ℝ] (Fin K₁.n → ℝ), Set.EqOn E_box₁ A_H (polyCellSet H) :=
    fun H hH => ⟨(hIso.2.2.2.2.1 H hH).1, (hIso.2.2.2.2.1 H hH).2.2.1, (hIso.2.2.2.2.1 H hH).2.2.2⟩
  rcases hRef with ⟨hMan', _, _, _, _, hFuncs, _, hInj_ref, hImgCar,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, hGridEmb, hTetDichot, _⟩
  have hCard4' : ∀ t' ∈ K'.tets, (zhTetFinset t').card = 4 := hMan'.2.2.1
  have hGridFree : ∀ t ∈ T_free, HasCubeGridPlanes (zhRefTetPlanes M_grid ℒ t) 2 (2 * M_grid) :=
    fun t ht => (hGridEmb t ht).1
  have hTetBranch : ∀ t' ∈ K'.tets,
      (∃ t ∈ T_free, ∃ emb_t : Fin (zhRefTetComb M_grid ℒ t).n → Fin K'.n,
        Function.Injective emb_t ∧
        (∀ v : Fin (zhRefTetComb M_grid ℒ t).n,
          ι_ref (Pi.single (emb_t v) 1) =
            zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos v)) ∧
        ∃ s_loc ∈ (zhRefTetComb M_grid ℒ t).tets, t' = zhRefMapTet4 emb_t s_loc) ∨
      (∃ t ∈ K₁.tets, (zhTetFinset t ∩ V_shell).Nonempty ∧
        ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆ zhSimplexCarrier K₁.n (zhTetFinset t)) :=
    fun t' ht' => (hTetDichot t' ht').imp (fun h => h.2) id
  clear hMan₁ hV₁ hNoTet₁ hEdges₁ hBdry₁ hNotBdry₁ hMult₁ hIso hMan' hGridEmb hTetDichot
    hV' hBdry' hMult' hPreVerts hSat_pre

  
  have hQ_box : ∀ s' : Finset (Fin K'.n), s'.Nonempty →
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
         (∀ w ∈ zhSimplexCarrier K'.n s', 0 ≤ Q_s w 0 + Q_s w 1)) := by
    clear hTk hE_Sall hE_SCstar hInj_ref hCore hCstar_mem hBys_eq hImg_pre hBys_props
    have h_closed_cover : ∀ {X : Type} [PseudoMetricSpace X] {α : Type}
        (L : List α) (Z : α → Set X) (V : Set X),
        IsOpen V → V.Nonempty → (∀ a ∈ L, IsClosed (Z a)) →
        (∀ y ∈ V, ∃ a ∈ L, y ∈ Z a) →
        ∃ a₀ ∈ L, ∃ y₀ ∈ V, ∃ r : ℝ, 0 < r ∧ Metric.ball y₀ r ⊆ V ∩ Z a₀ := by
      intro X _ α L Z V hV_open hV_ne hZ_cl hcov
      induction L generalizing V with
      | nil =>
        rcases hV_ne with ⟨y, hy⟩
        rcases hcov y hy with ⟨a, ha, _⟩
        cases ha
      | cons a L' ih =>
        by_cases hsub : ∀ y ∈ V, y ∈ Z a
        · rcases hV_ne with ⟨y₀, hy₀⟩
          rcases Metric.isOpen_iff.mp hV_open y₀ hy₀ with ⟨r, hr, hball⟩
          exact ⟨a, List.mem_cons_self, y₀, hy₀, r, hr, fun z hz => ⟨hball hz, hsub z (hball hz)⟩⟩
        · push_neg at hsub
          rcases hsub with ⟨y₁, hy₁_V, hy₁_nZ⟩
          have hZa_cl : IsClosed (Z a) := hZ_cl a List.mem_cons_self
          have hV'_open : IsOpen (V \ Z a) := hV_open.sdiff hZa_cl
          have hV'_ne : (V \ Z a).Nonempty := ⟨y₁, hy₁_V, hy₁_nZ⟩
          have hZ'_cl : ∀ b ∈ L', IsClosed (Z b) := fun b hb => hZ_cl b (List.mem_cons_of_mem a hb)
          have hcov' : ∀ y ∈ V \ Z a, ∃ b ∈ L', y ∈ Z b := by
            intro y hy
            rcases hcov y hy.1 with ⟨b, hb_cons, hy_Zb⟩
            rcases List.mem_cons.mp hb_cons with rfl | hb_L'
            · exact False.elim (hy.2 hy_Zb)
            · exact ⟨b, hb_L', hy_Zb⟩
          rcases ih (V \ Z a) hV'_open hV'_ne hZ'_cl hcov' with ⟨a₀, ha₀, y₀, hy₀, r, hr, hball⟩
          exact ⟨a₀, List.mem_cons_of_mem a ha₀, y₀, hy₀.1, r, hr,
            fun z hz => ⟨(hball hz).1.1, (hball hz).2⟩⟩
    have hmk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun x y z => by simp [BraidClosure.mkR3]
    have hmk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun x y z => by simp [BraidClosure.mkR3]
    have hmk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun x y z => by simp [BraidClosure.mkR3]
    have h_inner_mk : ∀ (a b c : ℝ) (u : R3),
        inner ℝ (BraidClosure.mkR3 a b c) u = a * u 0 + b * u 1 + c * u 2 := by
      intro a b c u
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [BraidClosure.mkR3]
      ring
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hCont_inner : ∀ p : R3, Continuous (fun x : R3 => inner ℝ p x) := by
      intro p
      have hEq : (fun x : R3 => inner ℝ p x) =
          fun x : R3 => p 0 * x 0 + p 1 * x 1 + p 2 * x 2 := by
        funext x
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp only [RCLike.inner_apply, conj_trivial]
        ring
      rw [hEq]
      exact (((continuous_const.mul (hCont_coord 0)).add
        (continuous_const.mul (hCont_coord 1))).add
        (continuous_const.mul (hCont_coord 2)))
    have hPolyClosed : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
      intro H
      induction H with
      | nil =>
        have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
        rw [hEq]; exact isClosed_univ
      | cons p H' ih =>
        have hEq : polyCellSet (p :: H') = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet H' := by
          ext x; simp [polyCellSet]
        rw [hEq]
        exact (isClosed_le (hCont_inner p.1) continuous_const).inter ih
    have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
      intro B
      have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by
        ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    have hCompactCube : ∀ B : ℝ, IsCompact (closedCube3 B) := by
      intro B
      let M : ℝ := max B 0
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M)) (hClosedCube B) ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hM0 : 0 ≤ M := le_max_right B 0
      have hBM : B ≤ M := le_max_left B 0
      have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ M ^ 2 := by
        intro i
        have hi : |x i| ≤ M := le_trans (hx i) hBM
        have h0 : 0 ≤ |x i| := abs_nonneg _
        nlinarith
      have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
      rw [Fin.sum_univ_three] at hnorm_sq
      have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
      have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
      have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
      have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
      have hnn := norm_nonneg x
      nlinarith
    have hAffApply : ∀ {D E : Type} [AddCommGroup D] [Module ℝ D] [AddCommGroup E] [Module ℝ E]
        (F : D →ᵃ[ℝ] E) (x : D), F x = F.linear x + F 0 := by
      intro D E _ _ _ _ F x
      simpa [vadd_eq_add] using F.map_vadd 0 x
    have hAffUnivSum : ∀ {n : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]
        (F : (Fin n → ℝ) →ᵃ[ℝ] E) (w : Fin n → ℝ),
        (∑ i : Fin n, w i = 1) → F w = ∑ i : Fin n, w i • F (Pi.single i 1) := by
      intro n E _ _ F w hsum
      have hw_eq : w = ∑ i : Fin n, w i • Pi.single i (1 : ℝ) := by
        ext j
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hLin : F.linear w = ∑ i : Fin n, w i • F.linear (Pi.single i 1) := by
        conv_lhs => rw [hw_eq]
        rw [map_sum]
        exact Finset.sum_congr rfl (fun i _ => LinearMap.map_smul _ _ _)
      have h0 : F 0 = ∑ i : Fin n, w i • F 0 := by
        rw [← Finset.sum_smul, hsum, one_smul]
      rw [hAffApply F w, hLin, h0, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hAffApply F (Pi.single i 1), smul_add]
    have hStdTetEq : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) (u : R3),
        zhStdTetEmbed n t u =
          (1 - u 0 - u 1 - u 2) • Pi.single t.1 (1 : ℝ) +
          u 0 • Pi.single t.2.1 (1 : ℝ) +
          u 1 • Pi.single t.2.2.1 (1 : ℝ) +
          u 2 • Pi.single t.2.2.2 (1 : ℝ) :=
      fun t u => by simp [zhStdTetEmbed, zhTetBaryComb]
    have hTetRetract : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n),
        (zhTetFinset t).card = 4 →
        ∀ w ∈ zhSimplexCarrier n (zhTetFinset t),
          BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2) ∈ stdTetSet3 ∧
          zhStdTetEmbed n t (BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)) = w := by
      intro n t hcard4 w hw
      have hcard3 : ∀ x y z : Fin n, ({x, y, z} : Finset (Fin n)).card ≤ 3 := by
        intro x y z
        exact le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
      have h12 : t.1 ≠ t.2.1 := by
        intro heq
        have hsub : zhTetFinset t ⊆ {t.2.1, t.2.2.1, t.2.2.2} := by
          intro x hx; simp [zhTetFinset, heq] at hx ⊢; exact hx
        have hle := le_trans (Finset.card_le_card hsub) (hcard3 _ _ _)
        omega
      have h13 : t.1 ≠ t.2.2.1 := by
        intro heq
        have hsub : zhTetFinset t ⊆ {t.2.1, t.2.2.1, t.2.2.2} := by
          intro x hx; simp [zhTetFinset, heq] at hx ⊢; exact hx
        have hle := le_trans (Finset.card_le_card hsub) (hcard3 _ _ _)
        omega
      have h14 : t.1 ≠ t.2.2.2 := by
        intro heq
        have hsub : zhTetFinset t ⊆ {t.2.1, t.2.2.1, t.2.2.2} := by
          intro x hx; simp [zhTetFinset, heq] at hx ⊢; exact hx
        have hle := le_trans (Finset.card_le_card hsub) (hcard3 _ _ _)
        omega
      have h23 : t.2.1 ≠ t.2.2.1 := by
        intro heq
        have hsub : zhTetFinset t ⊆ {t.1, t.2.2.1, t.2.2.2} := by
          intro x hx; simp [zhTetFinset, heq] at hx ⊢; exact hx
        have hle := le_trans (Finset.card_le_card hsub) (hcard3 _ _ _)
        omega
      have h24 : t.2.1 ≠ t.2.2.2 := by
        intro heq
        have hsub : zhTetFinset t ⊆ {t.1, t.2.2.1, t.2.2.2} := by
          intro x hx; simp [zhTetFinset, heq] at hx ⊢; exact hx
        have hle := le_trans (Finset.card_le_card hsub) (hcard3 _ _ _)
        omega
      have h34 : t.2.2.1 ≠ t.2.2.2 := by
        intro heq
        have hsub : zhTetFinset t ⊆ {t.1, t.2.1, t.2.2.2} := by
          intro x hx; simp [zhTetFinset, heq] at hx ⊢; exact hx
        have hle := le_trans (Finset.card_le_card hsub) (hcard3 _ _ _)
        omega
      have hsum4 : w t.1 + w t.2.1 + w t.2.2.1 + w t.2.2.2 = 1 := by
        have hsum_tet : ∑ i ∈ zhTetFinset t, w i = 1 := by
          rw [← hw.2.1]
          exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)
        have hm1 : t.1 ∉ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin n)) := by
          simp [h12, h13, h14]
        have hm2 : t.2.1 ∉ ({t.2.2.1, t.2.2.2} : Finset (Fin n)) := by
          simp [h23, h24]
        have hm3 : t.2.2.1 ∉ ({t.2.2.2} : Finset (Fin n)) := by
          simp [h34]
        dsimp only [zhTetFinset] at hsum_tet
        rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3,
          Finset.sum_singleton] at hsum_tet
        linarith
      refine ⟨?_, ?_⟩
      · simp only [stdTetSet3, Set.mem_ofPred_eq, hmk0, hmk1, hmk2]
        exact ⟨hw.1 t.2.1, hw.1 t.2.2.1, hw.1 t.2.2.2, by linarith [hw.1 t.1]⟩
      · rw [hStdTetEq]
        ext j
        simp only [hmk0, hmk1, hmk2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hj1 : j = t.1
        · subst hj1
          simp only [↓reduceIte, h12, h13, h14]
          linarith
        · by_cases hj2 : j = t.2.1
          · subst hj2
            simp only [hj1, ↓reduceIte, h23, h24]
            ring
          · by_cases hj3 : j = t.2.2.1
            · subst hj3
              simp only [hj1, hj2, ↓reduceIte, h34]
              ring
            · by_cases hj4 : j = t.2.2.2
              · subst hj4
                simp only [hj1, hj2, hj3, ↓reduceIte]
                ring
              · have hnot : j ∉ zhTetFinset t := by
                  simp [zhTetFinset, hj1, hj2, hj3, hj4]
                have hw0 := hw.2.2 j hnot
                simp [hj1, hj2, hj3, hj4, hw0]
    let coords1D : List ℝ :=
      [-1, -(31 / 32), -(15 / 16), -(7 / 8), -(3 / 4), 0,
       3 / 4, 7 / 8, 15 / 16, 31 / 32, 1]
    let axisVecs : List R3 :=
      [BraidClosure.mkR3 1 0 0, BraidClosure.mkR3 0 1 0, BraidClosure.mkR3 0 0 1]
    let slicePlanes : List (R3 × ℝ) :=
      axisVecs.flatMap (fun v => coords1D.map (fun c => (v, c))) ++
        [(BraidClosure.mkR3 1 (-1) 0, 0), (BraidClosure.mkR3 1 1 0, 0)]
    have hCellSubCube : ∀ H ∈ cells_E₁, polyCellSet H ⊆ closedCube3 1 := by
      intro H hH q hq
      rw [hPartE.2.2]
      exact ⟨H, hH, hq⟩
    have hCellAct : ∀ H ∈ cells_E₁,
        let B_H := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
        (∃ A_star : R3 →ᵃ[ℝ] (Fin K₁.n → ℝ),
          Set.EqOn E_box₁ A_star (polyCellSet H) ∧
          ∀ q ∈ polyCellSet H, B_H (E_box₁ q) = q) ∧
        (∀ p ∈ H ++ slicePlanes,
          ∃ α ∈ ℒ, ∀ w : Fin K₁.n → ℝ, (∑ j : Fin K₁.n, w j = 1) →
            zhRefEvalLin α w = inner ℝ p.1 (B_H w) - p.2) := by
      intro H hH B_H
      rcases hCellsE H hH with ⟨htH_mem, hImgH_tet, A_H, hEq_AH⟩
      let t_H := t_of_cell₁ H
      let π_t : (Fin K₁.n → ℝ) →ₗ[ℝ] R3 :=
        { toFun := fun w => BraidClosure.mkR3 (w t_H.2.1) (w t_H.2.2.1) (w t_H.2.2.2)
          map_add' := fun x y => by ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.add_apply]
          map_smul' := fun r x => by ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul] }
      have hEx : ∃ A_H' : R3 →ᵃ[ℝ] (Fin K₁.n → ℝ),
          Set.EqOn E_box₁ A_H' (polyCellSet H) ∧ Function.Injective (π_t.comp A_H'.linear) := by
        refine ⟨A_H, hEq_AH, ?_⟩
        intro u₁ u₂ hu_eq
        rcases hPartE.1 H hH with ⟨q₀, hq₀_int⟩
        rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq₀_int) with ⟨r₀, hr₀_pos, hball_H⟩
        let v : R3 := u₁ - u₂
        have hv_ker : π_t (A_H.linear v) = 0 := by
          have hsub : (π_t.comp A_H.linear) u₁ - (π_t.comp A_H.linear) u₂ = 0 := sub_eq_zero.mpr hu_eq
          simpa only [LinearMap.comp_apply, ← map_sub] using hsub
        have hden_pos : 0 < 2 * (‖v‖ + 1) := by linarith [norm_nonneg v]
        let η : ℝ := r₀ / (2 * (‖v‖ + 1))
        have hη_pos : 0 < η := div_pos hr₀_pos hden_pos
        let q₁ : R3 := η • v + q₀
        have hq₀_H : q₀ ∈ polyCellSet H := hball_H (Metric.mem_ball_self hr₀_pos)
        have hq₁_H : q₁ ∈ polyCellSet H := by
          apply hball_H
          rw [Metric.mem_ball, dist_eq_norm]
          have hdiff : q₁ - q₀ = η • v := by dsimp only [q₁]; abel
          rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt hη_pos)]
          have hlt : ‖v‖ < 2 * (‖v‖ + 1) := by linarith [norm_nonneg v]
          calc (r₀ / (2 * (‖v‖ + 1))) * ‖v‖
              < (r₀ / (2 * (‖v‖ + 1))) * (2 * (‖v‖ + 1)) :=
                mul_lt_mul_of_pos_left hlt hη_pos
            _ = r₀ := div_mul_cancel₀ r₀ (ne_of_gt hden_pos)
        have hAH_q₁ : A_H q₁ = η • A_H.linear v + A_H q₀ := by
          simpa [q₁, vadd_eq_add, LinearMap.map_smul] using A_H.map_vadd q₀ (η • v)
        have hπ_eq : π_t (E_box₁ q₁) = π_t (E_box₁ q₀) := by
          rw [hEq_AH hq₁_H, hEq_AH hq₀_H, hAH_q₁, map_add, map_smul, hv_ker, smul_zero, zero_add]
        have hw₁_tet : E_box₁ q₁ ∈ zhSimplexCarrier K₁.n (zhTetFinset t_H) :=
          hImgH_tet ⟨q₁, hq₁_H, rfl⟩
        have hw₀_tet : E_box₁ q₀ ∈ zhSimplexCarrier K₁.n (zhTetFinset t_H) :=
          hImgH_tet ⟨q₀, hq₀_H, rfl⟩
        have hE_eq : E_box₁ q₁ = E_box₁ q₀ := by
          have hr1 := (hTetRetract t_H (hCard4₁ t_H htH_mem) (E_box₁ q₁) hw₁_tet).2
          have hr0 := (hTetRetract t_H (hCard4₁ t_H htH_mem) (E_box₁ q₀) hw₀_tet).2
          calc E_box₁ q₁ = zhStdTetEmbed K₁.n t_H (π_t (E_box₁ q₁)) := hr1.symm
            _ = zhStdTetEmbed K₁.n t_H (π_t (E_box₁ q₀)) := by rw [hπ_eq]
            _ = E_box₁ q₀ := hr0
        have hq_eq : q₁ = q₀ := hInjE (hCellSubCube H hH hq₁_H) (hCellSubCube H hH hq₀_H) hE_eq
        have hηv : η • v = 0 := by
          have : η • v + q₀ = 0 + q₀ := by simpa [q₁] using hq_eq
          exact add_right_cancel this
        rcases smul_eq_zero.mp hηv with hη0 | hv0
        · exfalso; linarith
        · exact sub_eq_zero.mp hv0
      refine ⟨?_, ?_⟩
      · let A_star := Classical.choose hEx
        have hSpec := Classical.choose_spec hEx
        let eL : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofInjectiveEndo (π_t.comp A_star.linear) hSpec.2
        refine ⟨A_star, hSpec.1, ?_⟩
        intro q hq
        have hBH_eq : B_H =
            (eL.symm.toLinearMap.toAffineMap +
              AffineMap.const ℝ R3 (- eL.symm (π_t (A_star 0)))).comp π_t.toAffineMap := by
          dsimp only [B_H, cut2adCellInvAff]
          exact dif_pos hEx
        rw [hBH_eq, hSpec.1 hq, hAffApply A_star q]
        change eL.symm (π_t (A_star.linear q + A_star 0)) + (- eL.symm (π_t (A_star 0))) = q
        rw [map_add, map_add]
        have heL_q : eL.symm (π_t (A_star.linear q)) = q := eL.symm_apply_apply q
        rw [heL_q]
        abel
      · intro p hp
        let α_p : Fin K₁.n → ℝ := fun j => inner ℝ p.1 (B_H (Pi.single j 1)) - p.2
        have hα_in : α_p ∈ ℒ := by
          apply hFuncs
          unfold cut2adHandleFuncs
          exact List.mem_flatMap.mpr ⟨H, hH, List.mem_map.mpr ⟨p, hp, rfl⟩⟩
        refine ⟨α_p, hα_in, ?_⟩
        intro w hw_sum
        dsimp only [zhRefEvalLin, α_p]
        rw [hAffUnivSum B_H w hw_sum, inner_sum]
        have hp2 : p.2 = ∑ j : Fin K₁.n, w j * p.2 := by
          rw [← Finset.sum_mul, hw_sum, one_mul]
        conv_rhs => rw [hp2]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [real_inner_smul_right]
        ring
    intro s' hs'_ne ⟨t', ht'_mem, hs'_sub⟩ ⟨z_hit, hz_s', hq_hit⟩
    rcases hz_s' with ⟨z₁, hz₁_s', rfl⟩
    rcases hq_hit with ⟨q₁, hq₁_34, hEq_z₁⟩
    have hSimpMono : ∀ {n : ℕ} {a b : Finset (Fin n)}, a ⊆ b →
        zhSimplexCarrier n a ⊆ zhSimplexCarrier n b :=
      fun hab _ hw => ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun ha => hi (hab ha))⟩
    have hz₁_t' : z₁ ∈ zhSimplexCarrier K'.n (zhTetFinset t') := hSimpMono hs'_sub hz₁_s'
    have hq₁_1 : q₁ ∈ closedCube3 1 := fun i => le_trans (hq₁_34 i) (by norm_num)
    have hFreeBranch : ∃ t ∈ T_free, ∃ emb_t : Fin (zhRefTetComb M_grid ℒ t).n → Fin K'.n,
        Function.Injective emb_t ∧
        (∀ v : Fin (zhRefTetComb M_grid ℒ t).n,
          ι_ref (Pi.single (emb_t v) 1) =
            zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos v)) ∧
        ∃ s_loc ∈ (zhRefTetComb M_grid ℒ t).tets, t' = zhRefMapTet4 emb_t s_loc := by
      rcases hTetBranch t' ht'_mem with hfree | ⟨t, ht_mem, ht_sh, ht_sub⟩
      · exact hfree
      · exfalso
        have h_in_tet : ι_ref z₁ ∈ zhSimplexCarrier K₁.n (zhTetFinset t) := ht_sub ⟨z₁, hz₁_t', rfl⟩
        have h_in_box : ι_ref z₁ ∈ E_box₁ '' closedCube3 1 := ⟨q₁, hq₁_1, hEq_z₁⟩
        exact Set.disjoint_left.mp (hShellDisj t ht_mem ht_sh) h_in_tet h_in_box
    rcases hFreeBranch with ⟨t, ht_free, emb_t, hInj_emb, hEmb_pos, s_loc, hs_loc_mem, rfl⟩
    let planes_t := zhRefTetPlanes M_grid ℒ t
    let ch_t := zhRefTetChambers M_grid ℒ t
    let K_loc := zhRefTetComb M_grid ℒ t
    have hCh_ne : ch_t.Nonempty := by
      have hmem_map : s_loc ∈ (arrFlags planes_t 2 ch_t).attach.toList.map _ := hs_loc_mem
      rcases List.mem_map.mp hmem_map with ⟨⟨F₀, hF₀⟩, _, _⟩
      exact ⟨F₀.2.2.2, ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF₀).2.2.2.2.1⟩
    have hCh_spec : ∀ τ ∈ ch_t, τ ∈ arrRealizable planes_t 2 ∧ arrRank planes_t τ = 3 := by
      intro τ hτ
      rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτ with ⟨hreal, hrank, _⟩
      exact ⟨hreal, hrank⟩
    have hArr_t := hArr planes_t 2 (2 * M_grid) (hGridFree t ht_free)
    have hComb_t := hArr_t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ch_t hCh_ne hCh_spec
    have hs_in_map : tetFinset s_loc ∈ K_loc.tets.map tetFinset :=
      List.mem_map.mpr ⟨s_loc, hs_loc_mem, rfl⟩
    rcases (hComb_t.2.2.2.2.2.2.2.2.2.2.2.2.1 (tetFinset s_loc)).mp hs_in_map with
      ⟨_, F, hF_flags, hImg_verts⟩
    let τ₃ : ArrSign planes_t.length := F.2.2.2
    have hF_prop : IsArrFlag4 planes_t 2 ch_t F := (Finset.mem_filter.mp hF_flags).2
    rcases hF_prop with ⟨hF0_r, hF1_r, hF2_r, hτ₃_ch, _, _, _, hτ₃_rk3, hle01, hle12, hle23⟩
    have hτ₃_real : τ₃ ∈ arrRealizable planes_t 2 := (hCh_spec τ₃ hτ₃_ch).1
    have hLe_trans := hArr_t.2.1
    have hLe_refl := hArr_t.1
    have hVert_in_face : ∀ v ∈ tetFinset s_loc, K_loc.pos v ∈ arrClosedFace planes_t 2 τ₃ := by
      intro v hv
      let σ_v := arrVertOf planes_t 2 ch_t v
      have hσ_mem : σ_v ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes_t.length)) := by
        rw [← hImg_verts]
        exact Finset.mem_image_of_mem _ hv
      have hσ_le : σ_v ∈ arrRealizable planes_t 2 ∧ arrSignLe σ_v τ₃ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hσ_mem
        rcases hσ_mem with hEq | hEq | hEq | hEq <;> rw [hEq]
        · exact ⟨hF0_r, hLe_trans _ _ _ hle01 (hLe_trans _ _ _ hle12 hle23)⟩
        · exact ⟨hF1_r, hLe_trans _ _ _ hle12 hle23⟩
        · exact ⟨hF2_r, hle23⟩
        · exact ⟨hτ₃_real, hLe_refl _⟩
      have hpos_eq : K_loc.pos v = arrBary planes_t 2 σ_v := (hComb_t.2.2.2.1 v).2
      have hbary_rel : arrBary planes_t 2 σ_v ∈ arrRelInt planes_t 2 σ_v :=
        (hArr_t.2.2.2.2.2.2.2.2.2.1 σ_v hσ_le.1).2.2.1
      rw [hpos_eq, hArr_t.2.2.2.2.1 τ₃ hτ₃_real _ hbary_rel.1, hbary_rel.2]
      exact hσ_le.2
    have hConv_τ₃ : Convex ℝ (arrClosedFace planes_t 2 τ₃) :=
      (hArr_t.2.2.2.2.2.2.1 τ₃ hτ₃_real).2.2.1
    have hNoOne_τ₃ : ∀ i : Fin planes_t.length, τ₃ i ≠ 1 :=
      (hArr_t.2.2.2.2.2.2.2.2.2.2.2.1 τ₃ hτ₃_real hτ₃_rk3).1
    have hEmbedSum1 : ∀ u : R3, ∑ j : Fin K₁.n, zhStdTetEmbed K₁.n t u j = 1 := by
      intro u
      have hsingle_sum : ∀ a : Fin K₁.n, ∑ j : Fin K₁.n, (Pi.single a (1 : ℝ) : Fin K₁.n → ℝ) j = 1 := by
        intro a
        simp [Pi.single_apply]
      rw [hStdTetEq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, hsingle_sum]
      ring
    have hPullEval : ∀ (α : Fin K₁.n → ℝ) (u : R3),
        zhRefEvalLin α (zhStdTetEmbed K₁.n t u) =
          inner ℝ (zhRefPullPlane t α).1 u - (zhRefPullPlane t α).2 := by
      intro α u
      have hsingle_eval : ∀ a : Fin K₁.n,
          ∑ j : Fin K₁.n, α j * (Pi.single a (1 : ℝ) : Fin K₁.n → ℝ) j = α a := by
        intro a
        simp [Pi.single_apply]
      dsimp only [zhRefEvalLin, zhRefPullPlane]
      rw [h_inner_mk, hStdTetEq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      have hmul : ∀ (c : ℝ) (a : Fin K₁.n),
          (∑ j : Fin K₁.n, α j * (c * (Pi.single a (1 : ℝ) : Fin K₁.n → ℝ) j)) = c * α a := by
        intro c a
        have : (fun j : Fin K₁.n => α j * (c * (Pi.single a (1 : ℝ) : Fin K₁.n → ℝ) j)) =
            fun j => c * (α j * (Pi.single a (1 : ℝ) : Fin K₁.n → ℝ) j) := by
          funext j; ring
        rw [this, ← Finset.mul_sum, hsingle_eval]
      rw [hmul, hmul, hmul, hmul]
      ring
    have hTetMap : ∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset (zhRefMapTet4 emb_t s_loc)),
        (∑ j : Fin K₁.n, ι_ref w j = 1) ∧
        ∃ u_w ∈ arrClosedFace planes_t 2 τ₃, ι_ref w = zhStdTetEmbed K₁.n t u_w := by
      intro w hw
      have hFinset_eq : zhTetFinset (zhRefMapTet4 emb_t s_loc) = (tetFinset s_loc).image emb_t := by
        ext x
        simp [zhTetFinset, tetFinset, zhRefMapTet4]
      have hw_decomp : w = ∑ v ∈ tetFinset s_loc, w (emb_t v) • Pi.single (emb_t v) (1 : ℝ) := by
        have hw1 : w = ∑ x ∈ zhTetFinset (zhRefMapTet4 emb_t s_loc), w x • Pi.single x (1 : ℝ) := by
          ext j
          rw [Finset.sum_apply]
          simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
          by_cases hj : j ∈ zhTetFinset (zhRefMapTet4 emb_t s_loc)
          · rw [Finset.sum_ite_eq _ j w, ite_eq_left_iff.mpr (fun h => False.elim (h hj))]
          · rw [Finset.sum_ite_eq _ j w, ite_eq_right_iff.mpr (fun h => False.elim (hj h)),
              hw.2.2 j hj]
        conv_lhs => rw [hw1]
        rw [hFinset_eq, Finset.sum_image (fun a _ b _ hab => hInj_emb hab)]
      have hw_sum_loc : ∑ v ∈ tetFinset s_loc, w (emb_t v) = 1 := by
        rw [← Finset.sum_image (fun a _ b _ hab => hInj_emb hab), ← hFinset_eq, ← hw.2.1]
        exact Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => hw.2.2 x hx)
      let u_w : R3 := ∑ v ∈ tetFinset s_loc, w (emb_t v) • K_loc.pos v
      have hu_mem : u_w ∈ arrClosedFace planes_t 2 τ₃ :=
        hConv_τ₃.sum_mem (fun v _ => hw.1 (emb_t v)) hw_sum_loc (fun v hv => hVert_in_face v hv)
      have hι_eq : ι_ref w = zhStdTetEmbed K₁.n t u_w := by
        conv_lhs => rw [hw_decomp]
        rw [map_sum]
        have hstep : (∑ x ∈ tetFinset s_loc, ι_ref (w (emb_t x) • Pi.single (emb_t x) 1)) =
            ∑ x ∈ tetFinset s_loc, w (emb_t x) • zhStdTetEmbed K₁.n t (K_loc.pos x) := by
          refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [LinearMap.map_smul, hEmb_pos v]
        rw [hstep]
        ext j
        rw [Finset.sum_apply]
        simp only [hStdTetEq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u_w]
        have hu_coord : ∀ i : Fin 3,
            (∑ v ∈ tetFinset s_loc, w (emb_t v) • K_loc.pos v) i =
              ∑ v ∈ tetFinset s_loc, w (emb_t v) * (K_loc.pos v i) := by
          intro i
          let hproj : R3 →L[ℝ] ℝ :=
            (ContinuousLinearMap.proj i).comp
              (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap
          change hproj (∑ v ∈ tetFinset s_loc, w (emb_t v) • K_loc.pos v) = _
          rw [map_sum]
          exact Finset.sum_congr rfl (fun v _ => hproj.map_smul _ _)
        rw [hu_coord 0, hu_coord 1, hu_coord 2]
        have h1 : (1 : ℝ) - (∑ v ∈ tetFinset s_loc, w (emb_t v) * K_loc.pos v 0) -
            (∑ v ∈ tetFinset s_loc, w (emb_t v) * K_loc.pos v 1) -
            (∑ v ∈ tetFinset s_loc, w (emb_t v) * K_loc.pos v 2) =
            ∑ v ∈ tetFinset s_loc, w (emb_t v) *
              (1 - K_loc.pos v 0 - K_loc.pos v 1 - K_loc.pos v 2) := by
          conv_lhs => rw [← hw_sum_loc]
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun v _ => by ring)
        rw [h1, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun v _ => by ring)
      exact ⟨by rw [hι_eq]; exact hEmbedSum1 u_w, u_w, hu_mem, hι_eq⟩
    have hSign_ℒ : ∀ α ∈ ℒ,
        (∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset (zhRefMapTet4 emb_t s_loc)),
          zhRefEvalLin α (ι_ref w) ≤ 0) ∨
        (∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset (zhRefMapTet4 emb_t s_loc)),
          0 ≤ zhRefEvalLin α (ι_ref w)) := by
      intro α hα
      let p_t := zhRefPullPlane t α
      by_cases hp0 : p_t.1 = 0
      · rcases le_total (-p_t.2) 0 with hle | hge
        · left
          intro w hw
          rcases (hTetMap w hw).2 with ⟨u_w, _, hι⟩
          rw [hι, hPullEval α u_w]
          change inner ℝ p_t.1 u_w - p_t.2 ≤ 0
          rw [hp0, inner_zero_left, zero_sub]
          exact hle
        · right
          intro w hw
          rcases (hTetMap w hw).2 with ⟨u_w, _, hι⟩
          rw [hι, hPullEval α u_w]
          change 0 ≤ inner ℝ p_t.1 u_w - p_t.2
          rw [hp0, inner_zero_left, zero_sub]
          exact hge
      · have hp_in : p_t ∈ planes_t := by
          dsimp only [planes_t, zhRefTetPlanes]
          refine List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨α, hα, rfl⟩, ?_⟩)
          exact @decide_eq_true _ (Classical.propDecidable _) hp0
        rcases List.mem_iff_getElem.mp hp_in with ⟨idx, hidx_lt, hget_eq⟩
        let i : Fin planes_t.length := ⟨idx, hidx_lt⟩
        have hne1 : τ₃ i ≠ 1 := hNoOne_τ₃ i
        have h02 : τ₃ i = 0 ∨ τ₃ i = 2 := by
          revert hne1
          generalize τ₃ i = x
          fin_cases x <;> simp
        rcases h02 with h0 | h2
        · left
          intro w hw
          rcases (hTetMap w hw).2 with ⟨u_w, hu_face, hι⟩
          rw [hι, hPullEval α u_w]
          change inner ℝ p_t.1 u_w - p_t.2 ≤ 0
          have hface_i := (hu_face.2 i).1 (by rw [h0]; decide)
          dsimp only [i] at hface_i
          rw [hget_eq] at hface_i
          linarith
        · right
          intro w hw
          rcases (hTetMap w hw).2 with ⟨u_w, hu_face, hι⟩
          rw [hι, hPullEval α u_w]
          change 0 ≤ inner ℝ p_t.1 u_w - p_t.2
          have hface_i := (hu_face.2 i).2 (by rw [h2]; decide)
          dsimp only [i] at hface_i
          rw [hget_eq] at hface_i
          linarith
    let t' := zhRefMapTet4 emb_t s_loc
    have hSignCell : ∀ H ∈ cells_E₁, ∀ p ∈ H ++ slicePlanes,
        let B_H := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
        (∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset t'), inner ℝ p.1 (B_H (ι_ref w)) ≤ p.2) ∨
        (∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset t'), p.2 ≤ inner ℝ p.1 (B_H (ι_ref w))) := by
      intro H hH p hp B_H
      rcases (hCellAct H hH).2 p hp with ⟨α, hα_ℒ, hα_eval⟩
      rcases hSign_ℒ α hα_ℒ with hle | hge
      · left
        intro w hw
        have h1 := hle w hw
        rw [hα_eval (ι_ref w) (hTetMap w hw).1] at h1
        linarith
      · right
        intro w hw
        have h1 := hge w hw
        rw [hα_eval (ι_ref w) (hTetMap w hw).1] at h1
        linarith
    have hConvSimp : ∀ {n : ℕ} (s : Finset (Fin n)), Convex ℝ (zhSimplexCarrier n s) := by
      intro n s x hx y hy a b ha hb hab
      refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hx.2.1, hy.2.1]
        linarith
      · intro i hi
        simp [hx.2.2 i hi, hy.2.2 i hi]
    have hTrap : ∀ z₂ ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
        ι_ref z₂ ∈ E_box₁ '' openCube3 (31 / 32) := by
      intro z₂ hz₂_t'
      by_contra hz₂_out
      rcases hObox_ex with ⟨O_box, hO_open, hO_eq⟩
      let z_seg : ℝ → (Fin K'.n → ℝ) := fun lam => (1 - lam) • z₁ + lam • z₂
      let w_seg : ℝ → (Fin K₁.n → ℝ) := fun lam => ι_ref (z_seg lam)
      have hCont_ι : Continuous ι_ref := LinearMap.continuous_of_finiteDimensional ι_ref
      have hCont_z : Continuous z_seg :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hCont_w : Continuous w_seg := hCont_ι.comp hCont_z
      have hz_in_t' : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          z_seg lam ∈ zhSimplexCarrier K'.n (zhTetFinset t') := by
        intro lam hlam
        exact hConvSimp _ hz₁_t' hz₂_t' (sub_nonneg.mpr hlam.2) hlam.1 (by ring)
      have hw_in_K₁ : ∀ lam ∈ Set.Icc (0 : ℝ) 1, w_seg lam ∈ K₁.carrier := by
        intro lam hlam
        rw [← hImgCar]
        exact ⟨z_seg lam, ⟨t', ht'_mem, hz_in_t' lam hlam⟩, rfl⟩
      let S_bad : Set ℝ := {lam : ℝ | lam ∈ Set.Icc (0 : ℝ) 1 ∧ w_seg lam ∉ O_box}
      have hCl_bad : IsClosed S_bad :=
        isClosed_Icc.inter (hO_open.preimage hCont_w).isClosed_compl
      have hComp_bad : IsCompact S_bad :=
        isCompact_Icc.of_isClosed_subset hCl_bad (fun _ h => h.1)
      have h1_bad : (1 : ℝ) ∈ S_bad := by
        refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
        intro hO1
        have hw1_eq : w_seg 1 = ι_ref z₂ := by simp [w_seg, z_seg]
        have hmem : ι_ref z₂ ∈ O_box ∩ K₁.carrier := by
          rw [← hw1_eq]
          exact ⟨hO1, hw_in_K₁ 1 ⟨by norm_num, by norm_num⟩⟩
        rw [hO_eq] at hmem
        exact hz₂_out hmem
      have h0_not_bad : (0 : ℝ) ∉ S_bad := by
        intro h0
        have hw0_eq : w_seg 0 = ι_ref z₁ := by simp [w_seg, z_seg]
        have hq1_31 : q₁ ∈ openCube3 (31 / 32) :=
          fun i => lt_of_le_of_lt (hq₁_34 i) (by norm_num)
        have hmem : w_seg 0 ∈ E_box₁ '' openCube3 (31 / 32) := by
          rw [hw0_eq, ← hEq_z₁]
          exact ⟨q₁, hq1_31, rfl⟩
        rw [← hO_eq] at hmem
        exact h0.2 hmem.1
      obtain ⟨lam₀, hlam₀_bad, hlam₀_min⟩ :=
        hComp_bad.exists_isMinOn ⟨1, h1_bad⟩ continuous_id.continuousOn
      have hlam₀_min' : ∀ lam ∈ S_bad, lam₀ ≤ lam := isMinOn_iff.mp hlam₀_min
      have hlam₀_pos : 0 < lam₀ :=
        lt_of_le_of_ne hlam₀_bad.1.1 (fun h0 => h0_not_bad (h0 ▸ hlam₀_bad))
      have hlam₀_le1 : lam₀ ≤ 1 := hlam₀_bad.1.2
      let K_31 : Set (Fin K₁.n → ℝ) := E_box₁ '' closedCube3 (31 / 32)
      have hSub31_1 : closedCube3 (31 / 32) ⊆ closedCube3 1 :=
        fun _ h i => le_trans (h i) (by norm_num)
      have hCl_K31 : IsClosed K_31 :=
        ((hCompactCube (31 / 32)).image_of_continuousOn (hContE.mono hSub31_1)).isClosed
      have hw_lt_K31 : ∀ lam : ℝ, 0 ≤ lam → lam < lam₀ → w_seg lam ∈ K_31 := by
        intro lam h0 hlt
        have hn : lam ∉ S_bad := fun hb => not_lt_of_ge (hlam₀_min' lam hb) hlt
        have hIcc : lam ∈ Set.Icc (0 : ℝ) 1 := ⟨h0, le_trans (le_of_lt hlt) hlam₀_le1⟩
        have hO : w_seg lam ∈ O_box := by
          by_contra hno
          exact hn ⟨hIcc, hno⟩
        have hmem : w_seg lam ∈ O_box ∩ K₁.carrier := ⟨hO, hw_in_K₁ lam hIcc⟩
        rw [hO_eq] at hmem
        rcases hmem with ⟨q, hq, hEq⟩
        exact ⟨q, fun i => le_of_lt (hq i), hEq⟩
      have hw_lam0_K31 : w_seg lam₀ ∈ K_31 := by
        have hmem_cl : lam₀ ∈ closure (Set.Ioo (0 : ℝ) lam₀) := by
          rw [closure_Ioo (ne_of_lt hlam₀_pos)]
          exact ⟨le_of_lt hlam₀_pos, le_rfl⟩
        have hcl_sub := hCont_w.continuousWithinAt.mem_closure hmem_cl
          (fun x hx => hw_lt_K31 x (le_of_lt hx.1) hx.2)
        rwa [hCl_K31.closure_eq] at hcl_sub
      rcases hw_lam0_K31 with ⟨q₀, hq₀_31, hEq_q₀⟩
      have hq₀_not_open : q₀ ∉ openCube3 (31 / 32) := by
        intro hopen
        have hmem : w_seg lam₀ ∈ E_box₁ '' openCube3 (31 / 32) := ⟨q₀, hopen, hEq_q₀⟩
        rw [← hO_eq] at hmem
        exact hlam₀_bad.2 hmem.1
      have hex_i₀ : ∃ i₀ : Fin 3, |q₀ i₀| = 31 / 32 := by
        by_contra hall
        push_neg at hall
        exact hq₀_not_open (fun i => lt_of_le_of_ne (hq₀_31 i) (hall i))
      rcases hex_i₀ with ⟨i₀, hi₀_abs⟩
      let γ : ℝ → (Fin K'.n → ℝ) := fun θ => z_seg (θ * lam₀)
      have hCont_γ : Continuous γ := hCont_z.comp (continuous_id.mul continuous_const)
      have hγ_t' : ∀ θ ∈ Set.Icc (0 : ℝ) 1, γ θ ∈ zhSimplexCarrier K'.n (zhTetFinset t') := by
        intro θ hθ
        apply hz_in_t'
        exact ⟨mul_nonneg hθ.1 (le_of_lt hlam₀_pos),
          le_trans (mul_le_of_le_one_left (le_of_lt hlam₀_pos) hθ.2) hlam₀_le1⟩
      have hγ_cov : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
          ∃ H ∈ cells_E₁, θ ∈ (ι_ref ∘ γ) ⁻¹' (E_box₁ '' polyCellSet H) := by
        intro θ hθ
        have hlt : θ * lam₀ < lam₀ := by nlinarith [hθ.2]
        have h0 : 0 ≤ θ * lam₀ := mul_nonneg (le_of_lt hθ.1) (le_of_lt hlam₀_pos)
        rcases hw_lt_K31 (θ * lam₀) h0 hlt with ⟨q, hq, hEq⟩
        have hq1 : q ∈ closedCube3 1 := hSub31_1 hq
        rw [hPartE.2.2] at hq1
        rcases hq1 with ⟨H, hH, hqH⟩
        exact ⟨H, hH, q, hqH, hEq⟩
      have hZ_cl : ∀ H ∈ cells_E₁, IsClosed ((ι_ref ∘ γ) ⁻¹' (E_box₁ '' polyCellSet H)) := by
        intro H hH
        have hComp_H : IsCompact (polyCellSet H) :=
          (hCompactCube 1).of_isClosed_subset (hPolyClosed H) (hCellSubCube H hH)
        have hCl_img : IsClosed (E_box₁ '' polyCellSet H) :=
          (hComp_H.image_of_continuousOn (hContE.mono (hCellSubCube H hH))).isClosed
        exact hCl_img.preimage (hCont_ι.comp hCont_γ)
      obtain ⟨H₁, hH₁_mem, θ_star, hθ_in, r₁, hr₁_pos, hball_H₁⟩ :=
        h_closed_cover cells_E₁ (fun H => (ι_ref ∘ γ) ⁻¹' (E_box₁ '' polyCellSet H))
          (Set.Ioo (0 : ℝ) 1) isOpen_Ioo ⟨1 / 2, by norm_num, by norm_num⟩ hZ_cl hγ_cov
      let B_H₁ := cut2adCellInvAff E_box₁ (t_of_cell₁ H₁) H₁
      rcases (hCellAct H₁ hH₁_mem).1 with ⟨A_star₁, hEq_A₁, hInv_H₁⟩
      let θ_a : ℝ := θ_star
      let θ_b : ℝ := θ_star + r₁ / 2
      have hθa_ball : θ_a ∈ Metric.ball θ_star r₁ := Metric.mem_ball_self hr₁_pos
      have hθb_ball : θ_b ∈ Metric.ball θ_star r₁ := by
        rw [Metric.mem_ball, Real.dist_eq]
        have : θ_b - θ_star = r₁ / 2 := by dsimp only [θ_b]; ring
        rw [this, abs_of_pos (by linarith)]
        linarith
      have hθa_mem := hball_H₁ hθa_ball
      have hθb_mem := hball_H₁ hθb_ball
      have hγ_aff : ∀ θ : ℝ, γ θ = γ 0 + θ • (lam₀ • (z₂ - z₁)) := by
        intro θ
        ext j
        simp only [γ, z_seg, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hBH_poly_on : ∀ θ ∈ Set.Icc (0 : ℝ) 1, B_H₁ (ι_ref (γ θ)) ∈ polyCellSet H₁ := by
        intro θ hθ p hp
        rcases hSignCell H₁ hH₁_mem p (List.mem_append_left _ hp) with hle | hge
        · exact hle (γ θ) (hγ_t' θ hθ)
        · rcases hθa_mem.2 with ⟨qa, hqa_H, hE_qa⟩
          rcases hθb_mem.2 with ⟨qb, hqb_H, hE_qb⟩
          have hBa : B_H₁ (ι_ref (γ θ_a)) = qa := by
            change B_H₁ ((ι_ref ∘ γ) θ_a) = qa
            rw [← hE_qa]; exact hInv_H₁ qa hqa_H
          have hBb : B_H₁ (ι_ref (γ θ_b)) = qb := by
            change B_H₁ ((ι_ref ∘ γ) θ_b) = qb
            rw [← hE_qb]; exact hInv_H₁ qb hqb_H
          have hle_a : inner ℝ p.1 (B_H₁ (ι_ref (γ θ_a))) ≤ p.2 := by
            rw [hBa]; exact hqa_H p hp
          have hle_b : inner ℝ p.1 (B_H₁ (ι_ref (γ θ_b))) ≤ p.2 := by
            rw [hBb]; exact hqb_H p hp
          have hge_a := hge (γ θ_a) (hγ_t' θ_a ⟨le_of_lt hθa_mem.1.1, le_of_lt hθa_mem.1.2⟩)
          have hge_b := hge (γ θ_b) (hγ_t' θ_b ⟨le_of_lt hθb_mem.1.1, le_of_lt hθb_mem.1.2⟩)
          have heq_a : inner ℝ p.1 (B_H₁ (ι_ref (γ θ_a))) - p.2 = 0 := by linarith
          have heq_b : inner ℝ p.1 (B_H₁ (ι_ref (γ θ_b))) - p.2 = 0 := by linarith
          let v_dir : R3 := B_H₁.linear (ι_ref (lam₀ • (z₂ - z₁)))
          have hlin_θ : ∀ t_p : ℝ,
              inner ℝ p.1 (B_H₁ (ι_ref (γ t_p))) - p.2 =
                (inner ℝ p.1 (B_H₁ (ι_ref (γ 0))) - p.2) + t_p * inner ℝ p.1 v_dir := by
            intro t_p
            rw [hγ_aff t_p, map_add, map_smul, hAffApply B_H₁, map_add, map_smul,
              hAffApply B_H₁ (ι_ref (γ 0))]
            have : B_H₁.linear (ι_ref (γ 0)) + t_p • v_dir + B_H₁ 0 =
                (B_H₁.linear (ι_ref (γ 0)) + B_H₁ 0) + t_p • v_dir := by abel
            rw [this, inner_add_right, real_inner_smul_right]
            ring
          rw [hlin_θ θ_a] at heq_a
          rw [hlin_θ θ_b] at heq_b
          have hdiff : (r₁ / 2) * inner ℝ p.1 v_dir = 0 := by
            dsimp only [θ_a, θ_b] at heq_a heq_b
            linarith
          rcases mul_eq_zero.mp hdiff with hr0 | hv0
          · exfalso; linarith
          · have hc0 : inner ℝ p.1 (B_H₁ (ι_ref (γ 0))) - p.2 = 0 := by
              rw [hv0, mul_zero, add_zero] at heq_a; exact heq_a
            have hcur := hlin_θ θ
            rw [hc0, hv0, mul_zero, add_zero] at hcur
            linarith
      have hA_eq_on : ∀ θ : ℝ, A_star₁ (B_H₁ (ι_ref (γ θ))) = ι_ref (γ θ) := by
        rcases hθa_mem.2 with ⟨qa, hqa_H, hE_qa⟩
        rcases hθb_mem.2 with ⟨qb, hqb_H, hE_qb⟩
        have hEq_at_a : A_star₁ (B_H₁ (ι_ref (γ θ_a))) = ι_ref (γ θ_a) := by
          change A_star₁ (B_H₁ ((ι_ref ∘ γ) θ_a)) = (ι_ref ∘ γ) θ_a
          rw [← hE_qa, hInv_H₁ qa hqa_H, ← hEq_A₁ hqa_H]
        have hEq_at_b : A_star₁ (B_H₁ (ι_ref (γ θ_b))) = ι_ref (γ θ_b) := by
          change A_star₁ (B_H₁ ((ι_ref ∘ γ) θ_b)) = (ι_ref ∘ γ) θ_b
          rw [← hE_qb, hInv_H₁ qb hqb_H, ← hEq_A₁ hqb_H]
        intro θ
        ext j
        let d_vec : Fin K₁.n → ℝ :=
          A_star₁.linear (B_H₁.linear (ι_ref (lam₀ • (z₂ - z₁)))) - ι_ref (lam₀ • (z₂ - z₁))
        let c_vec : Fin K₁.n → ℝ := A_star₁ (B_H₁ (ι_ref (γ 0))) - ι_ref (γ 0)
        have hform : ∀ t_p : ℝ,
            A_star₁ (B_H₁ (ι_ref (γ t_p))) j - ι_ref (γ t_p) j = c_vec j + t_p * d_vec j := by
          intro t_p
          dsimp only [c_vec, d_vec]
          rw [hγ_aff t_p, LinearMap.map_add, LinearMap.map_smul,
            hAffApply B_H₁, LinearMap.map_add, LinearMap.map_smul,
            hAffApply A_star₁, LinearMap.map_add, LinearMap.map_add, LinearMap.map_smul,
            hAffApply B_H₁ (ι_ref (γ 0)), hAffApply A_star₁ (B_H₁.linear (ι_ref (γ 0)) + B_H₁ 0),
            LinearMap.map_add]
          simp only [LinearMap.map_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        have ha0 : c_vec j + θ_a * d_vec j = 0 := by
          rw [← hform θ_a, hEq_at_a, sub_self]
        have hb0 : c_vec j + θ_b * d_vec j = 0 := by
          rw [← hform θ_b, hEq_at_b, sub_self]
        have hdj : (r₁ / 2) * d_vec j = 0 := by
          dsimp only [θ_a, θ_b] at ha0 hb0
          linarith
        rcases mul_eq_zero.mp hdj with hr0 | hdj0
        · exfalso; linarith
        · have hcj0 : c_vec j = 0 := by rw [hdj0, mul_zero, add_zero] at ha0; exact ha0
          have hθ0 := hform θ
          rw [hcj0, hdj0, mul_zero, add_zero] at hθ0
          linarith
      have hB0 : B_H₁ (ι_ref z₁) = q₁ := by
        have hγ0 : γ 0 = z₁ := by simp [γ, z_seg]
        have hBH0_H : B_H₁ (ι_ref z₁) ∈ polyCellSet H₁ := by
          rw [← hγ0]; exact hBH_poly_on 0 ⟨by norm_num, by norm_num⟩
        have hE0 : E_box₁ (B_H₁ (ι_ref z₁)) = E_box₁ q₁ := by
          rw [hEq_A₁ hBH0_H, ← hγ0, hA_eq_on 0, hγ0, hEq_z₁]
        exact hInjE (hCellSubCube H₁ hH₁_mem hBH0_H) hq₁_1 hE0
      have hB1 : B_H₁ (ι_ref (z_seg lam₀)) = q₀ := by
        have hγ1 : γ 1 = z_seg lam₀ := by simp [γ]
        have hBH1_H : B_H₁ (ι_ref (z_seg lam₀)) ∈ polyCellSet H₁ := by
          rw [← hγ1]; exact hBH_poly_on 1 ⟨by norm_num, by norm_num⟩
        have hE1 : E_box₁ (B_H₁ (ι_ref (z_seg lam₀))) = E_box₁ q₀ := by
          dsimp only [w_seg] at hEq_q₀
          rw [hEq_A₁ hBH1_H, ← hγ1, hA_eq_on 1, hγ1, ← hEq_q₀]
        exact hInjE (hCellSubCube H₁ hH₁_mem hBH1_H) (hSub31_1 hq₀_31) hE1
      let v_i0 : R3 := arrAxisVec i₀
      have hv_in : v_i0 ∈ axisVecs := by
        fin_cases i₀ <;> simp [v_i0, arrAxisVec, axisVecs]
      have hv_inner : ∀ x : R3, inner ℝ v_i0 x = x i₀ := by
        intro x
        fin_cases i₀ <;> simp [v_i0, arrAxisVec, h_inner_mk]
      have hz_lam0_t' : z_seg lam₀ ∈ zhSimplexCarrier K'.n (zhTetFinset t') :=
        hz_in_t' lam₀ hlam₀_bad.1
      have hq1_i0 : -(3 / 4 : ℝ) ≤ q₁ i₀ ∧ q₁ i₀ ≤ 3 / 4 := abs_le.mp (hq₁_34 i₀)
      rcases eq_or_eq_neg_of_abs_eq hi₀_abs with hpos_q0 | hneg_q0
      · have hp_sl : (v_i0, (7 / 8 : ℝ)) ∈ slicePlanes := by
          refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨v_i0, hv_in, ?_⟩)
          exact List.mem_map.mpr ⟨7 / 8, by simp [coords1D], rfl⟩
        rcases hSignCell H₁ hH₁_mem (v_i0, (7 / 8 : ℝ)) (List.mem_append_right _ hp_sl) with hle | hge
        · have h1 := hle (z_seg lam₀) hz_lam0_t'
          rw [hB1, hv_inner, hpos_q0] at h1
          norm_num at h1
        · have h0 := hge z₁ hz₁_t'
          rw [hB0, hv_inner] at h0
          linarith [hq1_i0.2]
      · have hp_sl : (v_i0, -(7 / 8 : ℝ)) ∈ slicePlanes := by
          refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨v_i0, hv_in, ?_⟩)
          exact List.mem_map.mpr ⟨-(7 / 8), by simp [coords1D], rfl⟩
        rcases hSignCell H₁ hH₁_mem (v_i0, -(7 / 8 : ℝ)) (List.mem_append_right _ hp_sl) with hle | hge
        · have h0 := hle z₁ hz₁_t'
          rw [hB0, hv_inner] at h0
          linarith [hq1_i0.1]
        · have h1 := hge (z_seg lam₀) hz_lam0_t'
          rw [hB1, hv_inner, hneg_q0] at h1
          norm_num at h1
    let Ψ_t' : R3 → (Fin K'.n → ℝ) := zhStdTetEmbed K'.n t'
    have hCont_Ψ : Continuous Ψ_t' := by
      have hEq : Ψ_t' = fun u : R3 =>
          (1 - u 0 - u 1 - u 2) • Pi.single t'.1 (1 : ℝ) +
          u 0 • Pi.single t'.2.1 (1 : ℝ) +
          u 1 • Pi.single t'.2.2.1 (1 : ℝ) +
          u 2 • Pi.single t'.2.2.2 (1 : ℝ) := by
        funext u; simp [Ψ_t', zhStdTetEmbed, zhTetBaryComb]
      rw [hEq]
      exact (((((continuous_const.sub (hCont_coord 0)).sub (hCont_coord 1)).sub
        (hCont_coord 2)).smul continuous_const).add
        ((hCont_coord 0).smul continuous_const)).add
        ((hCont_coord 1).smul continuous_const) |>.add
        ((hCont_coord 2).smul continuous_const)
    have hΨ_maps : ∀ u ∈ stdTetSet3, Ψ_t' u ∈ zhSimplexCarrier K'.n (zhTetFinset t') := by
      intro u ⟨hu0, hu1, hu2, hus⟩
      have hu3 : 0 ≤ 1 - u 0 - u 1 - u 2 := by linarith
      refine ⟨?_, ?_, ?_⟩
      · intro j
        dsimp only [Ψ_t']
        rw [hStdTetEq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        have hnn : ∀ (c : ℝ) (a : Fin K'.n), 0 ≤ c → 0 ≤ c * (if j = a then (1 : ℝ) else 0) := by
          intro c a hc; split_ifs <;> linarith
        linarith [hnn _ t'.1 hu3, hnn _ t'.2.1 hu0, hnn _ t'.2.2.1 hu1, hnn _ t'.2.2.2 hu2]
      · have hsingle_sum : ∀ a : Fin K'.n, ∑ j : Fin K'.n, (Pi.single a (1 : ℝ) : Fin K'.n → ℝ) j = 1 :=
          fun a => by simp [Pi.single_apply]
        dsimp only [Ψ_t']
        rw [hStdTetEq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, hsingle_sum]
        ring
      · intro j hj
        have hj' : j ≠ t'.1 ∧ j ≠ t'.2.1 ∧ j ≠ t'.2.2.1 ∧ j ≠ t'.2.2.2 := by
          simpa [zhTetFinset] using hj
        dsimp only [Ψ_t']
        rw [hStdTetEq]
        simp [hj'.1, hj'.2.1, hj'.2.2.1, hj'.2.2.2]
    let c_tet : R3 := BraidClosure.mkR3 (1 / 4) (1 / 4) (1 / 4)
    let V₃ : Set R3 := Metric.ball c_tet (1 / 16)
    have hV₃_sub : V₃ ⊆ stdTetSet3 := by
      intro u hu
      rw [Metric.mem_ball, dist_eq_norm] at hu
      have hc : ∀ i : Fin 3, |(u - c_tet) i| < 1 / 16 := by
        intro i
        have hle : |(u - c_tet) i| ≤ ‖u - c_tet‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (u - c_tet) i
        exact lt_of_le_of_lt hle hu
      have h0 := abs_lt.mp (hc 0)
      have h1 := abs_lt.mp (hc 1)
      have h2 := abs_lt.mp (hc 2)
      simp only [PiLp.sub_apply, c_tet, hmk0, hmk1, hmk2] at h0 h1 h2
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hCont_ι : Continuous ι_ref := LinearMap.continuous_of_finiteDimensional ι_ref
    have hZ₃_cl : ∀ H ∈ cells_E₁, IsClosed ((ι_ref ∘ Ψ_t') ⁻¹' (E_box₁ '' polyCellSet H)) := by
      intro H hH
      have hComp_H : IsCompact (polyCellSet H) :=
        (hCompactCube 1).of_isClosed_subset (hPolyClosed H) (hCellSubCube H hH)
      have hCl_img : IsClosed (E_box₁ '' polyCellSet H) :=
        (hComp_H.image_of_continuousOn (hContE.mono (hCellSubCube H hH))).isClosed
      exact hCl_img.preimage (hCont_ι.comp hCont_Ψ)
    have hV₃_cov : ∀ u ∈ V₃, ∃ H ∈ cells_E₁, u ∈ (ι_ref ∘ Ψ_t') ⁻¹' (E_box₁ '' polyCellSet H) := by
      intro u hu
      rcases hTrap (Ψ_t' u) (hΨ_maps u (hV₃_sub hu)) with ⟨q, hq, hEq⟩
      have hq1 : q ∈ closedCube3 1 := fun i => le_trans (le_of_lt (hq i)) (by norm_num)
      rw [hPartE.2.2] at hq1
      rcases hq1 with ⟨H, hH, hqH⟩
      exact ⟨H, hH, q, hqH, hEq⟩
    obtain ⟨H₀, hH₀_mem, u_star, _, r₀, hr₀_pos, hball_H₀⟩ :=
      h_closed_cover cells_E₁ (fun H => (ι_ref ∘ Ψ_t') ⁻¹' (E_box₁ '' polyCellSet H))
        V₃ Metric.isOpen_ball ⟨c_tet, Metric.mem_ball_self (by norm_num)⟩ hZ₃_cl hV₃_cov
    let B_H₀ := cut2adCellInvAff E_box₁ (t_of_cell₁ H₀) H₀
    rcases (hCellAct H₀ hH₀_mem).1 with ⟨A_star₀, hEq_A₀, hInv_H₀⟩
    let Q_s : (Fin K'.n → ℝ) →ᵃ[ℝ] R3 := B_H₀.comp ι_ref.toAffineMap
    have hΨ_aff : ∃ L_Ψ : R3 →ₗ[ℝ] (Fin K'.n → ℝ), ∀ u : R3, Ψ_t' u = L_Ψ u + Ψ_t' 0 := by
      let L_Ψ : R3 →ₗ[ℝ] (Fin K'.n → ℝ) :=
        { toFun := fun u =>
            (-u 0 - u 1 - u 2) • Pi.single t'.1 (1 : ℝ) +
            u 0 • Pi.single t'.2.1 (1 : ℝ) +
            u 1 • Pi.single t'.2.2.1 (1 : ℝ) +
            u 2 • Pi.single t'.2.2.2 (1 : ℝ)
          map_add' := fun x y => by
            ext j; simp [PiLp.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          map_smul' := fun c x => by
            ext j; simp [PiLp.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring }
      refine ⟨L_Ψ, fun u => ?_⟩
      ext j
      simp [Ψ_t', L_Ψ, zhStdTetEmbed, zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rcases hΨ_aff with ⟨L_Ψ, hL_Ψ⟩
    have hBallVanish : ∀ {E : Type} [AddCommGroup E] [Module ℝ E]
        (L : R3 →ₗ[ℝ] E) (c₀ : E),
        (∀ u ∈ Metric.ball u_star r₀, L u + c₀ = 0) → ∀ u : R3, L u + c₀ = 0 := by
      intro E _ _ L c₀ hvan u
      let v : R3 := u - u_star
      have hden_pos : 0 < 2 * (‖v‖ + 1) := by linarith [norm_nonneg v]
      let η : ℝ := r₀ / (2 * (‖v‖ + 1))
      have hη_pos : 0 < η := div_pos hr₀_pos hden_pos
      have hu0 : u_star ∈ Metric.ball u_star r₀ := Metric.mem_ball_self hr₀_pos
      have hu1 : η • v + u_star ∈ Metric.ball u_star r₀ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : η • v + u_star - u_star = η • v := by abel
        rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt hη_pos)]
        have hlt : ‖v‖ < 2 * (‖v‖ + 1) := by linarith [norm_nonneg v]
        calc (r₀ / (2 * (‖v‖ + 1))) * ‖v‖
            < (r₀ / (2 * (‖v‖ + 1))) * (2 * (‖v‖ + 1)) := mul_lt_mul_of_pos_left hlt hη_pos
          _ = r₀ := div_mul_cancel₀ r₀ (ne_of_gt hden_pos)
      have hv0 := hvan u_star hu0
      have hv1 := hvan (η • v + u_star) hu1
      rw [map_add, map_smul] at hv1
      have hηL : η • L v = 0 := by
        calc η • L v = (η • L v + L u_star + c₀) - (L u_star + c₀) := by abel
          _ = 0 - 0 := by rw [hv1, hv0]
          _ = 0 := sub_zero 0
      have hLv : L v = 0 := by
        rcases smul_eq_zero.mp hηL with hη0 | hLv0
        · exfalso; linarith
        · exact hLv0
      have hu_decomp : u = v + u_star := by dsimp only [v]; abel
      rw [hu_decomp, map_add, hLv, zero_add, hv0]
    have hQs_app : ∀ x : Fin K'.n → ℝ,
        cut2adCellInvAff E_box₁ (t_of_cell₁ H₀) H₀ (ι_ref x) = Q_s x := fun _ => rfl
    have hQs_poly : ∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset t'), Q_s w ∈ polyCellSet H₀ := by
      intro w hw p hp
      rcases hSignCell H₀ hH₀_mem p (List.mem_append_left _ hp) with hle | hge
      · exact hle w hw
      · let L_p : R3 →ₗ[ℝ] ℝ :=
          { toFun := fun u => inner ℝ p.1 (B_H₀.linear (ι_ref (L_Ψ u)))
            map_add' := fun x y => by simp [inner_add_right]
            map_smul' := fun c x => by simp [real_inner_smul_right] }
        let c_p : ℝ := inner ℝ p.1 (B_H₀ (ι_ref (Ψ_t' 0))) - p.2
        have hform : ∀ u : R3, inner ℝ p.1 (Q_s (Ψ_t' u)) - p.2 = L_p u + c_p := by
          intro u
          change inner ℝ p.1 (B_H₀ (ι_ref (Ψ_t' u))) - p.2 =
            inner ℝ p.1 (B_H₀.linear (ι_ref (L_Ψ u))) + (inner ℝ p.1 (B_H₀ (ι_ref (Ψ_t' 0))) - p.2)
          rw [hL_Ψ u, LinearMap.map_add, hAffApply B_H₀, LinearMap.map_add, hAffApply B_H₀ (ι_ref (Ψ_t' 0))]
          have : B_H₀.linear (ι_ref (L_Ψ u)) + B_H₀.linear (ι_ref (Ψ_t' 0)) + B_H₀ 0 =
              B_H₀.linear (ι_ref (L_Ψ u)) + (B_H₀.linear (ι_ref (Ψ_t' 0)) + B_H₀ 0) := by abel
          rw [this, inner_add_right]
          ring
        have hvan_ball : ∀ u ∈ Metric.ball u_star r₀, L_p u + c_p = 0 := by
          intro u hu
          have hm := hball_H₀ hu
          rcases hm.2 with ⟨qu, hqu_H, hE_qu⟩
          have hQu : Q_s (Ψ_t' u) = qu := by
            change B_H₀ ((ι_ref ∘ Ψ_t') u) = qu
            rw [← hE_qu]; exact hInv_H₀ qu hqu_H
          have hle_u : inner ℝ p.1 (Q_s (Ψ_t' u)) ≤ p.2 := by rw [hQu]; exact hqu_H p hp
          have hge_u := hge (Ψ_t' u) (hΨ_maps u (hV₃_sub hm.1))
          rw [hQs_app] at hge_u
          rw [← hform u]
          linarith
        have hall := hBallVanish L_p c_p hvan_ball
        have hret := (hTetRetract t' (hCard4' t' ht'_mem) w hw).2
        have hval := hall (BraidClosure.mkR3 (w t'.2.1) (w t'.2.2.1) (w t'.2.2.2))
        rw [← hform] at hval
        dsimp only [Ψ_t'] at hval
        rw [hret] at hval
        linarith
    have hQs_inv : ∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset t'), E_box₁ (Q_s w) = ι_ref w := by
      let L_A : R3 →ₗ[ℝ] (Fin K₁.n → ℝ) :=
        A_star₀.linear.comp (B_H₀.linear.comp (ι_ref.comp L_Ψ)) - ι_ref.comp L_Ψ
      let c_A : Fin K₁.n → ℝ := A_star₀ (Q_s (Ψ_t' 0)) - ι_ref (Ψ_t' 0)
      have hform : ∀ u : R3, A_star₀ (Q_s (Ψ_t' u)) - ι_ref (Ψ_t' u) = L_A u + c_A := by
        intro u
        ext j
        dsimp only [Q_s, AffineMap.comp_apply, LinearMap.coe_toAffineMap, L_A, c_A]
        rw [hL_Ψ u, LinearMap.map_add, hAffApply B_H₀, LinearMap.map_add,
          hAffApply A_star₀, LinearMap.map_add, LinearMap.map_add,
          hAffApply B_H₀ (ι_ref (Ψ_t' 0)), hAffApply A_star₀ (B_H₀.linear (ι_ref (Ψ_t' 0)) + B_H₀ 0),
          LinearMap.map_add]
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, Pi.add_apply, Pi.sub_apply]
        ring
      have hvan_ball : ∀ u ∈ Metric.ball u_star r₀, L_A u + c_A = 0 := by
        intro u hu
        have hm := hball_H₀ hu
        rcases hm.2 with ⟨qu, hqu_H, hE_qu⟩
        have hQu : Q_s (Ψ_t' u) = qu := by
          change B_H₀ ((ι_ref ∘ Ψ_t') u) = qu
          rw [← hE_qu]; exact hInv_H₀ qu hqu_H
        rw [← hform u, hQu, ← hEq_A₀ hqu_H, hE_qu]
        exact sub_self _
      have hall := hBallVanish L_A c_A hvan_ball
      intro w hw
      rw [hEq_A₀ (hQs_poly w hw)]
      have hret := (hTetRetract t' (hCard4' t' ht'_mem) w hw).2
      have hval := hall (BraidClosure.mkR3 (w t'.2.1) (w t'.2.2.1) (w t'.2.2.2))
      rw [← hform] at hval
      dsimp only [Ψ_t'] at hval
      rw [hret] at hval
      exact sub_eq_zero.mp hval
    have hQs_z₁ : Q_s z₁ = q₁ := by
      have hEqE : E_box₁ (Q_s z₁) = E_box₁ q₁ := (hQs_inv z₁ hz₁_t').trans hEq_z₁.symm
      exact hInjE (hCellSubCube H₀ hH₀_mem (hQs_poly z₁ hz₁_t')) hq₁_1 hEqE
    have hAxisPlane : ∀ (i : Fin 3) (c : ℝ), c ∈ coords1D →
        (∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset t'), Q_s w i ≤ c) ∨
        (∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset t'), c ≤ Q_s w i) := by
      intro i c hc
      let v_i : R3 := arrAxisVec i
      have hv_in : v_i ∈ axisVecs := by
        fin_cases i <;> simp [v_i, arrAxisVec, axisVecs]
      have hp_sl : (v_i, c) ∈ slicePlanes := by
        refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨v_i, hv_in, ?_⟩)
        exact List.mem_map.mpr ⟨c, hc, rfl⟩
      have hv_inner : ∀ x : R3, inner ℝ v_i x = x i := by
        intro x; fin_cases i <;> simp [v_i, arrAxisVec, h_inner_mk]
      rcases hSignCell H₀ hH₀_mem (v_i, c) (List.mem_append_right _ hp_sl) with hle | hge
      · left; intro w hw; simpa only [hv_inner, hQs_app] using hle w hw
      · right; intro w hw; simpa only [hv_inner, hQs_app] using hge w hw
    have hQs_cube78 : ∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset t'), Q_s w ∈ closedCube3 (7 / 8) := by
      intro w hw i
      have hq1_i : -(3 / 4 : ℝ) ≤ q₁ i ∧ q₁ i ≤ 3 / 4 := abs_le.mp (hq₁_34 i)
      have hhi : Q_s w i ≤ 7 / 8 := by
        rcases hAxisPlane i (7 / 8) (by simp [coords1D]) with hle | hge
        · exact hle w hw
        · exfalso
          have hz := hge z₁ hz₁_t'
          rw [hQs_z₁] at hz
          linarith [hq1_i.2]
      have hlo : -(7 / 8 : ℝ) ≤ Q_s w i := by
        rcases hAxisPlane i (-(7 / 8)) (by simp [coords1D]) with hle | hge
        · exfalso
          have hz := hle z₁ hz₁_t'
          rw [hQs_z₁] at hz
          linarith [hq1_i.1]
        · exact hge w hw
      exact abs_le.mpr ⟨hlo, hhi⟩
    refine ⟨Q_s, ?_, ?_, ?_, ?_⟩
    · intro w hw
      exact ⟨hQs_cube78 w (hSimpMono hs'_sub hw), hQs_inv w (hSimpMono hs'_sub hw)⟩
    · intro i c hc
      have hc_in : c ∈ coords1D := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> simp [coords1D]
      rcases hAxisPlane i c hc_in with hle | hge
      · left; exact fun w hw => hle w (hSimpMono hs'_sub hw)
      · right; exact fun w hw => hge w (hSimpMono hs'_sub hw)
    · have hp_d1 : (BraidClosure.mkR3 1 (-1) 0, (0 : ℝ)) ∈ slicePlanes := by
        refine List.mem_append_right _ ?_; simp
      rcases hSignCell H₀ hH₀_mem (BraidClosure.mkR3 1 (-1) 0, 0) (List.mem_append_right _ hp_d1) with hle | hge
      · left
        intro w hw
        have h1 := hle w (hSimpMono hs'_sub hw)
        dsimp only at h1
        rw [hQs_app, h_inner_mk] at h1
        linarith
      · right
        intro w hw
        have h1 := hge w (hSimpMono hs'_sub hw)
        dsimp only at h1
        rw [hQs_app, h_inner_mk] at h1
        linarith
    · have hp_d2 : (BraidClosure.mkR3 1 1 0, (0 : ℝ)) ∈ slicePlanes := by
        refine List.mem_append_right _ ?_; simp
      rcases hSignCell H₀ hH₀_mem (BraidClosure.mkR3 1 1 0, 0) (List.mem_append_right _ hp_d2) with hle | hge
      · left
        intro w hw
        have h1 := hle w (hSimpMono hs'_sub hw)
        dsimp only at h1
        rw [hQs_app, h_inner_mk] at h1
        linarith
      · right
        intro w hw
        have h1 := hge w (hSimpMono hs'_sub hw)
        dsimp only at h1
        rw [hQs_app, h_inner_mk] at h1
        linarith

  
  have h_s2 :
      surf2Carrier K'.n tris_rem ⊆ K'.carrier ∧
      surf2Carrier K'.n tris_A_left ⊆ K'.carrier ∧
      surf2Carrier K'.n tris_A_right ⊆ K'.carrier ∧
      surf2Carrier K'.n tris_D_neg ⊆ K'.carrier ∧
      surf2Carrier K'.n tris_D_pos ⊆ K'.carrier ∧
      ι_ref '' surf2Carrier K'.n tris_rem = S_Cstar \ A_open ∧
      ι_ref '' surf2Carrier K'.n tris_A_left = E_box₁ '' A_left ∧
      ι_ref '' surf2Carrier K'.n tris_A_right = E_box₁ '' A_right ∧
      (∀ f' ∈ tris_rem, f' ∈ fc1SurfTris K' X₀') ∧
      List.Perm tris_pre (tris_rem ++ (tris_A_left ++ tris_A_right)) ∧
      List.Perm tris_post_active (tris_rem ++ (tris_D_neg ++ tris_D_pos)) := by
    clear hArr hCard4₁ hCard4' hShellDisj hObox_ex hPartE hCellsE hFuncs
      hGridFree hTetBranch hQ_box
    have hmk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun x y z => by simp [BraidClosure.mkR3]
    have hmk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun x y z => by simp [BraidClosure.mkR3]
    have hmk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun x y z => by simp [BraidClosure.mkR3]
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hCont_ι : Continuous ι_ref := LinearMap.continuous_of_finiteDimensional ι_ref

    have hSurfTrisInfo : ∀ (X : Finset (Fin K'.n)) (f' : Finset (Fin K'.n)),
        f' ∈ fc1SurfTris K' X →
        f' ⊆ X ∧ f'.card = 3 ∧ ∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t' := by
      intro X f' hf'
      rcases List.mem_filter.mp hf' with ⟨hpow, htet⟩
      rw [Finset.mem_toList, Finset.mem_powersetCard] at hpow
      exact ⟨hpow.1, hpow.2, of_decide_eq_true htet⟩
    have hSimpSubCar : ∀ (f' : Finset (Fin K'.n)),
        (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') →
        zhSimplexCarrier K'.n f' ⊆ K'.carrier := by
      rintro f' ⟨t', ht', hf'_sub⟩ w hw
      exact ⟨t', ht', hw.1, hw.2.1, fun i hi => hw.2.2 i (fun hf => hi (hf'_sub hf))⟩
    have hSubCarrierOf : ∀ (tris : List (Finset (Fin K'.n))) (X : Finset (Fin K'.n)),
        (∀ f' ∈ tris, f' ∈ fc1SurfTris K' X) →
        surf2Carrier K'.n tris ⊆ K'.carrier := by
      intro tris X hsub w ⟨f', hf', hw⟩
      exact hSimpSubCar f' (hSurfTrisInfo X f' (hsub f' hf')).2.2 hw
    have hSub_rem : surf2Carrier K'.n tris_rem ⊆ K'.carrier :=
      hSubCarrierOf tris_rem X₀_ref (fun f' hf' => (List.mem_filter.mp (List.mem_filter.mp hf').1).1)
    have hSub_AL : surf2Carrier K'.n tris_A_left ⊆ K'.carrier :=
      hSubCarrierOf tris_A_left X₀_ref (fun f' hf' => (List.mem_filter.mp (List.mem_filter.mp hf').1).1)
    have hSub_AR : surf2Carrier K'.n tris_A_right ⊆ K'.carrier :=
      hSubCarrierOf tris_A_right X₀_ref (fun f' hf' => (List.mem_filter.mp (List.mem_filter.mp hf').1).1)
    have hSub_Dn : surf2Carrier K'.n tris_D_neg ⊆ K'.carrier :=
      hSubCarrierOf tris_D_neg X₀' (fun f' hf' => (List.mem_filter.mp hf').1)
    have hSub_Dp : surf2Carrier K'.n tris_D_pos ⊆ K'.carrier :=
      hSubCarrierOf tris_D_pos X₀' (fun f' hf' => (List.mem_filter.mp hf').1)
    have hRem_in_post : ∀ f' ∈ tris_rem, f' ∈ fc1SurfTris K' X₀' := by
      intro f' hf'
      have hf'_pre : f' ∈ tris_pre := (List.mem_filter.mp hf').1
      have hf'_sub : ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all \ A_open :=
        @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hf').2
      rcases hSurfTrisInfo X₀_ref f' (List.mem_filter.mp hf'_pre).1 with ⟨_, hf'_card, htet⟩
      exact (hCore.2.2.2.2.2.2.2.1 f').mpr ⟨hf'_card, htet, Or.inl hf'_sub⟩

    have hCompactCube1 : IsCompact (closedCube3 1) := by
      have hClosed : IsClosed (closedCube3 1) := by
        have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
          ext x; simp [closedCube3]
        rw [hEq]
        exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosed ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ 1 := by
        intro i; have hi := hx i; have h0 := abs_nonneg (x i); nlinarith
      have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
      rw [Fin.sum_univ_three] at hnorm_sq
      have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
      have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
      have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
      have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
      have hnn := norm_nonneg x
      nlinarith
    let Img_E : Set (Fin K₁.n → ℝ) := E_box₁ '' closedCube3 1
    haveI : CompactSpace ↥(closedCube3 1) := isCompact_iff_compactSpace.mp hCompactCube1
    let e_box : ↥(closedCube3 1) ≃ ↥Img_E :=
      Equiv.ofBijective
        (fun q => ⟨E_box₁ q.1, ⟨q.1, q.2, rfl⟩⟩)
        ⟨fun q₁ q₂ h => Subtype.ext (hInjE q₁.2 q₂.2 (Subtype.ext_iff.mp h)),
         fun ⟨_, q, hq, hEq⟩ => ⟨⟨q, hq⟩, Subtype.ext hEq⟩⟩
    have hCont_Ed : Continuous ((closedCube3 1).domRestrict E_box₁) :=
      continuousOn_iff_continuous_domRestrict.mp hContE
    have hCont_ebox : Continuous ⇑e_box := by
      have hEq_e : ⇑e_box =
          fun q : ↥(closedCube3 1) => ⟨((closedCube3 1).domRestrict E_box₁) q, ⟨q.1, q.2, rfl⟩⟩ := rfl
      rw [hEq_e]
      exact hCont_Ed.subtype_mk (fun q => ⟨q.1, q.2, rfl⟩)
    have hCont_ebox_symm : Continuous ⇑e_box.symm :=
      hCont_ebox.continuous_symm_of_equiv_compact_to_t2
    let invE : (Fin K₁.n → ℝ) → R3 := fun z =>
      if hz : z ∈ Img_E then (e_box.symm ⟨z, hz⟩).1 else 0
    have hCont_invE : ContinuousOn invE Img_E := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEqDom : Img_E.domRestrict invE = fun z : ↥Img_E => (e_box.symm z).1 := by
        funext ⟨z, hz⟩
        change (if hz' : z ∈ Img_E then (e_box.symm ⟨z, hz'⟩).1 else 0) = (e_box.symm ⟨z, hz⟩).1
        exact dif_pos hz
      rw [hEqDom]
      exact continuous_subtype_val.comp hCont_ebox_symm
    have hMaps_invE : Set.MapsTo invE Img_E (closedCube3 1) := by
      intro z hz; dsimp only [invE]; rw [dif_pos hz]; exact (e_box.symm ⟨z, hz⟩).2
    have hRight_invE : ∀ z ∈ Img_E, E_box₁ (invE z) = z := by
      intro z hz; dsimp only [invE]; rw [dif_pos hz]
      exact Subtype.ext_iff.mp (e_box.apply_symm_apply ⟨z, hz⟩)
    have hLeft_invE : ∀ q ∈ closedCube3 1, invE (E_box₁ q) = q := by
      intro q hq
      have hz : E_box₁ q ∈ Img_E := ⟨q, hq, rfl⟩
      exact hInjE (hMaps_invE hz) hq (hRight_invE (E_box₁ q) hz)

    have hConvSimp : ∀ s : Finset (Fin K'.n), Convex ℝ (zhSimplexCarrier K'.n s) := by
      intro s x hx y hy a b ha hb hab
      refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hx.2.1, hy.2.1]
        linarith
      · intro i hi
        simp [hx.2.2 i hi, hy.2.2 i hi]
    have hSingleMem : ∀ {s : Finset (Fin K'.n)} {v : Fin K'.n}, v ∈ s →
        (Pi.single v (1 : ℝ) : Fin K'.n → ℝ) ∈ zhSimplexCarrier K'.n s := by
      intro s v hv
      refine ⟨fun i => by simp only [Pi.single_apply]; split_ifs <;> norm_num,
        by simp [Pi.single_apply], fun i hi => ?_⟩
      have hne : i ≠ v := fun h => hi (h ▸ hv)
      simp [hne]
    have hSignLock : ∀ (f' : Finset (Fin K'.n)) (φ : (Fin K'.n → ℝ) → ℝ) (c : ℝ),
        0 < c →
        ContinuousOn φ (zhSimplexCarrier K'.n f') →
        (∀ w ∈ zhSimplexCarrier K'.n f', |φ w| = c) →
        ∀ w₁ ∈ zhSimplexCarrier K'.n f', ∀ w₂ ∈ zhSimplexCarrier K'.n f', φ w₁ = φ w₂ := by
      intro f' φ c hc hCont_φ habs w₁ hw₁ w₂ hw₂
      have hPrec : IsPreconnected (φ '' zhSimplexCarrier K'.n f') :=
        (hConvSimp f').isPreconnected.image φ hCont_φ
      have hDisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi (0 : ℝ)) :=
        Set.disjoint_left.mpr (fun x hx1 hx2 => by linarith [Set.mem_Iio.mp hx1, Set.mem_Ioi.mp hx2])
      have hSub : φ '' zhSimplexCarrier K'.n f' ⊆ Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) := by
        rintro _ ⟨w, hw, rfl⟩
        have hne : φ w ≠ 0 := by
          intro h0; have := habs w hw; rw [h0, abs_zero] at this; linarith
        exact lt_or_gt_of_ne hne
      rcases IsPreconnected.subset_or_subset isOpen_Iio isOpen_Ioi hDisj hSub hPrec with hneg | hpos
      · have h1 : φ w₁ < 0 := hneg ⟨w₁, hw₁, rfl⟩
        have h2 : φ w₂ < 0 := hneg ⟨w₂, hw₂, rfl⟩
        have e1 := habs w₁ hw₁; rw [abs_of_neg h1] at e1
        have e2 := habs w₂ hw₂; rw [abs_of_neg h2] at e2
        linarith
      · have h1 : 0 < φ w₁ := hpos ⟨w₁, hw₁, rfl⟩
        have h2 : 0 < φ w₂ := hpos ⟨w₂, hw₂, rfl⟩
        have e1 := habs w₁ hw₁; rw [abs_of_pos h1] at e1
        have e2 := habs w₂ hw₂; rw [abs_of_pos h2] at e2
        linarith
    let g_col : (Fin K'.n → ℝ) → R3 := fun w => invE (ι_ref w)
    have hNoRimTri : ∀ f' : Finset (Fin K'.n),
        f'.card = 3 →
        zhSimplexCarrier K'.n f' ⊆ K'.carrier →
        (∀ w ∈ zhSimplexCarrier K'.n f',
          ∃ q ∈ closedCube3 1, max (|q 0|) (|q 1|) = 3 / 4 ∧ |q 2| = 3 / 4 ∧ E_box₁ q = ι_ref w) →
        False := by
      intro f' hf'_card hf'_car hrim
      have hMaps_ι : Set.MapsTo ι_ref (zhSimplexCarrier K'.n f') Img_E := by
        intro w hw
        rcases hrim w hw with ⟨q, hq1, _, _, hEq⟩
        exact ⟨q, hq1, hEq⟩
      have hCont_g : ContinuousOn g_col (zhSimplexCarrier K'.n f') :=
        hCont_invE.comp hCont_ι.continuousOn hMaps_ι
      have hInj_g : Set.InjOn g_col (zhSimplexCarrier K'.n f') := by
        intro w₁ hw₁ w₂ hw₂ hge
        have hE : E_box₁ (g_col w₁) = E_box₁ (g_col w₂) := congrArg E_box₁ hge
        rw [hRight_invE _ (hMaps_ι hw₁), hRight_invE _ (hMaps_ι hw₂)] at hE
        exact hInj_ref (hf'_car hw₁) (hf'_car hw₂) hE
      have hg_props : ∀ w ∈ zhSimplexCarrier K'.n f',
          max (|g_col w 0|) (|g_col w 1|) = 3 / 4 ∧ |g_col w 2| = 3 / 4 := by
        intro w hw
        rcases hrim w hw with ⟨q, hq1, hm, hz2, hEq⟩
        have hgq : g_col w = q := by
          dsimp only [g_col]; rw [← hEq, hLeft_invE q hq1]
        rw [hgq]; exact ⟨hm, hz2⟩
      have hz_const : ∀ w₁ ∈ zhSimplexCarrier K'.n f', ∀ w₂ ∈ zhSimplexCarrier K'.n f',
          g_col w₁ 2 = g_col w₂ 2 :=
        hSignLock f' (fun w => g_col w 2) (3 / 4) (by norm_num)
          ((hCont_coord 2).comp_continuousOn hCont_g) (fun w hw => (hg_props w hw).2)
      let scale2d : R3 → ℝ × ℝ := fun q => ((4 / 3 : ℝ) * q 0, (4 / 3 : ℝ) * q 1)
      have hCont_sc : Continuous scale2d :=
        (continuous_const.mul (hCont_coord 0)).prodMk (continuous_const.mul (hCont_coord 1))
      let g2d : (Fin K'.n → ℝ) → ℝ × ℝ := fun w => scale2d (g_col w)
      have hCont_g2d : ContinuousOn g2d (zhSimplexCarrier K'.n f') :=
        hCont_sc.comp_continuousOn hCont_g
      have hMaps_g2d : Set.MapsTo g2d (zhSimplexCarrier K'.n f')
          {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1} := by
        intro w hw
        have hm := (hg_props w hw).1
        change max (|(4 / 3 : ℝ) * g_col w 0|) (|(4 / 3 : ℝ) * g_col w 1|) = 1
        have ha0 : |(4 / 3 : ℝ) * g_col w 0| = (4 / 3) * |g_col w 0| := by
          rw [abs_mul, abs_of_pos (by norm_num)]
        have ha1 : |(4 / 3 : ℝ) * g_col w 1| = (4 / 3) * |g_col w 1| := by
          rw [abs_mul, abs_of_pos (by norm_num)]
        rw [ha0, ha1]
        rcases le_total (|g_col w 0|) (|g_col w 1|) with hle | hle
        · rw [max_eq_right hle] at hm
          rw [max_eq_right (by linarith : (4 / 3 : ℝ) * |g_col w 0| ≤ (4 / 3) * |g_col w 1|), hm]
          norm_num
        · rw [max_eq_left hle] at hm
          rw [max_eq_left (by linarith : (4 / 3 : ℝ) * |g_col w 1| ≤ (4 / 3) * |g_col w 0|), hm]
          norm_num
      have hInj_g2d : Set.InjOn g2d (zhSimplexCarrier K'.n f') := by
        intro w₁ hw₁ w₂ hw₂ heq
        have heq0 : (4 / 3 : ℝ) * g_col w₁ 0 = (4 / 3 : ℝ) * g_col w₂ 0 := congrArg Prod.fst heq
        have heq1 : (4 / 3 : ℝ) * g_col w₁ 1 = (4 / 3 : ℝ) * g_col w₂ 1 := congrArg Prod.snd heq
        have hg_eq : g_col w₁ = g_col w₂ := by
          ext i; fin_cases i
          · change g_col w₁ 0 = g_col w₂ 0; linarith
          · change g_col w₁ 1 = g_col w₂ 1; linarith
          · exact hz_const w₁ hw₁ w₂ hw₂
        exact hInj_g hw₁ hw₂ hg_eq
      exact (hTk.2.1 K'.n f' hf'_card).2 g2d hCont_g2d hMaps_g2d hInj_g2d

    have hDisj_rem_AL : ∀ f' : Finset (Fin K'.n), f' ∈ tris_rem → f' ∉ tris_A_left := by
      intro f' hrem hAL
      have hf'_pre : f' ∈ tris_pre := (List.mem_filter.mp hrem).1
      rcases hSurfTrisInfo X₀_ref f' (List.mem_filter.mp hf'_pre).1 with ⟨_, hf'_card, htet⟩
      have hsub_rem : ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all \ A_open :=
        @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hrem).2
      have hsub_AL : ι_ref '' zhSimplexCarrier K'.n f' ⊆ E_box₁ '' A_left :=
        @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hAL).2
      refine hNoRimTri f' hf'_card (hSimpSubCar f' htet) (fun w hw => ?_)
      rcases hsub_AL ⟨w, hw, rfl⟩ with ⟨q, ⟨hq1, hm, hq2_le, _⟩, hEq⟩
      have hnot_open : ι_ref w ∉ A_open := (hsub_rem ⟨w, hw, rfl⟩).2
      have hq2_eq : |q 2| = 3 / 4 := by
        by_contra hne
        exact hnot_open ⟨q, ⟨hq1, hm, lt_of_le_of_ne hq2_le hne⟩, hEq⟩
      exact ⟨q, hq1, hm, hq2_eq, hEq⟩
    have hDisj_rem_AR : ∀ f' : Finset (Fin K'.n), f' ∈ tris_rem → f' ∉ tris_A_right := by
      intro f' hrem hAR
      have hf'_pre : f' ∈ tris_pre := (List.mem_filter.mp hrem).1
      rcases hSurfTrisInfo X₀_ref f' (List.mem_filter.mp hf'_pre).1 with ⟨_, hf'_card, htet⟩
      have hsub_rem : ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all \ A_open :=
        @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hrem).2
      have hsub_AR : ι_ref '' zhSimplexCarrier K'.n f' ⊆ E_box₁ '' A_right :=
        @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hAR).2
      refine hNoRimTri f' hf'_card (hSimpSubCar f' htet) (fun w hw => ?_)
      rcases hsub_AR ⟨w, hw, rfl⟩ with ⟨q, ⟨hq1, hm, hq2_le, _⟩, hEq⟩
      have hnot_open : ι_ref w ∉ A_open := (hsub_rem ⟨w, hw, rfl⟩).2
      have hq2_eq : |q 2| = 3 / 4 := by
        by_contra hne
        exact hnot_open ⟨q, ⟨hq1, hm, lt_of_le_of_ne hq2_le hne⟩, hEq⟩
      exact ⟨q, hq1, hm, hq2_eq, hEq⟩
    have hDisj_AL_AR : ∀ f' : Finset (Fin K'.n), f' ∈ tris_A_left → f' ∉ tris_A_right := by
      intro f' hAL hAR
      have hf'_pre : f' ∈ tris_pre := (List.mem_filter.mp hAL).1
      rcases hSurfTrisInfo X₀_ref f' (List.mem_filter.mp hf'_pre).1 with ⟨_, hf'_card, htet⟩
      have hf'_car := hSimpSubCar f' htet
      have hsub_AL : ι_ref '' zhSimplexCarrier K'.n f' ⊆ E_box₁ '' A_left :=
        @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hAL).2
      have hsub_AR : ι_ref '' zhSimplexCarrier K'.n f' ⊆ E_box₁ '' A_right :=
        @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hAR).2
      have hMaps_ι : Set.MapsTo ι_ref (zhSimplexCarrier K'.n f') Img_E := by
        intro w hw
        rcases hsub_AL ⟨w, hw, rfl⟩ with ⟨q, hqL, hEq⟩
        exact ⟨q, hqL.1, hEq⟩
      have hCont_g : ContinuousOn g_col (zhSimplexCarrier K'.n f') :=
        hCont_invE.comp hCont_ι.continuousOn hMaps_ι
      have hInj_g : Set.InjOn g_col (zhSimplexCarrier K'.n f') := by
        intro w₁ hw₁ w₂ hw₂ hge
        have hE : E_box₁ (g_col w₁) = E_box₁ (g_col w₂) := congrArg E_box₁ hge
        rw [hRight_invE _ (hMaps_ι hw₁), hRight_invE _ (hMaps_ι hw₂)] at hE
        exact hInj_ref (hf'_car hw₁) (hf'_car hw₂) hE
      have hg01 : ∀ w ∈ zhSimplexCarrier K'.n f', g_col w 0 = 0 ∧ |g_col w 1| = 3 / 4 := by
        intro w hw
        rcases hsub_AL ⟨w, hw, rfl⟩ with ⟨qL, ⟨hqL1, hmL, _, hqL0⟩, hEqL⟩
        rcases hsub_AR ⟨w, hw, rfl⟩ with ⟨qR, ⟨hqR1, _, _, hqR0⟩, hEqR⟩
        have hgL : g_col w = qL := by dsimp only [g_col]; rw [← hEqL, hLeft_invE qL hqL1]
        have hgR : g_col w = qR := by dsimp only [g_col]; rw [← hEqR, hLeft_invE qR hqR1]
        have h0 : g_col w 0 = 0 := by linarith [congrArg (fun x : R3 => x 0) hgL, congrArg (fun x : R3 => x 0) hgR]
        have h1 : |g_col w 1| = 3 / 4 := by
          rw [← hgL] at hmL
          rw [h0, abs_zero, max_eq_right (abs_nonneg _)] at hmL
          exact hmL
        exact ⟨h0, h1⟩
      have hy_const : ∀ w₁ ∈ zhSimplexCarrier K'.n f', ∀ w₂ ∈ zhSimplexCarrier K'.n f',
          g_col w₁ 1 = g_col w₂ 1 :=
        hSignLock f' (fun w => g_col w 1) (3 / 4) (by norm_num)
          ((hCont_coord 1).comp_continuousOn hCont_g) (fun w hw => (hg01 w hw).2)
      have hInj_z : Set.InjOn (fun w => g_col w 2) (zhSimplexCarrier K'.n f') := by
        intro w₁ hw₁ w₂ hw₂ hz
        have hg_eq : g_col w₁ = g_col w₂ := by
          ext i; fin_cases i
          · change g_col w₁ 0 = g_col w₂ 0; rw [(hg01 w₁ hw₁).1, (hg01 w₂ hw₂).1]
          · exact hy_const w₁ hw₁ w₂ hw₂
          · exact hz
        exact hInj_g hw₁ hw₂ hg_eq
      exact (hTk.2.1 K'.n f' hf'_card).1 (fun w => g_col w 2)
        ((hCont_coord 2).comp_continuousOn hCont_g) hInj_z
    have hDisj_rem_Dn : ∀ f' : Finset (Fin K'.n), f' ∈ tris_rem → f' ∉ tris_D_neg := by
      intro f' hrem hDn
      have hf'_pre : f' ∈ tris_pre := (List.mem_filter.mp hrem).1
      rcases hSurfTrisInfo X₀_ref f' (List.mem_filter.mp hf'_pre).1 with ⟨_, hf'_card, htet⟩
      have hsub_rem : ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all \ A_open :=
        @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hrem).2
      have hsub_Dn : ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_neg :=
        @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hDn).2
      refine hNoRimTri f' hf'_card (hSimpSubCar f' htet) (fun w hw => ?_)
      rcases hsub_Dn ⟨w, hw, rfl⟩ with ⟨q, ⟨hq1, _, hq2⟩, hEq⟩
      have hS : E_box₁ q ∈ S_all := by rw [hEq]; exact (hsub_rem ⟨w, hw, rfl⟩).1
      have hm : max (|q 0|) (|q 1|) = 3 / 4 := (hE_Sall q hq1).mp hS
      have hq2_abs : |q 2| = 3 / 4 := by rw [hq2]; norm_num
      exact ⟨q, hq1, hm, hq2_abs, hEq⟩
    have hDisj_rem_Dp : ∀ f' : Finset (Fin K'.n), f' ∈ tris_rem → f' ∉ tris_D_pos := by
      intro f' hrem hDp
      have hf'_pre : f' ∈ tris_pre := (List.mem_filter.mp hrem).1
      rcases hSurfTrisInfo X₀_ref f' (List.mem_filter.mp hf'_pre).1 with ⟨_, hf'_card, htet⟩
      have hsub_rem : ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all \ A_open :=
        @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hrem).2
      have hsub_Dp : ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_pos :=
        @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hDp).2
      refine hNoRimTri f' hf'_card (hSimpSubCar f' htet) (fun w hw => ?_)
      rcases hsub_Dp ⟨w, hw, rfl⟩ with ⟨q, ⟨hq1, _, hq2⟩, hEq⟩
      have hS : E_box₁ q ∈ S_all := by rw [hEq]; exact (hsub_rem ⟨w, hw, rfl⟩).1
      have hm : max (|q 0|) (|q 1|) = 3 / 4 := (hE_Sall q hq1).mp hS
      have hq2_abs : |q 2| = 3 / 4 := by rw [hq2]; norm_num
      exact ⟨q, hq1, hm, hq2_abs, hEq⟩
    have hDisj_Dn_Dp : ∀ f' : Finset (Fin K'.n), f' ∈ tris_D_neg → f' ∉ tris_D_pos := by
      intro f' hDn hDp
      rcases hSurfTrisInfo X₀' f' (List.mem_filter.mp hDn).1 with ⟨_, hf'_card, _⟩
      rcases Finset.card_pos.mp (by omega : 0 < f'.card) with ⟨v₀, hv₀⟩
      have hsub_Dn : ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_neg :=
        @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hDn).2
      have hsub_Dp : ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_pos :=
        @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hDp).2
      rcases hsub_Dn ⟨Pi.single v₀ 1, hSingleMem hv₀, rfl⟩ with ⟨q₁, ⟨hq₁, _, hq₁2⟩, hEq₁⟩
      rcases hsub_Dp ⟨Pi.single v₀ 1, hSingleMem hv₀, rfl⟩ with ⟨q₂, ⟨hq₂, _, hq₂2⟩, hEq₂⟩
      have hq_eq : q₁ = q₂ := hInjE hq₁ hq₂ (hEq₁.trans hEq₂.symm)
      have h2 : q₁ 2 = q₂ 2 := congrArg (fun x : R3 => x 2) hq_eq
      linarith

    have hNodup_surf : ∀ X : Finset (Fin K'.n), (fc1SurfTris K' X).Nodup :=
      fun X => (Finset.nodup_toList _).filter _
    have hNodup_pre : tris_pre.Nodup := (hNodup_surf X₀_ref).filter _
    have hNodup_rem : tris_rem.Nodup := hNodup_pre.filter _
    have hNodup_AL : tris_A_left.Nodup := hNodup_pre.filter _
    have hNodup_AR : tris_A_right.Nodup := hNodup_pre.filter _
    have hNodup_Dn : tris_D_neg.Nodup := (hNodup_surf X₀').filter _
    have hNodup_Dp : tris_D_pos.Nodup := (hNodup_surf X₀').filter _
    have hNodup_post : tris_post_active.Nodup := (hNodup_surf X₀').filter _

    have hNodup_ALAR : (tris_A_left ++ tris_A_right).Nodup :=
      List.nodup_append'.mpr ⟨hNodup_AL, hNodup_AR, fun f' h1 h2 => hDisj_AL_AR f' h1 h2⟩
    have hNodup_pre_rhs : (tris_rem ++ (tris_A_left ++ tris_A_right)).Nodup := by
      refine List.nodup_append'.mpr ⟨hNodup_rem, hNodup_ALAR, fun f' hrem hmem => ?_⟩
      rcases List.mem_append.mp hmem with hAL | hAR
      · exact hDisj_rem_AL f' hrem hAL
      · exact hDisj_rem_AR f' hrem hAR
    have hPerm_pre : List.Perm tris_pre (tris_rem ++ (tris_A_left ++ tris_A_right)) := by
      refine List.perm_of_nodup_nodup_toFinset_eq hNodup_pre hNodup_pre_rhs ?_
      ext f'
      simp only [List.mem_toFinset, List.mem_append]
      constructor
      · intro hf'_pre
        have hf'_ref : f' ∈ fc1SurfTris K' X₀_ref := (List.mem_filter.mp hf'_pre).1
        rcases hCore.2.2.2.2.2.2.2.2.2 f' hf'_ref with h1 | h2 | h3
        · exact Or.inl (List.mem_filter.mpr ⟨hf'_pre, @decide_eq_true _ (Classical.propDecidable _) h1⟩)
        · exact Or.inr (Or.inl (List.mem_filter.mpr ⟨hf'_pre, @decide_eq_true _ (Classical.propDecidable _) h2⟩))
        · exact Or.inr (Or.inr (List.mem_filter.mpr ⟨hf'_pre, @decide_eq_true _ (Classical.propDecidable _) h3⟩))
      · rintro (hrem | hAL | hAR)
        · exact (List.mem_filter.mp hrem).1
        · exact (List.mem_filter.mp hAL).1
        · exact (List.mem_filter.mp hAR).1

    have hNodup_DnDp : (tris_D_neg ++ tris_D_pos).Nodup :=
      List.nodup_append'.mpr ⟨hNodup_Dn, hNodup_Dp, fun f' h1 h2 => hDisj_Dn_Dp f' h1 h2⟩
    have hNodup_post_rhs : (tris_rem ++ (tris_D_neg ++ tris_D_pos)).Nodup := by
      refine List.nodup_append'.mpr ⟨hNodup_rem, hNodup_DnDp, fun f' hrem hmem => ?_⟩
      rcases List.mem_append.mp hmem with hDn | hDp
      · exact hDisj_rem_Dn f' hrem hDn
      · exact hDisj_rem_Dp f' hrem hDp
    have hMemComp : ∀ (X : Finset (Fin K'.n)) (v u : Fin K'.n),
        u ∈ fc1CompVerts K' X v ↔
          u ∈ X ∧ Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K' X)) v u :=
      fun X v u => @Finset.mem_filter _ _ (Classical.decPred _) X u
    have hRTGSymm : ∀ {tris : List (Finset (Fin K'.n))} {u v : Fin K'.n},
        Relation.ReflTransGen (fc1SurfAdj tris) u v →
        Relation.ReflTransGen (fc1SurfAdj tris) v u := by
      intro tris u v h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | head hab _ ih =>
        rcases hab with ⟨f, hf, ha, hb⟩
        exact ih.tail ⟨f, hf, hb, ha⟩
    have hCompEqOfInter : ∀ {C₁ C₂ : Finset (Fin K'.n)},
        C₁ ∈ fc1SurfComps K' X₀_ref →
        C₂ ∈ fc1SurfComps K' X₀_ref →
        ∀ u : Fin K'.n, u ∈ C₁ → u ∈ C₂ → C₁ = C₂ := by
      intro C₁ C₂ hC₁ hC₂ u hu₁ hu₂
      rcases Finset.mem_image.mp hC₁ with ⟨v₁, _, rfl⟩
      rcases Finset.mem_image.mp hC₂ with ⟨v₂, _, rfl⟩
      rcases (hMemComp X₀_ref v₁ u).mp hu₁ with ⟨_, hr₁⟩
      rcases (hMemComp X₀_ref v₂ u).mp hu₂ with ⟨_, hr₂⟩
      have hv₁₂ : Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K' X₀_ref)) v₁ v₂ :=
        hr₁.trans (hRTGSymm hr₂)
      have hv₂₁ : Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K' X₀_ref)) v₂ v₁ :=
        hr₂.trans (hRTGSymm hr₁)
      ext x
      rw [hMemComp, hMemComp]
      exact ⟨fun ⟨hx, h⟩ => ⟨hx, hv₂₁.trans h⟩, fun ⟨hx, h⟩ => ⟨hx, hv₁₂.trans h⟩⟩
    have hPerm_post : List.Perm tris_post_active (tris_rem ++ (tris_D_neg ++ tris_D_pos)) := by
      refine List.perm_of_nodup_nodup_toFinset_eq hNodup_post hNodup_post_rhs ?_
      ext f'
      simp only [List.mem_toFinset, List.mem_append]
      constructor
      · intro hf'_act
        rcases List.mem_filter.mp hf'_act with ⟨hf'_surf, hf'_disj_b⟩
        have hf'_disj : Disjoint f' (bystanders.biUnion id) := of_decide_eq_true hf'_disj_b
        rcases (hCore.2.2.2.2.2.2.2.1 f').mp hf'_surf with ⟨hf'_card, htet, hrem_sub | hDn_sub | hDp_sub⟩
        · left
          have hf'_ref : f' ∈ fc1SurfTris K' X₀_ref :=
            (hCore.2.2.2.2.2.1 f').mpr ⟨hf'_card, htet, fun z hz => (hrem_sub hz).1⟩
          have hf'_Xref : f' ⊆ X₀_ref := (hSurfTrisInfo X₀_ref f' hf'_ref).1
          rcases Finset.card_pos.mp (by omega : 0 < f'.card) with ⟨v₀, hv₀_f'⟩
          have hv₀_X : v₀ ∈ X₀_ref := hf'_Xref hv₀_f'
          let C_v := fc1CompVerts K' X₀_ref v₀
          have hCv_mem : C_v ∈ fc1SurfComps K' X₀_ref := Finset.mem_image_of_mem _ hv₀_X
          have hv₀_Cv : v₀ ∈ C_v := (hMemComp X₀_ref v₀ v₀).mpr ⟨hv₀_X, Relation.ReflTransGen.refl⟩
          have hf'_sub_Cv : f' ⊆ C_v := by
            intro u hu_f'
            exact (hMemComp X₀_ref v₀ u).mpr ⟨hf'_Xref hu_f',
              Relation.ReflTransGen.single ⟨f', hf'_ref, hv₀_f', hu_f'⟩⟩
          have hCv_eq : C_v = C_star_ref := by
            by_contra hne
            have hCv_bys : C_v ∈ bystanders := by
              rw [hBys_eq]; exact Finset.mem_erase.mpr ⟨hne, hCv_mem⟩
            have hv₀_bi : v₀ ∈ bystanders.biUnion id :=
              Finset.mem_biUnion.mpr ⟨C_v, hCv_bys, hv₀_Cv⟩
            exact Finset.disjoint_left.mp hf'_disj hv₀_f' hv₀_bi
          have hf'_pre : f' ∈ tris_pre :=
            List.mem_filter.mpr ⟨hf'_ref, decide_eq_true (hCv_eq ▸ hf'_sub_Cv)⟩
          exact List.mem_filter.mpr ⟨hf'_pre, @decide_eq_true _ (Classical.propDecidable _) hrem_sub⟩
        · exact Or.inr (Or.inl (List.mem_filter.mpr ⟨hf'_surf,
            @decide_eq_true _ (Classical.propDecidable _) hDn_sub⟩))
        · exact Or.inr (Or.inr (List.mem_filter.mpr ⟨hf'_surf,
            @decide_eq_true _ (Classical.propDecidable _) hDp_sub⟩))
      · rintro (hrem | hDn | hDp)
        · have hf'_post := hRem_in_post f' hrem
          have hf'_pre : f' ∈ tris_pre := (List.mem_filter.mp hrem).1
          have hf'_Cstar : f' ⊆ C_star_ref := of_decide_eq_true (List.mem_filter.mp hf'_pre).2
          have hf'_disj : Disjoint f' (bystanders.biUnion id) := by
            refine Finset.disjoint_left.mpr (fun u hu_f' hu_bi => ?_)
            rcases Finset.mem_biUnion.mp hu_bi with ⟨C_r, hCr_bys, hu_Cr⟩
            rw [hBys_eq] at hCr_bys
            rcases Finset.mem_erase.mp hCr_bys with ⟨hCr_ne, hCr_mem⟩
            exact hCr_ne (hCompEqOfInter hCr_mem hCstar_mem u hu_Cr (hf'_Cstar hu_f'))
          exact List.mem_filter.mpr ⟨hf'_post, decide_eq_true hf'_disj⟩
        · have hf'_post : f' ∈ fc1SurfTris K' X₀' := (List.mem_filter.mp hDn).1
          have hsub_Dn : ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_neg :=
            @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hDn).2
          have hf'_disj : Disjoint f' (bystanders.biUnion id) := by
            refine Finset.disjoint_left.mpr (fun u hu_f' hu_bi => ?_)
            rcases Finset.mem_biUnion.mp hu_bi with ⟨C_r, hCr_bys, hu_Cr⟩
            have hf'_sub_Cr : f' ⊆ C_r :=
              (hBys_props C_r hCr_bys).2.2 f' hf'_post ⟨u, Finset.mem_inter.mpr ⟨hu_f', hu_Cr⟩⟩
            have hf'_in_Cr : f' ∈ (fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C_r)) :=
              List.mem_filter.mpr ⟨hf'_post, decide_eq_true hf'_sub_Cr⟩
            have hz_Cr : ι_ref (Pi.single u 1) ∈
                ι_ref '' surf2Carrier K'.n ((fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C_r))) :=
              ⟨Pi.single u 1, ⟨f', hf'_in_Cr, hSingleMem hu_f'⟩, rfl⟩
            rcases hsub_Dn ⟨Pi.single u 1, hSingleMem hu_f', rfl⟩ with ⟨q, hqD, hEq⟩
            have hz_box : ι_ref (Pi.single u 1) ∈ E_box₁ '' closedCube3 1 := ⟨q, hqD.1, hEq⟩
            exact Set.disjoint_left.mp (hBys_props C_r hCr_bys).2.1 hz_Cr hz_box
          exact List.mem_filter.mpr ⟨hf'_post, decide_eq_true hf'_disj⟩
        · have hf'_post : f' ∈ fc1SurfTris K' X₀' := (List.mem_filter.mp hDp).1
          have hsub_Dp : ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_pos :=
            @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hDp).2
          have hf'_disj : Disjoint f' (bystanders.biUnion id) := by
            refine Finset.disjoint_left.mpr (fun u hu_f' hu_bi => ?_)
            rcases Finset.mem_biUnion.mp hu_bi with ⟨C_r, hCr_bys, hu_Cr⟩
            have hf'_sub_Cr : f' ⊆ C_r :=
              (hBys_props C_r hCr_bys).2.2 f' hf'_post ⟨u, Finset.mem_inter.mpr ⟨hu_f', hu_Cr⟩⟩
            have hf'_in_Cr : f' ∈ (fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C_r)) :=
              List.mem_filter.mpr ⟨hf'_post, decide_eq_true hf'_sub_Cr⟩
            have hz_Cr : ι_ref (Pi.single u 1) ∈
                ι_ref '' surf2Carrier K'.n ((fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C_r))) :=
              ⟨Pi.single u 1, ⟨f', hf'_in_Cr, hSingleMem hu_f'⟩, rfl⟩
            rcases hsub_Dp ⟨Pi.single u 1, hSingleMem hu_f', rfl⟩ with ⟨q, hqD, hEq⟩
            have hz_box : ι_ref (Pi.single u 1) ∈ E_box₁ '' closedCube3 1 := ⟨q, hqD.1, hEq⟩
            exact Set.disjoint_left.mp (hBys_props C_r hCr_bys).2.1 hz_Cr hz_box
          exact List.mem_filter.mpr ⟨hf'_post, decide_eq_true hf'_disj⟩

    have hCompSimp : ∀ s : Finset (Fin K'.n), IsCompact (zhSimplexCarrier K'.n s) := by
      intro s
      have hBox : IsCompact (Set.univ.pi fun _ : Fin K'.n => Set.Icc (0 : ℝ) 1) :=
        isCompact_univ_pi (fun _ => isCompact_Icc)
      have hCl : IsClosed (zhSimplexCarrier K'.n s) := by
        have hEq : zhSimplexCarrier K'.n s =
            (⋂ i : Fin K'.n, {w : Fin K'.n → ℝ | 0 ≤ w i}) ∩
            {w : Fin K'.n → ℝ | (∑ i : Fin K'.n, w i) = 1} ∩
            (⋂ i : Fin K'.n, {w : Fin K'.n → ℝ | i ∉ s → w i = 0}) := by
          ext w; simp only [zhSimplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]; tauto
        rw [hEq]
        refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)).inter
          (isClosed_iInter fun i => ?_)
        by_cases hi : i ∈ s
        · have : {w : Fin K'.n → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [hi]
          rw [this]; exact isClosed_univ
        · have : {w : Fin K'.n → ℝ | i ∉ s → w i = 0} = {w : Fin K'.n → ℝ | w i = 0} := by ext w; simp [hi]
          rw [this]; exact isClosed_eq (continuous_apply i) continuous_const
      refine hBox.of_isClosed_subset hCl ?_
      intro w hw i _
      exact ⟨hw.1 i, by calc w i ≤ ∑ j : Fin K'.n, w j :=
          Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
        _ = 1 := hw.2.1⟩
    have hImgSurfClosed : ∀ tris : List (Finset (Fin K'.n)),
        IsClosed (ι_ref '' surf2Carrier K'.n tris) := by
      intro tris
      have hEq : surf2Carrier K'.n tris = ⋃ f' ∈ tris.toFinset, zhSimplexCarrier K'.n f' := by
        ext w
        simp only [surf2Carrier, Set.mem_ofPred_eq, Set.mem_iUnion, List.mem_toFinset]
        exact ⟨fun ⟨f', hf', hw⟩ => ⟨f', hf', hw⟩, fun ⟨f', hf', hw⟩ => ⟨f', hf', hw⟩⟩
      have hComp : IsCompact (surf2Carrier K'.n tris) := by
        rw [hEq]
        exact tris.toFinset.isCompact_biUnion (fun f' _ => hCompSimp f')
      exact (hComp.image hCont_ι).isClosed

    let C_rem : Set (Fin K₁.n → ℝ) := ι_ref '' surf2Carrier K'.n tris_rem
    let C_L : Set (Fin K₁.n → ℝ) := ι_ref '' surf2Carrier K'.n tris_A_left
    let C_R : Set (Fin K₁.n → ℝ) := ι_ref '' surf2Carrier K'.n tris_A_right
    have hCl_Crem : IsClosed C_rem := hImgSurfClosed tris_rem
    have hCl_CL : IsClosed C_L := hImgSurfClosed tris_A_left
    have hCl_CR : IsClosed C_R := hImgSurfClosed tris_A_right

    have hUnion_SCstar : S_Cstar = C_rem ∪ C_L ∪ C_R := by
      have hSurfUnion : surf2Carrier K'.n tris_pre =
          surf2Carrier K'.n tris_rem ∪ surf2Carrier K'.n tris_A_left ∪ surf2Carrier K'.n tris_A_right := by
        ext w
        simp only [surf2Carrier, Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · rintro ⟨f', hf', hw⟩
          have hmem := hPerm_pre.mem_iff.mp hf'
          rcases List.mem_append.mp hmem with hrem | hrest
          · exact Or.inl (Or.inl ⟨f', hrem, hw⟩)
          · rcases List.mem_append.mp hrest with hAL | hAR
            · exact Or.inl (Or.inr ⟨f', hAL, hw⟩)
            · exact Or.inr ⟨f', hAR, hw⟩
        · rintro ((⟨f', hrem, hw⟩ | ⟨f', hAL, hw⟩) | ⟨f', hAR, hw⟩)
          · exact ⟨f', hPerm_pre.mem_iff.mpr (List.mem_append_left _ hrem), hw⟩
          · exact ⟨f', hPerm_pre.mem_iff.mpr (List.mem_append_right _ (List.mem_append_left _ hAL)), hw⟩
          · exact ⟨f', hPerm_pre.mem_iff.mpr (List.mem_append_right _ (List.mem_append_right _ hAR)), hw⟩
      rw [← hImg_pre, hSurfUnion, Set.image_union, Set.image_union]
    have hSub_Crem : C_rem ⊆ S_Cstar \ A_open := by
      rintro _ ⟨w, ⟨f', hf', hw⟩, rfl⟩
      have hf'_pre : f' ∈ tris_pre := (List.mem_filter.mp hf').1
      have hsub : ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all \ A_open :=
        @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hf').2
      have hz_SC : ι_ref w ∈ S_Cstar := by
        rw [← hImg_pre]; exact ⟨w, ⟨f', hf'_pre, hw⟩, rfl⟩
      exact ⟨hz_SC, (hsub ⟨w, hw, rfl⟩).2⟩
    have hSub_CL : C_L ⊆ E_box₁ '' A_left := by
      rintro _ ⟨w, ⟨f', hf', hw⟩, rfl⟩
      exact (@of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hf').2) ⟨w, hw, rfl⟩
    have hSub_CR : C_R ⊆ E_box₁ '' A_right := by
      rintro _ ⟨w, ⟨f', hf', hw⟩, rfl⟩
      exact (@of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hf').2) ⟨w, hw, rfl⟩

    have hCar_rem : C_rem = S_Cstar \ A_open := by
      apply Set.Subset.antisymm hSub_Crem
      intro z ⟨hz_SC, hz_not_open⟩
      by_cases hz_ALR : z ∈ E_box₁ '' A_left ∨ z ∈ E_box₁ '' A_right
      · have hex_q : ∃ q₀ : R3, q₀ ∈ closedCube3 1 ∧ max (|q₀ 0|) (|q₀ 1|) = 3 / 4 ∧
            |q₀ 2| ≤ 3 / 4 ∧ E_box₁ q₀ = z := by
          rcases hz_ALR with ⟨q, ⟨hq1, hm, hq2, _⟩, hEq⟩ | ⟨q, ⟨hq1, hm, hq2, _⟩, hEq⟩
          · exact ⟨q, hq1, hm, hq2, hEq⟩
          · exact ⟨q, hq1, hm, hq2, hEq⟩
        rcases hex_q with ⟨q₀, hq₀_1, hq₀_m, hq₀_2le, hEq_q₀⟩
        have hq₀_2eq : |q₀ 2| = 3 / 4 := by
          by_contra hne
          exact hz_not_open ⟨q₀, ⟨hq₀_1, hq₀_m, lt_of_le_of_ne hq₀_2le hne⟩, hEq_q₀⟩
        let σ_z : ℝ := if 0 ≤ q₀ 2 then 1 else -1
        have h_z_shift : ∀ t : ℝ, 0 ≤ t → |q₀ 2 + σ_z * t| = 3 / 4 + t := by
          intro t ht
          dsimp only [σ_z]
          split_ifs with hnn
          · have hq2_val : q₀ 2 = 3 / 4 := by rw [abs_of_nonneg hnn] at hq₀_2eq; exact hq₀_2eq
            rw [hq2_val, one_mul, abs_of_pos (by linarith)]
          · have hneg : q₀ 2 < 0 := lt_of_not_ge hnn
            have hq2_val : q₀ 2 = -(3 / 4) := by
              rw [abs_of_neg hneg] at hq₀_2eq; linarith
            have hsum : q₀ 2 + (-1 : ℝ) * t = -(3 / 4 + t) := by rw [hq2_val]; ring
            rw [hsum, abs_neg, abs_of_pos (by linarith)]
        let γ_v : ℝ → R3 := fun t => BraidClosure.mkR3 (q₀ 0) (q₀ 1) (q₀ 2 + σ_z * t)
        have hCont_γv : Continuous γ_v := by
          refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi (fun i => ?_))
          fin_cases i
          · exact continuous_const
          · exact continuous_const
          · exact continuous_const.add (continuous_const.mul continuous_id)
        have hMaps_γv : Set.MapsTo γ_v (Set.Icc (0 : ℝ) (1 / 4)) (closedCube3 1) := by
          intro t ht i
          fin_cases i
          · exact hq₀_1 0
          · exact hq₀_1 1
          · change |q₀ 2 + σ_z * t| ≤ 1
            rw [h_z_shift t ht.1]; linarith [ht.2]
        have hCont_Eγ : ContinuousOn (E_box₁ ∘ γ_v) (Set.Icc (0 : ℝ) (1 / 4)) :=
          hContE.comp hCont_γv.continuousOn hMaps_γv
        have hIoo_in : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 4), (E_box₁ ∘ γ_v) t ∈ C_rem := by
          intro t ht
          have hcube : γ_v t ∈ closedCube3 1 := hMaps_γv ⟨le_of_lt ht.1, le_of_lt ht.2⟩
          have hm_t : max (|(γ_v t) 0|) (|(γ_v t) 1|) = 3 / 4 := by
            change max (|(BraidClosure.mkR3 (q₀ 0) (q₀ 1) (q₀ 2 + σ_z * t)) 0|)
              (|(BraidClosure.mkR3 (q₀ 0) (q₀ 1) (q₀ 2 + σ_z * t)) 1|) = 3 / 4
            rw [hmk0, hmk1]; exact hq₀_m
          have hz_SC_t : E_box₁ (γ_v t) ∈ S_Cstar := hE_SCstar (γ_v t) hcube hm_t
          have hz2_gt : (3 / 4 : ℝ) < |(γ_v t) 2| := by
            change 3 / 4 < |(BraidClosure.mkR3 (q₀ 0) (q₀ 1) (q₀ 2 + σ_z * t)) 2|
            rw [hmk2, h_z_shift t (le_of_lt ht.1)]; linarith [ht.1]
          have hnot_CL : E_box₁ (γ_v t) ∉ C_L := by
            intro hin
            rcases hSub_CL hin with ⟨q', ⟨hq'1, _, hq'2, _⟩, hEq'⟩
            have heq := hInjE hq'1 hcube hEq'
            rw [heq] at hq'2; linarith
          have hnot_CR : E_box₁ (γ_v t) ∉ C_R := by
            intro hin
            rcases hSub_CR hin with ⟨q', ⟨hq'1, _, hq'2, _⟩, hEq'⟩
            have heq := hInjE hq'1 hcube hEq'
            rw [heq] at hq'2; linarith
          rw [hUnion_SCstar] at hz_SC_t
          rcases hz_SC_t with (hrem | hL) | hR
          · exact hrem
          · exact False.elim (hnot_CL hL)
          · exact False.elim (hnot_CR hR)
        have h0_cl : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) (1 / 4)) := by
          rw [closure_Ioo (by norm_num)]; exact ⟨le_rfl, by norm_num⟩
        have hlim := (hCont_Eγ.continuousWithinAt ⟨le_rfl, by norm_num⟩).mono
          Set.Ioo_subset_Icc_self |>.mem_closure h0_cl hIoo_in
        rw [hCl_Crem.closure_eq] at hlim
        have h0_eq : γ_v 0 = q₀ := by
          ext i; fin_cases i
          · exact hmk0 _ _ _
          · exact hmk1 _ _ _
          · change (BraidClosure.mkR3 (q₀ 0) (q₀ 1) (q₀ 2 + σ_z * 0)) 2 = q₀ 2
            rw [hmk2, mul_zero, add_zero]
        have hE0 : E_box₁ (γ_v 0) ∈ C_rem := hlim
        rwa [h0_eq, hEq_q₀] at hE0
      · rw [hUnion_SCstar] at hz_SC
        rcases hz_SC with (hrem | hL) | hR
        · exact hrem
        · exact False.elim (hz_ALR (Or.inl (hSub_CL hL)))
        · exact False.elim (hz_ALR (Or.inr (hSub_CR hR)))

    let S_fwd : R3 → R3 := fun q =>
      BraidClosure.mkR3 ((4 / 3 : ℝ) * q 0) ((4 / 3 : ℝ) * q 1) ((2 / 3 : ℝ) * q 2)
    let S_inv : R3 → R3 := fun u =>
      BraidClosure.mkR3 ((3 / 4 : ℝ) * u 0) ((3 / 4 : ℝ) * u 1) ((3 / 2 : ℝ) * u 2)
    have hCont_Sinv : Continuous S_inv := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi (fun i => ?_))
      fin_cases i
      · exact continuous_const.mul (hCont_coord 0)
      · exact continuous_const.mul (hCont_coord 1)
      · exact continuous_const.mul (hCont_coord 2)
    have hSinv_Sfwd : ∀ q : R3, S_inv (S_fwd q) = q := by
      intro q; ext i; fin_cases i
      · change (BraidClosure.mkR3 _ _ _) 0 = q 0
        rw [hmk0]; dsimp only [S_fwd]; rw [hmk0]; ring
      · change (BraidClosure.mkR3 _ _ _) 1 = q 1
        rw [hmk1]; dsimp only [S_fwd]; rw [hmk1]; ring
      · change (BraidClosure.mkR3 _ _ _) 2 = q 2
        rw [hmk2]; dsimp only [S_fwd]; rw [hmk2]; ring
    have hCLeft_neg : ∀ u : ℝ, |u| < 1 → (fc1spCLeft u).1 < 0 := by
      intro u hu
      have hu' := abs_lt.mp hu
      dsimp only [fc1spCLeft]
      split_ifs with h1 h2
      · linarith
      · norm_num
      · linarith
    have hMulMaxPos : ∀ (c a b : ℝ), 0 < c → max (|c * a|) (|c * b|) = c * max (|a|) (|b|) := by
      intro c a b hc
      rw [abs_mul, abs_mul, abs_of_pos hc]
      rcases le_total (|a|) (|b|) with hle | hle
      · rw [max_eq_right hle, max_eq_right (mul_le_mul_of_nonneg_left hle (le_of_lt hc))]
      · rw [max_eq_left hle, max_eq_left (mul_le_mul_of_nonneg_left hle (le_of_lt hc))]
    rcases hTk.2.2.2.2 with ⟨_, hCont_PsiL, hMaps_PhiL, hMaps_PsiL, hPsiPhiL, _,
      _, hCont_PsiR, hMaps_PhiR, hMaps_PsiR, hPsiPhiR, _⟩

    have hCar_AL : C_L = E_box₁ '' A_left := by
      apply Set.Subset.antisymm hSub_CL
      rintro _ ⟨q₀, ⟨hq₀_1, hq₀_m, hq₀_2, hq₀_0⟩, rfl⟩
      have hSfwd_dom : S_fwd q₀ ∈ fc1spALeftDomSet := by
        have hs0 : (S_fwd q₀) 0 = (4 / 3 : ℝ) * q₀ 0 := hmk0 _ _ _
        have hs1 : (S_fwd q₀) 1 = (4 / 3 : ℝ) * q₀ 1 := hmk1 _ _ _
        have hs2 : (S_fwd q₀) 2 = (2 / 3 : ℝ) * q₀ 2 := hmk2 _ _ _
        have hq0_le : |q₀ 0| ≤ 3 / 4 := by rw [← hq₀_m]; exact le_max_left _ _
        have hq1_le : |q₀ 1| ≤ 3 / 4 := by rw [← hq₀_m]; exact le_max_right _ _
        refine ⟨fun i => ?_, ?_, ?_, ?_⟩
        · fin_cases i
          · change |(S_fwd q₀) 0| ≤ 1; rw [hs0, abs_mul, abs_of_pos (by norm_num)]; linarith
          · change |(S_fwd q₀) 1| ≤ 1; rw [hs1, abs_mul, abs_of_pos (by norm_num)]; linarith
          · change |(S_fwd q₀) 2| ≤ 1; rw [hs2, abs_mul, abs_of_pos (by norm_num)]; linarith
        · rw [hs0, hs1, hMulMaxPos (4 / 3) _ _ (by norm_num), hq₀_m]; norm_num
        · rw [hs2, abs_mul, abs_of_pos (by norm_num)]; linarith
        · rw [hs0]; linarith
      let p₀ : ℝ × ℝ := fc1spALeftPhi (S_fwd q₀)
      have hp₀_sq : p₀ ∈ closedSquare2 1 := hMaps_PhiL hSfwd_dom
      let γ_sq : ℝ → ℝ × ℝ := fun r => ((1 - r) * p₀.1, (1 - r) * p₀.2)
      have hCont_γsq : Continuous γ_sq :=
        ((continuous_const.sub continuous_id).mul continuous_const).prodMk
          ((continuous_const.sub continuous_id).mul continuous_const)
      have hMaps_γsq : Set.MapsTo γ_sq (Set.Icc (0 : ℝ) (1 / 2)) (closedSquare2 1) := by
        intro r hr
        have h1r_pos : 0 < 1 - r := by linarith [hr.2]
        have h1r_le : 1 - r ≤ 1 := by linarith [hr.1]
        refine ⟨?_, ?_⟩
        · change |(1 - r) * p₀.1| ≤ 1
          rw [abs_mul, abs_of_pos h1r_pos]
          exact le_trans (mul_le_of_le_one_right (le_of_lt h1r_pos) hp₀_sq.1) h1r_le
        · change |(1 - r) * p₀.2| ≤ 1
          rw [abs_mul, abs_of_pos h1r_pos]
          exact le_trans (mul_le_of_le_one_right (le_of_lt h1r_pos) hp₀_sq.2) h1r_le
      let q_L : ℝ → R3 := fun r => S_inv (fc1spALeftPsi (γ_sq r))
      have hCont_qL : ContinuousOn q_L (Set.Icc (0 : ℝ) (1 / 2)) :=
        hCont_Sinv.comp_continuousOn (hCont_PsiL.comp hCont_γsq.continuousOn hMaps_γsq)
      have hMaps_qL : Set.MapsTo q_L (Set.Icc (0 : ℝ) (1 / 2)) (closedCube3 1) := by
        intro r hr i
        have hu_dom : fc1spALeftPsi (γ_sq r) ∈ fc1spALeftDomSet := hMaps_PsiL (hMaps_γsq hr)
        fin_cases i
        · change |(S_inv (fc1spALeftPsi (γ_sq r))) 0| ≤ 1
          rw [hmk0, abs_mul, abs_of_pos (by norm_num)]; linarith [hu_dom.1 0]
        · change |(S_inv (fc1spALeftPsi (γ_sq r))) 1| ≤ 1
          rw [hmk1, abs_mul, abs_of_pos (by norm_num)]; linarith [hu_dom.1 1]
        · change |(S_inv (fc1spALeftPsi (γ_sq r))) 2| ≤ 1
          rw [hmk2, abs_mul, abs_of_pos (by norm_num)]; linarith [hu_dom.2.2.1]
      have hCont_EqL : ContinuousOn (E_box₁ ∘ q_L) (Set.Icc (0 : ℝ) (1 / 2)) :=
        hContE.comp hCont_qL hMaps_qL
      have hIoo_in : ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), (E_box₁ ∘ q_L) r ∈ C_L := by
        intro r hr
        have hr_Icc : r ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_of_lt hr.1, le_of_lt hr.2⟩
        have hcube : q_L r ∈ closedCube3 1 := hMaps_qL hr_Icc
        have hu_dom : fc1spALeftPsi (γ_sq r) ∈ fc1spALeftDomSet := hMaps_PsiL (hMaps_γsq hr_Icc)
        have hm_r : max (|q_L r 0|) (|q_L r 1|) = 3 / 4 := by
          have h0 : q_L r 0 = (3 / 4 : ℝ) * (fc1spALeftPsi (γ_sq r)) 0 := hmk0 _ _ _
          have h1 : q_L r 1 = (3 / 4 : ℝ) * (fc1spALeftPsi (γ_sq r)) 1 := hmk1 _ _ _
          rw [h0, h1, hMulMaxPos (3 / 4) _ _ (by norm_num), hu_dom.2.1]; norm_num
        have hz_SC : E_box₁ (q_L r) ∈ S_Cstar := hE_SCstar (q_L r) hcube hm_r
        have h1r_pos : 0 < 1 - r := by linarith [hr.2]
        have hp1_lt : |(1 - r) * p₀.1| < 1 := by
          rw [abs_mul, abs_of_pos h1r_pos]
          calc (1 - r) * |p₀.1| ≤ (1 - r) * 1 := mul_le_mul_of_nonneg_left hp₀_sq.1 (le_of_lt h1r_pos)
            _ < 1 := by linarith [hr.1]
        have hp2_lt : |(1 - r) * p₀.2| < 1 := by
          rw [abs_mul, abs_of_pos h1r_pos]
          calc (1 - r) * |p₀.2| ≤ (1 - r) * 1 := mul_le_mul_of_nonneg_left hp₀_sq.2 (le_of_lt h1r_pos)
            _ < 1 := by linarith [hr.1]
        have hq2_lt : |q_L r 2| < 3 / 4 := by
          have h2 : q_L r 2 = (3 / 4 : ℝ) * ((1 / 2) * ((1 - r) * p₀.2)) * 2 / 1 := by
            dsimp only [q_L, S_inv, fc1spALeftPsi, γ_sq]
            rw [hmk2, hmk2]; ring
          have h2' : q_L r 2 = (3 / 4 : ℝ) * ((1 - r) * p₀.2) := by linarith
          rw [h2', abs_mul, abs_of_pos (by norm_num)]
          linarith
        have hq0_neg : q_L r 0 < 0 := by
          have h0 : q_L r 0 = (3 / 4 : ℝ) * (fc1spCLeft ((1 - r) * p₀.1)).1 := by
            dsimp only [q_L, S_inv, fc1spALeftPsi, γ_sq]
            rw [hmk0, hmk0]
          rw [h0]
          have hc := hCLeft_neg ((1 - r) * p₀.1) hp1_lt
          linarith
        have h_in_open : E_box₁ (q_L r) ∈ A_open := ⟨q_L r, ⟨hcube, hm_r, hq2_lt⟩, rfl⟩
        have hnot_rem : E_box₁ (q_L r) ∉ C_rem := fun h => (hSub_Crem h).2 h_in_open
        have hnot_CR : E_box₁ (q_L r) ∉ C_R := by
          intro hin
          rcases hSub_CR hin with ⟨q', ⟨hq'1, _, _, hq'0⟩, hEq'⟩
          have heq := hInjE hq'1 hcube hEq'
          rw [heq] at hq'0; linarith
        rw [hUnion_SCstar] at hz_SC
        rcases hz_SC with (hrem | hL) | hR
        · exact False.elim (hnot_rem hrem)
        · exact hL
        · exact False.elim (hnot_CR hR)
      have h0_cl : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) (1 / 2)) := by
        rw [closure_Ioo (by norm_num)]; exact ⟨le_rfl, by norm_num⟩
      have hlim := (hCont_EqL.continuousWithinAt ⟨le_rfl, by norm_num⟩).mono
        Set.Ioo_subset_Icc_self |>.mem_closure h0_cl hIoo_in
      rw [hCl_CL.closure_eq] at hlim
      have h0_eq : q_L 0 = q₀ := by
        have hγ0 : γ_sq 0 = p₀ := by ext <;> simp [γ_sq]
        dsimp only [q_L]
        rw [hγ0, hPsiPhiL (S_fwd q₀) hSfwd_dom, hSinv_Sfwd q₀]
      have hE0 : E_box₁ (q_L 0) ∈ C_L := hlim
      rwa [h0_eq] at hE0

    have hCar_AR : C_R = E_box₁ '' A_right := by
      apply Set.Subset.antisymm hSub_CR
      rintro _ ⟨q₀, ⟨hq₀_1, hq₀_m, hq₀_2, hq₀_0⟩, rfl⟩
      have hSfwd_dom : S_fwd q₀ ∈ fc1spARightDomSet := by
        have hs0 : (S_fwd q₀) 0 = (4 / 3 : ℝ) * q₀ 0 := hmk0 _ _ _
        have hs1 : (S_fwd q₀) 1 = (4 / 3 : ℝ) * q₀ 1 := hmk1 _ _ _
        have hs2 : (S_fwd q₀) 2 = (2 / 3 : ℝ) * q₀ 2 := hmk2 _ _ _
        have hq0_le : |q₀ 0| ≤ 3 / 4 := by rw [← hq₀_m]; exact le_max_left _ _
        have hq1_le : |q₀ 1| ≤ 3 / 4 := by rw [← hq₀_m]; exact le_max_right _ _
        refine ⟨fun i => ?_, ?_, ?_, ?_⟩
        · fin_cases i
          · change |(S_fwd q₀) 0| ≤ 1; rw [hs0, abs_mul, abs_of_pos (by norm_num)]; linarith
          · change |(S_fwd q₀) 1| ≤ 1; rw [hs1, abs_mul, abs_of_pos (by norm_num)]; linarith
          · change |(S_fwd q₀) 2| ≤ 1; rw [hs2, abs_mul, abs_of_pos (by norm_num)]; linarith
        · rw [hs0, hs1, hMulMaxPos (4 / 3) _ _ (by norm_num), hq₀_m]; norm_num
        · rw [hs2, abs_mul, abs_of_pos (by norm_num)]; linarith
        · rw [hs0]; linarith
      let p₀ : ℝ × ℝ := fc1spARightPhi (S_fwd q₀)
      have hp₀_sq : p₀ ∈ closedSquare2 1 := hMaps_PhiR hSfwd_dom
      let γ_sq : ℝ → ℝ × ℝ := fun r => ((1 - r) * p₀.1, (1 - r) * p₀.2)
      have hCont_γsq : Continuous γ_sq :=
        ((continuous_const.sub continuous_id).mul continuous_const).prodMk
          ((continuous_const.sub continuous_id).mul continuous_const)
      have hMaps_γsq : Set.MapsTo γ_sq (Set.Icc (0 : ℝ) (1 / 2)) (closedSquare2 1) := by
        intro r hr
        have h1r_pos : 0 < 1 - r := by linarith [hr.2]
        have h1r_le : 1 - r ≤ 1 := by linarith [hr.1]
        refine ⟨?_, ?_⟩
        · change |(1 - r) * p₀.1| ≤ 1
          rw [abs_mul, abs_of_pos h1r_pos]
          exact le_trans (mul_le_of_le_one_right (le_of_lt h1r_pos) hp₀_sq.1) h1r_le
        · change |(1 - r) * p₀.2| ≤ 1
          rw [abs_mul, abs_of_pos h1r_pos]
          exact le_trans (mul_le_of_le_one_right (le_of_lt h1r_pos) hp₀_sq.2) h1r_le
      let q_R : ℝ → R3 := fun r => S_inv (fc1spARightPsi (γ_sq r))
      have hCont_qR : ContinuousOn q_R (Set.Icc (0 : ℝ) (1 / 2)) :=
        hCont_Sinv.comp_continuousOn (hCont_PsiR.comp hCont_γsq.continuousOn hMaps_γsq)
      have hMaps_qR : Set.MapsTo q_R (Set.Icc (0 : ℝ) (1 / 2)) (closedCube3 1) := by
        intro r hr i
        have hu_dom : fc1spARightPsi (γ_sq r) ∈ fc1spARightDomSet := hMaps_PsiR (hMaps_γsq hr)
        fin_cases i
        · change |(S_inv (fc1spARightPsi (γ_sq r))) 0| ≤ 1
          rw [hmk0, abs_mul, abs_of_pos (by norm_num)]; linarith [hu_dom.1 0]
        · change |(S_inv (fc1spARightPsi (γ_sq r))) 1| ≤ 1
          rw [hmk1, abs_mul, abs_of_pos (by norm_num)]; linarith [hu_dom.1 1]
        · change |(S_inv (fc1spARightPsi (γ_sq r))) 2| ≤ 1
          rw [hmk2, abs_mul, abs_of_pos (by norm_num)]; linarith [hu_dom.2.2.1]
      have hCont_EqR : ContinuousOn (E_box₁ ∘ q_R) (Set.Icc (0 : ℝ) (1 / 2)) :=
        hContE.comp hCont_qR hMaps_qR
      have hIoo_in : ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), (E_box₁ ∘ q_R) r ∈ C_R := by
        intro r hr
        have hr_Icc : r ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_of_lt hr.1, le_of_lt hr.2⟩
        have hcube : q_R r ∈ closedCube3 1 := hMaps_qR hr_Icc
        have hu_dom : fc1spARightPsi (γ_sq r) ∈ fc1spARightDomSet := hMaps_PsiR (hMaps_γsq hr_Icc)
        have hm_r : max (|q_R r 0|) (|q_R r 1|) = 3 / 4 := by
          have h0 : q_R r 0 = (3 / 4 : ℝ) * (fc1spARightPsi (γ_sq r)) 0 := hmk0 _ _ _
          have h1 : q_R r 1 = (3 / 4 : ℝ) * (fc1spARightPsi (γ_sq r)) 1 := hmk1 _ _ _
          rw [h0, h1, hMulMaxPos (3 / 4) _ _ (by norm_num), hu_dom.2.1]; norm_num
        have hz_SC : E_box₁ (q_R r) ∈ S_Cstar := hE_SCstar (q_R r) hcube hm_r
        have h1r_pos : 0 < 1 - r := by linarith [hr.2]
        have hp1_lt : |(1 - r) * p₀.1| < 1 := by
          rw [abs_mul, abs_of_pos h1r_pos]
          calc (1 - r) * |p₀.1| ≤ (1 - r) * 1 := mul_le_mul_of_nonneg_left hp₀_sq.1 (le_of_lt h1r_pos)
            _ < 1 := by linarith [hr.1]
        have hp2_lt : |(1 - r) * p₀.2| < 1 := by
          rw [abs_mul, abs_of_pos h1r_pos]
          calc (1 - r) * |p₀.2| ≤ (1 - r) * 1 := mul_le_mul_of_nonneg_left hp₀_sq.2 (le_of_lt h1r_pos)
            _ < 1 := by linarith [hr.1]
        have hq2_lt : |q_R r 2| < 3 / 4 := by
          have h2 : q_R r 2 = (3 / 4 : ℝ) * ((1 - r) * p₀.2) := by
            dsimp only [q_R, S_inv, fc1spARightPsi, γ_sq]
            rw [hmk2, hmk2]; ring
          rw [h2, abs_mul, abs_of_pos (by norm_num)]
          linarith
        have hq0_pos : 0 < q_R r 0 := by
          have h0 : q_R r 0 = (3 / 4 : ℝ) * (-(fc1spCLeft ((1 - r) * p₀.1)).1) := by
            dsimp only [q_R, S_inv, fc1spARightPsi, γ_sq]
            rw [hmk0, hmk0]
          rw [h0]
          have hc := hCLeft_neg ((1 - r) * p₀.1) hp1_lt
          linarith
        have h_in_open : E_box₁ (q_R r) ∈ A_open := ⟨q_R r, ⟨hcube, hm_r, hq2_lt⟩, rfl⟩
        have hnot_rem : E_box₁ (q_R r) ∉ C_rem := fun h => (hSub_Crem h).2 h_in_open
        have hnot_CL : E_box₁ (q_R r) ∉ C_L := by
          intro hin
          rcases hSub_CL hin with ⟨q', ⟨hq'1, _, _, hq'0⟩, hEq'⟩
          have heq := hInjE hq'1 hcube hEq'
          rw [heq] at hq'0; linarith
        rw [hUnion_SCstar] at hz_SC
        rcases hz_SC with (hrem | hL) | hR
        · exact False.elim (hnot_rem hrem)
        · exact False.elim (hnot_CL hL)
        · exact hR
      have h0_cl : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) (1 / 2)) := by
        rw [closure_Ioo (by norm_num)]; exact ⟨le_rfl, by norm_num⟩
      have hlim := (hCont_EqR.continuousWithinAt ⟨le_rfl, by norm_num⟩).mono
        Set.Ioo_subset_Icc_self |>.mem_closure h0_cl hIoo_in
      rw [hCl_CR.closure_eq] at hlim
      have h0_eq : q_R 0 = q₀ := by
        have hγ0 : γ_sq 0 = p₀ := by ext <;> simp [γ_sq]
        dsimp only [q_R]
        rw [hγ0, hPsiPhiR (S_fwd q₀) hSfwd_dom, hSinv_Sfwd q₀]
      have hE0 : E_box₁ (q_R 0) ∈ C_R := hlim
      rwa [h0_eq] at hE0

    exact ⟨hSub_rem, hSub_AL, hSub_AR, hSub_Dn, hSub_Dp,
      hCar_rem, hCar_AL, hCar_AR, hRem_in_post, hPerm_pre, hPerm_post⟩

  rcases h_s2 with ⟨hSub_rem, hSub_AL, hSub_AR, hSub_Dn, hSub_Dp,
    hCar_rem, hCar_AL, hCar_AR, hRem_in_post, hPerm_pre, hPerm_post⟩

  
  have h_s3 :
      ι_ref '' surf2Carrier K'.n tris_D_neg = D_neg ∧
      ι_ref '' surf2Carrier K'.n tris_D_pos = D_pos := by
    clear hArr hTk hCard4₁ hShellDisj hObox_ex hE_Sall hE_SCstar hPartE hCellsE
      hFuncs hInj_ref hGridFree hTetBranch hCstar_mem hBys_eq hImg_pre hBys_props
      hSub_rem hSub_AL hSub_AR hSub_Dn hSub_Dp hCar_rem hCar_AL hCar_AR
      hRem_in_post hPerm_pre hPerm_post
    have h_closed_cover : ∀ {X : Type} [PseudoMetricSpace X] {α : Type}
        (L : List α) (Z : α → Set X) (V : Set X),
        IsOpen V → V.Nonempty → (∀ a ∈ L, IsClosed (Z a)) →
        (∀ y ∈ V, ∃ a ∈ L, y ∈ Z a) →
        ∃ a₀ ∈ L, ∃ y₀ ∈ V, ∃ r : ℝ, 0 < r ∧ Metric.ball y₀ r ⊆ V ∩ Z a₀ := by
      intro X _ α L Z V hV_open hV_ne hZ_cl hcov
      induction L generalizing V with
      | nil =>
        rcases hV_ne with ⟨y, hy⟩
        rcases hcov y hy with ⟨a, ha, _⟩
        cases ha
      | cons a L' ih =>
        by_cases hsub : ∀ y ∈ V, y ∈ Z a
        · rcases hV_ne with ⟨y₀, hy₀⟩
          rcases Metric.isOpen_iff.mp hV_open y₀ hy₀ with ⟨r, hr, hball⟩
          exact ⟨a, List.mem_cons_self, y₀, hy₀, r, hr, fun z hz => ⟨hball hz, hsub z (hball hz)⟩⟩
        · push_neg at hsub
          rcases hsub with ⟨y₁, hy₁_V, hy₁_nZ⟩
          have hZa_cl : IsClosed (Z a) := hZ_cl a List.mem_cons_self
          have hV'_open : IsOpen (V \ Z a) := hV_open.sdiff hZa_cl
          have hV'_ne : (V \ Z a).Nonempty := ⟨y₁, hy₁_V, hy₁_nZ⟩
          have hZ'_cl : ∀ b ∈ L', IsClosed (Z b) := fun b hb => hZ_cl b (List.mem_cons_of_mem a hb)
          have hcov' : ∀ y ∈ V \ Z a, ∃ b ∈ L', y ∈ Z b := by
            intro y hy
            rcases hcov y hy.1 with ⟨b, hb_cons, hy_Zb⟩
            rcases List.mem_cons.mp hb_cons with rfl | hb_L'
            · exact False.elim (hy.2 hy_Zb)
            · exact ⟨b, hb_L', hy_Zb⟩
          rcases ih (V \ Z a) hV'_open hV'_ne hZ'_cl hcov' with ⟨a₀, ha₀, y₀, hy₀, r, hr, hball⟩
          exact ⟨a₀, List.mem_cons_of_mem a ha₀, y₀, hy₀.1, r, hr,
            fun z hz => ⟨(hball hz).1.1, (hball hz).2⟩⟩
    have hmk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun x y z => by simp [BraidClosure.mkR3]
    have hmk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun x y z => by simp [BraidClosure.mkR3]
    have hmk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun x y z => by simp [BraidClosure.mkR3]
    have hCompSimp : ∀ s : Finset (Fin K'.n), IsCompact (zhSimplexCarrier K'.n s) := by
      intro s
      have hBox : IsCompact (Set.univ.pi fun _ : Fin K'.n => Set.Icc (0 : ℝ) 1) :=
        isCompact_univ_pi (fun _ => isCompact_Icc)
      have hCl : IsClosed (zhSimplexCarrier K'.n s) := by
        have hEq : zhSimplexCarrier K'.n s =
            (⋂ i : Fin K'.n, {w : Fin K'.n → ℝ | 0 ≤ w i}) ∩
            {w : Fin K'.n → ℝ | (∑ i : Fin K'.n, w i) = 1} ∩
            (⋂ i : Fin K'.n, {w : Fin K'.n → ℝ | i ∉ s → w i = 0}) := by
          ext w; simp only [zhSimplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]; tauto
        rw [hEq]
        refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)).inter
          (isClosed_iInter fun i => ?_)
        by_cases hi : i ∈ s
        · have : {w : Fin K'.n → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [hi]
          rw [this]; exact isClosed_univ
        · have : {w : Fin K'.n → ℝ | i ∉ s → w i = 0} = {w : Fin K'.n → ℝ | w i = 0} := by ext w; simp [hi]
          rw [this]; exact isClosed_eq (continuous_apply i) continuous_const
      refine hBox.of_isClosed_subset hCl ?_
      intro w hw i _
      exact ⟨hw.1 i, by calc w i ≤ ∑ j : Fin K'.n, w j :=
          Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
        _ = 1 := hw.2.1⟩
    have hCont_ι : Continuous ι_ref := LinearMap.continuous_of_finiteDimensional ι_ref
    have hAffSimpSum : ∀ (F : (Fin K'.n → ℝ) →ᵃ[ℝ] R3) (s : Finset (Fin K'.n))
        (w : Fin K'.n → ℝ), w ∈ zhSimplexCarrier K'.n s →
        (∑ i ∈ s, w i = 1) ∧ F w = ∑ i ∈ s, w i • F (Pi.single i 1) := by
      intro F s w hw
      have hsum_s : ∑ i ∈ s, w i = 1 := by
        rw [← hw.2.1]
        exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)
      have hw_eq : w = ∑ i ∈ s, w i • Pi.single i (1 : ℝ) := by
        ext j
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
        by_cases hj : j ∈ s
        · rw [Finset.sum_ite_eq s j w, ite_eq_left_iff.mpr (fun h => False.elim (h hj))]
        · rw [Finset.sum_ite_eq s j w, ite_eq_right_iff.mpr (fun h => False.elim (hj h)),
            hw.2.2 j hj]
      have hF_app : ∀ x : Fin K'.n → ℝ, F x = F.linear x + F 0 :=
        fun x => by simpa [vadd_eq_add] using F.map_vadd 0 x
      have hLin : F.linear w = ∑ i ∈ s, w i • F.linear (Pi.single i 1) := by
        conv_lhs => rw [hw_eq]
        rw [map_sum]
        exact Finset.sum_congr rfl (fun i _ => LinearMap.map_smul _ _ _)
      have h0 : F 0 = ∑ i ∈ s, w i • F 0 := by
        rw [← Finset.sum_smul, hsum_s, one_smul]
      refine ⟨hsum_s, ?_⟩
      rw [hF_app w, hLin, h0, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hF_app (Pi.single i 1), smul_add]
    have hCoordSum : ∀ (s : Finset (Fin K'.n)) (g : Fin K'.n → R3) (c : Fin K'.n → ℝ) (k : Fin 3),
        (∑ v ∈ s, c v • g v) k = ∑ v ∈ s, c v * (g v k) := by
      intro s g c k
      let proj_k : R3 →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj k).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap
      change proj_k (∑ v ∈ s, c v • g v) = _
      rw [map_sum]
      exact Finset.sum_congr rfl (fun v _ => proj_k.map_smul _ _)
    have hCapUnified : ∀ (σ : ℝ), (σ = -1 ∨ σ = 1) →
        let D_σ := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = σ * (3 / 4 : ℝ)}
        let tris_σ := (fc1SurfTris K' X₀').filter (fun f' =>
          @decide (ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_σ) (Classical.propDecidable _))
        ι_ref '' surf2Carrier K'.n tris_σ = D_σ := by
      intro σ hσ D_σ tris_σ
      have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have hD_or : ∀ S : Set (Fin K₁.n → ℝ), S ⊆ D_σ → S ⊆ D_neg ∨ S ⊆ D_pos := by
        intro S hS
        rcases hσ with rfl | rfl
        · left
          have hEq : D_σ = D_neg := by
            dsimp only [D_σ, D_neg]; congr 1; ext q; simp
          rwa [← hEq]
        · right
          have hEq : D_σ = D_pos := by
            dsimp only [D_σ, D_pos]; congr 1; ext q; simp
          rwa [← hEq]
      apply Set.Subset.antisymm
      · rintro _ ⟨w, ⟨f', hf'_mem, hw_f'⟩, rfl⟩
        have hf'_sub : ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_σ :=
          @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hf'_mem).2
        exact hf'_sub ⟨w, hw_f', rfl⟩
      · let C_σ : Set (Fin K₁.n → ℝ) := ι_ref '' surf2Carrier K'.n tris_σ
        have hSurfEq : surf2Carrier K'.n tris_σ =
            ⋃ f' ∈ tris_σ.toFinset, zhSimplexCarrier K'.n f' := by
          ext w
          simp only [surf2Carrier, Set.mem_ofPred_eq, Set.mem_iUnion, List.mem_toFinset]
          exact ⟨fun ⟨f', hf', hw⟩ => ⟨f', hf', hw⟩, fun ⟨f', hf', hw⟩ => ⟨f', hf', hw⟩⟩
        have hCl_Cσ : IsClosed C_σ := by
          have hComp : IsCompact (surf2Carrier K'.n tris_σ) := by
            rw [hSurfEq]
            exact tris_σ.toFinset.isCompact_biUnion (fun f' _ => hCompSimp f')
          exact (hComp.image hCont_ι).isClosed
        let E_ext : Set (Fin K₁.n → ℝ) :=
          E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ 3 / 4 < σ * q 2}
        let T'_σ := K'.tets.filter (fun t' =>
          @decide ((ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ∩ E_ext).Nonempty)
            (Classical.propDecidable _))
        let U_cov : Set (Fin K₁.n → ℝ) :=
          ⋃ t' ∈ T'_σ.toFinset, ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t')
        have hCl_Ucov : IsClosed U_cov :=
          (T'_σ.toFinset.isCompact_biUnion
            (fun t' _ => (hCompSimp (zhTetFinset t')).image hCont_ι)).isClosed
        let F_cap : ℝ × ℝ → R3 := fun p => BraidClosure.mkR3 p.1 p.2 (σ * (3 / 4))
        have hCont_Fcap : Continuous F_cap := by
          refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi (fun i => ?_))
          fin_cases i
          · exact continuous_fst
          · exact continuous_snd
          · exact continuous_const
        have hVertCov : ∀ x y : ℝ, |x| < 3 / 4 → |y| < 3 / 4 →
            E_box₁ (F_cap (x, y)) ∈ U_cov := by
          intro x y hx hy
          let γ_ray : ℝ → R3 := fun t => BraidClosure.mkR3 x y (σ * (3 / 4 + t))
          have hCont_ray : Continuous γ_ray := by
            refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi (fun i => ?_))
            fin_cases i
            · exact continuous_const
            · exact continuous_const
            · exact continuous_const.mul (continuous_const.add continuous_id)
          have hMaps_ray : Set.MapsTo γ_ray (Set.Icc (0 : ℝ) (1 / 8)) (closedCube3 1) := by
            intro t ht i
            fin_cases i
            · change |x| ≤ 1; linarith
            · change |y| ≤ 1; linarith
            · change |σ * (3 / 4 + t)| ≤ 1
              rw [abs_mul, hσ_abs, one_mul, abs_of_pos (by linarith [ht.1] : (0 : ℝ) < 3 / 4 + t)]
              linarith [ht.2]
          have hCont_Eray : ContinuousOn (E_box₁ ∘ γ_ray) (Set.Icc (0 : ℝ) (1 / 8)) :=
            hContE.comp hCont_ray.continuousOn hMaps_ray
          have hIoo_in : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 8), (E_box₁ ∘ γ_ray) t ∈ U_cov := by
            intro t ht
            have hcube : γ_ray t ∈ closedCube3 1 := hMaps_ray ⟨le_of_lt ht.1, le_of_lt ht.2⟩
            have hext : E_box₁ (γ_ray t) ∈ E_ext := by
              refine ⟨γ_ray t, ⟨hcube, ?_⟩, rfl⟩
              change 3 / 4 < σ * (σ * (3 / 4 + t))
              have : σ * (σ * (3 / 4 + t)) = (σ * σ) * (3 / 4 + t) := by ring
              rw [this, hσ_sq, one_mul]
              linarith [ht.1]
            have hcar : E_box₁ (γ_ray t) ∈ ι_ref '' K'.carrier := by
              rw [hImgCar]; exact hSubE ⟨γ_ray t, hcube, rfl⟩
            rcases hcar with ⟨w, ⟨t', ht'_mem, hw_t'⟩, hEq_w⟩
            have ht'_T : t' ∈ T'_σ := by
              refine List.mem_filter.mpr ⟨ht'_mem, @decide_eq_true _ (Classical.propDecidable _) ?_⟩
              exact ⟨E_box₁ (γ_ray t), ⟨w, hw_t', hEq_w⟩, hext⟩
            exact Set.mem_biUnion (List.mem_toFinset.mpr ht'_T) ⟨w, hw_t', hEq_w⟩
          have h0_cl : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) (1 / 8)) := by
            rw [closure_Ioo (by norm_num)]; exact ⟨le_rfl, by norm_num⟩
          have hlim := (hCont_Eray.continuousWithinAt ⟨le_rfl, by norm_num⟩).mono
            Set.Ioo_subset_Icc_self |>.mem_closure h0_cl hIoo_in
          rw [hCl_Ucov.closure_eq] at hlim
          have h0_eq : γ_ray 0 = F_cap (x, y) := by
            ext i; fin_cases i <;> simp [γ_ray, F_cap, BraidClosure.mkR3]
          simpa only [Function.comp_apply, h0_eq] using hlim
        let S_34 : Set (ℝ × ℝ) := Set.Icc (-(3 / 4 : ℝ)) (3 / 4) ×ˢ Set.Icc (-(3 / 4 : ℝ)) (3 / 4)
        have hCl_S34 : IsClosed S_34 := isClosed_Icc.prod isClosed_Icc
        have hFcap_maps : Set.MapsTo F_cap S_34 (closedCube3 1) := by
          intro p hp i
          have hp1 : |p.1| ≤ 3 / 4 := abs_le.mpr hp.1
          have hp2 : |p.2| ≤ 3 / 4 := abs_le.mpr hp.2
          fin_cases i
          · change |p.1| ≤ 1; linarith
          · change |p.2| ≤ 1; linarith
          · change |σ * (3 / 4)| ≤ 1; rw [abs_mul, hσ_abs, one_mul]; norm_num
        have hCont_EFcap : ContinuousOn (E_box₁ ∘ F_cap) S_34 :=
          hContE.comp hCont_Fcap.continuousOn hFcap_maps
        let P_σ : Set (ℝ × ℝ) := S_34 ∩ (E_box₁ ∘ F_cap) ⁻¹' C_σ
        have hCl_Pσ : IsClosed P_σ :=
          hCont_EFcap.preimage_isClosed_of_isClosed hCl_S34 hCl_Cσ
        have hOpenSq_in_Pσ :
            Set.Ioo (-(3 / 4 : ℝ)) (3 / 4) ×ˢ Set.Ioo (-(3 / 4 : ℝ)) (3 / 4) ⊆ P_σ := by
          rintro ⟨x₀, y₀⟩ ⟨hx₀, hy₀⟩
          have hmem_cl : (x₀, y₀) ∈ closure P_σ := by
            rw [Metric.mem_closure_iff]
            intro ε hε
            let V₀ : Set (ℝ × ℝ) :=
              Metric.ball (x₀, y₀) ε ∩
                (Set.Ioo (-(3 / 4 : ℝ)) (3 / 4) ×ˢ Set.Ioo (-(3 / 4 : ℝ)) (3 / 4))
            have hV₀_open : IsOpen V₀ :=
              Metric.isOpen_ball.inter (isOpen_Ioo.prod isOpen_Ioo)
            have hV₀_ne : V₀.Nonempty := ⟨(x₀, y₀), Metric.mem_ball_self hε, hx₀, hy₀⟩
            let Z_of : (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) → Set (ℝ × ℝ) := fun t' =>
              S_34 ∩ (E_box₁ ∘ F_cap) ⁻¹' (ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t'))
            have hZ_cl : ∀ t' ∈ T'_σ, IsClosed (Z_of t') := by
              intro t' _
              have hCl_t' : IsClosed (ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t')) :=
                ((hCompSimp (zhTetFinset t')).image hCont_ι).isClosed
              exact hCont_EFcap.preimage_isClosed_of_isClosed hCl_S34 hCl_t'
            have hV₀_cov : ∀ p ∈ V₀, ∃ t' ∈ T'_σ, p ∈ Z_of t' := by
              rintro ⟨x, y⟩ ⟨_, hx_in, hy_in⟩
              have hcov := hVertCov x y (abs_lt.mpr hx_in) (abs_lt.mpr hy_in)
              rcases Set.mem_iUnion₂.mp hcov with ⟨t', ht'_fin, hmem_img⟩
              exact ⟨t', List.mem_toFinset.mp ht'_fin,
                ⟨⟨le_of_lt hx_in.1, le_of_lt hx_in.2⟩, ⟨le_of_lt hy_in.1, le_of_lt hy_in.2⟩⟩,
                hmem_img⟩
            obtain ⟨t', ht'_T, ⟨x₁, y₁⟩, hxy₁_V₀, δ, hδ_pos, hball_Z⟩ :=
              h_closed_cover T'_σ Z_of V₀ hV₀_open hV₀_ne hZ_cl hV₀_cov
            have ht'_mem : t' ∈ K'.tets := (List.mem_filter.mp ht'_T).1
            have ht'_ext : (ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ∩ E_ext).Nonempty :=
              @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp ht'_T).2
            have hxy₁_Z : (x₁, y₁) ∈ Z_of t' := (hball_Z (Metric.mem_ball_self hδ_pos)).2
            have hs'_ne : (zhTetFinset t').Nonempty :=
              Finset.card_pos.mp (by rw [hCard4' t' ht'_mem]; decide)
            have hFcap_xy₁_34 : F_cap (x₁, y₁) ∈ closedCube3 (3 / 4) := by
              intro i
              fin_cases i
              · change |x₁| ≤ 3 / 4; exact abs_le.mpr hxy₁_Z.1.1
              · change |y₁| ≤ 3 / 4; exact abs_le.mpr hxy₁_Z.1.2
              · change |σ * (3 / 4)| ≤ 3 / 4; rw [abs_mul, hσ_abs, one_mul]; norm_num
            have hhit_34 :
                (ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ∩
                  E_box₁ '' closedCube3 (3 / 4)).Nonempty :=
              ⟨E_box₁ (F_cap (x₁, y₁)), hxy₁_Z.2, ⟨F_cap (x₁, y₁), hFcap_xy₁_34, rfl⟩⟩
            obtain ⟨Q_t, hQt_box, hQt_planes, _, _⟩ :=
              hQ_box (zhTetFinset t') hs'_ne ⟨t', ht'_mem, Finset.Subset.rfl⟩ hhit_34
            have hQt_eq_of_E : ∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
                ∀ q ∈ closedCube3 1, ι_ref w = E_box₁ q → Q_t w = q := by
              intro w hw q hq hEq
              have hQ1 : Q_t w ∈ closedCube3 1 :=
                fun i => le_trans ((hQt_box w hw).1 i) (by norm_num)
              exact hInjE hQ1 hq ((hQt_box w hw).2.trans hEq)
            rcases ht'_ext with ⟨_, ⟨w_ext, hw_ext, rfl⟩, ⟨q_ext, ⟨hq_ext1, hq_ext_gt⟩, hEq_ext⟩⟩
            have hQt_ext : Q_t w_ext = q_ext := hQt_eq_of_E w_ext hw_ext q_ext hq_ext1 hEq_ext.symm
            have hσ_gt_ext : 3 / 4 < σ * (Q_t w_ext 2) := by rwa [hQt_ext]
            have hσ_ge_all : ∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
                3 / 4 ≤ σ * (Q_t w 2) := by
              rcases hσ with rfl | rfl
              · rcases hQt_planes 2 (-(3 / 4)) (by simp) with hle | hge
                · intro w hw; linarith [hle w hw]
                · exfalso; linarith [hge w_ext hw_ext]
              · rcases hQt_planes 2 (3 / 4) (by simp) with hle | hge
                · exfalso; linarith [hle w_ext hw_ext]
                · intro w hw; linarith [hge w hw]
            rcases hxy₁_Z.2 with ⟨w₁, hw₁_t', hEq_w₁⟩
            have hQt_w₁ : Q_t w₁ = F_cap (x₁, y₁) :=
              hQt_eq_of_E w₁ hw₁_t' (F_cap (x₁, y₁)) (hFcap_maps hxy₁_Z.1) hEq_w₁
            have hx₁_Ioo : -(3 / 4 : ℝ) < x₁ ∧ x₁ < 3 / 4 := hxy₁_V₀.2.1
            have hy₁_Ioo : -(3 / 4 : ℝ) < y₁ ∧ y₁ < 3 / 4 := hxy₁_V₀.2.2
            have hQt_xy_le : ∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
                max (|Q_t w 0|) (|Q_t w 1|) ≤ 3 / 4 := by
              have h0_lo : ∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset t'), -(3 / 4 : ℝ) ≤ Q_t w 0 := by
                rcases hQt_planes 0 (-(3 / 4)) (by simp) with hle | hge
                · exfalso; have h := hle w₁ hw₁_t'; rw [hQt_w₁] at h; dsimp [F_cap] at h; rw [hmk0] at h; linarith
                · exact hge
              have h0_hi : ∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset t'), Q_t w 0 ≤ 3 / 4 := by
                rcases hQt_planes 0 (3 / 4) (by simp) with hle | hge
                · exact hle
                · exfalso; have h := hge w₁ hw₁_t'; rw [hQt_w₁] at h; dsimp [F_cap] at h; rw [hmk0] at h; linarith
              have h1_lo : ∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset t'), -(3 / 4 : ℝ) ≤ Q_t w 1 := by
                rcases hQt_planes 1 (-(3 / 4)) (by simp) with hle | hge
                · exfalso; have h := hle w₁ hw₁_t'; rw [hQt_w₁] at h; dsimp [F_cap] at h; rw [hmk1] at h; linarith
                · exact hge
              have h1_hi : ∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset t'), Q_t w 1 ≤ 3 / 4 := by
                rcases hQt_planes 1 (3 / 4) (by simp) with hle | hge
                · exact hle
                · exfalso; have h := hge w₁ hw₁_t'; rw [hQt_w₁] at h; dsimp [F_cap] at h; rw [hmk1] at h; linarith
              intro w hw
              exact max_le (abs_le.mpr ⟨h0_lo w hw, h0_hi w hw⟩) (abs_le.mpr ⟨h1_lo w hw, h1_hi w hw⟩)
            let f' : Finset (Fin K'.n) := (zhTetFinset t').filter
              (fun v => @decide (Q_t (Pi.single v 1) 2 = σ * (3 / 4)) (Classical.propDecidable _))
            have hf'_sub : f' ⊆ zhTetFinset t' := Finset.filter_subset _ _
            have hSingle_t' : ∀ v ∈ zhTetFinset t',
                (Pi.single v (1 : ℝ) : Fin K'.n → ℝ) ∈ zhSimplexCarrier K'.n (zhTetFinset t') := by
              intro v hv
              refine ⟨fun i => by simp only [Pi.single_apply]; split_ifs <;> norm_num,
                by simp [Pi.single_apply], fun i hi => ?_⟩
              have hne : i ≠ v := fun h => hi (h ▸ hv)
              simp [hne]
            have hf'_iff : ∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
                Q_t w 2 = σ * (3 / 4) ↔ w ∈ zhSimplexCarrier K'.n f' := by
              intro w hw
              constructor
              · intro hw2
                rcases hAffSimpSum Q_t (zhTetFinset t') w hw with ⟨hsum_w, hQt_sum⟩
                have hQt2_sum : Q_t w 2 = ∑ v ∈ zhTetFinset t', w v * (Q_t (Pi.single v 1) 2) := by
                  rw [hQt_sum]; exact hCoordSum _ _ _ 2
                have hzero_sum :
                    ∑ v ∈ zhTetFinset t', w v * (σ * (Q_t (Pi.single v 1) 2) - 3 / 4) = 0 := by
                  have h1 : (∑ v ∈ zhTetFinset t', w v * (σ * (Q_t (Pi.single v 1) 2) - 3 / 4)) =
                      σ * (∑ v ∈ zhTetFinset t', w v * (Q_t (Pi.single v 1) 2)) -
                        (∑ v ∈ zhTetFinset t', w v) * (3 / 4) := by
                    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
                    exact Finset.sum_congr rfl (fun v _ => by ring)
                  rw [h1, ← hQt2_sum, hw2, hsum_w]
                  calc σ * (σ * (3 / 4)) - 1 * (3 / 4) = (σ * σ) * (3 / 4) - 3 / 4 := by ring
                    _ = 0 := by rw [hσ_sq]; ring
                have hnn : ∀ v ∈ zhTetFinset t',
                    0 ≤ w v * (σ * (Q_t (Pi.single v 1) 2) - 3 / 4) := by
                  intro v hv
                  exact mul_nonneg (hw.1 v)
                    (sub_nonneg.mpr (hσ_ge_all (Pi.single v 1) (hSingle_t' v hv)))
                have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero_sum
                refine ⟨hw.1, hw.2.1, fun i hi => ?_⟩
                by_cases hit : i ∈ zhTetFinset t'
                · have hnot_eq : Q_t (Pi.single i 1) 2 ≠ σ * (3 / 4) := by
                    intro heq
                    exact hi (Finset.mem_filter.mpr ⟨hit, @decide_eq_true _ (Classical.propDecidable _) heq⟩)
                  rcases mul_eq_zero.mp (hall0 i hit) with hwi0 | hdiff0
                  · exact hwi0
                  · exfalso
                    apply hnot_eq
                    have hσ_eq : σ * Q_t (Pi.single i 1) 2 = 3 / 4 := by linarith
                    calc Q_t (Pi.single i 1) 2
                        = (σ * σ) * Q_t (Pi.single i 1) 2 := by rw [hσ_sq, one_mul]
                      _ = σ * (σ * Q_t (Pi.single i 1) 2) := by ring
                      _ = σ * (3 / 4) := by rw [hσ_eq]
                · exact hw.2.2 i hit
              · intro hwf'
                rcases hAffSimpSum Q_t f' w hwf' with ⟨hsum_f', hQt_f'⟩
                rw [hQt_f', hCoordSum]
                have hcongr : (∑ v ∈ f', w v * (Q_t (Pi.single v 1) 2)) =
                    ∑ v ∈ f', w v * (σ * (3 / 4)) := by
                  refine Finset.sum_congr rfl (fun v hv => ?_)
                  rw [@of_decide_eq_true _ (Classical.propDecidable _) (Finset.mem_filter.mp hv).2]
                rw [hcongr, ← Finset.sum_mul, hsum_f', one_mul]
            have hBallLift : ∀ p ∈ Metric.ball (x₁, y₁) δ,
                ∃ z ∈ zhSimplexCarrier K'.n f', Q_t z 0 = p.1 ∧ Q_t z 1 = p.2 ∧
                  ι_ref z = E_box₁ (F_cap p) := by
              intro p hp
              have hpZ := (hball_Z hp).2
              rcases hpZ.2 with ⟨z, hz_t', hEq_z⟩
              have hQt_z : Q_t z = F_cap p :=
                hQt_eq_of_E z hz_t' (F_cap p) (hFcap_maps hpZ.1) hEq_z
              have hz_f' : z ∈ zhSimplexCarrier K'.n f' := by
                apply (hf'_iff z hz_t').mp
                rw [hQt_z]; exact hmk2 _ _ _
              refine ⟨z, hz_f', ?_, ?_, hEq_z⟩
              · rw [hQt_z]; exact hmk0 _ _ _
              · rw [hQt_z]; exact hmk1 _ _ _
            have hp0_ball : (x₁, y₁) ∈ Metric.ball (x₁, y₁) δ := Metric.mem_ball_self hδ_pos
            have hp1_ball : (x₁ + δ / 2, y₁) ∈ Metric.ball (x₁, y₁) δ := by
              rw [Metric.mem_ball, Prod.dist_eq]
              simp only [Real.dist_eq, sub_self, abs_zero]
              have : x₁ + δ / 2 - x₁ = δ / 2 := by ring
              rw [this, abs_of_pos (by linarith)]
              exact max_lt (by linarith) hδ_pos
            have hp2_ball : (x₁, y₁ + δ / 2) ∈ Metric.ball (x₁, y₁) δ := by
              rw [Metric.mem_ball, Prod.dist_eq]
              simp only [Real.dist_eq, sub_self, abs_zero]
              have : y₁ + δ / 2 - y₁ = δ / 2 := by ring
              rw [this, abs_of_pos (by linarith)]
              exact max_lt hδ_pos (by linarith)
            obtain ⟨z₀, hz₀_f', hz₀_0, hz₀_1, hz₀_E⟩ := hBallLift (x₁, y₁) hp0_ball
            obtain ⟨z₁_p, hz₁_f', hz₁_0, hz₁_1, _⟩ := hBallLift (x₁ + δ / 2, y₁) hp1_ball
            obtain ⟨z₂_p, hz₂_f', hz₂_0, hz₂_1, _⟩ := hBallLift (x₁, y₁ + δ / 2) hp2_ball
            have hf'_le4 : f'.card ≤ 4 := by
              rw [← hCard4' t' ht'_mem]
              exact Finset.card_le_card hf'_sub
            have hf'_ne4 : f'.card ≠ 4 := by
              intro hc4
              have hf'_eq : f' = zhTetFinset t' :=
                Finset.eq_of_subset_of_card_le hf'_sub (by rw [hCard4' t' ht'_mem, hc4])
              have hw_in : w_ext ∈ zhSimplexCarrier K'.n f' := hf'_eq ▸ hw_ext
              have h2_eq := (hf'_iff w_ext hw_ext).mpr hw_in
              rw [h2_eq] at hσ_gt_ext
              have : σ * (σ * (3 / 4)) = 3 / 4 := by
                calc σ * (σ * (3 / 4)) = (σ * σ) * (3 / 4) := by ring
                  _ = 3 / 4 := by rw [hσ_sq]; ring
              linarith
            have hf'_ne0 : f'.card ≠ 0 := by
              intro hc0
              rw [Finset.card_eq_zero.mp hc0] at hz₀_f'
              rcases hAffSimpSum Q_t ∅ z₀ hz₀_f' with ⟨hsum0, _⟩
              simp at hsum0
            have hf'_ne1 : f'.card ≠ 1 := by
              intro hc1
              rcases Finset.card_eq_one.mp hc1 with ⟨v₀, hv₀_eq⟩
              rw [hv₀_eq] at hz₀_f' hz₁_f'
              rcases hAffSimpSum Q_t {v₀} z₀ hz₀_f' with ⟨hs0, hQ0⟩
              rcases hAffSimpSum Q_t {v₀} z₁_p hz₁_f' with ⟨hs1, hQ1⟩
              rw [Finset.sum_singleton] at hs0 hs1 hQ0 hQ1
              rw [hs0, one_smul] at hQ0
              rw [hs1, one_smul] at hQ1
              have : Q_t z₀ 0 = Q_t z₁_p 0 := by rw [hQ0, hQ1]
              linarith [hz₀_0, hz₁_0]
            have hf'_ne2 : f'.card ≠ 2 := by
              intro hc2
              rcases Finset.card_eq_two.mp hc2 with ⟨v₀, v₁, hv_ne, hv_eq⟩
              rw [hv_eq] at hz₀_f' hz₁_f' hz₂_f'
              let a₀ := Q_t (Pi.single v₀ 1) 0
              let b₀ := Q_t (Pi.single v₀ 1) 1
              let a₁ := Q_t (Pi.single v₁ 1) 0
              let b₁ := Q_t (Pi.single v₁ 1) 1
              have hLine : ∀ w ∈ zhSimplexCarrier K'.n {v₀, v₁},
                  (Q_t w 0 - a₀) * (b₁ - b₀) - (Q_t w 1 - b₀) * (a₁ - a₀) = 0 ∧
                  Q_t w 0 = a₀ + w v₁ * (a₁ - a₀) := by
                intro w hw
                rcases hAffSimpSum Q_t {v₀, v₁} w hw with ⟨hsw, hQw⟩
                have h0_c := hCoordSum {v₀, v₁} (fun v => Q_t (Pi.single v 1)) w 0
                have h1_c := hCoordSum {v₀, v₁} (fun v => Q_t (Pi.single v 1)) w 1
                rw [Finset.sum_pair hv_ne] at hsw
                have hx_w : Q_t w 0 = w v₀ * a₀ + w v₁ * a₁ := by
                  rw [hQw, h0_c, Finset.sum_pair hv_ne]
                have hy_w : Q_t w 1 = w v₀ * b₀ + w v₁ * b₁ := by
                  rw [hQw, h1_c, Finset.sum_pair hv_ne]
                have hw0_eq : w v₀ = 1 - w v₁ := by linarith
                rw [hw0_eq] at hx_w hy_w
                exact ⟨by rw [hx_w, hy_w]; ring, by rw [hx_w]; ring⟩
              have he0 := (hLine z₀ hz₀_f').1
              have he1 := (hLine z₁_p hz₁_f').1
              have he2 := (hLine z₂_p hz₂_f').1
              rw [hz₀_0, hz₀_1] at he0
              rw [hz₁_0, hz₁_1] at he1
              rw [hz₂_0, hz₂_1] at he2
              have hb_diff : (δ / 2) * (b₁ - b₀) = 0 := by linarith
              have ha_diff : (δ / 2) * (a₁ - a₀) = 0 := by linarith
              have ha_eq : a₁ = a₀ := by
                rcases mul_eq_zero.mp ha_diff with hd0 | ha0
                · exfalso; linarith
                · linarith
              have hx0_a := (hLine z₀ hz₀_f').2
              have hx1_a := (hLine z₁_p hz₁_f').2
              rw [hz₀_0, ha_eq, sub_self, mul_zero, add_zero] at hx0_a
              rw [hz₁_0, ha_eq, sub_self, mul_zero, add_zero] at hx1_a
              linarith
            have hf'_card3 : f'.card = 3 := by omega
            have hf'_Dσ : ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_σ := by
              rintro _ ⟨w, hw_f', rfl⟩
              have hw_t' : w ∈ zhSimplexCarrier K'.n (zhTetFinset t') :=
                ⟨hw_f'.1, hw_f'.2.1, fun i hi => hw_f'.2.2 i (fun hf => hi (hf'_sub hf))⟩
              have hQt_1 : Q_t w ∈ closedCube3 1 :=
                fun i => le_trans ((hQt_box w hw_t').1 i) (by norm_num)
              exact ⟨Q_t w, ⟨hQt_1, hQt_xy_le w hw_t', (hf'_iff w hw_t').mpr hw_f'⟩,
                (hQt_box w hw_t').2⟩
            have hf'_surf : f' ∈ fc1SurfTris K' X₀' :=
              (hCore.2.2.2.2.2.2.2.1 f').mpr ⟨hf'_card3, ⟨t', ht'_mem, hf'_sub⟩, Or.inr (hD_or _ hf'_Dσ)⟩
            have hf'_tris : f' ∈ tris_σ :=
              List.mem_filter.mpr ⟨hf'_surf, @decide_eq_true _ (Classical.propDecidable _) hf'_Dσ⟩
            have hxy₁_Cσ : E_box₁ (F_cap (x₁, y₁)) ∈ C_σ := by
              rw [← hz₀_E]
              exact ⟨z₀, ⟨f', hf'_tris, hz₀_f'⟩, rfl⟩
            have hxy₁_Pσ : (x₁, y₁) ∈ P_σ := ⟨hxy₁_Z.1, hxy₁_Cσ⟩
            have hdist_lt : dist (x₀, y₀) (x₁, y₁) < ε := by
              rw [dist_comm]
              exact Metric.mem_ball.mp hxy₁_V₀.1
            exact ⟨(x₁, y₁), hxy₁_Pσ, hdist_lt⟩
          rwa [hCl_Pσ.closure_eq] at hmem_cl
        have hS34_sub_Pσ : S_34 ⊆ P_σ := by
          have hcl_eq : closure (Set.Ioo (-(3 / 4 : ℝ)) (3 / 4) ×ˢ Set.Ioo (-(3 / 4 : ℝ)) (3 / 4)) = S_34 := by
            rw [closure_prod_eq, closure_Ioo (by norm_num)]
          rw [← hcl_eq]
          exact hCl_Pσ.closure_subset_iff.mpr hOpenSq_in_Pσ
        rintro _ ⟨q, ⟨_, hq_m, hq_z⟩, rfl⟩
        have hq0 : |q 0| ≤ 3 / 4 := le_trans (le_max_left _ _) hq_m
        have hq1 : |q 1| ≤ 3 / 4 := le_trans (le_max_right _ _) hq_m
        have hp_S34 : (q 0, q 1) ∈ S_34 := ⟨abs_le.mp hq0, abs_le.mp hq1⟩
        have hp_Pσ := hS34_sub_Pσ hp_S34
        have hF_eq : F_cap (q 0, q 1) = q := by
          ext i; fin_cases i
          · exact hmk0 (q 0) (q 1) (σ * (3 / 4))
          · exact hmk1 (q 0) (q 1) (σ * (3 / 4))
          · change (BraidClosure.mkR3 (q 0) (q 1) (σ * (3 / 4))) 2 = q 2
            rw [hmk2, hq_z]
        have hp_Cσ : E_box₁ (F_cap (q 0, q 1)) ∈ C_σ := hp_Pσ.2
        rwa [hF_eq] at hp_Cσ
    refine ⟨?_, ?_⟩
    · have hneg := hCapUnified (-1) (Or.inl rfl)
      have hD_eq : E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧
          q 2 = (-1 : ℝ) * (3 / 4 : ℝ)} = D_neg := by
        dsimp only [D_neg]; congr 1; ext q; simp
      have htris_eq : (fc1SurfTris K' X₀').filter (fun f' =>
          @decide (ι_ref '' zhSimplexCarrier K'.n f' ⊆
            E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧
              q 2 = (-1 : ℝ) * (3 / 4 : ℝ)}) (Classical.propDecidable _)) = tris_D_neg := by
        dsimp only [tris_D_neg]
        rw [hD_eq]
      simpa only [hD_eq, htris_eq] using hneg
    · have hpos := hCapUnified 1 (Or.inr rfl)
      have hD_eq : E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧
          q 2 = (1 : ℝ) * (3 / 4 : ℝ)} = D_pos := by
        dsimp only [D_pos]; congr 1; ext q; simp
      have htris_eq : (fc1SurfTris K' X₀').filter (fun f' =>
          @decide (ι_ref '' zhSimplexCarrier K'.n f' ⊆
            E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧
              q 2 = (1 : ℝ) * (3 / 4 : ℝ)}) (Classical.propDecidable _)) = tris_D_pos := by
        dsimp only [tris_D_pos]
        rw [hD_eq]
      simpa only [hD_eq, htris_eq] using hpos

  rcases h_s3 with ⟨hCar_Dn, hCar_Dp⟩
  exact ⟨hSub_rem, hSub_AL, hSub_AR, hSub_Dn, hSub_Dp,
    hCar_rem, hCar_AL, hCar_AR, hCar_Dn, hCar_Dp,
    hRem_in_post, hPerm_pre, hPerm_post, hQ_box⟩


theorem cut2ad_proper_affine_square_patch_engine : ∀ (N : ℕ) (tris_amb tris : List (Finset (Fin N)))
      (φ : (Fin N → ℝ) → ℝ × ℝ) (ψ : ℝ × ℝ → (Fin N → ℝ)),
      FC1SPSquarePatchToolkit →
      tris.Nodup →
      (∀ f ∈ tris, f.card = 3) →
      (∀ f ∈ tris, f ∈ tris_amb) →
      (∀ e ∈ surf2Edges N tris_amb,
        (tris_amb.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (tris_amb.filter (fun f => decide (e ⊆ f))).length = 2) →
      ContinuousOn φ (surf2Carrier N tris) →
      ContinuousOn ψ (closedSquare2 1) →
      Set.MapsTo φ (surf2Carrier N tris) (closedSquare2 1) →
      Set.MapsTo ψ (closedSquare2 1) (surf2Carrier N tris) →
      (∀ w ∈ surf2Carrier N tris, ψ (φ w) = w) →
      (∀ p ∈ closedSquare2 1, φ (ψ p) = p) →
      (∀ f ∈ tris, ∃ A_f : (Fin N → ℝ) →ᵃ[ℝ] (ℝ × ℝ),
        Set.EqOn φ A_f (zhSimplexCarrier N f)) →
      IsFC1SContractiblePatch N tris :=
by
  intro N tris_amb tris φ ψ hTk hNodup hCard3 hSubAmb hMultAmb
    hCont_φ hCont_ψ hMaps_φ hMaps_ψ hLeft hRight hAff
  have hp0 : ((0 : ℝ), (0 : ℝ)) ∈ closedSquare2 1 := by
    simp [closedSquare2]
  have hTris_ne : tris ≠ [] := by
    intro hNil
    rcases hMaps_ψ hp0 with ⟨f, hf, _⟩
    rw [hNil] at hf
    cases hf
  have hEdgeMult : ∀ e ∈ surf2Edges N tris,
      (tris.filter (fun f => decide (e ⊆ f))).length = 1 ∨
      (tris.filter (fun f => decide (e ⊆ f))).length = 2 := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨_, he_card, f₀, hf₀, he_sub⟩
    let P : Finset (Fin N) → Bool := fun f => decide (e ⊆ f)
    have hf₀_mem : f₀ ∈ tris.filter P :=
      List.mem_filter.mpr ⟨hf₀, decide_eq_true he_sub⟩
    have hpos : 0 < (tris.filter P).length := List.length_pos_of_mem hf₀_mem
    have he_amb : e ∈ surf2Edges N tris_amb :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_card, f₀, hSubAmb f₀ hf₀, he_sub⟩
    have hamb_le : (tris_amb.filter P).length ≤ 2 := by
      dsimp only [P]
      rcases hMultAmb e he_amb with h1 | h2 <;> omega
    have hsub_fin : (tris.filter P).toFinset ⊆ (tris_amb.filter P).toFinset := by
      intro g hg
      rcases List.mem_filter.mp (List.mem_toFinset.mp hg) with ⟨hg_t, hg_P⟩
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hSubAmb g hg_t, hg_P⟩)
    have hlen_le : (tris.filter P).length ≤ (tris_amb.filter P).length := by
      calc (tris.filter P).length
          = (tris.filter P).toFinset.card := (List.toFinset_card_of_nodup (hNodup.filter P)).symm
        _ ≤ (tris_amb.filter P).toFinset.card := Finset.card_le_card hsub_fin
        _ ≤ (tris_amb.filter P).length := List.toFinset_card_le (tris_amb.filter P)
    change (tris.filter P).length = 1 ∨ (tris.filter P).length = 2
    omega
  let stdE : Fin N → (Fin N → ℝ) := fun v => Pi.single v (1 : ℝ)
  have hStdE_nonneg : ∀ (v i : Fin N), 0 ≤ stdE v i := by
    intro v i
    dsimp only [stdE]
    by_cases h : i = v
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have hStdE_sum : ∀ v : Fin N, ∑ i : Fin N, stdE v i = 1 := by
    intro v
    dsimp only [stdE]
    rw [Finset.sum_eq_single v]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hv
      exact absurd (Finset.mem_univ v) hv
  have hStdE_mem : ∀ {s : Finset (Fin N)} {v : Fin N}, v ∈ s → stdE v ∈ simplexCarrier N s := by
    intro s v hv
    refine ⟨hStdE_nonneg v, hStdE_sum v, ?_⟩
    intro i hi
    have hne : i ≠ v := fun hEq => hi (hEq ▸ hv)
    simp [stdE, hne]
  have hStdE_car : ∀ {f : Finset (Fin N)} {v : Fin N},
      f ∈ tris → v ∈ f → stdE v ∈ surf2Carrier N tris :=
    fun hf hv => ⟨_, hf, hStdE_mem hv⟩
  have hStdE_inj : Function.Injective stdE := by
    intro u v huv
    by_contra hne
    have h1 : stdE u u = stdE v u := congrArg (fun w => w u) huv
    dsimp only [stdE] at h1
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h1
    norm_num at h1
  have hInj_φ : Set.InjOn φ (surf2Carrier N tris) := by
    intro w₁ hw₁ w₂ hw₂ hEq
    calc w₁ = ψ (φ w₁) := (hLeft w₁ hw₁).symm
      _ = ψ (φ w₂) := by rw [hEq]
      _ = w₂ := hLeft w₂ hw₂
  have hComb3_mem : ∀ {s : Finset (Fin N)} {u₀ u₁ u₂ : Fin N} {c₀ c₁ c₂ : ℝ},
      u₀ ∈ s → u₁ ∈ s → u₂ ∈ s →
      0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → c₀ + c₁ + c₂ = 1 →
      c₀ • stdE u₀ + c₁ • stdE u₁ + c₂ • stdE u₂ ∈ simplexCarrier N s := by
    intro s u₀ u₁ u₂ c₀ c₁ c₂ hu₀ hu₁ hu₂ hc₀ hc₁ hc₂ hcsum
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg
        (add_nonneg (mul_nonneg hc₀ (hStdE_nonneg u₀ i)) (mul_nonneg hc₁ (hStdE_nonneg u₁ i)))
        (mul_nonneg hc₂ (hStdE_nonneg u₂ i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        hStdE_sum]
      linarith
    · intro i hi
      have h0 : i ≠ u₀ := fun h => hi (h ▸ hu₀)
      have h1 : i ≠ u₁ := fun h => hi (h ▸ hu₁)
      have h2 : i ≠ u₂ := fun h => hi (h ▸ hu₂)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdE,
        Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
      ring
  have hAff3 : ∀ (A : (Fin N → ℝ) →ᵃ[ℝ] (ℝ × ℝ)) (p₀ p₁ p₂ : Fin N → ℝ) (c₀ c₁ c₂ : ℝ),
      c₀ + c₁ + c₂ = 1 →
      A (c₀ • p₀ + c₁ • p₁ + c₂ • p₂) = c₀ • A p₀ + c₁ • A p₁ + c₂ • A p₂ := by
    intro A p₀ p₁ p₂ c₀ c₁ c₂ hc
    have hlin1 : A.linear (p₁ - p₀) = A p₁ - A p₀ := by
      have hm := A.map_vadd p₀ (p₁ - p₀)
      simp only [vadd_eq_add, sub_add_cancel] at hm
      ext <;> [have h := congrArg Prod.fst hm; have h := congrArg Prod.snd hm] <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at h ⊢ <;> linarith
    have hlin2 : A.linear (p₂ - p₀) = A p₂ - A p₀ := by
      have hm := A.map_vadd p₀ (p₂ - p₀)
      simp only [vadd_eq_add, sub_add_cancel] at hm
      ext <;> [have h := congrArg Prod.fst hm; have h := congrArg Prod.snd hm] <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at h ⊢ <;> linarith
    have hv : c₀ • p₀ + c₁ • p₁ + c₂ • p₂ = (c₁ • (p₁ - p₀) + c₂ • (p₂ - p₀)) +ᵥ p₀ := by
      ext i
      simp only [vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      linarith [show c₀ * p₀ i = (1 - c₁ - c₂) * p₀ i by rw [show c₀ = 1 - c₁ - c₂ by linarith]]
    rw [hv, A.map_vadd, LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul,
      hlin1, hlin2, vadd_eq_add]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      linarith [show c₀ * (A p₀).1 = (1 - c₁ - c₂) * (A p₀).1 by rw [show c₀ = 1 - c₁ - c₂ by linarith]]
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      linarith [show c₀ * (A p₀).2 = (1 - c₁ - c₂) * (A p₀).2 by rw [show c₀ = 1 - c₁ - c₂ by linarith]]
  have hBary3 : ∀ {f : Finset (Fin N)} {u₀ u₁ u₂ : Fin N},
      f ∈ tris → u₀ ≠ u₁ → u₀ ≠ u₂ → u₁ ≠ u₂ → f = {u₀, u₁, u₂} →
      ∀ w ∈ simplexCarrier N f,
        w = w u₀ • stdE u₀ + w u₁ • stdE u₁ + w u₂ • stdE u₂ ∧
        w u₀ + w u₁ + w u₂ = 1 ∧
        φ w = w u₀ • φ (stdE u₀) + w u₁ • φ (stdE u₁) + w u₂ • φ (stdE u₂) := by
    intro f u₀ u₁ u₂ hf h01 h02 h12 hf_eq w hw
    have hw_decomp : w = w u₀ • stdE u₀ + w u₁ • stdE u₁ + w u₂ • stdE u₂ := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdE]
      by_cases hi0 : i = u₀
      · subst hi0
        rw [Pi.single_eq_same, Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h02]
        ring
      · by_cases hi1 : i = u₁
        · subst hi1
          rw [Pi.single_eq_of_ne (Ne.symm h01), Pi.single_eq_same, Pi.single_eq_of_ne h12]
          ring
        · by_cases hi2 : i = u₂
          · subst hi2
            rw [Pi.single_eq_of_ne (Ne.symm h02), Pi.single_eq_of_ne (Ne.symm h12), Pi.single_eq_same]
            ring
          · have hnot : i ∉ f := by
              rw [hf_eq]
              simp [hi0, hi1, hi2]
            rw [hw.2.2 i hnot, Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1, Pi.single_eq_of_ne hi2]
            ring
    have hw_sum : w u₀ + w u₁ + w u₂ = 1 := by
      have hsub : ∑ i ∈ ({u₀, u₁, u₂} : Finset (Fin N)), w i = ∑ i : Fin N, w i := by
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro i _ hi
        exact hw.2.2 i (hf_eq ▸ hi)
      have h0_not : u₀ ∉ ({u₁, u₂} : Finset (Fin N)) := by simp [h01, h02]
      have h1_not : u₁ ∉ ({u₂} : Finset (Fin N)) := by simp [h12]
      rw [Finset.sum_insert h0_not, Finset.sum_insert h1_not, Finset.sum_singleton, hw.2.1] at hsub
      linarith
    obtain ⟨A_f, hA_f⟩ := hAff f hf
    have hu0_mem : u₀ ∈ f := by rw [hf_eq]; simp
    have hu1_mem : u₁ ∈ f := by rw [hf_eq]; simp
    have hu2_mem : u₂ ∈ f := by rw [hf_eq]; simp
    have hφ_eq : φ w = w u₀ • φ (stdE u₀) + w u₁ • φ (stdE u₁) + w u₂ • φ (stdE u₂) := by
      rw [hA_f hw, hA_f (hStdE_mem hu0_mem), hA_f (hStdE_mem hu1_mem), hA_f (hStdE_mem hu2_mem)]
      conv_lhs => rw [hw_decomp]
      exact hAff3 A_f (stdE u₀) (stdE u₁) (stdE u₂) (w u₀) (w u₁) (w u₂) hw_sum
    exact ⟨hw_decomp, hw_sum, hφ_eq⟩
  have hVertY_ge : ∀ {f : Finset (Fin N)} {v : Fin N},
      f ∈ tris → v ∈ f → -1 ≤ (φ (stdE v)).2 := by
    intro f v hf hv
    exact (abs_le.mp (hMaps_φ (hStdE_car hf hv)).2).1
  have hBotSupp : ∀ {f : Finset (Fin N)} {w : Fin N → ℝ},
      f ∈ tris → w ∈ simplexCarrier N f →
      ((φ w).2 = -1 ↔ ∀ v ∈ f, 0 < w v → (φ (stdE v)).2 = -1) := by
    intro f w hf hw
    rcases Finset.card_eq_three.mp (hCard3 f hf) with ⟨u₀, u₁, u₂, h01, h02, h12, hf_eq⟩
    rcases hBary3 hf h01 h02 h12 hf_eq w hw with ⟨_, hw_sum, hφ_eq⟩
    have hφ2 : (φ w).2 = w u₀ * (φ (stdE u₀)).2 + w u₁ * (φ (stdE u₁)).2 + w u₂ * (φ (stdE u₂)).2 := by
      simpa only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hφ_eq
    have hy0 : -1 ≤ (φ (stdE u₀)).2 := hVertY_ge hf (by rw [hf_eq]; simp)
    have hy1 : -1 ≤ (φ (stdE u₁)).2 := hVertY_ge hf (by rw [hf_eq]; simp)
    have hy2 : -1 ≤ (φ (stdE u₂)).2 := hVertY_ge hf (by rw [hf_eq]; simp)
    have hd0 : 0 ≤ w u₀ * ((φ (stdE u₀)).2 + 1) := mul_nonneg (hw.1 u₀) (by linarith)
    have hd1 : 0 ≤ w u₁ * ((φ (stdE u₁)).2 + 1) := mul_nonneg (hw.1 u₁) (by linarith)
    have hd2 : 0 ≤ w u₂ * ((φ (stdE u₂)).2 + 1) := mul_nonneg (hw.1 u₂) (by linarith)
    have hsum_d : (φ w).2 + 1 =
        w u₀ * ((φ (stdE u₀)).2 + 1) + w u₁ * ((φ (stdE u₁)).2 + 1) + w u₂ * ((φ (stdE u₂)).2 + 1) := by
      rw [hφ2]
      linarith
    constructor
    · intro hbot v hv hwv
      have hv_cases : v = u₀ ∨ v = u₁ ∨ v = u₂ := by
        rw [hf_eq] at hv
        simpa using hv
      rcases hv_cases with rfl | rfl | rfl
      · by_contra hne
        have hpos : 0 < w v * ((φ (stdE v)).2 + 1) :=
          mul_pos hwv (lt_of_le_of_ne (by linarith) (fun h => hne (by linarith)))
        linarith
      · by_contra hne
        have hpos : 0 < w v * ((φ (stdE v)).2 + 1) :=
          mul_pos hwv (lt_of_le_of_ne (by linarith) (fun h => hne (by linarith)))
        linarith
      · by_contra hne
        have hpos : 0 < w v * ((φ (stdE v)).2 + 1) :=
          mul_pos hwv (lt_of_le_of_ne (by linarith) (fun h => hne (by linarith)))
        linarith
    · intro hall
      have hterm0 : w u₀ * ((φ (stdE u₀)).2 + 1) = 0 := by
        rcases eq_or_lt_of_le (hw.1 u₀) with h0 | hpos
        · rw [← h0, zero_mul]
        · rw [hall u₀ (by rw [hf_eq]; simp) hpos]; ring
      have hterm1 : w u₁ * ((φ (stdE u₁)).2 + 1) = 0 := by
        rcases eq_or_lt_of_le (hw.1 u₁) with h0 | hpos
        · rw [← h0, zero_mul]
        · rw [hall u₁ (by rw [hf_eq]; simp) hpos]; ring
      have hterm2 : w u₂ * ((φ (stdE u₂)).2 + 1) = 0 := by
        rcases eq_or_lt_of_le (hw.1 u₂) with h0 | hpos
        · rw [← h0, zero_mul]
        · rw [hall u₂ (by rw [hf_eq]; simp) hpos]; ring
      linarith
  have hNotAll3Bot : ∀ f ∈ tris, ¬ (∀ v ∈ f, (φ (stdE v)).2 = -1) := by
    intro f hf hall
    obtain ⟨A_f, hA_f⟩ := hAff f hf
    let g : (Fin N → ℝ) → ℝ := fun w => (A_f w).1
    have hCont_g : Continuous g := continuous_fst.comp A_f.continuous_of_finiteDimensional
    have hInj_g : Set.InjOn g (zhSimplexCarrier N f) := by
      intro w₁ hw₁ w₂ hw₂ hgeq
      have hy₁ : (φ w₁).2 = -1 := (hBotSupp hf hw₁).mpr (fun v hv _ => hall v hv)
      have hy₂ : (φ w₂).2 = -1 := (hBotSupp hf hw₂).mpr (fun v hv _ => hall v hv)
      have hx₁ : (φ w₁).1 = g w₁ := by dsimp [g]; rw [hA_f hw₁]
      have hx₂ : (φ w₂).1 = g w₂ := by dsimp [g]; rw [hA_f hw₂]
      exact hInj_φ ⟨f, hf, hw₁⟩ ⟨f, hf, hw₂⟩ (Prod.ext (by linarith) (by linarith))
    exact (hTk.2.1 N f (hCard3 f hf)).1 g hCont_g.continuousOn hInj_g
  have hBdryNe : (surf2BdryEdges N tris).Nonempty := by
    classical
    let X_V : Finset ℝ := (surf2Verts N tris).image (fun v => (φ (stdE v)).1)
    let D : ℕ := X_V.card + 1
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD_pos
    let τ : Fin D → ℝ := fun k => (k.val : ℝ) / (D : ℝ)
    have hτ_inj : Function.Injective τ := by
      intro k₁ k₂ hk
      dsimp only [τ] at hk
      have hk_cast : (k₁.val : ℝ) = (k₂.val : ℝ) := (div_left_inj' hD_ne).mp hk
      exact Fin.ext (Nat.cast_inj.mp hk_cast)
    let S_grid : Finset ℝ := Finset.univ.image τ
    have hS_card : S_grid.card = X_V.card + 1 := by
      dsimp only [S_grid, D]
      rw [Finset.card_image_of_injective _ hτ_inj, Finset.card_fin]
    have hNotSub : ¬ (S_grid ⊆ X_V) := by
      intro hsub
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨t_star, ht_mem⟩ := Finset.sdiff_nonempty.mpr hNotSub
    rcases Finset.mem_sdiff.mp ht_mem with ⟨ht_grid, ht_not_XV⟩
    rcases Finset.mem_image.mp ht_grid with ⟨k_star, _, rfl⟩
    have ht0 : 0 ≤ τ k_star := div_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
    have ht1 : τ k_star < 1 :=
      (div_lt_one hD_pos).mpr (Nat.cast_lt.mpr k_star.isLt)
    let p_star : ℝ × ℝ := (τ k_star, -1)
    have hp_star : p_star ∈ closedSquare2 1 := by
      refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
      dsimp only [p_star]
      norm_num
    let w_star : Fin N → ℝ := ψ p_star
    obtain ⟨f_star, hf_star, hw_star⟩ := hMaps_ψ hp_star
    have hφ_wstar : φ w_star = (τ k_star, -1) := hRight p_star hp_star
    let e₀ : Finset (Fin N) := f_star.filter (fun v => 0 < w_star v)
    have he₀_sub : e₀ ⊆ f_star := Finset.filter_subset _ _
    have he₀_bot : ∀ v ∈ e₀, (φ (stdE v)).2 = -1 := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hv_f, hv_pos⟩
      exact (hBotSupp hf_star hw_star).mp (congrArg Prod.snd hφ_wstar) v hv_f hv_pos
    have he₀_ne : e₀.Nonempty := by
      by_contra hEmpty
      rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
      have hall0 : ∀ i : Fin N, w_star i = 0 := by
        intro i
        by_cases hi : i ∈ f_star
        · by_contra hne0
          have hpos : 0 < w_star i := lt_of_le_of_ne (hw_star.1 i) (Ne.symm hne0)
          have hmem : i ∈ e₀ := Finset.mem_filter.mpr ⟨hi, hpos⟩
          rw [hEmpty] at hmem
          exact Finset.notMem_empty i hmem
        · exact hw_star.2.2 i hi
      have hsum0 : ∑ i : Fin N, w_star i = 0 :=
        Finset.sum_eq_zero (fun i _ => hall0 i)
      linarith [hw_star.2.1]
    have he₀_ge1 : 1 ≤ e₀.card := Finset.one_le_card.mpr he₀_ne
    have he₀_le3 : e₀.card ≤ 3 := by
      calc e₀.card ≤ f_star.card := Finset.card_le_card he₀_sub
        _ = 3 := hCard3 f_star hf_star
    have he₀_ne3 : e₀.card ≠ 3 := by
      intro hc3
      have hEq : e₀ = f_star :=
        Finset.eq_of_subset_of_card_le he₀_sub (by rw [hCard3 f_star hf_star, hc3])
      exact hNotAll3Bot f_star hf_star (fun v hv => he₀_bot v (hEq.symm ▸ hv))
    have he₀_ne1 : e₀.card ≠ 1 := by
      intro hc1
      rcases Finset.card_eq_one.mp hc1 with ⟨v₀, hv₀_eq⟩
      have hv₀_e : v₀ ∈ e₀ := by rw [hv₀_eq]; simp
      have hv₀_f : v₀ ∈ f_star := he₀_sub hv₀_e
      have hother0 : ∀ i : Fin N, i ≠ v₀ → w_star i = 0 := by
        intro i hi_ne
        by_cases hi_f : i ∈ f_star
        · by_contra hne0
          have hpos : 0 < w_star i := lt_of_le_of_ne (hw_star.1 i) (Ne.symm hne0)
          have himem : i ∈ e₀ := Finset.mem_filter.mpr ⟨hi_f, hpos⟩
          rw [hv₀_eq, Finset.mem_singleton] at himem
          exact hi_ne himem
        · exact hw_star.2.2 i hi_f
      have hw_v0 : w_star v₀ = 1 := by
        have h1 := hw_star.2.1
        rw [Finset.sum_eq_single v₀ (fun b _ hb => hother0 b hb)
          (fun hv => absurd (Finset.mem_univ v₀) hv)] at h1
        exact h1
      have hw_eq_std : w_star = stdE v₀ := by
        ext i
        dsimp only [stdE]
        by_cases hi : i = v₀
        · subst hi; rw [hw_v0, Pi.single_eq_same]
        · rw [hother0 i hi, Pi.single_eq_of_ne hi]
      have hv₀_verts : v₀ ∈ surf2Verts N tris :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, f_star, hf_star, hv₀_f⟩
      have hmem_XV : τ k_star ∈ X_V := by
        have hx : (φ (stdE v₀)).1 = τ k_star := by
          rw [← hw_eq_std, hφ_wstar]
        exact Finset.mem_image.mpr ⟨v₀, hv₀_verts, hx⟩
      exact ht_not_XV hmem_XV
    have he₀_card2 : e₀.card = 2 := by omega
    have he₀_edges : e₀ ∈ surf2Edges N tris :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, he₀_card2, f_star, hf_star, he₀_sub⟩
    rcases Finset.card_eq_two.mp he₀_card2 with ⟨a, b, hab, he₀_ab⟩
    have ha_e : a ∈ e₀ := by rw [he₀_ab]; simp
    have hb_e : b ∈ e₀ := by rw [he₀_ab]; simp
    let x_a : ℝ := (φ (stdE a)).1
    let x_b : ℝ := (φ (stdE b)).1
    have hφ_a : φ (stdE a) = (x_a, -1) := Prod.ext rfl (he₀_bot a ha_e)
    have hφ_b : φ (stdE b) = (x_b, -1) := Prod.ext rfl (he₀_bot b hb_e)
    have hxab_ne : x_a ≠ x_b := by
      intro hxeq
      have hφab : φ (stdE a) = φ (stdE b) := by rw [hφ_a, hφ_b, hxeq]
      have ha_car : stdE a ∈ surf2Carrier N tris := hStdE_car hf_star (he₀_sub ha_e)
      have hb_car : stdE b ∈ surf2Carrier N tris := hStdE_car hf_star (he₀_sub hb_e)
      exact hab (hStdE_inj (hInj_φ ha_car hb_car hφab))
    have hxba_ne : x_b - x_a ≠ 0 := sub_ne_zero.mpr (Ne.symm hxab_ne)
    have hxba_abs_pos : 0 < |x_b - x_a| := abs_pos.mpr hxba_ne
    let P₀ : Finset (Fin N) → Bool := fun f => decide (e₀ ⊆ f)
    have hLen_not2 : (tris.filter P₀).length ≠ 2 := by
      intro hlen2
      have hNodup_L0 : (tris.filter P₀).Nodup := hNodup.filter P₀
      rcases hL0_eq : tris.filter P₀ with _ | ⟨f₀, _ | ⟨f₁, _ | ⟨f₂, tl⟩⟩⟩
      · simp [hL0_eq] at hlen2
      · simp [hL0_eq] at hlen2
      · rw [hL0_eq] at hNodup_L0
        have hf01_ne : f₀ ≠ f₁ := by
          intro hEq
          rcases List.nodup_cons.mp hNodup_L0 with ⟨hnot, _⟩
          exact hnot (by simp [hEq])
        have hf₀_memL : f₀ ∈ tris.filter P₀ := by rw [hL0_eq]; simp
        have hf₁_memL : f₁ ∈ tris.filter P₀ := by rw [hL0_eq]; simp
        rcases List.mem_filter.mp hf₀_memL with ⟨hf₀, hf₀_P⟩
        rcases List.mem_filter.mp hf₁_memL with ⟨hf₁, hf₁_P⟩
        have he₀_f₀ : e₀ ⊆ f₀ := of_decide_eq_true hf₀_P
        have he₀_f₁ : e₀ ⊆ f₁ := of_decide_eq_true hf₁_P
        have hExtract3 : ∀ f ∈ tris, e₀ ⊆ f →
            ∃ c : Fin N, c ≠ a ∧ c ≠ b ∧ f = {a, b, c} := by
          intro f hf hef
          have ha_f : a ∈ f := hef ha_e
          have hb_f : b ∈ f := hef hb_e
          have hb_era : b ∈ f.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hb_f⟩
          have hcard_era1 : (f.erase a).card = 2 := by
            rw [Finset.card_erase_of_mem ha_f, hCard3 f hf]
          have hcard_era2 : ((f.erase a).erase b).card = 1 := by
            rw [Finset.card_erase_of_mem hb_era, hcard_era1]
          rcases Finset.card_eq_one.mp hcard_era2 with ⟨c, hc_eq⟩
          have hc_mem2 : c ∈ (f.erase a).erase b := by rw [hc_eq]; simp
          rcases Finset.mem_erase.mp hc_mem2 with ⟨hcb, hc_mem1⟩
          rcases Finset.mem_erase.mp hc_mem1 with ⟨hca, _⟩
          have hf_ins : f = {a, b, c} := by
            calc f = insert a (f.erase a) := (Finset.insert_erase ha_f).symm
              _ = insert a (insert b ((f.erase a).erase b)) := by rw [Finset.insert_erase hb_era]
              _ = {a, b, c} := by rw [hc_eq]
          exact ⟨c, hca, hcb, hf_ins⟩
        obtain ⟨c₀, hc₀_a, hc₀_b, hf₀_eq⟩ := hExtract3 f₀ hf₀ he₀_f₀
        obtain ⟨c₁, hc₁_a, hc₁_b, hf₁_eq⟩ := hExtract3 f₁ hf₁ he₀_f₁
        have hc01_ne : c₀ ≠ c₁ := by
          intro hEq
          exact hf01_ne (by rw [hf₀_eq, hf₁_eq, hEq])
        let x₀ : ℝ := (φ (stdE c₀)).1
        let y₀ : ℝ := (φ (stdE c₀)).2
        let x₁ : ℝ := (φ (stdE c₁)).1
        let y₁ : ℝ := (φ (stdE c₁)).2
        have hφ_c₀ : φ (stdE c₀) = (x₀, y₀) := Prod.ext rfl rfl
        have hφ_c₁ : φ (stdE c₁) = (x₁, y₁) := Prod.ext rfl rfl
        have hy₀_ge : -1 ≤ y₀ := hVertY_ge hf₀ (by rw [hf₀_eq]; simp)
        have hy₁_ge : -1 ≤ y₁ := hVertY_ge hf₁ (by rw [hf₁_eq]; simp)
        have hy₀_ne : y₀ ≠ -1 := by
          intro hy
          refine hNotAll3Bot f₀ hf₀ ?_
          intro v hv
          rw [hf₀_eq] at hv
          rcases (by simpa using hv : v = a ∨ v = b ∨ v = c₀) with h | h | h
          · rw [h]; exact he₀_bot a ha_e
          · rw [h]; exact he₀_bot b hb_e
          · rw [h]; exact hy
        have hy₁_ne : y₁ ≠ -1 := by
          intro hy
          refine hNotAll3Bot f₁ hf₁ ?_
          intro v hv
          rw [hf₁_eq] at hv
          rcases (by simpa using hv : v = a ∨ v = b ∨ v = c₁) with h | h | h
          · rw [h]; exact he₀_bot a ha_e
          · rw [h]; exact he₀_bot b hb_e
          · rw [h]; exact hy
        let h₀ : ℝ := y₀ + 1
        let h₁ : ℝ := y₁ + 1
        have hh₀ : 0 < h₀ := lt_of_le_of_ne (by dsimp [h₀]; linarith) (fun h => hy₀_ne (by dsimp [h₀] at h; linarith))
        have hh₁ : 0 < h₁ := lt_of_le_of_ne (by dsimp [h₁]; linarith) (fun h => hy₁_ne (by dsimp [h₁] at h; linarith))
        let C : ℝ := (1 / h₀ - 1 / h₁) * ((x_a + x_b) / 2) + x₁ / h₁ - x₀ / h₀
        have hC_den_pos : 0 < 4 * (|C| + 1) := by linarith [abs_nonneg C]
        let ε : ℝ := min (h₀ / 2) (min (h₁ / 2) (|x_b - x_a| / (4 * (|C| + 1))))
        have hε_pos : 0 < ε :=
          lt_min (by linarith) (lt_min (by linarith) (div_pos hxba_abs_pos hC_den_pos))
        have hε_le_h0 : ε ≤ h₀ / 2 := min_le_left _ _
        have hε_le_h1 : ε ≤ h₁ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hε_le_C : ε ≤ |x_b - x_a| / (4 * (|C| + 1)) :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        let t₀ : ℝ := ε / h₀
        let t₁ : ℝ := ε / h₁
        have ht₀_pos : 0 < t₀ := div_pos hε_pos hh₀
        have ht₁_pos : 0 < t₁ := div_pos hε_pos hh₁
        have ht₀_le : t₀ ≤ 1 / 2 := (div_le_iff₀ hh₀).mpr (by linarith)
        have ht₁_le : t₁ ≤ 1 / 2 := (div_le_iff₀ hh₁).mpr (by linarith)
        have h1t₀_ge : 1 / 2 ≤ 1 - t₀ := by linarith
        have h1t₀_pos : 0 < 1 - t₀ := by linarith
        let δ_α : ℝ := (ε * C) / ((1 - t₀) * (x_b - x_a))
        have hδα_abs : |δ_α| ≤ 1 / 2 := by
          have hmul_C : ε * (4 * (|C| + 1)) ≤ |x_b - x_a| :=
            (le_div_iff₀ hC_den_pos).mp hε_le_C
          have hεC_le : ε * |C| ≤ |x_b - x_a| / 4 := by
            have h1 : 4 * (ε * |C|) ≤ ε * (4 * (|C| + 1)) := by
              have h2 : |C| ≤ |C| + 1 := by linarith
              have h3 : ε * |C| ≤ ε * (|C| + 1) := mul_le_mul_of_nonneg_left h2 (le_of_lt hε_pos)
              linarith
            linarith
          have hden_ge : |x_b - x_a| / 2 ≤ (1 - t₀) * |x_b - x_a| := by
            have h1 := mul_le_mul_of_nonneg_right h1t₀_ge (le_of_lt hxba_abs_pos)
            linarith
          have hden_pos : 0 < (1 - t₀) * |x_b - x_a| := mul_pos h1t₀_pos hxba_abs_pos
          have habs_eq : |δ_α| = (ε * |C|) / ((1 - t₀) * |x_b - x_a|) := by
            dsimp only [δ_α]
            rw [abs_div, abs_mul, abs_of_pos hε_pos, abs_mul, abs_of_pos h1t₀_pos]
          rw [habs_eq]
          exact (div_le_iff₀ hden_pos).mpr (by linarith)
        rcases abs_le.mp hδα_abs with ⟨hδα_lo, hδα_hi⟩
        let α : ℝ := 1 / 2 + δ_α
        have hα0 : 0 ≤ α := by dsimp [α]; linarith
        have hα1 : 0 ≤ 1 - α := by dsimp [α]; linarith
        let w₀ : Fin N → ℝ :=
          ((1 - t₀) * (1 - α)) • stdE a + ((1 - t₀) * α) • stdE b + t₀ • stdE c₀
        let w₁ : Fin N → ℝ :=
          ((1 - t₁) / 2) • stdE a + ((1 - t₁) / 2) • stdE b + t₁ • stdE c₁
        have hw₀_mem : w₀ ∈ simplexCarrier N f₀ :=
          hComb3_mem (he₀_f₀ ha_e) (he₀_f₀ hb_e) (by rw [hf₀_eq]; simp)
            (mul_nonneg (by linarith) hα1) (mul_nonneg (by linarith) hα0)
            (le_of_lt ht₀_pos) (by ring)
        have hw₁_mem : w₁ ∈ simplexCarrier N f₁ :=
          hComb3_mem (he₀_f₁ ha_e) (he₀_f₁ hb_e) (by rw [hf₁_eq]; simp)
            (by linarith) (by linarith) (le_of_lt ht₁_pos) (by ring)
        have hφ_w₀ : φ w₀ =
            ((1 - t₀) * (1 - α)) • (x_a, -1) + ((1 - t₀) * α) • (x_b, -1) + t₀ • (x₀, y₀) := by
          obtain ⟨A₀, hA₀⟩ := hAff f₀ hf₀
          have ha_m : stdE a ∈ zhSimplexCarrier N f₀ := hStdE_mem (he₀_f₀ ha_e)
          have hb_m : stdE b ∈ zhSimplexCarrier N f₀ := hStdE_mem (he₀_f₀ hb_e)
          have hc_m : stdE c₀ ∈ zhSimplexCarrier N f₀ := hStdE_mem (by rw [hf₀_eq]; simp)
          rw [hA₀ hw₀_mem, ← hφ_a, ← hφ_b, ← hφ_c₀, hA₀ ha_m, hA₀ hb_m, hA₀ hc_m]
          exact hAff3 A₀ (stdE a) (stdE b) (stdE c₀)
            ((1 - t₀) * (1 - α)) ((1 - t₀) * α) t₀ (by ring)
        have hφ_w₁ : φ w₁ =
            ((1 - t₁) / 2) • (x_a, -1) + ((1 - t₁) / 2) • (x_b, -1) + t₁ • (x₁, y₁) := by
          obtain ⟨A₁, hA₁⟩ := hAff f₁ hf₁
          have ha_m : stdE a ∈ zhSimplexCarrier N f₁ := hStdE_mem (he₀_f₁ ha_e)
          have hb_m : stdE b ∈ zhSimplexCarrier N f₁ := hStdE_mem (he₀_f₁ hb_e)
          have hc_m : stdE c₁ ∈ zhSimplexCarrier N f₁ := hStdE_mem (by rw [hf₁_eq]; simp)
          rw [hA₁ hw₁_mem, ← hφ_a, ← hφ_b, ← hφ_c₁, hA₁ ha_m, hA₁ hb_m, hA₁ hc_m]
          exact hAff3 A₁ (stdE a) (stdE b) (stdE c₁)
            ((1 - t₁) / 2) ((1 - t₁) / 2) t₁ (by ring)
        have hφ_eq01 : φ w₀ = φ w₁ := by
          rw [hφ_w₀, hφ_w₁]
          have hh₀_ne : h₀ ≠ 0 := ne_of_gt hh₀
          have hh₁_ne : h₁ ≠ 0 := ne_of_gt hh₁
          have h1t₀_ne : 1 - t₀ ≠ 0 := ne_of_gt h1t₀_pos
          have hy₀_sub : y₀ = h₀ - 1 := by dsimp [h₀]; ring
          have hy₁_sub : y₁ = h₁ - 1 := by dsimp [h₁]; ring
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            calc (1 - t₀) * (1 - α) * x_a + (1 - t₀) * α * x_b + t₀ * x₀
                = (1 - t₀) * ((x_a + x_b) / 2) + ε * C + t₀ * x₀ := by
                    dsimp only [α, δ_α]
                    field_simp [h1t₀_ne, hxba_ne]
                    ring
              _ = (1 - t₁) / 2 * x_a + (1 - t₁) / 2 * x_b + t₁ * x₁ := by
                    dsimp only [t₀, t₁, C]
                    field_simp [hh₀_ne, hh₁_ne]
                    ring
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hy₀_sub, hy₁_sub]
            dsimp only [t₀, t₁]
            field_simp [hh₀_ne, hh₁_ne]
            ring
        have hw01_eq : w₀ = w₁ :=
          hInj_φ ⟨f₀, hf₀, hw₀_mem⟩ ⟨f₁, hf₁, hw₁_mem⟩ hφ_eq01
        have heval_c0 := congrArg (fun w => w c₀) hw01_eq
        simp only [w₀, w₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdE,
          Pi.single_eq_of_ne hc₀_a, Pi.single_eq_of_ne hc₀_b,
          Pi.single_eq_same, Pi.single_eq_of_ne hc01_ne] at heval_c0
        linarith
      · simp [hL0_eq] at hlen2
    have hLen_eq1 : (tris.filter P₀).length = 1 := by
      rcases hEdgeMult e₀ he₀_edges with h1 | h2
      · exact h1
      · exact absurd h2 hLen_not2
    exact ⟨e₀, Finset.mem_filter.mpr ⟨he₀_edges, hLen_eq1⟩⟩
  have hClosedSimp : ∀ s : Finset (Fin N), IsClosed (simplexCarrier N s) := by
    intro s
    have hEq : simplexCarrier N s =
        ((⋂ i : Fin N, {w : Fin N → ℝ | 0 ≤ w i}) ∩
          {w : Fin N → ℝ | ∑ i : Fin N, w i = 1}) ∩
        (⋂ i : Fin N, ⋂ (_ : i ∉ s), {w : Fin N → ℝ | w i = 0}) := by
      ext w
      simp [simplexCarrier, and_assoc]
    rw [hEq]
    refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
        continuous_const)).inter ?_
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const
  have hClosedSurf : ∀ L : List (Finset (Fin N)), IsClosed (surf2Carrier N L) := by
    intro L
    induction L with
    | nil =>
        have hEmpty : surf2Carrier N [] = ∅ := by
          ext w
          simp [surf2Carrier]
        rw [hEmpty]
        exact isClosed_empty
    | cons f tl ih =>
        have hCons : surf2Carrier N (f :: tl) = simplexCarrier N f ∪ surf2Carrier N tl := by
          ext w
          simp [surf2Carrier, or_and_right, exists_or]
        rw [hCons]
        exact (hClosedSimp f).union ih
  let DualStep : Finset (Fin N) → Finset (Fin N) → Prop :=
    fun a b => a ∈ tris ∧ b ∈ tris ∧ (a ∩ b).card = 2
  have hDualConn : ∀ f₁ ∈ tris, ∀ f₂ ∈ tris, Relation.ReflTransGen DualStep f₁ f₂ := by
    classical
    let V_pts : Set (Fin N → ℝ) := {w | ∃ v : Fin N, w = stdE v}
    let S_punc : Set (Fin N → ℝ) := surf2Carrier N tris \ V_pts
    let F_sq : Finset (ℝ × ℝ) := (surf2Verts N tris).image (fun v => φ (stdE v))
    have hSq_eq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
      ext p
      constructor <;> intro hp <;>
        simp only [closedSquare2, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, abs_le] at hp ⊢ <;>
        exact hp
    have hPreconn_dom : IsPreconnected (closedSquare2 1 \ (F_sq : Set (ℝ × ℝ))) := by
      rw [hSq_eq]
      exact (hTk.1 (-1) 1 (-1) 1 F_sq (by norm_num) (by norm_num)).2
    have hImg_punc : ψ '' (closedSquare2 1 \ (F_sq : Set (ℝ × ℝ))) = S_punc := by
      ext w
      constructor
      · rintro ⟨p, ⟨hp_sq, hp_nf⟩, rfl⟩
        refine ⟨hMaps_ψ hp_sq, ?_⟩
        rintro ⟨v, hv_eq⟩
        rcases hMaps_ψ hp_sq with ⟨f, hf, hψ_mem⟩
        rw [hv_eq] at hψ_mem
        have hv_in_f : v ∈ f := by
          by_contra hnot
          have h0 := hψ_mem.2.2 v hnot
          dsimp only [stdE] at h0
          rw [Pi.single_eq_same] at h0
          norm_num at h0
        have hv_verts : v ∈ surf2Verts N tris :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, f, hf, hv_in_f⟩
        have hp_eq : p = φ (stdE v) := by
          calc p = φ (ψ p) := (hRight p hp_sq).symm
            _ = φ (stdE v) := by rw [hv_eq]
        exact hp_nf (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v, hv_verts, hp_eq.symm⟩))
      · rintro ⟨hw_car, hw_nv⟩
        refine ⟨φ w, ⟨hMaps_φ hw_car, ?_⟩, hLeft w hw_car⟩
        intro hmem
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem) with ⟨v, hv_verts, hφ_eq⟩
        rcases Finset.mem_filter.mp hv_verts with ⟨_, f, hf, hv_f⟩
        have hw_eq : stdE v = w := hInj_φ (hStdE_car hf hv_f) hw_car hφ_eq
        exact hw_nv ⟨v, hw_eq.symm⟩
    have hPreconn_Spunc : IsPreconnected S_punc := by
      rw [← hImg_punc]
      exact hPreconn_dom.image ψ (hCont_ψ.mono Set.sdiff_subset)
    have hBary : ∀ g ∈ tris, ∃ b_g : Fin N → ℝ, b_g ∈ simplexCarrier N g ∧ b_g ∈ S_punc := by
      intro g hg
      rcases Finset.card_eq_three.mp (hCard3 g hg) with ⟨a, b, c, hab, hac, hbc, hg_eq⟩
      let b_g : Fin N → ℝ :=
        (1 / 3 : ℝ) • stdE a + (1 / 3 : ℝ) • stdE b + (1 / 3 : ℝ) • stdE c
      have hbg_simp : b_g ∈ simplexCarrier N g :=
        hComb3_mem (by rw [hg_eq]; simp) (by rw [hg_eq]; simp) (by rw [hg_eq]; simp)
          (by norm_num) (by norm_num) (by norm_num) (by ring)
      refine ⟨b_g, hbg_simp, ⟨⟨g, hg, hbg_simp⟩, ?_⟩⟩
      rintro ⟨v, hv_eq⟩
      have hval := congrArg (fun w => w v) hv_eq
      dsimp only [b_g, stdE] at hval
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same] at hval
      by_cases hva : v = a
      · subst hva
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hac] at hval
        norm_num at hval
      · by_cases hvb : v = b
        · subst hvb
          rw [Pi.single_eq_of_ne (Ne.symm hab), Pi.single_eq_same, Pi.single_eq_of_ne hbc] at hval
          norm_num at hval
        · by_cases hvc : v = c
          · subst hvc
            rw [Pi.single_eq_of_ne (Ne.symm hac), Pi.single_eq_of_ne (Ne.symm hbc),
              Pi.single_eq_same] at hval
            norm_num at hval
          · rw [Pi.single_eq_of_ne hva, Pi.single_eq_of_ne hvb, Pi.single_eq_of_ne hvc] at hval
            norm_num at hval
    intro f₁ hf₁ f₂ hf₂
    let P_d : Finset (Fin N) → Bool := fun g => decide (Relation.ReflTransGen DualStep f₁ g)
    let D₀ : List (Finset (Fin N)) := tris.filter P_d
    let D₁ : List (Finset (Fin N)) := tris.filter (fun g => !P_d g)
    have hCover : S_punc ⊆ surf2Carrier N D₀ ∪ surf2Carrier N D₁ := by
      intro w hw
      rcases hw.1 with ⟨g, hg, hwg⟩
      cases hPd : P_d g
      · right
        exact ⟨g, List.mem_filter.mpr ⟨hg, by simp [hPd]⟩, hwg⟩
      · left
        exact ⟨g, List.mem_filter.mpr ⟨hg, hPd⟩, hwg⟩
    have hDisj : S_punc ∩ (surf2Carrier N D₀ ∩ surf2Carrier N D₁) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      rintro w ⟨hw_punc, ⟨g₀, hg₀_D, hwg₀⟩, ⟨g₁, hg₁_D, hwg₁⟩⟩
      rcases List.mem_filter.mp hg₀_D with ⟨hg₀_t, hg₀_P⟩
      rcases List.mem_filter.mp hg₁_D with ⟨hg₁_t, hg₁_P⟩
      have hReach₀ : Relation.ReflTransGen DualStep f₁ g₀ := of_decide_eq_true hg₀_P
      have hUnreach₁ : ¬ Relation.ReflTransGen DualStep f₁ g₁ := by
        intro hR
        have hT : P_d g₁ = true := decide_eq_true hR
        rw [hT] at hg₁_P
        cases hg₁_P
      let supp : Finset (Fin N) := Finset.univ.filter (fun i => 0 < w i)
      have hsupp_sub : supp ⊆ g₀ ∩ g₁ := by
        intro i hi
        have hw_pos : 0 < w i := (Finset.mem_filter.mp hi).2
        have hi0 : i ∈ g₀ := by
          by_contra hnot
          linarith [hwg₀.2.2 i hnot]
        have hi1 : i ∈ g₁ := by
          by_contra hnot
          linarith [hwg₁.2.2 i hnot]
        exact Finset.mem_inter.mpr ⟨hi0, hi1⟩
      have hsupp_ne : supp.Nonempty := by
        by_contra hEmpty
        rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
        have hall0 : ∀ i : Fin N, w i = 0 := by
          intro i
          by_contra hne0
          have hpos : 0 < w i := lt_of_le_of_ne (hwg₀.1 i) (Ne.symm hne0)
          have hmem : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
          rw [hEmpty] at hmem
          exact Finset.notMem_empty i hmem
        have hsum0 : ∑ i : Fin N, w i = 0 := Finset.sum_eq_zero (fun i _ => hall0 i)
        linarith [hwg₀.2.1]
      have hsupp_ge1 : 1 ≤ supp.card := Finset.one_le_card.mpr hsupp_ne
      have hsupp_ne1 : supp.card ≠ 1 := by
        intro hc1
        rcases Finset.card_eq_one.mp hc1 with ⟨v, hv_eq⟩
        have hother0 : ∀ i : Fin N, i ≠ v → w i = 0 := by
          intro i hi_ne
          by_contra hne0
          have hpos : 0 < w i := lt_of_le_of_ne (hwg₀.1 i) (Ne.symm hne0)
          have himem : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
          rw [hv_eq, Finset.mem_singleton] at himem
          exact hi_ne himem
        have hw_v : w v = 1 := by
          have h1 := hwg₀.2.1
          rw [Finset.sum_eq_single v (fun b _ hb => hother0 b hb)
            (fun hv => absurd (Finset.mem_univ v) hv)] at h1
          exact h1
        have hw_std : w = stdE v := by
          ext i
          dsimp only [stdE]
          by_cases hi : i = v
          · subst hi; rw [hw_v, Pi.single_eq_same]
          · rw [hother0 i hi, Pi.single_eq_of_ne hi]
        exact hw_punc.2 ⟨v, hw_std⟩
      have hint_ge2 : 2 ≤ (g₀ ∩ g₁).card := by
        have hle := Finset.card_le_card hsupp_sub
        omega
      have hint_le3 : (g₀ ∩ g₁).card ≤ 3 := by
        calc (g₀ ∩ g₁).card ≤ g₀.card := Finset.card_le_card Finset.inter_subset_left
          _ = 3 := hCard3 g₀ hg₀_t
      rcases (by omega : (g₀ ∩ g₁).card = 2 ∨ (g₀ ∩ g₁).card = 3) with hc2 | hc3
      · exact hUnreach₁ (hReach₀.tail ⟨hg₀_t, hg₁_t, hc2⟩)
      · have heq0 : g₀ ∩ g₁ = g₀ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left
            (by rw [hCard3 g₀ hg₀_t, hc3])
        have heq1 : g₀ ∩ g₁ = g₁ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right
            (by rw [hCard3 g₁ hg₁_t, hc3])
        have hg01 : g₀ = g₁ := heq0.symm.trans heq1
        exact hUnreach₁ (hg01 ▸ hReach₀)
    have hSub0_or_1 : S_punc ⊆ surf2Carrier N D₀ ∨ S_punc ⊆ surf2Carrier N D₁ :=
      (isPreconnected_iff_subset_of_disjoint_closed.mp hPreconn_Spunc)
        (surf2Carrier N D₀) (surf2Carrier N D₁) (hClosedSurf D₀) (hClosedSurf D₁) hCover hDisj
    obtain ⟨b₁, hb₁_simp, hb₁_punc⟩ := hBary f₁ hf₁
    have hf₁_D₀ : f₁ ∈ D₀ := List.mem_filter.mpr ⟨hf₁, decide_eq_true Relation.ReflTransGen.refl⟩
    have hb₁_D₀ : b₁ ∈ surf2Carrier N D₀ := ⟨f₁, hf₁_D₀, hb₁_simp⟩
    have hSub0 : S_punc ⊆ surf2Carrier N D₀ := by
      rcases hSub0_or_1 with h0 | h1
      · exact h0
      · exfalso
        have hmem : b₁ ∈ S_punc ∩ (surf2Carrier N D₀ ∩ surf2Carrier N D₁) :=
          ⟨hb₁_punc, hb₁_D₀, h1 hb₁_punc⟩
        rw [hDisj] at hmem
        exact hmem
    obtain ⟨b₂, hb₂_simp, hb₂_punc⟩ := hBary f₂ hf₂
    by_contra hNotReach₂
    have hf₂_D₁ : f₂ ∈ D₁ := by
      refine List.mem_filter.mpr ⟨hf₂, ?_⟩
      have hF : P_d f₂ = false := decide_eq_false hNotReach₂
      simp [hF]
    have hmem₂ : b₂ ∈ S_punc ∩ (surf2Carrier N D₀ ∩ surf2Carrier N D₁) :=
      ⟨hb₂_punc, hSub0 hb₂_punc, ⟨f₂, hf₂_D₁, hb₂_simp⟩⟩
    rw [hDisj] at hmem₂
    exact hmem₂
  have hVertConn : IsSimpleGraphConn (surf2Verts N tris) tris := by
    obtain ⟨f₀, hf₀⟩ := List.exists_mem_of_ne_nil tris hTris_ne
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by rw [hCard3 f₀ hf₀]; norm_num)
    refine ⟨⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, f₀, hf₀, hu₀⟩⟩, ?_⟩
    intro u hu v hv
    rcases Finset.mem_filter.mp hu with ⟨_, f_u, hf_u, hu_fu⟩
    rcases Finset.mem_filter.mp hv with ⟨_, f_v, hf_v, hv_fv⟩
    let R_v : Fin N → Fin N → Prop := fun a b => ∃ c ∈ tris, a ∈ c ∧ b ∈ c
    have hWalkV : ∀ {g : Finset (Fin N)},
        Relation.ReflTransGen DualStep f_u g → ∀ x ∈ g, Relation.ReflTransGen R_v u x := by
      intro g hW
      induction hW with
      | refl =>
          intro x hx
          exact Relation.ReflTransGen.single ⟨f_u, hf_u, hu_fu, hx⟩
      | @tail g_a g_b _ hstep ih =>
          intro x hx
          rcases hstep with ⟨_, hg_b, hcard2⟩
          obtain ⟨m, hm⟩ := Finset.card_pos.mp (by rw [hcard2]; norm_num)
          rcases Finset.mem_inter.mp hm with ⟨hm_a, hm_b⟩
          exact (ih m hm_a).tail ⟨g_b, hg_b, hm_b, hx⟩
    exact hWalkV (hDualConn f_u hf_u f_v hf_v) v hv_fv
  exact ⟨hTris_ne, hNodup, hCard3, hEdgeMult, hBdryNe, hVertConn, hDualConn,
    φ, ψ, hCont_φ, hCont_ψ, hMaps_φ, hMaps_ψ, hLeft, hRight⟩


theorem cut2ad_four_surgical_patches_square_homeos_and_aff : ∀ (K₁ : ZHCombMan3)
      (E_box₁ : R3 → (Fin K₁.n → ℝ))
      (K' : ZHCombMan3)
      (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
      (tris_A_left tris_A_right tris_D_neg tris_D_pos : List (Finset (Fin K'.n))),
      let A_left := {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧ |q 2| ≤ 3 / 4 ∧ q 0 ≤ 0}
      let A_right := {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧ |q 2| ≤ 3 / 4 ∧ 0 ≤ q 0}
      let D_neg := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = -(3 / 4 : ℝ)}
      let D_pos := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = (3 / 4 : ℝ)}
      let hasSqAff := fun (tris : List (Finset (Fin K'.n))) =>
        ∃ (φ : (Fin K'.n → ℝ) → ℝ × ℝ) (ψ : ℝ × ℝ → (Fin K'.n → ℝ)),
          ContinuousOn φ (surf2Carrier K'.n tris) ∧
          ContinuousOn ψ (closedSquare2 1) ∧
          Set.MapsTo φ (surf2Carrier K'.n tris) (closedSquare2 1) ∧
          Set.MapsTo ψ (closedSquare2 1) (surf2Carrier K'.n tris) ∧
          (∀ w ∈ surf2Carrier K'.n tris, ψ (φ w) = w) ∧
          (∀ p ∈ closedSquare2 1, φ (ψ p) = p) ∧
          (∀ f ∈ tris, ∃ A_f : (Fin K'.n → ℝ) →ᵃ[ℝ] (ℝ × ℝ),
            Set.EqOn φ A_f (zhSimplexCarrier K'.n f))
      FC1SPSquarePatchToolkit →
      Set.InjOn ι_ref K'.carrier →
      ContinuousOn E_box₁ (closedCube3 1) →
      Set.InjOn E_box₁ (closedCube3 1) →
      (∀ f ∈ tris_A_left, f.Nonempty ∧ ∃ t' ∈ K'.tets, f ⊆ zhTetFinset t') →
      (∀ f ∈ tris_A_right, f.Nonempty ∧ ∃ t' ∈ K'.tets, f ⊆ zhTetFinset t') →
      (∀ f ∈ tris_D_neg, f.Nonempty ∧ ∃ t' ∈ K'.tets, f ⊆ zhTetFinset t') →
      (∀ f ∈ tris_D_pos, f.Nonempty ∧ ∃ t' ∈ K'.tets, f ⊆ zhTetFinset t') →
      surf2Carrier K'.n tris_A_left ⊆ K'.carrier →
      surf2Carrier K'.n tris_A_right ⊆ K'.carrier →
      surf2Carrier K'.n tris_D_neg ⊆ K'.carrier →
      surf2Carrier K'.n tris_D_pos ⊆ K'.carrier →
      ι_ref '' surf2Carrier K'.n tris_A_left = E_box₁ '' A_left →
      ι_ref '' surf2Carrier K'.n tris_A_right = E_box₁ '' A_right →
      ι_ref '' surf2Carrier K'.n tris_D_neg = D_neg →
      ι_ref '' surf2Carrier K'.n tris_D_pos = D_pos →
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
      hasSqAff tris_D_neg ∧
      hasSqAff tris_D_pos ∧
      hasSqAff tris_A_left ∧
      hasSqAff tris_A_right :=
by
  intro K₁ E_box₁ K' ι_ref tris_A_left tris_A_right tris_D_neg tris_D_pos
    A_left A_right D_neg D_pos hasSqAff
    _hTk hInj_ref hE_cont hE_inj
    hNeTet_AL hNeTet_AR hNeTet_Dn hNeTet_Dp
    hSub_AL hSub_AR hSub_Dn hSub_Dp
    hCar_AL hCar_AR hCar_Dn hCar_Dp hQ_box
  classical
  have hmk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun x y z => by
    simp [BraidClosure.mkR3]
  have hmk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun x y z => by
    simp [BraidClosure.mkR3]
  have hmk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun x y z => by
    simp [BraidClosure.mkR3]
  let mkLin : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → R3 →ₗ[ℝ] (ℝ × ℝ) :=
    fun a₀ a₁ a₂ b₀ b₁ b₂ =>
      { toFun := fun q => (a₀ * q 0 + a₁ * q 1 + a₂ * q 2, b₀ * q 0 + b₁ * q 1 + b₂ * q 2)
        map_add' := fun x y => by ext <;> simp [PiLp.add_apply] <;> ring
        map_smul' := fun r x => by ext <;> simp [PiLp.smul_apply] <;> ring }
  let mkAff : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → R3 →ᵃ[ℝ] (ℝ × ℝ) :=
    fun c₁ a₀ a₁ a₂ c₂ b₀ b₁ b₂ =>
      { toFun := fun q =>
          (c₁ + a₀ * q 0 + a₁ * q 1 + a₂ * q 2, c₂ + b₀ * q 0 + b₁ * q 1 + b₂ * q 2)
        linear := mkLin a₀ a₁ a₂ b₀ b₁ b₂
        map_vadd' := fun q v => by
          ext <;> simp [vadd_eq_add, mkLin, PiLp.add_apply] <;> ring }
  have hCompactSimplex : ∀ f : Finset (Fin K'.n), IsCompact (simplexCarrier K'.n f) := by
    intro f
    have hClosed : IsClosed (simplexCarrier K'.n f) := by
      have hEq : simplexCarrier K'.n f =
          ((⋂ i : Fin K'.n, {w : Fin K'.n → ℝ | 0 ≤ w i}) ∩
            {w : Fin K'.n → ℝ | ∑ i : Fin K'.n, w i = 1}) ∩
          (⋂ i : Fin K'.n, {w : Fin K'.n → ℝ | i ∉ f → w i = 0}) := by
        ext w
        simp only [simplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
      rw [hEq]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
          continuous_const)).inter (isClosed_iInter fun i => ?_)
      by_cases hi : i ∈ f
      · have hUniv : {w : Fin K'.n → ℝ | i ∉ f → w i = 0} = Set.univ := by
          ext w; simp [hi]
        rw [hUniv]; exact isClosed_univ
      · have hZero : {w : Fin K'.n → ℝ | i ∉ f → w i = 0} = {w : Fin K'.n → ℝ | w i = 0} := by
          ext w; simp [hi]
        rw [hZero]; exact isClosed_eq (continuous_apply i) continuous_const
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin K'.n => isCompact_Icc (a := (0 : ℝ)) (b := 1)) hClosed ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    calc w i ≤ ∑ j : Fin K'.n, w j :=
          Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      _ = 1 := hw.2.1
  have hCompactSq : IsCompact (closedSquare2 1) := by
    have hEq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
      ext ⟨u, v⟩
      simp only [closedSquare2, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, abs_le]
    rw [hEq]
    exact isCompact_Icc.prod isCompact_Icc
  
  have hPullback : ∀ (Dom : Set R3) (φ_dom : R3 → ℝ × ℝ) (ψ_dom : ℝ × ℝ → R3)
      (tris : List (Finset (Fin K'.n))),
      Dom ⊆ closedCube3 (3 / 4) →
      ContinuousOn ψ_dom (closedSquare2 1) →
      Set.MapsTo ψ_dom (closedSquare2 1) Dom →
      Set.MapsTo φ_dom Dom (closedSquare2 1) →
      (∀ q ∈ Dom, ψ_dom (φ_dom q) = q) →
      (∀ p ∈ closedSquare2 1, φ_dom (ψ_dom p) = p) →
      (∀ f ∈ tris, f.Nonempty) →
      surf2Carrier K'.n tris ⊆ K'.carrier →
      ι_ref '' surf2Carrier K'.n tris = E_box₁ '' Dom →
      ∃ (φ : (Fin K'.n → ℝ) → ℝ × ℝ) (ψ : ℝ × ℝ → (Fin K'.n → ℝ)),
        ContinuousOn φ (surf2Carrier K'.n tris) ∧
        ContinuousOn ψ (closedSquare2 1) ∧
        Set.MapsTo φ (surf2Carrier K'.n tris) (closedSquare2 1) ∧
        Set.MapsTo ψ (closedSquare2 1) (surf2Carrier K'.n tris) ∧
        (∀ w ∈ surf2Carrier K'.n tris, ψ (φ w) = w) ∧
        (∀ p ∈ closedSquare2 1, φ (ψ p) = p) ∧
        (∀ f ∈ tris,
          (ι_ref '' zhSimplexCarrier K'.n f ∩ E_box₁ '' closedCube3 (3 / 4)).Nonempty ∧
          ∀ Q : (Fin K'.n → ℝ) → R3,
            (∀ w ∈ zhSimplexCarrier K'.n f, Q w ∈ closedCube3 (7 / 8) ∧ E_box₁ (Q w) = ι_ref w) →
            ∀ w ∈ zhSimplexCarrier K'.n f, Q w ∈ Dom ∧ φ w = φ_dom (Q w)) := by
    intro Dom φ_dom ψ_dom tris hDom_sub hψ_cont hMaps_ψ hMaps_φ hLI_dom hRI_dom hNe hSub_car hImg_car
    let X := surf2Carrier K'.n tris
    let S_sq := closedSquare2 1
    let Y := E_box₁ '' Dom
    have hCompactX : IsCompact X := by
      have hEqX : X = ⋃ f ∈ tris.toFinset, simplexCarrier K'.n f := by
        ext w; simp [X, surf2Carrier]
      rw [hEqX]
      exact tris.toFinset.isCompact_biUnion fun f _ => hCompactSimplex f
    have : CompactSpace ↥X := isCompact_iff_compactSpace.mp hCompactX
    have : CompactSpace ↥S_sq := isCompact_iff_compactSpace.mp hCompactSq
    have hDom_1 : Dom ⊆ closedCube3 1 := fun q hq i => le_trans (hDom_sub hq i) (by norm_num)
    let g_ref : ↥X → ↥Y := fun x => ⟨ι_ref x.1, by dsimp [Y]; rw [← hImg_car]; exact ⟨x.1, x.2, rfl⟩⟩
    have hCont_gref : Continuous g_ref :=
      (ι_ref.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
    have hBij_gref : Function.Bijective g_ref := by
      refine ⟨fun x₁ x₂ h => ?_, fun y => ?_⟩
      · apply Subtype.ext
        exact hInj_ref (hSub_car x₁.2) (hSub_car x₂.2) (congrArg Subtype.val h)
      · have hy : y.1 ∈ ι_ref '' X := by rw [hImg_car]; exact y.2
        rcases hy with ⟨w, hw, hwy⟩
        exact ⟨⟨w, hw⟩, Subtype.ext hwy⟩
    let e_ref : ↥X ≃ ↥Y := Equiv.ofBijective g_ref hBij_gref
    have hCont_eref : Continuous e_ref := hCont_gref
    have hCont_eref_symm : Continuous e_ref.symm :=
      hCont_eref.continuous_symm_of_equiv_compact_to_t2
    let f_sq : ℝ × ℝ → (Fin K₁.n → ℝ) := fun p => E_box₁ (ψ_dom p)
    have hCont_fsq : ContinuousOn f_sq S_sq :=
      hE_cont.comp hψ_cont (hMaps_ψ.mono_right hDom_1)
    let g_sq : ↥S_sq → ↥Y := fun p => ⟨f_sq p.1, ⟨ψ_dom p.1, hMaps_ψ p.2, rfl⟩⟩
    have hCont_gsq : Continuous g_sq :=
      (hCont_fsq.comp_continuous continuous_subtype_val (fun p => p.2)).subtype_mk _
    have hBij_gsq : Function.Bijective g_sq := by
      refine ⟨fun p₁ p₂ h => ?_, fun y => ?_⟩
      · have hEqE : E_box₁ (ψ_dom p₁.1) = E_box₁ (ψ_dom p₂.1) := congrArg Subtype.val h
        have hEqψ : ψ_dom p₁.1 = ψ_dom p₂.1 :=
          hE_inj (hDom_1 (hMaps_ψ p₁.2)) (hDom_1 (hMaps_ψ p₂.2)) hEqE
        apply Subtype.ext
        calc p₁.1 = φ_dom (ψ_dom p₁.1) := (hRI_dom p₁.1 p₁.2).symm
          _ = φ_dom (ψ_dom p₂.1) := congrArg φ_dom hEqψ
          _ = p₂.1 := hRI_dom p₂.1 p₂.2
      · rcases y.2 with ⟨q, hq, hqy⟩
        refine ⟨⟨φ_dom q, hMaps_φ hq⟩, Subtype.ext ?_⟩
        dsimp [g_sq, f_sq]
        rw [hLI_dom q hq, hqy]
    let e_sq : ↥S_sq ≃ ↥Y := Equiv.ofBijective g_sq hBij_gsq
    have hCont_esq : Continuous e_sq := hCont_gsq
    have hCont_esq_symm : Continuous e_sq.symm :=
      hCont_esq.continuous_symm_of_equiv_compact_to_t2
    let e_tot : ↥X ≃ ↥S_sq := e_ref.trans e_sq.symm
    have hCont_etot : Continuous e_tot := hCont_esq_symm.comp hCont_eref
    have hCont_etot_symm : Continuous e_tot.symm := hCont_eref_symm.comp hCont_esq
    let φ : (Fin K'.n → ℝ) → ℝ × ℝ := fun w => if hw : w ∈ X then (e_tot ⟨w, hw⟩).1 else (0, 0)
    let ψ : ℝ × ℝ → (Fin K'.n → ℝ) := fun p => if hp : p ∈ S_sq then (e_tot.symm ⟨p, hp⟩).1 else 0
    have hCont_φ : ContinuousOn φ X := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : X.domRestrict φ = fun x : ↥X => (e_tot x).1 := by
        funext x; simp only [Set.domRestrict, φ, x.2, ↓reduceDIte]
      rw [hEq]
      exact continuous_subtype_val.comp hCont_etot
    have hCont_ψ : ContinuousOn ψ S_sq := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : S_sq.domRestrict ψ = fun p : ↥S_sq => (e_tot.symm p).1 := by
        funext p; simp only [Set.domRestrict, ψ, p.2, ↓reduceDIte]
      rw [hEq]
      exact continuous_subtype_val.comp hCont_etot_symm
    have hMaps_φ_out : Set.MapsTo φ X S_sq := by
      intro w hw; simp only [φ, hw, ↓reduceDIte]; exact (e_tot ⟨w, hw⟩).2
    have hMaps_ψ_out : Set.MapsTo ψ S_sq X := by
      intro p hp; simp only [ψ, hp, ↓reduceDIte]; exact (e_tot.symm ⟨p, hp⟩).2
    have hLI_out : ∀ w ∈ X, ψ (φ w) = w := by
      intro w hw
      have hφw : φ w ∈ S_sq := hMaps_φ_out hw
      simp only [ψ, hφw, ↓reduceDIte]
      have hSub : (⟨φ w, hφw⟩ : ↥S_sq) = e_tot ⟨w, hw⟩ := by
        apply Subtype.ext; simp only [φ, hw, ↓reduceDIte]
      rw [hSub, e_tot.symm_apply_apply]
    have hRI_out : ∀ p ∈ S_sq, φ (ψ p) = p := by
      intro p hp
      have hψp : ψ p ∈ X := hMaps_ψ_out hp
      simp only [φ, hψp, ↓reduceDIte]
      have hSub : (⟨ψ p, hψp⟩ : ↥X) = e_tot.symm ⟨p, hp⟩ := by
        apply Subtype.ext; simp only [ψ, hp, ↓reduceDIte]
      rw [hSub, e_tot.apply_symm_apply]
    have hE_φ : ∀ w ∈ X, E_box₁ (ψ_dom (φ w)) = ι_ref w := by
      intro w hw
      have hφw : φ w ∈ S_sq := hMaps_φ_out hw
      have hSub : (⟨φ w, hφw⟩ : ↥S_sq) = e_sq.symm (e_ref ⟨w, hw⟩) := by
        apply Subtype.ext; simp only [φ, e_tot, Equiv.trans_apply, hw, ↓reduceDIte]
      have hAp : e_sq ⟨φ w, hφw⟩ = e_ref ⟨w, hw⟩ := by
        rw [hSub, e_sq.apply_symm_apply]
      exact congrArg Subtype.val hAp
    refine ⟨φ, ψ, hCont_φ, hCont_ψ, hMaps_φ_out, hMaps_ψ_out, hLI_out, hRI_out, ?_⟩
    intro f hf
    refine ⟨?_, ?_⟩
    · rcases hNe f hf with ⟨v, hv⟩
      let w₀ : Fin K'.n → ℝ := Pi.single v 1
      have hw₀_f : w₀ ∈ zhSimplexCarrier K'.n f := by
        refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
        · by_cases h : i = v <;> simp [w₀, h]
        · dsimp [w₀]
          rw [Finset.sum_eq_single v
            (fun i _ hiv => Pi.single_eq_of_ne hiv 1)
            (fun h => False.elim (h (Finset.mem_univ v))),
            Pi.single_eq_same]
        · have hiv : i ≠ v := fun hEq => hi (hEq ▸ hv)
          exact Pi.single_eq_of_ne hiv 1
      have hw₀_X : w₀ ∈ X := ⟨f, hf, hw₀_f⟩
      have hImg_w₀ : ι_ref w₀ ∈ E_box₁ '' Dom := by
        rw [← hImg_car]; exact ⟨w₀, hw₀_X, rfl⟩
      exact ⟨ι_ref w₀, ⟨w₀, hw₀_f, rfl⟩, Set.image_mono hDom_sub hImg_w₀⟩
    · intro Q hQ w hw
      have hw_X : w ∈ X := ⟨f, hf, hw⟩
      rcases hQ w hw with ⟨hQw_78, hEQw⟩
      have hQw_1 : Q w ∈ closedCube3 1 := fun i => le_trans (hQw_78 i) (by norm_num)
      have hφw : φ w ∈ S_sq := hMaps_φ_out hw_X
      have hψφ_Dom : ψ_dom (φ w) ∈ Dom := hMaps_ψ hφw
      have hEqQ : Q w = ψ_dom (φ w) :=
        hE_inj hQw_1 (hDom_1 hψφ_Dom) (hEQw.trans (hE_φ w hw_X).symm)
      refine ⟨hEqQ ▸ hψφ_Dom, ?_⟩
      rw [hEqQ, hRI_dom (φ w) hφw]
  
  let Dom_cap : ℝ → Set R3 := fun σ =>
    {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = σ}
  have hCap_sqAff : ∀ (σ : ℝ) (tris : List (Finset (Fin K'.n))),
      |σ| ≤ 3 / 4 →
      (∀ f ∈ tris, f.Nonempty ∧ ∃ t' ∈ K'.tets, f ⊆ zhTetFinset t') →
      surf2Carrier K'.n tris ⊆ K'.carrier →
      ι_ref '' surf2Carrier K'.n tris = E_box₁ '' (Dom_cap σ) →
      hasSqAff tris := by
    intro σ tris hσ hNeTet hSub hCar
    let φ_cap : R3 → ℝ × ℝ := fun q => ((4 / 3 : ℝ) * q 0, (4 / 3 : ℝ) * q 1)
    let ψ_cap : ℝ × ℝ → R3 := fun p => BraidClosure.mkR3 ((3 / 4 : ℝ) * p.1) ((3 / 4 : ℝ) * p.2) σ
    let A_cap : R3 →ᵃ[ℝ] (ℝ × ℝ) := mkAff 0 (4 / 3) 0 0 0 0 (4 / 3) 0
    have hDom_sub : Dom_cap σ ⊆ closedCube3 (3 / 4) := by
      intro q hq i
      fin_cases i
      · change |q 0| ≤ 3 / 4; exact le_trans (le_max_left _ _) hq.2.1
      · change |q 1| ≤ 3 / 4; exact le_trans (le_max_right _ _) hq.2.1
      · change |q 2| ≤ 3 / 4; rw [hq.2.2]; exact hσ
    have hψ_cont : Continuous ψ_cap := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_const.mul continuous_fst
      · exact continuous_const.mul continuous_snd
      · exact continuous_const
    have hMaps_ψ : Set.MapsTo ψ_cap (closedSquare2 1) (Dom_cap σ) := by
      rintro ⟨u, v⟩ ⟨hu, hv⟩
      have hu34 : |(3 / 4 : ℝ) * u| ≤ 3 / 4 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]; linarith
      have hv34 : |(3 / 4 : ℝ) * v| ≤ 3 / 4 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]; linarith
      refine ⟨?_, ?_, ?_⟩
      · intro i
        fin_cases i
        · change |(ψ_cap (u, v)) 0| ≤ 1; dsimp [ψ_cap]; rw [hmk0]; linarith
        · change |(ψ_cap (u, v)) 1| ≤ 1; dsimp [ψ_cap]; rw [hmk1]; linarith
        · change |(ψ_cap (u, v)) 2| ≤ 1; dsimp [ψ_cap]; rw [hmk2]; linarith
      · dsimp [ψ_cap]; rw [hmk0, hmk1]; exact max_le hu34 hv34
      · dsimp [ψ_cap]; exact hmk2 _ _ _
    have hMaps_φ : Set.MapsTo φ_cap (Dom_cap σ) (closedSquare2 1) := by
      intro q hq
      have hq0 : |q 0| ≤ 3 / 4 := le_trans (le_max_left _ _) hq.2.1
      have hq1 : |q 1| ≤ 3 / 4 := le_trans (le_max_right _ _) hq.2.1
      refine ⟨?_, ?_⟩
      · dsimp [φ_cap]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]; linarith
      · dsimp [φ_cap]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]; linarith
    have hLI_cap : ∀ q ∈ Dom_cap σ, ψ_cap (φ_cap q) = q := by
      intro q hq
      ext i
      fin_cases i
      · change (ψ_cap (φ_cap q)) 0 = q 0; dsimp [ψ_cap, φ_cap]; rw [hmk0]; ring
      · change (ψ_cap (φ_cap q)) 1 = q 1; dsimp [ψ_cap, φ_cap]; rw [hmk1]; ring
      · change (ψ_cap (φ_cap q)) 2 = q 2; dsimp [ψ_cap, φ_cap]; rw [hmk2, hq.2.2]
    have hRI_cap : ∀ p ∈ closedSquare2 1, φ_cap (ψ_cap p) = p := by
      rintro ⟨u, v⟩ _
      ext
      · dsimp [φ_cap, ψ_cap]; rw [hmk0]; ring
      · dsimp [φ_cap, ψ_cap]; rw [hmk1]; ring
    rcases hPullback (Dom_cap σ) φ_cap ψ_cap tris hDom_sub hψ_cont.continuousOn
        hMaps_ψ hMaps_φ hLI_cap hRI_cap (fun f hf => (hNeTet f hf).1) hSub hCar with
      ⟨φ, ψ, hCφ, hCψ, hMφ, hMψ, hLI, hRI, hRead⟩
    refine ⟨φ, ψ, hCφ, hCψ, hMφ, hMψ, hLI, hRI, ?_⟩
    intro f hf
    rcases hRead f hf with ⟨hHit, hQRead⟩
    rcases hQ_box f (hNeTet f hf).1 (hNeTet f hf).2 hHit with ⟨Q_f, hQf_box, _, _, _⟩
    refine ⟨A_cap.comp Q_f, fun w hw => ?_⟩
    rw [(hQRead Q_f hQf_box w hw).2]
    ext <;> dsimp [φ_cap, A_cap, mkAff] <;> ring
  
  let ψ_AL : ℝ × ℝ → R3 := fun p =>
    BraidClosure.mkR3
      (max (-(3 / 4 : ℝ)) ((3 / 2 : ℝ) * |p.1| - 3 / 2))
      (max (-(3 / 4 : ℝ)) (min (3 / 4 : ℝ) ((3 / 2 : ℝ) * p.1)))
      ((3 / 4 : ℝ) * p.2)
  let φ_AL : R3 → ℝ × ℝ := fun q =>
    (max ((4 / 3 : ℝ) * q 1 + (2 / 3 : ℝ) * q 0)
         (min ((2 / 3 : ℝ) * q 1) ((4 / 3 : ℝ) * q 1 - (2 / 3 : ℝ) * q 0)),
     (4 / 3 : ℝ) * q 2)
  have hAL_sub : A_left ⊆ closedCube3 (3 / 4) := by
    intro q hq i
    fin_cases i
    · change |q 0| ≤ 3 / 4; linarith [le_max_left (|q 0|) (|q 1|), hq.2.1]
    · change |q 1| ≤ 3 / 4; linarith [le_max_right (|q 0|) (|q 1|), hq.2.1]
    · change |q 2| ≤ 3 / 4; exact hq.2.2.1
  have hψAL_cont : Continuous ψ_AL := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const.max ((continuous_const.mul continuous_fst.abs).sub continuous_const)
    · exact continuous_const.max (continuous_const.min (continuous_const.mul continuous_fst))
    · exact continuous_const.mul continuous_snd
  have hψAL_fwd : ∀ p ∈ closedSquare2 1, ψ_AL p ∈ A_left ∧ φ_AL (ψ_AL p) = p := by
    rintro ⟨u, v⟩ ⟨hu_abs, hv_abs⟩
    rcases abs_le.mp hu_abs with ⟨hu_lo, hu_hi⟩
    have hv34 : |(3 / 4 : ℝ) * v| ≤ 3 / 4 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]; linarith
    have hv_rt : (4 / 3 : ℝ) * ((3 / 4 : ℝ) * v) = v := by ring
    rcases le_total u (-(1 / 2 : ℝ)) with huS | huNW
    · 
      have h_abs_u : |u| = -u := abs_of_nonpos (by linarith)
      have hq0 : (ψ_AL (u, v)) 0 = -(3 / 2 : ℝ) * u - 3 / 2 := by
        dsimp [ψ_AL]; rw [hmk0, h_abs_u]
        rw [max_eq_right (by linarith : -(3 / 4 : ℝ) ≤ (3 / 2 : ℝ) * -u - 3 / 2)]; ring
      have hq1 : (ψ_AL (u, v)) 1 = -(3 / 4 : ℝ) := by
        dsimp [ψ_AL]; rw [hmk1]
        rw [min_eq_right (by linarith : (3 / 2 : ℝ) * u ≤ 3 / 4),
            max_eq_left (by linarith : (3 / 2 : ℝ) * u ≤ -(3 / 4 : ℝ))]
      have hq2 : (ψ_AL (u, v)) 2 = (3 / 4 : ℝ) * v := by dsimp [ψ_AL]; exact hmk2 _ _ _
      have hq0_abs : |(ψ_AL (u, v)) 0| ≤ 3 / 4 := by
        rw [hq0, abs_le]; constructor <;> linarith
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro i
        fin_cases i
        · change |(ψ_AL (u, v)) 0| ≤ 1; linarith
        · change |(ψ_AL (u, v)) 1| ≤ 1; rw [hq1]; norm_num
        · change |(ψ_AL (u, v)) 2| ≤ 1; rw [hq2]; linarith
      · have hq1_abs : |(ψ_AL (u, v)) 1| = 3 / 4 := by rw [hq1]; norm_num
        rw [hq1_abs, max_eq_right hq0_abs]
      · rw [hq2]; exact hv34
      · rw [hq0]; linarith
      · ext
        · dsimp [φ_AL]; rw [hq0, hq1]
          have h1 : (4 / 3 : ℝ) * -(3 / 4 : ℝ) - (2 / 3 : ℝ) * (-(3 / 2 : ℝ) * u - 3 / 2) = u := by ring
          have h2 : (2 / 3 : ℝ) * -(3 / 4 : ℝ) = -(1 / 2 : ℝ) := by ring
          have h3 : (4 / 3 : ℝ) * -(3 / 4 : ℝ) + (2 / 3 : ℝ) * (-(3 / 2 : ℝ) * u - 3 / 2) = -u - 2 := by ring
          rw [h1, h2, h3, min_eq_right huS, max_eq_right (by linarith : -u - 2 ≤ u)]
        · dsimp [φ_AL]; rw [hq2, hv_rt]
    · rcases le_total u (1 / 2 : ℝ) with huW | huN
      · 
        have hu_abs12 : |u| ≤ 1 / 2 := abs_le.mpr ⟨huNW, huW⟩
        have hq0 : (ψ_AL (u, v)) 0 = -(3 / 4 : ℝ) := by
          dsimp [ψ_AL]; rw [hmk0]
          exact max_eq_left (by linarith : (3 / 2 : ℝ) * |u| - 3 / 2 ≤ -(3 / 4 : ℝ))
        have hq1 : (ψ_AL (u, v)) 1 = (3 / 2 : ℝ) * u := by
          dsimp [ψ_AL]; rw [hmk1]
          rw [min_eq_right (by linarith : (3 / 2 : ℝ) * u ≤ 3 / 4),
              max_eq_right (by linarith : -(3 / 4 : ℝ) ≤ (3 / 2 : ℝ) * u)]
        have hq2 : (ψ_AL (u, v)) 2 = (3 / 4 : ℝ) * v := by dsimp [ψ_AL]; exact hmk2 _ _ _
        have hq1_abs : |(ψ_AL (u, v)) 1| ≤ 3 / 4 := by
          rw [hq1, abs_le]; constructor <;> linarith
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
        · intro i
          fin_cases i
          · change |(ψ_AL (u, v)) 0| ≤ 1; rw [hq0]; norm_num
          · change |(ψ_AL (u, v)) 1| ≤ 1; linarith
          · change |(ψ_AL (u, v)) 2| ≤ 1; rw [hq2]; linarith
        · have hq0_abs : |(ψ_AL (u, v)) 0| = 3 / 4 := by rw [hq0]; norm_num
          rw [hq0_abs, max_eq_left hq1_abs]
        · rw [hq2]; exact hv34
        · rw [hq0]; norm_num
        · ext
          · dsimp [φ_AL]; rw [hq0, hq1]
            have h1 : (4 / 3 : ℝ) * ((3 / 2 : ℝ) * u) - (2 / 3 : ℝ) * -(3 / 4 : ℝ) = 2 * u + 1 / 2 := by ring
            have h2 : (2 / 3 : ℝ) * ((3 / 2 : ℝ) * u) = u := by ring
            have h3 : (4 / 3 : ℝ) * ((3 / 2 : ℝ) * u) + (2 / 3 : ℝ) * -(3 / 4 : ℝ) = 2 * u - 1 / 2 := by ring
            rw [h1, h2, h3, min_eq_left (by linarith : u ≤ 2 * u + 1 / 2),
                max_eq_right (by linarith : 2 * u - 1 / 2 ≤ u)]
          · dsimp [φ_AL]; rw [hq2, hv_rt]
      · 
        have h_abs_u : |u| = u := abs_of_nonneg (by linarith)
        have hq0 : (ψ_AL (u, v)) 0 = (3 / 2 : ℝ) * u - 3 / 2 := by
          dsimp [ψ_AL]; rw [hmk0, h_abs_u]
          exact max_eq_right (by linarith : -(3 / 4 : ℝ) ≤ (3 / 2 : ℝ) * u - 3 / 2)
        have hq1 : (ψ_AL (u, v)) 1 = (3 / 4 : ℝ) := by
          dsimp [ψ_AL]; rw [hmk1]
          rw [min_eq_left (by linarith : (3 / 4 : ℝ) ≤ (3 / 2 : ℝ) * u),
              max_eq_right (by norm_num : -(3 / 4 : ℝ) ≤ 3 / 4)]
        have hq2 : (ψ_AL (u, v)) 2 = (3 / 4 : ℝ) * v := by dsimp [ψ_AL]; exact hmk2 _ _ _
        have hq0_abs : |(ψ_AL (u, v)) 0| ≤ 3 / 4 := by
          rw [hq0, abs_le]; constructor <;> linarith
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
        · intro i
          fin_cases i
          · change |(ψ_AL (u, v)) 0| ≤ 1; linarith
          · change |(ψ_AL (u, v)) 1| ≤ 1; rw [hq1]; norm_num
          · change |(ψ_AL (u, v)) 2| ≤ 1; rw [hq2]; linarith
        · have hq1_abs : |(ψ_AL (u, v)) 1| = 3 / 4 := by rw [hq1]; norm_num
          rw [hq1_abs, max_eq_right hq0_abs]
        · rw [hq2]; exact hv34
        · rw [hq0]; linarith
        · ext
          · dsimp [φ_AL]; rw [hq0, hq1]
            have h1 : (4 / 3 : ℝ) * (3 / 4 : ℝ) - (2 / 3 : ℝ) * ((3 / 2 : ℝ) * u - 3 / 2) = 2 - u := by ring
            have h2 : (2 / 3 : ℝ) * (3 / 4 : ℝ) = 1 / 2 := by ring
            have h3 : (4 / 3 : ℝ) * (3 / 4 : ℝ) + (2 / 3 : ℝ) * ((3 / 2 : ℝ) * u - 3 / 2) = u := by ring
            rw [h1, h2, h3, min_eq_left (by linarith : (1 / 2 : ℝ) ≤ 2 - u),
                max_eq_left huN]
          · dsimp [φ_AL]; rw [hq2, hv_rt]
  
  have hWall_S : ∀ q ∈ A_left, q 1 = -(3 / 4 : ℝ) →
      φ_AL q = (-1 - (2 / 3 : ℝ) * q 0, (4 / 3 : ℝ) * q 2) ∧
      φ_AL q ∈ closedSquare2 1 ∧ ψ_AL (φ_AL q) = q := by
    intro q hq hq1
    have hq0_abs : |q 0| ≤ 3 / 4 := hAL_sub hq 0
    rcases abs_le.mp hq0_abs with ⟨hq0_lo, _⟩
    have hq0_hi : q 0 ≤ 0 := hq.2.2.2
    have hq2_abs : |q 2| ≤ 3 / 4 := hq.2.2.1
    have hφ_eq : φ_AL q = (-1 - (2 / 3 : ℝ) * q 0, (4 / 3 : ℝ) * q 2) := by
      ext
      · dsimp [φ_AL]; rw [hq1]
        have h1 : (4 / 3 : ℝ) * -(3 / 4 : ℝ) - (2 / 3 : ℝ) * q 0 = -1 - (2 / 3 : ℝ) * q 0 := by ring
        have h2 : (2 / 3 : ℝ) * -(3 / 4 : ℝ) = -(1 / 2 : ℝ) := by ring
        have h3 : (4 / 3 : ℝ) * -(3 / 4 : ℝ) + (2 / 3 : ℝ) * q 0 = -1 + (2 / 3 : ℝ) * q 0 := by ring
        rw [h1, h2, h3,
            min_eq_right (by linarith : -1 - (2 / 3 : ℝ) * q 0 ≤ -(1 / 2 : ℝ)),
            max_eq_right (by linarith : -1 + (2 / 3 : ℝ) * q 0 ≤ -1 - (2 / 3 : ℝ) * q 0)]
      · rfl
    have hφ_mem : φ_AL q ∈ closedSquare2 1 := by
      rw [hφ_eq]
      refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
      dsimp; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]; linarith
    refine ⟨hφ_eq, hφ_mem, ?_⟩
    rw [hφ_eq]
    have hu_nonpos : -1 - (2 / 3 : ℝ) * q 0 ≤ 0 := by linarith
    ext i
    fin_cases i
    · change (ψ_AL (-1 - (2 / 3 : ℝ) * q 0, (4 / 3 : ℝ) * q 2)) 0 = q 0
      dsimp [ψ_AL]; rw [hmk0, abs_of_nonpos hu_nonpos]
      have hsimp : (3 / 2 : ℝ) * -(-1 - (2 / 3 : ℝ) * q 0) - 3 / 2 = q 0 := by ring
      rw [hsimp, max_eq_right hq0_lo]
    · change (ψ_AL (-1 - (2 / 3 : ℝ) * q 0, (4 / 3 : ℝ) * q 2)) 1 = q 1
      dsimp [ψ_AL]; rw [hmk1, hq1]
      rw [min_eq_right (by linarith : (3 / 2 : ℝ) * (-1 - (2 / 3 : ℝ) * q 0) ≤ 3 / 4),
          max_eq_left (by linarith : (3 / 2 : ℝ) * (-1 - (2 / 3 : ℝ) * q 0) ≤ -(3 / 4 : ℝ))]
    · change (ψ_AL (-1 - (2 / 3 : ℝ) * q 0, (4 / 3 : ℝ) * q 2)) 2 = q 2
      dsimp [ψ_AL]; rw [hmk2]; ring
  have hWall_W : ∀ q ∈ A_left, q 0 = -(3 / 4 : ℝ) →
      φ_AL q = ((2 / 3 : ℝ) * q 1, (4 / 3 : ℝ) * q 2) ∧
      φ_AL q ∈ closedSquare2 1 ∧ ψ_AL (φ_AL q) = q := by
    intro q hq hq0
    have hq1_abs : |q 1| ≤ 3 / 4 := hAL_sub hq 1
    rcases abs_le.mp hq1_abs with ⟨hq1_lo, hq1_hi⟩
    have hq2_abs : |q 2| ≤ 3 / 4 := hq.2.2.1
    have hφ_eq : φ_AL q = ((2 / 3 : ℝ) * q 1, (4 / 3 : ℝ) * q 2) := by
      ext
      · dsimp [φ_AL]; rw [hq0]
        have h1 : (4 / 3 : ℝ) * q 1 - (2 / 3 : ℝ) * -(3 / 4 : ℝ) = (4 / 3 : ℝ) * q 1 + 1 / 2 := by ring
        have h3 : (4 / 3 : ℝ) * q 1 + (2 / 3 : ℝ) * -(3 / 4 : ℝ) = (4 / 3 : ℝ) * q 1 - 1 / 2 := by ring
        rw [h1, h3,
            min_eq_left (by linarith : (2 / 3 : ℝ) * q 1 ≤ (4 / 3 : ℝ) * q 1 + 1 / 2),
            max_eq_right (by linarith : (4 / 3 : ℝ) * q 1 - 1 / 2 ≤ (2 / 3 : ℝ) * q 1)]
      · rfl
    have hφ_mem : φ_AL q ∈ closedSquare2 1 := by
      rw [hφ_eq]
      refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
      dsimp; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]; linarith
    refine ⟨hφ_eq, hφ_mem, ?_⟩
    rw [hφ_eq]
    have hu_abs : |(2 / 3 : ℝ) * q 1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    ext i
    fin_cases i
    · change (ψ_AL ((2 / 3 : ℝ) * q 1, (4 / 3 : ℝ) * q 2)) 0 = q 0
      dsimp [ψ_AL]; rw [hmk0, hq0]
      exact max_eq_left (by linarith : (3 / 2 : ℝ) * |(2 / 3 : ℝ) * q 1| - 3 / 2 ≤ -(3 / 4 : ℝ))
    · change (ψ_AL ((2 / 3 : ℝ) * q 1, (4 / 3 : ℝ) * q 2)) 1 = q 1
      dsimp [ψ_AL]; rw [hmk1]
      have hsimp : (3 / 2 : ℝ) * ((2 / 3 : ℝ) * q 1) = q 1 := by ring
      rw [hsimp, min_eq_right hq1_hi, max_eq_right hq1_lo]
    · change (ψ_AL ((2 / 3 : ℝ) * q 1, (4 / 3 : ℝ) * q 2)) 2 = q 2
      dsimp [ψ_AL]; rw [hmk2]; ring
  have hWall_N : ∀ q ∈ A_left, q 1 = (3 / 4 : ℝ) →
      φ_AL q = (1 + (2 / 3 : ℝ) * q 0, (4 / 3 : ℝ) * q 2) ∧
      φ_AL q ∈ closedSquare2 1 ∧ ψ_AL (φ_AL q) = q := by
    intro q hq hq1
    have hq0_abs : |q 0| ≤ 3 / 4 := hAL_sub hq 0
    rcases abs_le.mp hq0_abs with ⟨hq0_lo, _⟩
    have hq0_hi : q 0 ≤ 0 := hq.2.2.2
    have hq2_abs : |q 2| ≤ 3 / 4 := hq.2.2.1
    have hφ_eq : φ_AL q = (1 + (2 / 3 : ℝ) * q 0, (4 / 3 : ℝ) * q 2) := by
      ext
      · dsimp [φ_AL]; rw [hq1]
        have h1 : (4 / 3 : ℝ) * (3 / 4 : ℝ) - (2 / 3 : ℝ) * q 0 = 1 - (2 / 3 : ℝ) * q 0 := by ring
        have h2 : (2 / 3 : ℝ) * (3 / 4 : ℝ) = 1 / 2 := by ring
        have h3 : (4 / 3 : ℝ) * (3 / 4 : ℝ) + (2 / 3 : ℝ) * q 0 = 1 + (2 / 3 : ℝ) * q 0 := by ring
        rw [h1, h2, h3,
            min_eq_left (by linarith : (1 / 2 : ℝ) ≤ 1 - (2 / 3 : ℝ) * q 0),
            max_eq_left (by linarith : (1 / 2 : ℝ) ≤ 1 + (2 / 3 : ℝ) * q 0)]
      · rfl
    have hφ_mem : φ_AL q ∈ closedSquare2 1 := by
      rw [hφ_eq]
      refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
      dsimp; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]; linarith
    refine ⟨hφ_eq, hφ_mem, ?_⟩
    rw [hφ_eq]
    have hu_nonneg : 0 ≤ 1 + (2 / 3 : ℝ) * q 0 := by linarith
    ext i
    fin_cases i
    · change (ψ_AL (1 + (2 / 3 : ℝ) * q 0, (4 / 3 : ℝ) * q 2)) 0 = q 0
      dsimp [ψ_AL]; rw [hmk0, abs_of_nonneg hu_nonneg]
      have hsimp : (3 / 2 : ℝ) * (1 + (2 / 3 : ℝ) * q 0) - 3 / 2 = q 0 := by ring
      rw [hsimp, max_eq_right hq0_lo]
    · change (ψ_AL (1 + (2 / 3 : ℝ) * q 0, (4 / 3 : ℝ) * q 2)) 1 = q 1
      dsimp [ψ_AL]; rw [hmk1, hq1]
      rw [min_eq_left (by linarith : (3 / 4 : ℝ) ≤ (3 / 2 : ℝ) * (1 + (2 / 3 : ℝ) * q 0)),
          max_eq_right (by norm_num : -(3 / 4 : ℝ) ≤ 3 / 4)]
    · change (ψ_AL (1 + (2 / 3 : ℝ) * q 0, (4 / 3 : ℝ) * q 2)) 2 = q 2
      dsimp [ψ_AL]; rw [hmk2]; ring
  have hφAL_bwd : ∀ q ∈ A_left, φ_AL q ∈ closedSquare2 1 ∧ ψ_AL (φ_AL q) = q := by
    intro q hq
    have hmax := hq.2.1
    rcases le_total (|q 0|) (|q 1|) with h01 | h10
    · rw [max_eq_right h01] at hmax
      rcases le_total (q 1) 0 with h1neg | h1pos
      · rw [abs_of_nonpos h1neg] at hmax
        have hS := hWall_S q hq (by linarith)
        exact ⟨hS.2.1, hS.2.2⟩
      · rw [abs_of_nonneg h1pos] at hmax
        have hN := hWall_N q hq hmax
        exact ⟨hN.2.1, hN.2.2⟩
    · rw [max_eq_left h10] at hmax
      rw [abs_of_nonpos hq.2.2.2] at hmax
      have hW := hWall_W q hq (by linarith)
      exact ⟨hW.2.1, hW.2.2⟩
  have hPanel_AL : ∀ (S : Set (Fin K'.n → ℝ)) (Q : (Fin K'.n → ℝ) →ᵃ[ℝ] R3),
      (∀ w ∈ S, Q w ∈ A_left) →
      ((∀ w ∈ S, Q w 0 - Q w 1 ≤ 0) ∨ (∀ w ∈ S, 0 ≤ Q w 0 - Q w 1)) →
      ((∀ w ∈ S, Q w 0 + Q w 1 ≤ 0) ∨ (∀ w ∈ S, 0 ≤ Q w 0 + Q w 1)) →
      ∃ A : (Fin K'.n → ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn (φ_AL ∘ Q) A S := by
    intro S Q hDom hDiff hSum
    rcases hDiff with hDiff_le | hDiff_ge
    · rcases hSum with hSum_le | hSum_ge
      · 
        refine ⟨(mkAff 0 0 (2 / 3) 0 0 0 0 (4 / 3)).comp Q, fun w hw => ?_⟩
        have hq := hDom w hw
        have hd := hDiff_le w hw
        have hs := hSum_le w hw
        have hq0_nonpos : Q w 0 ≤ 0 := hq.2.2.2
        have h10 : |Q w 1| ≤ |Q w 0| := by
          rw [abs_of_nonpos hq0_nonpos]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hmax := hq.2.1
        rw [max_eq_left h10, abs_of_nonpos hq0_nonpos] at hmax
        have hq0 : Q w 0 = -(3 / 4 : ℝ) := by linarith
        change φ_AL (Q w) = mkAff 0 0 (2 / 3) 0 0 0 0 (4 / 3) (Q w)
        rw [(hWall_W (Q w) hq hq0).1]
        ext <;> dsimp [mkAff] <;> ring
      · 
        refine ⟨(mkAff 1 (2 / 3) 0 0 0 0 0 (4 / 3)).comp Q, fun w hw => ?_⟩
        have hq := hDom w hw
        have hs := hSum_ge w hw
        have hq0_nonpos : Q w 0 ≤ 0 := hq.2.2.2
        have hq1_nonneg : 0 ≤ Q w 1 := by linarith
        have h01 : |Q w 0| ≤ |Q w 1| := by
          rw [abs_of_nonpos hq0_nonpos, abs_of_nonneg hq1_nonneg]; linarith
        have hmax := hq.2.1
        rw [max_eq_right h01, abs_of_nonneg hq1_nonneg] at hmax
        change φ_AL (Q w) = mkAff 1 (2 / 3) 0 0 0 0 0 (4 / 3) (Q w)
        rw [(hWall_N (Q w) hq hmax).1]
        ext <;> dsimp [mkAff] <;> ring
    · 
      refine ⟨(mkAff (-1) (-(2 / 3)) 0 0 0 0 0 (4 / 3)).comp Q, fun w hw => ?_⟩
      have hq := hDom w hw
      have hd := hDiff_ge w hw
      have hq0_nonpos : Q w 0 ≤ 0 := hq.2.2.2
      have hq1_nonpos : Q w 1 ≤ 0 := by linarith
      have h01 : |Q w 0| ≤ |Q w 1| := by
        rw [abs_of_nonpos hq0_nonpos, abs_of_nonpos hq1_nonpos]; linarith
      have hmax := hq.2.1
      rw [max_eq_right h01, abs_of_nonpos hq1_nonpos] at hmax
      have hq1 : Q w 1 = -(3 / 4 : ℝ) := by linarith
      change φ_AL (Q w) = mkAff (-1) (-(2 / 3)) 0 0 0 0 0 (4 / 3) (Q w)
      rw [(hWall_S (Q w) hq hq1).1]
      ext <;> dsimp [mkAff] <;> ring
  
  let negX_lin : R3 →ₗ[ℝ] R3 :=
    { toFun := fun q => BraidClosure.mkR3 (-q 0) (q 1) (q 2)
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.add_apply]
        ring
      map_smul' := fun r x => by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.smul_apply] }
  have hnegX_0 : ∀ q : R3, (negX_lin q) 0 = -q 0 := fun q => hmk0 (-q 0) (q 1) (q 2)
  have hnegX_1 : ∀ q : R3, (negX_lin q) 1 = q 1 := fun q => hmk1 (-q 0) (q 1) (q 2)
  have hnegX_2 : ∀ q : R3, (negX_lin q) 2 = q 2 := fun q => hmk2 (-q 0) (q 1) (q 2)
  have hnegX_inv : ∀ q : R3, negX_lin (negX_lin q) = q := by
    intro q; ext i
    fin_cases i
    · change (negX_lin (negX_lin q)) 0 = q 0; rw [hnegX_0, hnegX_0, neg_neg]
    · change (negX_lin (negX_lin q)) 1 = q 1; rw [hnegX_1, hnegX_1]
    · change (negX_lin (negX_lin q)) 2 = q 2; rw [hnegX_2, hnegX_2]
  have hnegX_cube : ∀ (R : ℝ) (q : R3), negX_lin q ∈ closedCube3 R ↔ q ∈ closedCube3 R := by
    intro R q
    constructor <;> intro h i <;> fin_cases i
    · change |q 0| ≤ R; have h0 := h 0; rw [hnegX_0, abs_neg] at h0; exact h0
    · change |q 1| ≤ R; have h1 := h 1; rw [hnegX_1] at h1; exact h1
    · change |q 2| ≤ R; have h2 := h 2; rw [hnegX_2] at h2; exact h2
    · change |(negX_lin q) 0| ≤ R; rw [hnegX_0, abs_neg]; exact h 0
    · change |(negX_lin q) 1| ≤ R; rw [hnegX_1]; exact h 1
    · change |(negX_lin q) 2| ≤ R; rw [hnegX_2]; exact h 2
  have hAR_iff : ∀ q : R3, q ∈ A_right ↔ negX_lin q ∈ A_left := by
    intro q
    dsimp only [A_right, A_left]
    simp only [Set.mem_ofPred_eq, hnegX_cube, hnegX_0, hnegX_1, hnegX_2, abs_neg]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h1, h2, h3, by linarith⟩
  let φ_AR : R3 → ℝ × ℝ := fun q => φ_AL (negX_lin q)
  let ψ_AR : ℝ × ℝ → R3 := fun p => negX_lin (ψ_AL p)
  have hAR_sub : A_right ⊆ closedCube3 (3 / 4) := by
    intro q hq
    exact (hnegX_cube (3 / 4) q).mp (hAL_sub ((hAR_iff q).mp hq))
  have hψAR_cont : Continuous ψ_AR :=
    negX_lin.continuous_of_finiteDimensional.comp hψAL_cont
  have hMaps_ψAR : Set.MapsTo ψ_AR (closedSquare2 1) A_right := by
    intro p hp
    rw [hAR_iff]; dsimp [ψ_AR]; rw [hnegX_inv]; exact (hψAL_fwd p hp).1
  have hMaps_φAR : Set.MapsTo φ_AR A_right (closedSquare2 1) := by
    intro q hq
    exact (hφAL_bwd (negX_lin q) ((hAR_iff q).mp hq)).1
  have hLI_AR : ∀ q ∈ A_right, ψ_AR (φ_AR q) = q := by
    intro q hq
    dsimp [ψ_AR, φ_AR]
    rw [(hφAL_bwd (negX_lin q) ((hAR_iff q).mp hq)).2, hnegX_inv]
  have hRI_AR : ∀ p ∈ closedSquare2 1, φ_AR (ψ_AR p) = p := by
    intro p hp
    dsimp [φ_AR, ψ_AR]
    rw [hnegX_inv, (hψAL_fwd p hp).2]
  have hPanel_AR : ∀ (S : Set (Fin K'.n → ℝ)) (Q : (Fin K'.n → ℝ) →ᵃ[ℝ] R3),
      (∀ w ∈ S, Q w ∈ A_right) →
      ((∀ w ∈ S, Q w 0 - Q w 1 ≤ 0) ∨ (∀ w ∈ S, 0 ≤ Q w 0 - Q w 1)) →
      ((∀ w ∈ S, Q w 0 + Q w 1 ≤ 0) ∨ (∀ w ∈ S, 0 ≤ Q w 0 + Q w 1)) →
      ∃ A : (Fin K'.n → ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn (φ_AR ∘ Q) A S := by
    intro S Q hDom hDiff hSum
    let Q' : (Fin K'.n → ℝ) →ᵃ[ℝ] R3 := negX_lin.toAffineMap.comp Q
    have hQ'_dom : ∀ w ∈ S, Q' w ∈ A_left := fun w hw => (hAR_iff (Q w)).mp (hDom w hw)
    have hQ'_diff : (∀ w ∈ S, Q' w 0 - Q' w 1 ≤ 0) ∨ (∀ w ∈ S, 0 ≤ Q' w 0 - Q' w 1) := by
      rcases hSum with hSum_le | hSum_ge
      · right; intro w hw
        change 0 ≤ (negX_lin (Q w)) 0 - (negX_lin (Q w)) 1
        rw [hnegX_0, hnegX_1]; linarith [hSum_le w hw]
      · left; intro w hw
        change (negX_lin (Q w)) 0 - (negX_lin (Q w)) 1 ≤ 0
        rw [hnegX_0, hnegX_1]; linarith [hSum_ge w hw]
    have hQ'_sum : (∀ w ∈ S, Q' w 0 + Q' w 1 ≤ 0) ∨ (∀ w ∈ S, 0 ≤ Q' w 0 + Q' w 1) := by
      rcases hDiff with hDiff_le | hDiff_ge
      · right; intro w hw
        change 0 ≤ (negX_lin (Q w)) 0 + (negX_lin (Q w)) 1
        rw [hnegX_0, hnegX_1]; linarith [hDiff_le w hw]
      · left; intro w hw
        change (negX_lin (Q w)) 0 + (negX_lin (Q w)) 1 ≤ 0
        rw [hnegX_0, hnegX_1]; linarith [hDiff_ge w hw]
    exact hPanel_AL S Q' hQ'_dom hQ'_diff hQ'_sum
  
  have hSq_Dn : hasSqAff tris_D_neg :=
    hCap_sqAff (-(3 / 4 : ℝ)) tris_D_neg (by norm_num) hNeTet_Dn hSub_Dn hCar_Dn
  have hSq_Dp : hasSqAff tris_D_pos :=
    hCap_sqAff (3 / 4 : ℝ) tris_D_pos (by norm_num) hNeTet_Dp hSub_Dp hCar_Dp
  have hSq_AL : hasSqAff tris_A_left := by
    rcases hPullback A_left φ_AL ψ_AL tris_A_left hAL_sub hψAL_cont.continuousOn
        (fun p hp => (hψAL_fwd p hp).1) (fun q hq => (hφAL_bwd q hq).1)
        (fun q hq => (hφAL_bwd q hq).2) (fun p hp => (hψAL_fwd p hp).2)
        (fun f hf => (hNeTet_AL f hf).1) hSub_AL hCar_AL with
      ⟨φ, ψ, hCφ, hCψ, hMφ, hMψ, hLI, hRI, hRead⟩
    refine ⟨φ, ψ, hCφ, hCψ, hMφ, hMψ, hLI, hRI, ?_⟩
    intro f hf
    rcases hRead f hf with ⟨hHit, hQRead⟩
    rcases hQ_box f (hNeTet_AL f hf).1 (hNeTet_AL f hf).2 hHit with
      ⟨Q_f, hQf_box, _, hQf_diff, hQf_sum⟩
    rcases hPanel_AL (zhSimplexCarrier K'.n f) Q_f
        (fun w hw => (hQRead Q_f hQf_box w hw).1) hQf_diff hQf_sum with
      ⟨A_f, hAf⟩
    refine ⟨A_f, fun w hw => ?_⟩
    rw [(hQRead Q_f hQf_box w hw).2]
    exact hAf hw
  have hSq_AR : hasSqAff tris_A_right := by
    rcases hPullback A_right φ_AR ψ_AR tris_A_right hAR_sub hψAR_cont.continuousOn
        hMaps_ψAR hMaps_φAR hLI_AR hRI_AR
        (fun f hf => (hNeTet_AR f hf).1) hSub_AR hCar_AR with
      ⟨φ, ψ, hCφ, hCψ, hMφ, hMψ, hLI, hRI, hRead⟩
    refine ⟨φ, ψ, hCφ, hCψ, hMφ, hMψ, hLI, hRI, ?_⟩
    intro f hf
    rcases hRead f hf with ⟨hHit, hQRead⟩
    rcases hQ_box f (hNeTet_AR f hf).1 (hNeTet_AR f hf).2 hHit with
      ⟨Q_f, hQf_box, _, hQf_diff, hQf_sum⟩
    rcases hPanel_AR (zhSimplexCarrier K'.n f) Q_f
        (fun w hw => (hQRead Q_f hQf_box w hw).1) hQf_diff hQf_sum with
      ⟨A_f, hAf⟩
    refine ⟨A_f, fun w hw => ?_⟩
    rw [(hQRead Q_f hQf_box w hw).2]
    exact hAf hw
  exact ⟨hSq_Dn, hSq_Dp, hSq_AL, hSq_AR⟩


theorem cut2ad_seam_and_rim_intersections_card : ∀ (K₁ : ZHCombMan3)
      (S_all S_Cstar : Set (Fin K₁.n → ℝ))
      (E_box₁ : R3 → (Fin K₁.n → ℝ))
      (K' : ZHCombMan3)
      (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
      (tris_rem tris_A_left tris_A_right tris_D_neg tris_D_pos : List (Finset (Fin K'.n))),
      let A_open := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧ |q 2| < 3 / 4}
      let A_left := {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧ |q 2| ≤ 3 / 4 ∧ q 0 ≤ 0}
      let A_right := {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧ |q 2| ≤ 3 / 4 ∧ 0 ≤ q 0}
      let D_neg := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = -(3 / 4 : ℝ)}
      let D_pos := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = (3 / 4 : ℝ)}
      Set.InjOn ι_ref K'.carrier →
      ContinuousOn E_box₁ (closedCube3 1) →
      Set.InjOn E_box₁ (closedCube3 1) →
      S_Cstar ⊆ S_all →
      (∀ q ∈ closedCube3 1, E_box₁ q ∈ S_all ↔ max (|q 0|) (|q 1|) = 3 / 4) →
      (∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) = 3 / 4 → E_box₁ q ∈ S_Cstar) →
      (∀ f ∈ tris_A_left, f.card = 3 ∧ ∃ t' ∈ K'.tets, f ⊆ zhTetFinset t') →
      (∀ f ∈ tris_A_right, f.card = 3 ∧ ∃ t' ∈ K'.tets, f ⊆ zhTetFinset t') →
      Disjoint tris_A_left.toFinset tris_A_right.toFinset →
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
      surf2Verts K'.n tris_D_neg ∩ surf2Verts K'.n tris_D_pos = ∅ ∧
      surf2Edges K'.n tris_D_neg ∩ surf2Edges K'.n tris_D_pos = ∅ ∧
      ((surf2Verts K'.n tris_A_left ∩ surf2Verts K'.n tris_A_right).card : ℤ) =
        ((surf2Edges K'.n tris_A_left ∩ surf2Edges K'.n tris_A_right).card : ℤ) + 2 ∧
      surf2Verts K'.n tris_rem ∩ surf2Verts K'.n (tris_A_left ++ tris_A_right) =
        surf2Verts K'.n tris_rem ∩ surf2Verts K'.n (tris_D_neg ++ tris_D_pos) ∧
      surf2Edges K'.n tris_rem ∩ surf2Edges K'.n (tris_A_left ++ tris_A_right) =
        surf2Edges K'.n tris_rem ∩ surf2Edges K'.n (tris_D_neg ++ tris_D_pos) :=
by
  classical
  intro K₁ S_all S_Cstar E_box₁ K' ι_ref
    tris_rem tris_A_left tris_A_right tris_D_neg tris_D_pos
    A_open A_left A_right D_neg D_pos
    hInj_ref hE_cont hE_inj hSCstar_sub hE_Sall hE_SCstar
    hCardTet_AL hCardTet_AR hDisj_LR
    hSub_rem hSub_AL hSub_AR hSub_Dn hSub_Dp
    hCar_rem hCar_AL hCar_AR hCar_Dn hCar_Dp hQ_box
  let N : ℕ := K'.n
  let eVec : Fin N → (Fin N → ℝ) := fun v => Pi.single v (1 : ℝ)
  let midVec : Fin N → Fin N → (Fin N → ℝ) :=
    fun a b => (1 / 2 : ℝ) • eVec a + (1 / 2 : ℝ) • eVec b

  
  
  
  have heVec_nonneg : ∀ (v i : Fin N), 0 ≤ eVec v i := by
    intro v i
    dsimp only [eVec]
    by_cases h : i = v
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]

  have heVec_sum : ∀ v : Fin N, ∑ i : Fin N, eVec v i = 1 :=
    fun v => Fintype.sum_pi_single' v (1 : ℝ)

  have hVert_simp : ∀ (s : Finset (Fin N)) (v : Fin N),
      v ∈ s ↔ eVec v ∈ simplexCarrier N s := by
    intro s v
    constructor
    · intro hvs
      refine ⟨heVec_nonneg v, heVec_sum v, ?_⟩
      intro i his
      have hiv : i ≠ v := fun hEq => his (hEq ▸ hvs)
      simp [eVec, Pi.single_eq_of_ne hiv]
    · rintro ⟨_, _, hsupp⟩
      by_contra hvs
      have h0 : eVec v v = 0 := hsupp v hvs
      have h1 : eVec v v = 1 := by simp [eVec]
      linarith

  have hVert_surf : ∀ (L : List (Finset (Fin N))) (v : Fin N),
      v ∈ surf2Verts N L ↔ eVec v ∈ surf2Carrier N L := by
    intro L v
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, surf2Carrier,
      Set.mem_ofPred_eq]
    exact exists_congr (fun f => and_congr_right (fun _ => hVert_simp f v))

  have hSeg_simp : ∀ (s : Finset (Fin N)) (u v : Fin N) (t : ℝ),
      u ∈ s → v ∈ s → 0 ≤ t → t ≤ 1 →
      (1 - t) • eVec u + t • eVec v ∈ simplexCarrier N s := by
    intro s u v t hu hv ht0 ht1
    have h1t : 0 ≤ 1 - t := by linarith
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg h1t (heVec_nonneg u i)) (mul_nonneg ht0 (heVec_nonneg v i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, heVec_sum]
      ring
    · intro i his
      have hiu : i ≠ u := fun hEq => his (hEq ▸ hu)
      have hiv : i ≠ v := fun hEq => his (hEq ▸ hv)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eVec,
        Pi.single_eq_of_ne hiu, Pi.single_eq_of_ne hiv, mul_zero, add_zero]

  have hEdge_simp : ∀ (s : Finset (Fin N)) (a b : Fin N), a ≠ b →
      (({a, b} : Finset (Fin N)) ⊆ s ↔ midVec a b ∈ simplexCarrier N s) := by
    intro s a b hab
    constructor
    · intro hsub
      have ha : a ∈ s := hsub (by simp)
      have hb : b ∈ s := hsub (by simp)
      have hEq : midVec a b = (1 - (1 / 2 : ℝ)) • eVec a + (1 / 2 : ℝ) • eVec b := by
        ext i; simp only [midVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hEq]
      exact hSeg_simp s a b (1 / 2) ha hb (by norm_num) (by norm_num)
    · rintro ⟨_, _, hsupp⟩
      have ha : a ∈ s := by
        by_contra has
        have h0 : midVec a b a = 0 := hsupp a has
        have hval : midVec a b a = 1 / 2 := by
          simp only [midVec, eVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_eq_same, Pi.single_eq_of_ne hab]
          ring
        linarith
      have hb : b ∈ s := by
        by_contra hbs
        have h0 : midVec a b b = 0 := hsupp b hbs
        have hval : midVec a b b = 1 / 2 := by
          simp only [midVec, eVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_eq_same, Pi.single_eq_of_ne hab.symm]
          ring
        linarith
      exact Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)

  have hEdge_surf : ∀ (L : List (Finset (Fin N))) (a b : Fin N), a ≠ b →
      (({a, b} : Finset (Fin N)) ∈ surf2Edges N L ↔ midVec a b ∈ surf2Carrier N L) := by
    intro L a b hab
    simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.card_pair hab, true_and, surf2Carrier, Set.mem_ofPred_eq]
    exact exists_congr (fun f => and_congr_right (fun _ => hEdge_simp f a b hab))

  have hSimp_mono : ∀ {s₁ s₂ : Finset (Fin N)}, s₁ ⊆ s₂ →
      simplexCarrier N s₁ ⊆ simplexCarrier N s₂ := by
    intro s₁ s₂ hsub w ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun i hi2 => h3 i (fun hi1 => hi2 (hsub hi1))⟩

  have hAppend_car : ∀ (L₁ L₂ : List (Finset (Fin N))),
      surf2Carrier N (L₁ ++ L₂) = surf2Carrier N L₁ ∪ surf2Carrier N L₂ := by
    intro L₁ L₂
    ext w
    simp only [surf2Carrier, Set.mem_ofPred_eq, List.mem_append, Set.mem_union]
    exact ⟨fun ⟨f, hf, hw⟩ => hf.elim (fun h1 => Or.inl ⟨f, h1, hw⟩) (fun h2 => Or.inr ⟨f, h2, hw⟩),
      fun h => h.elim (fun ⟨f, h1, hw⟩ => ⟨f, Or.inl h1, hw⟩) (fun ⟨f, h2, hw⟩ => ⟨f, Or.inr h2, hw⟩)⟩

  have hImg_inter_ref : ∀ {X₁ X₂ : Set (Fin K'.n → ℝ)},
      X₁ ⊆ K'.carrier → X₂ ⊆ K'.carrier →
      ι_ref '' (X₁ ∩ X₂) = (ι_ref '' X₁) ∩ (ι_ref '' X₂) := by
    intro X₁ X₂ hX₁ hX₂
    refine Set.Subset.antisymm (Set.image_inter_subset _ _ _) ?_
    rintro y ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hxEq⟩⟩
    have h12 : x₁ = x₂ := hInj_ref (hX₁ hx₁) (hX₂ hx₂) hxEq.symm
    exact ⟨x₁, ⟨hx₁, h12 ▸ hx₂⟩, rfl⟩

  have hEq_of_img_ref : ∀ {U V : Set (Fin K'.n → ℝ)},
      U ⊆ K'.carrier → V ⊆ K'.carrier → ι_ref '' U = ι_ref '' V → U = V := by
    intro U V hU hV hEq
    ext w
    constructor
    · intro hw
      have hmem : ι_ref w ∈ ι_ref '' V := hEq ▸ Set.mem_image_of_mem ι_ref hw
      rcases hmem with ⟨v, hv, hvw⟩
      exact (hInj_ref (hV hv) (hU hw) hvw) ▸ hv
    · intro hw
      have hmem : ι_ref w ∈ ι_ref '' U := hEq.symm ▸ Set.mem_image_of_mem ι_ref hw
      rcases hmem with ⟨u, hu, huw⟩
      exact (hInj_ref (hU hu) (hV hw) huw) ▸ hu

  
  have hCap_car_disj : ∀ w : Fin N → ℝ,
      ¬ (w ∈ surf2Carrier N tris_D_neg ∧ w ∈ surf2Carrier N tris_D_pos) := by
    rintro w ⟨hwn, hwp⟩
    have hyn : ι_ref w ∈ D_neg := hCar_Dn ▸ Set.mem_image_of_mem ι_ref hwn
    have hyp : ι_ref w ∈ D_pos := hCar_Dp ▸ Set.mem_image_of_mem ι_ref hwp
    rcases hyn with ⟨qn, ⟨hqn_c, _, hqn_z⟩, hEq_n⟩
    rcases hyp with ⟨qp, ⟨hqp_c, _, hqp_z⟩, hEq_p⟩
    have hq_eq : qn = qp := hE_inj hqn_c hqp_c (hEq_n.trans hEq_p.symm)
    have hz_eq : qn 2 = qp 2 := congrArg (fun p : R3 => p 2) hq_eq
    linarith

  have hDisjV_D : surf2Verts N tris_D_neg ∩ surf2Verts N tris_D_pos = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    rw [Finset.mem_inter, hVert_surf, hVert_surf] at hv
    exact hCap_car_disj (eVec v) hv

  have hDisjE_D : surf2Edges N tris_D_neg ∩ surf2Edges N tris_D_pos = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [Finset.mem_inter] at he
    have hcard : e.card = 2 := (Finset.mem_filter.mp he.1).2.1
    rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, rfl⟩
    rw [hEdge_surf _ a b hab, hEdge_surf _ a b hab] at he
    exact hCap_car_disj (midVec a b) he

  
  let Rim_dom : Set R3 :=
    {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧
      (q 2 = -(3 / 4 : ℝ) ∨ q 2 = (3 / 4 : ℝ))}

  have hRim_in_rem : ∀ q ∈ Rim_dom, E_box₁ q ∈ S_Cstar \ A_open := by
    rintro q ⟨hq_c, hq_m, hq_z⟩
    refine ⟨hE_SCstar q hq_c hq_m, ?_⟩
    rintro ⟨q', ⟨hq'_c, _, hq'_z⟩, hEq⟩
    have hqq : q' = q := hE_inj hq'_c hq_c hEq
    subst hqq
    rcases hq_z with hz | hz
    · rw [hz] at hq'_z; norm_num at hq'_z
    · rw [hz] at hq'_z; norm_num at hq'_z

  have hRim_eq_A :
      (S_Cstar \ A_open) ∩ (E_box₁ '' A_left ∪ E_box₁ '' A_right) = E_box₁ '' Rim_dom := by
    ext y
    constructor
    · rintro ⟨⟨_, hy_not_open⟩, hy_LR⟩
      have hq_ex : ∃ q : R3, q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧
          |q 2| ≤ 3 / 4 ∧ E_box₁ q = y := by
        rcases hy_LR with ⟨q, ⟨h1, h2, h3, _⟩, rfl⟩ | ⟨q, ⟨h1, h2, h3, _⟩, rfl⟩
        · exact ⟨q, h1, h2, h3, rfl⟩
        · exact ⟨q, h1, h2, h3, rfl⟩
      rcases hq_ex with ⟨q, hq_c, hq_m, hq_z_le, rfl⟩
      have hnot_lt : ¬ |q 2| < 3 / 4 := fun hlt => hy_not_open ⟨q, ⟨hq_c, hq_m, hlt⟩, rfl⟩
      have hq_abs : |q 2| = 3 / 4 := le_antisymm hq_z_le (not_lt.mp hnot_lt)
      have hq_z : q 2 = -(3 / 4 : ℝ) ∨ q 2 = (3 / 4 : ℝ) := by
        rcases le_or_gt (q 2) 0 with hle | hgt
        · rw [abs_of_nonpos hle] at hq_abs; left; linarith
        · rw [abs_of_pos hgt] at hq_abs; right; linarith
      exact ⟨q, ⟨hq_c, hq_m, hq_z⟩, rfl⟩
    · rintro ⟨q, hq_rim, rfl⟩
      refine ⟨hRim_in_rem q hq_rim, ?_⟩
      rcases hq_rim with ⟨hq_c, hq_m, hq_z⟩
      have hq_z_le : |q 2| ≤ 3 / 4 := by
        rcases hq_z with hz | hz <;> rw [hz] <;> norm_num
      rcases le_total (q 0) 0 with hq0 | hq0
      · left; exact ⟨q, ⟨hq_c, hq_m, hq_z_le, hq0⟩, rfl⟩
      · right; exact ⟨q, ⟨hq_c, hq_m, hq_z_le, hq0⟩, rfl⟩

  have hRim_eq_D :
      (S_Cstar \ A_open) ∩ (D_neg ∪ D_pos) = E_box₁ '' Rim_dom := by
    ext y
    constructor
    · rintro ⟨⟨hy_Cstar, _⟩, hy_D⟩
      have hq_ex : ∃ q : R3, q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧
          (q 2 = -(3 / 4 : ℝ) ∨ q 2 = (3 / 4 : ℝ)) ∧ E_box₁ q = y := by
        rcases hy_D with ⟨q, ⟨h1, h2, h3⟩, rfl⟩ | ⟨q, ⟨h1, h2, h3⟩, rfl⟩
        · exact ⟨q, h1, h2, Or.inl h3, rfl⟩
        · exact ⟨q, h1, h2, Or.inr h3, rfl⟩
      rcases hq_ex with ⟨q, hq_c, _, hq_z, rfl⟩
      have hq_m : max (|q 0|) (|q 1|) = 3 / 4 :=
        (hE_Sall q hq_c).mp (hSCstar_sub hy_Cstar)
      exact ⟨q, ⟨hq_c, hq_m, hq_z⟩, rfl⟩
    · rintro ⟨q, hq_rim, rfl⟩
      refine ⟨hRim_in_rem q hq_rim, ?_⟩
      rcases hq_rim with ⟨hq_c, hq_m, hq_z⟩
      have hq_mle : max (|q 0|) (|q 1|) ≤ 3 / 4 := le_of_eq hq_m
      rcases hq_z with hz | hz
      · left; exact ⟨q, ⟨hq_c, hq_mle, hz⟩, rfl⟩
      · right; exact ⟨q, ⟨hq_c, hq_mle, hz⟩, rfl⟩

  have hRim_car_eq :
      surf2Carrier N tris_rem ∩ surf2Carrier N (tris_A_left ++ tris_A_right) =
        surf2Carrier N tris_rem ∩ surf2Carrier N (tris_D_neg ++ tris_D_pos) := by
    have hSub_A : surf2Carrier N (tris_A_left ++ tris_A_right) ⊆ K'.carrier := by
      rw [hAppend_car]; exact Set.union_subset hSub_AL hSub_AR
    have hSub_D : surf2Carrier N (tris_D_neg ++ tris_D_pos) ⊆ K'.carrier := by
      rw [hAppend_car]; exact Set.union_subset hSub_Dn hSub_Dp
    refine hEq_of_img_ref (Set.inter_subset_left.trans hSub_rem)
      (Set.inter_subset_left.trans hSub_rem) ?_
    rw [hImg_inter_ref hSub_rem hSub_A, hImg_inter_ref hSub_rem hSub_D,
      hAppend_car, hAppend_car, Set.image_union, Set.image_union,
      hCar_rem, hCar_AL, hCar_AR, hCar_Dn, hCar_Dp, hRim_eq_A, hRim_eq_D]

  have hRimV_eq :
      surf2Verts N tris_rem ∩ surf2Verts N (tris_A_left ++ tris_A_right) =
        surf2Verts N tris_rem ∩ surf2Verts N (tris_D_neg ++ tris_D_pos) := by
    ext v
    simp only [Finset.mem_inter, hVert_surf]
    exact Set.ext_iff.mp hRim_car_eq (eVec v)

  have hRimE_eq :
      surf2Edges N tris_rem ∩ surf2Edges N (tris_A_left ++ tris_A_right) =
        surf2Edges N tris_rem ∩ surf2Edges N (tris_D_neg ++ tris_D_pos) := by
    ext e
    by_cases he_rem : e ∈ surf2Edges N tris_rem
    · have hcard : e.card = 2 := (Finset.mem_filter.mp he_rem).2.1
      rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, rfl⟩
      simp only [Finset.mem_inter, hEdge_surf _ a b hab]
      exact Set.ext_iff.mp hRim_car_eq (midVec a b)
    · simp [he_rem]

  
  
  
  have hIntervalCard : ∀ (V : Finset (Fin N)) (E : Finset (Finset (Fin N)))
      (z : Fin N → ℝ) (a₀ b₀ : ℝ),
      a₀ < b₀ →
      (∀ v ∈ V, a₀ ≤ z v ∧ z v ≤ b₀) →
      Set.InjOn z (V : Set (Fin N)) →
      (∀ e ∈ E, e.card = 2 ∧ e ⊆ V) →
      (∀ x ∈ Set.Icc a₀ b₀, ∃ e ∈ E, ∃ u ∈ e, ∃ v ∈ e, z u ≤ x ∧ x ≤ z v) →
      (∀ e ∈ E, ∀ u ∈ e, ∀ v ∈ e, ∀ w ∈ V, ¬ (z u < z w ∧ z w < z v)) →
      V.card = E.card + 1 := by
    intro V E z a₀ b₀ hab hBnd hInj hEdge hCov hNoInt
    rcases hCov a₀ ⟨le_rfl, le_of_lt hab⟩ with ⟨e_min, he_min, u_min, hu_min_e, _, _, hzu_min, _⟩
    rcases hCov b₀ ⟨le_of_lt hab, le_rfl⟩ with ⟨e_max, he_max, _, _, u_max, hu_max_e, _, hzu_max⟩
    have hu_min_V : u_min ∈ V := (hEdge e_min he_min).2 hu_min_e
    have hu_max_V : u_max ∈ V := (hEdge e_max he_max).2 hu_max_e
    have hz_umin : z u_min = a₀ := le_antisymm hzu_min (hBnd u_min hu_min_V).1
    have hz_umax : z u_max = b₀ := le_antisymm (hBnd u_max hu_max_V).2 hzu_max
    have hne_minmax : u_min ≠ u_max := by
      intro hEq; rw [hEq, hz_umax] at hz_umin; linarith
    have hV_ge2 : 2 ≤ V.card := by
      have hsub : ({u_min, u_max} : Finset (Fin N)) ⊆ V :=
        Finset.insert_subset hu_min_V (Finset.singleton_subset_iff.mpr hu_max_V)
      have hc : ({u_min, u_max} : Finset (Fin N)).card = 2 := Finset.card_pair hne_minmax
      exact hc ▸ Finset.card_le_card hsub
    let m : ℕ := V.card - 1
    have hV_card : V.card = m + 1 := by omega
    let Z : Finset ℝ := V.image z
    have hZ_card : Z.card = m + 1 := by
      rw [Finset.card_image_of_injOn hInj, hV_card]
    let iso : Fin (m + 1) ≃o ↥Z := Z.orderIsoOfFin hZ_card
    have hBij : Set.BijOn z (V : Set (Fin N)) (Z : Set ℝ) := by
      refine ⟨fun v hv => Finset.mem_coe.mpr (Finset.mem_image_of_mem z hv), hInj, ?_⟩
      intro y hy
      exact Finset.mem_image.mp (Finset.mem_coe.mp hy)
    let β : ↥V ≃ ↥Z := hBij.equiv
    let ψ_eq : Fin (m + 1) ≃ ↥V := iso.toEquiv.trans β.symm
    let ψ : Fin (m + 1) → Fin N := fun i => (ψ_eq i).1
    have hψ_mem : ∀ i : Fin (m + 1), ψ i ∈ V := fun i => (ψ_eq i).2
    have hψ_inj : Function.Injective ψ := fun i j hij =>
      ψ_eq.injective (Subtype.ext hij)
    have hz_ψ : ∀ i : Fin (m + 1), z (ψ i) = (iso i).1 := by
      intro i
      have h1 : β (ψ_eq i) = iso i := β.apply_symm_apply (iso i)
      exact congrArg Subtype.val h1
    have hψ_lt : ∀ i j : Fin (m + 1), z (ψ i) < z (ψ j) ↔ i < j := by
      intro i j
      rw [hz_ψ, hz_ψ]
      exact iso.lt_iff_lt
    have hψ_le : ∀ i j : Fin (m + 1), z (ψ i) ≤ z (ψ j) ↔ i ≤ j := by
      intro i j
      rw [hz_ψ, hz_ψ]
      exact iso.le_iff_le
    let idx : ∀ v : Fin N, v ∈ V → Fin (m + 1) := fun v hv => ψ_eq.symm ⟨v, hv⟩
    have hψ_idx : ∀ (v : Fin N) (hv : v ∈ V), ψ (idx v hv) = v := by
      intro v hv
      exact congrArg Subtype.val (ψ_eq.apply_symm_apply ⟨v, hv⟩)
    have hz_zero : z (ψ 0) = a₀ := by
      have hle1 : z (ψ 0) ≤ z (ψ (idx u_min hu_min_V)) :=
        (hψ_le 0 (idx u_min hu_min_V)).mpr (Fin.zero_le _)
      rw [hψ_idx, hz_umin] at hle1
      exact le_antisymm hle1 (hBnd (ψ 0) (hψ_mem 0)).1
    have hz_last : z (ψ (Fin.last m)) = b₀ := by
      have hle1 : z (ψ (idx u_max hu_max_V)) ≤ z (ψ (Fin.last m)) :=
        (hψ_le (idx u_max hu_max_V) (Fin.last m)).mpr (Fin.le_last _)
      rw [hψ_idx, hz_umax] at hle1
      exact le_antisymm (hBnd (ψ (Fin.last m)) (hψ_mem (Fin.last m))).2 hle1
    let Φ : Fin m → Finset (Fin N) := fun j => {ψ j.castSucc, ψ j.succ}
    have hΦ_inj : Function.Injective Φ := by
      intro j₁ j₂ hEq
      have hm1 : ψ j₁.castSucc ∈ Φ j₂ := hEq ▸ Finset.mem_insert_self _ _
      have hm2 : ψ j₁.succ ∈ Φ j₂ :=
        hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Φ, Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      have hv1 : j₁.val = j₂.val ∨ j₁.val = j₂.val + 1 := by
        rcases hm1 with h | h
        · left; have h' := congrArg Fin.val (hψ_inj h); exact h'
        · right; have h' := congrArg Fin.val (hψ_inj h); exact h'
      have hv2 : j₁.val + 1 = j₂.val ∨ j₁.val + 1 = j₂.val + 1 := by
        rcases hm2 with h | h
        · left; have h' := congrArg Fin.val (hψ_inj h); exact h'
        · right; have h' := congrArg Fin.val (hψ_inj h); exact h'
      exact Fin.ext (by omega)
    have hΦ_mem : ∀ j : Fin m, Φ j ∈ E := by
      intro j
      have hlt_j : z (ψ j.castSucc) < z (ψ j.succ) :=
        (hψ_lt j.castSucc j.succ).mpr Fin.castSucc_lt_succ
      have hlo_j : a₀ ≤ z (ψ j.castSucc) := by
        rw [← hz_zero]; exact (hψ_le 0 j.castSucc).mpr (Fin.zero_le _)
      have hhi_j : z (ψ j.succ) ≤ b₀ := by
        rw [← hz_last]; exact (hψ_le j.succ (Fin.last m)).mpr (Fin.le_last _)
      let x_j : ℝ := (z (ψ j.castSucc) + z (ψ j.succ)) / 2
      have hxj_mem : x_j ∈ Set.Icc a₀ b₀ := ⟨by dsimp [x_j]; linarith, by dsimp [x_j]; linarith⟩
      rcases hCov x_j hxj_mem with ⟨e, he, u, hu_e, v, hv_e, hzu_le, hzv_ge⟩
      have hu_V : u ∈ V := (hEdge e he).2 hu_e
      have hv_V : v ∈ V := (hEdge e he).2 hv_e
      let i_u := idx u hu_V
      let i_v := idx v hv_V
      have hiu_lt_succ : i_u < j.succ := by
        rw [← hψ_lt, hψ_idx]; dsimp [x_j] at hzu_le; linarith
      have hj_lt_iv : j.castSucc < i_v := by
        rw [← hψ_lt, hψ_idx]; dsimp [x_j] at hzv_ge; linarith
      have hiu_val : i_u.val ≤ j.val := Nat.lt_succ_iff.mp hiu_lt_succ
      have hiv_val : j.val + 1 ≤ i_v.val := hj_lt_iv
      have hiu_eq : i_u = j.castSucc := by
        by_contra hne
        have hne_val : i_u.val ≠ j.val := fun h => hne (Fin.ext h)
        have hlt1 : i_u < j.castSucc := show i_u.val < j.val from Nat.lt_of_le_of_ne hiu_val hne_val
        have hz1 : z u < z (ψ j.castSucc) := by
          rw [← hψ_idx u hu_V]; exact (hψ_lt i_u j.castSucc).mpr hlt1
        have hz2 : z (ψ j.castSucc) < z v := by
          rw [← hψ_idx v hv_V]; exact (hψ_lt j.castSucc i_v).mpr hj_lt_iv
        exact hNoInt e he u hu_e v hv_e (ψ j.castSucc) (hψ_mem j.castSucc) ⟨hz1, hz2⟩
      have hiv_eq : i_v = j.succ := by
        by_contra hne
        have hne_val : j.val + 1 ≠ i_v.val := fun h => hne (Fin.ext h.symm)
        have hlt2 : j.succ < i_v := show j.val + 1 < i_v.val from Nat.lt_of_le_of_ne hiv_val hne_val
        have hlt1 : i_u < j.succ := hiu_eq ▸ Fin.castSucc_lt_succ
        have hz1 : z u < z (ψ j.succ) := by
          rw [← hψ_idx u hu_V]; exact (hψ_lt i_u j.succ).mpr hlt1
        have hz2 : z (ψ j.succ) < z v := by
          rw [← hψ_idx v hv_V]; exact (hψ_lt j.succ i_v).mpr hlt2
        exact hNoInt e he u hu_e v hv_e (ψ j.succ) (hψ_mem j.succ) ⟨hz1, hz2⟩
      have hu_eq : ψ j.castSucc = u := by rw [← hiu_eq, hψ_idx]
      have hv_eq : ψ j.succ = v := by rw [← hiv_eq, hψ_idx]
      have hΦ_sub : Φ j ⊆ e := by
        dsimp [Φ]; rw [hu_eq, hv_eq]
        exact Finset.insert_subset hu_e (Finset.singleton_subset_iff.mpr hv_e)
      have hne_uv : ψ j.castSucc ≠ ψ j.succ := fun h => (ne_of_lt hlt_j) (congrArg z h)
      have hΦ_card : (Φ j).card = 2 := Finset.card_pair hne_uv
      have he_card : e.card = 2 := (hEdge e he).1
      have hΦ_eq_e : Φ j = e := Finset.eq_of_subset_of_card_le hΦ_sub (by omega)
      exact hΦ_eq_e ▸ he
    have hImg_eq_E : Finset.univ.image Φ = E := by
      refine Finset.Subset.antisymm ?_ ?_
      · intro e he
        rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
        exact hΦ_mem j
      · intro e he
        rcases Finset.card_eq_two.mp (hEdge e he).1 with ⟨u, v, huv, rfl⟩
        have hu_V : u ∈ V := (hEdge _ he).2 (by simp)
        have hv_V : v ∈ V := (hEdge _ he).2 (by simp)
        let i_u := idx u hu_V
        let i_v := idx v hv_V
        have hne_idx : i_u ≠ i_v := fun h =>
          huv (by rw [← hψ_idx u hu_V, ← hψ_idx v hv_V]; exact congrArg ψ h)
        rcases lt_or_gt_of_ne hne_idx with hlt | hgt
        · have hstep : i_v.val = i_u.val + 1 := by
            by_contra hns
            have hmid_lt : i_u.val + 1 < i_v.val := by
              have : i_u.val < i_v.val := hlt
              omega
            let k : Fin (m + 1) := ⟨i_u.val + 1, Nat.lt_trans hmid_lt i_v.isLt⟩
            have hz1 : z u < z (ψ k) := by
              rw [← hψ_idx u hu_V]; exact (hψ_lt i_u k).mpr (Nat.lt_succ_self _)
            have hz2 : z (ψ k) < z v := by
              rw [← hψ_idx v hv_V]; exact (hψ_lt k i_v).mpr hmid_lt
            exact hNoInt {u, v} he u (by simp) v (by simp) (ψ k) (hψ_mem k) ⟨hz1, hz2⟩
          let j : Fin m := ⟨i_u.val, by have := i_v.isLt; omega⟩
          have hj1 : j.castSucc = i_u := Fin.ext rfl
          have hj2 : j.succ = i_v := Fin.ext hstep.symm
          refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
          dsimp [Φ]; rw [hj1, hj2, hψ_idx, hψ_idx]
        · have hstep : i_u.val = i_v.val + 1 := by
            by_contra hns
            have hmid_lt : i_v.val + 1 < i_u.val := by
              have : i_v.val < i_u.val := hgt
              omega
            let k : Fin (m + 1) := ⟨i_v.val + 1, Nat.lt_trans hmid_lt i_u.isLt⟩
            have hz1 : z v < z (ψ k) := by
              rw [← hψ_idx v hv_V]; exact (hψ_lt i_v k).mpr (Nat.lt_succ_self _)
            have hz2 : z (ψ k) < z u := by
              rw [← hψ_idx u hu_V]; exact (hψ_lt k i_u).mpr hmid_lt
            exact hNoInt {u, v} he v (by simp) u (by simp) (ψ k) (hψ_mem k) ⟨hz1, hz2⟩
          let j : Fin m := ⟨i_v.val, by have := i_u.isLt; omega⟩
          have hj1 : j.castSucc = i_v := Fin.ext rfl
          have hj2 : j.succ = i_u := Fin.ext hstep.symm
          refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
          dsimp [Φ]; rw [hj1, hj2, hψ_idx, hψ_idx, Finset.pair_comm]
    have hE_card : E.card = m := by
      rw [← hImg_eq_E, Finset.card_image_of_injective _ hΦ_inj, Finset.card_fin]
    omega

  
  
  
  have hmk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := by
    intro x y z; simp [BraidClosure.mkR3]
  have hmk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := by
    intro x y z; simp [BraidClosure.mkR3]
  have hmk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := by
    intro x y z; simp [BraidClosure.mkR3]

  have hCube_sub_34_1 : closedCube3 (3 / 4) ⊆ closedCube3 1 :=
    fun _ hq i => le_trans (hq i) (by norm_num)
  have hCube_sub_78_1 : closedCube3 (7 / 8) ⊆ closedCube3 1 :=
    fun _ hq i => le_trans (hq i) (by norm_num)

  let Seam : ℝ → Set R3 := fun σ => {q : R3 | q 0 = 0 ∧ q 1 = σ ∧ |q 2| ≤ 3 / 4}

  have hSeam_sub_34 : ∀ σ : ℝ, (σ = -(3 / 4 : ℝ) ∨ σ = (3 / 4 : ℝ)) →
      Seam σ ⊆ closedCube3 (3 / 4) := by
    intro σ hσ q ⟨hq0, hq1, hq2⟩ i
    fin_cases i
    · change |q 0| ≤ 3 / 4; rw [hq0]; norm_num
    · change |q 1| ≤ 3 / 4; rw [hq1]; rcases hσ with rfl | rfl <;> norm_num
    · change |q 2| ≤ 3 / 4; exact hq2

  have hALR_inter : A_left ∩ A_right = Seam (-(3 / 4 : ℝ)) ∪ Seam (3 / 4 : ℝ) := by
    ext q
    constructor
    · rintro ⟨⟨_, hq_m, hq_z, hq0_le⟩, ⟨_, _, _, hq0_ge⟩⟩
      have hq0 : q 0 = 0 := le_antisymm hq0_le hq0_ge
      have hq1_abs : |q 1| = 3 / 4 := by
        rw [hq0, abs_zero, max_eq_right (abs_nonneg _)] at hq_m
        exact hq_m
      rcases le_or_gt (q 1) 0 with hle | hgt
      · rw [abs_of_nonpos hle] at hq1_abs
        left; exact ⟨hq0, by linarith, hq_z⟩
      · rw [abs_of_pos hgt] at hq1_abs
        right; exact ⟨hq0, by linarith, hq_z⟩
    · intro hq
      have hq_34 : q ∈ closedCube3 (3 / 4) := by
        rcases hq with h | h
        · exact hSeam_sub_34 _ (Or.inl rfl) h
        · exact hSeam_sub_34 _ (Or.inr rfl) h
      have hq_1 : q ∈ closedCube3 1 := hCube_sub_34_1 hq_34
      rcases hq with ⟨hq0, hq1, hq2⟩ | ⟨hq0, hq1, hq2⟩
      · have hm : max (|q 0|) (|q 1|) = 3 / 4 := by rw [hq0, hq1]; norm_num
        exact ⟨⟨hq_1, hm, hq2, by linarith⟩, ⟨hq_1, hm, hq2, by linarith⟩⟩
      · have hm : max (|q 0|) (|q 1|) = 3 / 4 := by rw [hq0, hq1]; norm_num
        exact ⟨⟨hq_1, hm, hq2, by linarith⟩, ⟨hq_1, hm, hq2, by linarith⟩⟩

  have hSeam_img_disj : ∀ y : Fin K₁.n → ℝ,
      ¬ (y ∈ E_box₁ '' Seam (-(3 / 4 : ℝ)) ∧ y ∈ E_box₁ '' Seam (3 / 4 : ℝ)) := by
    rintro y ⟨⟨qn, hqn, rfl⟩, ⟨qp, hqp, hEq⟩⟩
    have hqn1 : qn ∈ closedCube3 1 := hCube_sub_34_1 (hSeam_sub_34 _ (Or.inl rfl) hqn)
    have hqp1 : qp ∈ closedCube3 1 := hCube_sub_34_1 (hSeam_sub_34 _ (Or.inr rfl) hqp)
    have hqq : qn = qp := hE_inj hqn1 hqp1 hEq.symm
    have h1 : qn 1 = qp 1 := congrArg (fun p : R3 => p 1) hqq
    linarith [hqn.2.1, hqp.2.1]

  have hCar_ALR :
      ι_ref '' (surf2Carrier N tris_A_left ∩ surf2Carrier N tris_A_right) =
        E_box₁ '' Seam (-(3 / 4 : ℝ)) ∪ E_box₁ '' Seam (3 / 4 : ℝ) := by
    rw [hImg_inter_ref hSub_AL hSub_AR, hCar_AL, hCar_AR, ← Set.image_union, ← hALR_inter]
    refine Set.Subset.antisymm ?_ (Set.image_inter_subset _ _ _)
    rintro y ⟨⟨qL, hqL, rfl⟩, ⟨qR, hqR, hEq⟩⟩
    have hqq : qL = qR := hE_inj hqL.1 hqR.1 hEq.symm
    exact ⟨qL, ⟨hqL, hqq ▸ hqR⟩, rfl⟩

  let V_LR : Finset (Fin N) := surf2Verts N tris_A_left ∩ surf2Verts N tris_A_right
  let E_LR : Finset (Finset (Fin N)) := surf2Edges N tris_A_left ∩ surf2Edges N tris_A_right
  let V_of : ℝ → Finset (Fin N) :=
    fun σ => V_LR.filter (fun v => ι_ref (eVec v) ∈ E_box₁ '' Seam σ)
  let E_of : ℝ → Finset (Finset (Fin N)) :=
    fun σ => E_LR.filter (fun e => ι_ref '' simplexCarrier N e ⊆ E_box₁ '' Seam σ)

  have hDisjV_LR : Disjoint (V_of (-(3 / 4 : ℝ))) (V_of (3 / 4 : ℝ)) := by
    rw [Finset.disjoint_left]
    intro v hvn hvp
    exact hSeam_img_disj (ι_ref (eVec v))
      ⟨(Finset.mem_filter.mp hvn).2, (Finset.mem_filter.mp hvp).2⟩

  have hEqV_LR : V_LR = V_of (-(3 / 4 : ℝ)) ∪ V_of (3 / 4 : ℝ) := by
    ext v
    simp only [V_of, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hv
      have hv_car : eVec v ∈ surf2Carrier N tris_A_left ∩ surf2Carrier N tris_A_right := by
        rcases Finset.mem_inter.mp hv with ⟨hvL, hvR⟩
        exact ⟨(hVert_surf _ v).mp hvL, (hVert_surf _ v).mp hvR⟩
      have himg : ι_ref (eVec v) ∈ E_box₁ '' Seam (-(3 / 4 : ℝ)) ∪ E_box₁ '' Seam (3 / 4 : ℝ) :=
        hCar_ALR ▸ Set.mem_image_of_mem ι_ref hv_car
      rcases himg with hn | hp
      · exact Or.inl ⟨hv, hn⟩
      · exact Or.inr ⟨hv, hp⟩
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv

  have hEdge_Q : ∀ e ∈ E_LR,
      simplexCarrier N e ⊆ surf2Carrier N tris_A_left ∩ surf2Carrier N tris_A_right ∧
      ∃ Q_e : (Fin K'.n → ℝ) →ᵃ[ℝ] R3,
        (∀ w ∈ simplexCarrier N e, Q_e w ∈ closedCube3 (7 / 8) ∧ E_box₁ (Q_e w) = ι_ref w) ∧
        ((∀ w ∈ simplexCarrier N e, Q_e w 1 ≤ 0) ∨
         (∀ w ∈ simplexCarrier N e, 0 ≤ Q_e w 1)) := by
    intro e he
    rcases Finset.mem_inter.mp he with ⟨heL, heR⟩
    rcases (Finset.mem_filter.mp heL).2 with ⟨he_card, fL, hfL, he_fL⟩
    rcases (Finset.mem_filter.mp heR).2 with ⟨_, fR, hfR, he_fR⟩
    have hsub_car : simplexCarrier N e ⊆
        surf2Carrier N tris_A_left ∩ surf2Carrier N tris_A_right :=
      fun w hw => ⟨⟨fL, hfL, hSimp_mono he_fL hw⟩, ⟨fR, hfR, hSimp_mono he_fR hw⟩⟩
    have he_ne : e.Nonempty := Finset.card_pos.mp (by omega)
    rcases he_ne with ⟨a, ha⟩
    rcases (hCardTet_AL fL hfL).2 with ⟨t', ht', hfL_tet⟩
    have ha_simp : eVec a ∈ simplexCarrier N e := (hVert_simp e a).mp ha
    have ha_img : ι_ref (eVec a) ∈ E_box₁ '' Seam (-(3 / 4 : ℝ)) ∪ E_box₁ '' Seam (3 / 4 : ℝ) :=
      hCar_ALR ▸ Set.mem_image_of_mem ι_ref (hsub_car ha_simp)
    have ha_34 : ι_ref (eVec a) ∈ E_box₁ '' closedCube3 (3 / 4) := by
      rcases ha_img with h | h
      · exact Set.image_mono (hSeam_sub_34 _ (Or.inl rfl)) h
      · exact Set.image_mono (hSeam_sub_34 _ (Or.inr rfl)) h
    have hHit : (ι_ref '' zhSimplexCarrier K'.n e ∩ E_box₁ '' closedCube3 (3 / 4)).Nonempty :=
      ⟨ι_ref (eVec a), Set.mem_image_of_mem ι_ref ha_simp, ha_34⟩
    rcases hQ_box e ⟨a, ha⟩ ⟨t', ht', he_fL.trans hfL_tet⟩ hHit with
      ⟨Q_e, hQe_inv, hQe_planes, _, _⟩
    have hSign1 := hQe_planes 1 0 (by simp)
    exact ⟨hsub_car, Q_e, hQe_inv, hSign1⟩

  have hDisjE_LR : Disjoint (E_of (-(3 / 4 : ℝ))) (E_of (3 / 4 : ℝ)) := by
    rw [Finset.disjoint_left]
    intro e hen hep
    have he_card : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hen).1).1).2.1
    rcases Finset.card_pos.mp (by omega : 0 < e.card) with ⟨a, ha⟩
    have ha_mem : ι_ref (eVec a) ∈ ι_ref '' simplexCarrier N e :=
      Set.mem_image_of_mem ι_ref ((hVert_simp e a).mp ha)
    exact hSeam_img_disj (ι_ref (eVec a))
      ⟨(Finset.mem_filter.mp hen).2 ha_mem, (Finset.mem_filter.mp hep).2 ha_mem⟩

  have hEqE_LR : E_LR = E_of (-(3 / 4 : ℝ)) ∪ E_of (3 / 4 : ℝ) := by
    ext e
    simp only [E_of, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro he
      rcases hEdge_Q e he with ⟨hsub_car, Q_e, hQe_inv, hSign1⟩
      have hQw_seam : ∀ w ∈ simplexCarrier N e,
          Q_e w ∈ Seam (-(3 / 4 : ℝ)) ∪ Seam (3 / 4 : ℝ) := by
        intro w hw
        have hw_img : ι_ref w ∈ E_box₁ '' Seam (-(3 / 4 : ℝ)) ∪ E_box₁ '' Seam (3 / 4 : ℝ) :=
          hCar_ALR ▸ Set.mem_image_of_mem ι_ref (hsub_car hw)
        have hQw1 : Q_e w ∈ closedCube3 1 := hCube_sub_78_1 (hQe_inv w hw).1
        have hEQw : E_box₁ (Q_e w) = ι_ref w := (hQe_inv w hw).2
        rcases hw_img with ⟨q, hq, hEq⟩ | ⟨q, hq, hEq⟩
        · have hq1 : q ∈ closedCube3 1 := hCube_sub_34_1 (hSeam_sub_34 _ (Or.inl rfl) hq)
          have hqq : Q_e w = q := hE_inj hQw1 hq1 (hEQw.trans hEq.symm)
          exact Or.inl (hqq ▸ hq)
        · have hq1 : q ∈ closedCube3 1 := hCube_sub_34_1 (hSeam_sub_34 _ (Or.inr rfl) hq)
          have hqq : Q_e w = q := hE_inj hQw1 hq1 (hEQw.trans hEq.symm)
          exact Or.inr (hqq ▸ hq)
      rcases hSign1 with hle0 | hge0
      · left; refine ⟨he, ?_⟩
        rintro _ ⟨w, hw, rfl⟩
        rcases hQw_seam w hw with hsn | hsp
        · exact ⟨Q_e w, hsn, (hQe_inv w hw).2⟩
        · exfalso; linarith [hle0 w hw, hsp.2.1]
      · right; refine ⟨he, ?_⟩
        rintro _ ⟨w, hw, rfl⟩
        rcases hQw_seam w hw with hsn | hsp
        · exfalso; linarith [hge0 w hw, hsn.2.1]
        · exact ⟨Q_e w, hsp, (hQe_inv w hw).2⟩
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he

  
  have hCompact_simp : ∀ e : Finset (Fin N), IsCompact (simplexCarrier N e) := by
    intro e
    let CubeN : Set (Fin N → ℝ) := Set.univ.pi (fun _ : Fin N => Set.Icc (0 : ℝ) 1)
    have hCompCube : IsCompact CubeN := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hClosedSimp : IsClosed (simplexCarrier N e) := by
      have hEq : simplexCarrier N e =
          (⋂ i : Fin N, {w : Fin N → ℝ | 0 ≤ w i}) ∩
          {w : Fin N → ℝ | ∑ i : Fin N, w i = 1} ∩
          (⋂ i : Fin N, {w : Fin N → ℝ | i ∉ e → w i = 0}) := by
        ext w
        simp only [simplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
      rw [hEq]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
          continuous_const)).inter (isClosed_iInter fun i => ?_)
      by_cases hi : i ∈ e
      · have hUniv : {w : Fin N → ℝ | i ∉ e → w i = 0} = Set.univ := by
          ext w; simp [hi]
        rw [hUniv]; exact isClosed_univ
      · have hZero : {w : Fin N → ℝ | i ∉ e → w i = 0} = {w : Fin N → ℝ | w i = 0} := by
          ext w; simp [hi]
        rw [hZero]; exact isClosed_eq (continuous_apply i) continuous_const
    refine IsCompact.of_isClosed_subset hCompCube hClosedSimp ?_
    intro w ⟨hw_nn, hw_sum, _⟩ i _
    exact ⟨hw_nn i, hw_sum ▸ Finset.single_le_sum (fun j _ => hw_nn j) (Finset.mem_univ i)⟩

  have hCont_ref : Continuous ι_ref := ι_ref.continuous_of_finiteDimensional

  have hAffSeg : ∀ (Q : (Fin K'.n → ℝ) →ᵃ[ℝ] R3) (p₀ p₁ : Fin K'.n → ℝ) (t : ℝ),
      Q ((1 - t) • p₀ + t • p₁) = (1 - t) • Q p₀ + t • Q p₁ := by
    intro Q p₀ p₁ t
    have h1 : (1 - t) • p₀ + t • p₁ = AffineMap.lineMap p₀ p₁ t := by
      rw [AffineMap.lineMap_apply_module]
    rw [h1, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]

  
  have hSingleSeamCard : ∀ σ : ℝ, (σ = -(3 / 4 : ℝ) ∨ σ = (3 / 4 : ℝ)) →
      (V_of σ).card = (E_of σ).card + 1 := by
    intro σ hσ
    let mkPt : ℝ → R3 := fun x => BraidClosure.mkR3 0 σ x
    let γ : ℝ → (Fin K₁.n → ℝ) := fun x => E_box₁ (mkPt x)
    have hmkPt_seam : ∀ x ∈ Set.Icc (-(3 / 4 : ℝ)) (3 / 4), mkPt x ∈ Seam σ :=
      fun x hx => ⟨hmk0 0 σ x, hmk1 0 σ x, (hmk2 0 σ x).symm ▸ abs_le.mpr hx⟩
    have hSeam_eq_mkPt : ∀ q ∈ Seam σ, q = mkPt (q 2) := by
      intro q ⟨hq0, hq1, _⟩
      ext i
      fin_cases i
      · change q 0 = (mkPt (q 2)) 0; rw [hq0, hmk0]
      · change q 1 = (mkPt (q 2)) 1; rw [hq1, hmk1]
      · change q 2 = (mkPt (q 2)) 2; rw [hmk2]
    have hCont_mkPt : Continuous mkPt := by
      unfold mkPt BraidClosure.mkR3
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp [continuous_const, continuous_id']
    have hMaps_mkPt : Set.MapsTo mkPt (Set.Icc (-(3 / 4 : ℝ)) (3 / 4)) (closedCube3 1) :=
      fun x hx => hCube_sub_34_1 (hSeam_sub_34 σ hσ (hmkPt_seam x hx))
    have hCont_γ : ContinuousOn γ (Set.Icc (-(3 / 4 : ℝ)) (3 / 4)) :=
      hE_cont.comp hCont_mkPt.continuousOn hMaps_mkPt
    have hInj_γ : Set.InjOn γ (Set.Icc (-(3 / 4 : ℝ)) (3 / 4)) := by
      intro x₁ hx₁ x₂ hx₂ hEq
      have hmEq : mkPt x₁ = mkPt x₂ := hE_inj (hMaps_mkPt hx₁) (hMaps_mkPt hx₂) hEq
      have h2 := congrArg (fun p : R3 => p 2) hmEq
      simpa only [mkPt, hmk2] using h2

    let C_seam : Set (Fin K₁.n → ℝ) := ⋃ e ∈ E_of σ, ι_ref '' simplexCarrier N e

    
    have hDichot : ∀ x ∈ Set.Icc (-(3 / 4 : ℝ)) (3 / 4),
        γ x ∈ C_seam ∨ γ x ∈ ((V_of σ).image (fun u => ι_ref (eVec u)) : Set (Fin K₁.n → ℝ)) := by
      intro x hx
      have hγ_mem : γ x ∈ E_box₁ '' Seam σ := ⟨mkPt x, hmkPt_seam x hx, rfl⟩
      have hγ_union : γ x ∈ E_box₁ '' Seam (-(3 / 4 : ℝ)) ∪ E_box₁ '' Seam (3 / 4 : ℝ) := by
        rcases hσ with rfl | rfl
        · exact Or.inl hγ_mem
        · exact Or.inr hγ_mem
      rw [← hCar_ALR] at hγ_union
      rcases hγ_union with ⟨w, ⟨⟨fL, hfL, hwL⟩, ⟨fR, hfR, hwR⟩⟩, hw_eq⟩
      let S_w : Finset (Fin N) := Finset.univ.filter (fun i => 0 < w i)
      have hw_Sw : w ∈ simplexCarrier N S_w := by
        refine ⟨hwL.1, hwL.2.1, ?_⟩
        intro i hi
        simp only [S_w, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        exact le_antisymm hi (hwL.1 i)
      have hSw_fL : S_w ⊆ fL := by
        intro i hi
        have hpos : 0 < w i := (Finset.mem_filter.mp hi).2
        by_contra hnot
        linarith [hwL.2.2 i hnot]
      have hSw_fR : S_w ⊆ fR := by
        intro i hi
        have hpos : 0 < w i := (Finset.mem_filter.mp hi).2
        by_contra hnot
        linarith [hwR.2.2 i hnot]
      have hSw_ne : S_w.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hall0 : ∀ i : Fin N, w i = 0 := fun i => hw_Sw.2.2 i (hempty ▸ Finset.notMem_empty i)
        have hsum0 : ∑ i : Fin N, w i = 0 := Finset.sum_eq_zero (fun i _ => hall0 i)
        linarith [hwL.2.1]
      have hfLR_ne : fL ≠ fR := fun hEq =>
        Finset.disjoint_left.mp hDisj_LR (List.mem_toFinset.mpr hfL)
          (hEq ▸ List.mem_toFinset.mpr hfR)
      have hInter_le2 : (fL ∩ fR).card ≤ 2 := by
        have hcL : fL.card = 3 := (hCardTet_AL fL hfL).1
        have hcR : fR.card = 3 := (hCardTet_AR fR hfR).1
        have hle3 : (fL ∩ fR).card ≤ 3 := hcL ▸ Finset.card_le_card Finset.inter_subset_left
        by_contra hgt2
        have heq3 : (fL ∩ fR).card = 3 := by omega
        have heqL : fL ∩ fR = fL :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have heqR : fL ∩ fR = fR :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact hfLR_ne (heqL.symm.trans heqR)
      have hSw_le2 : S_w.card ≤ 2 :=
        le_trans (Finset.card_le_card (Finset.subset_inter hSw_fL hSw_fR)) hInter_le2
      have hSw_ge1 : 1 ≤ S_w.card := Finset.card_pos.mpr hSw_ne
      rcases (by omega : S_w.card = 1 ∨ S_w.card = 2) with hc1 | hc2
      · right
        rcases Finset.card_eq_one.mp hc1 with ⟨v, hSw_eq⟩
        have hv_Sw : v ∈ S_w := hSw_eq ▸ Finset.mem_singleton_self v
        have hv_LR : v ∈ V_LR := by
          refine Finset.mem_inter.mpr ⟨?_, ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, fL, hfL, hSw_fL hv_Sw⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, fR, hfR, hSw_fR hv_Sw⟩
        have hw_eVec : w = eVec v := by
          have hother : ∀ i : Fin N, i ≠ v → w i = 0 := fun i hiv =>
            hw_Sw.2.2 i (by rw [hSw_eq, Finset.mem_singleton]; exact hiv)
          have hwv1 : w v = 1 := by
            have hsum : ∑ i : Fin N, w i = w v :=
              Finset.sum_eq_single v (fun b _ hbv => hother b hbv)
                (fun hv_abs => absurd (Finset.mem_univ v) hv_abs)
            linarith [hwL.2.1]
          ext i
          dsimp only [eVec]
          by_cases hiv : i = v
          · subst hiv; simp [hwv1]
          · simp [Pi.single_eq_of_ne hiv, hother i hiv]
        rw [hw_eVec] at hw_eq
        have hv_Vσ : v ∈ V_of σ :=
          Finset.mem_filter.mpr ⟨hv_LR, hw_eq.symm ▸ hγ_mem⟩
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v, hv_Vσ, hw_eq⟩)
      · left
        have hSw_ELR : S_w ∈ E_LR := by
          refine Finset.mem_inter.mpr ⟨?_, ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2, fL, hfL, hSw_fL⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2, fR, hfR, hSw_fR⟩
        have hSw_Eσ : S_w ∈ E_of σ := by
          have hunion := hEqE_LR ▸ hSw_ELR
          rcases hσ with rfl | rfl
          · rcases Finset.mem_union.mp hunion with hn | hp
            · exact hn
            · exfalso
              have hp_mem : γ x ∈ E_box₁ '' Seam (3 / 4 : ℝ) :=
                (Finset.mem_filter.mp hp).2 (hw_eq ▸ Set.mem_image_of_mem ι_ref hw_Sw)
              exact hSeam_img_disj (γ x) ⟨hγ_mem, hp_mem⟩
          · rcases Finset.mem_union.mp hunion with hn | hp
            · exfalso
              have hn_mem : γ x ∈ E_box₁ '' Seam (-(3 / 4 : ℝ)) :=
                (Finset.mem_filter.mp hn).2 (hw_eq ▸ Set.mem_image_of_mem ι_ref hw_Sw)
              exact hSeam_img_disj (γ x) ⟨hn_mem, hγ_mem⟩
            · exact hp
        exact Set.mem_biUnion hSw_Eσ ⟨w, hw_Sw, hw_eq⟩

    
    have hClosed_Cseam : IsClosed C_seam :=
      isClosed_biUnion_finset (fun e _ => ((hCompact_simp e).image hCont_ref).isClosed)

    have hCover_all : ∀ x ∈ Set.Icc (-(3 / 4 : ℝ)) (3 / 4), γ x ∈ C_seam := by
      intro x₀ hx₀
      by_contra hx₀_not
      rcases Metric.isOpen_iff.mp hClosed_Cseam.isOpen_compl (γ x₀) hx₀_not with ⟨ε, hε, hBall⟩
      rcases Metric.continuousOn_iff.mp hCont_γ x₀ hx₀ ε hε with ⟨δ, hδ, hCont_at⟩
      let r : ℝ := min (δ / 2) (3 / 4)
      have hr_pos : 0 < r := lt_min (by linarith) (by norm_num)
      have hr_δ : r ≤ δ / 2 := min_le_left _ _
      have hr_34 : r ≤ 3 / 4 := min_le_right _ _
      let M : ℕ := (V_of σ).card + 1
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      let pts : Fin M → ℝ := fun k =>
        if x₀ ≤ 0 then x₀ + (((k.val + 1 : ℕ) : ℝ) / (M : ℝ)) * r
        else x₀ - (((k.val + 1 : ℕ) : ℝ) / (M : ℝ)) * r
      have hpts_in : ∀ k : Fin M,
          pts k ∈ Set.Icc (-(3 / 4 : ℝ)) (3 / 4) ∧ dist (pts k) x₀ < δ := by
        intro k
        have hk1_pos : (0 : ℝ) < ((k.val + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hk1_le : ((k.val + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : k.val + 1 ≤ M)
        have hfrac_pos : 0 < ((k.val + 1 : ℕ) : ℝ) / (M : ℝ) := div_pos hk1_pos hM_pos
        have hfrac_le1 : ((k.val + 1 : ℕ) : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr hk1_le
        let step_k : ℝ := (((k.val + 1 : ℕ) : ℝ) / (M : ℝ)) * r
        have hstep_pos : 0 < step_k := mul_pos hfrac_pos hr_pos
        have hstep_le : step_k ≤ r := by
          calc step_k ≤ 1 * r := mul_le_mul_of_nonneg_right hfrac_le1 (le_of_lt hr_pos)
            _ = r := one_mul r
        dsimp only [pts]
        by_cases hx0_le : x₀ ≤ 0
        · simp only [hx0_le, ↓reduceIte]
          refine ⟨⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩, ?_⟩
          rw [Real.dist_eq, show x₀ + step_k - x₀ = step_k by ring, abs_of_pos hstep_pos]
          linarith
        · simp only [hx0_le, ↓reduceIte]
          refine ⟨⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩, ?_⟩
          rw [Real.dist_eq, show x₀ - step_k - x₀ = -step_k by ring, abs_neg, abs_of_pos hstep_pos]
          linarith
      have hpts_in_Vimg : ∀ k : Fin M,
          γ (pts k) ∈ (V_of σ).image (fun u => ι_ref (eVec u)) := by
        intro k
        rcases hpts_in k with ⟨hk_Icc, hk_dist⟩
        have hnot_C : γ (pts k) ∉ C_seam :=
          hBall (Metric.mem_ball.mpr (hCont_at (pts k) hk_Icc hk_dist))
        rcases hDichot (pts k) hk_Icc with hC | hV
        · exact absurd hC hnot_C
        · exact Finset.mem_coe.mp hV
      have hγpts_inj : Function.Injective (fun k : Fin M => γ (pts k)) := by
        intro k₁ k₂ hEq
        have hpEq : pts k₁ = pts k₂ := hInj_γ (hpts_in k₁).1 (hpts_in k₂).1 hEq
        have hstep_eq : (((k₁.val + 1 : ℕ) : ℝ) / (M : ℝ)) * r =
            (((k₂.val + 1 : ℕ) : ℝ) / (M : ℝ)) * r := by
          dsimp only [pts] at hpEq
          split_ifs at hpEq <;> linarith
        have hrM_ne : r / (M : ℝ) ≠ 0 := ne_of_gt (div_pos hr_pos hM_pos)
        have hdiff0 : (((k₁.val + 1 : ℕ) : ℝ) - ((k₂.val + 1 : ℕ) : ℝ)) * (r / (M : ℝ)) = 0 := by
          calc (((k₁.val + 1 : ℕ) : ℝ) - ((k₂.val + 1 : ℕ) : ℝ)) * (r / (M : ℝ))
              = (((k₁.val + 1 : ℕ) : ℝ) / (M : ℝ)) * r -
                (((k₂.val + 1 : ℕ) : ℝ) / (M : ℝ)) * r := by ring
            _ = 0 := by rw [hstep_eq, sub_self]
        have hcast_eq : ((k₁.val + 1 : ℕ) : ℝ) = ((k₂.val + 1 : ℕ) : ℝ) := by
          rcases mul_eq_zero.mp hdiff0 with hd | hrM
          · linarith
          · exact absurd hrM hrM_ne
        have hnat_eq : k₁.val + 1 = k₂.val + 1 := by exact_mod_cast hcast_eq
        exact Fin.ext (by omega)
      have hsub_fin : Finset.univ.image (fun k : Fin M => γ (pts k)) ⊆
          (V_of σ).image (fun u => ι_ref (eVec u)) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
        exact hpts_in_Vimg k
      have hcard1 : (Finset.univ.image (fun k : Fin M => γ (pts k))).card = M := by
        rw [Finset.card_image_of_injective _ hγpts_inj, Finset.card_fin]
      have hcard2 : (Finset.univ.image (fun k : Fin M => γ (pts k))).card ≤ (V_of σ).card :=
        le_trans (Finset.card_le_card hsub_fin) Finset.card_image_le
      omega

    
    let z_σ : Fin N → ℝ := fun v =>
      if hv : v ∈ V_of σ then (Classical.choose (Finset.mem_filter.mp hv).2) 2 else 0

    have hz_spec : ∀ v (hv : v ∈ V_of σ),
        (-(3 / 4 : ℝ) ≤ z_σ v ∧ z_σ v ≤ 3 / 4) ∧ γ (z_σ v) = ι_ref (eVec v) := by
      intro v hv
      let q_v := Classical.choose (Finset.mem_filter.mp hv).2
      have hq_v : q_v ∈ Seam σ ∧ E_box₁ q_v = ι_ref (eVec v) :=
        Classical.choose_spec (Finset.mem_filter.mp hv).2
      have hzv_eq : z_σ v = q_v 2 := by simp only [z_σ, q_v, hv, ↓reduceDIte]
      have hzbnd : -(3 / 4 : ℝ) ≤ z_σ v ∧ z_σ v ≤ 3 / 4 := by
        rw [hzv_eq]; exact abs_le.mp hq_v.1.2.2
      have hγ_eq : γ (z_σ v) = ι_ref (eVec v) := by
        dsimp only [γ]
        rw [hzv_eq, ← hSeam_eq_mkPt q_v hq_v.1, hq_v.2]
      exact ⟨hzbnd, hγ_eq⟩

    have hChain_bnd : ∀ v ∈ V_of σ, -(3 / 4 : ℝ) ≤ z_σ v ∧ z_σ v ≤ 3 / 4 :=
      fun v hv => (hz_spec v hv).1

    have hChain_inj : Set.InjOn z_σ (V_of σ : Set (Fin N)) := by
      intro u hu v hv hzEq
      have hu_V : u ∈ V_of σ := hu
      have hv_V : v ∈ V_of σ := hv
      have hι_eq : ι_ref (eVec u) = ι_ref (eVec v) := by
        rw [← (hz_spec u hu_V).2, ← (hz_spec v hv_V).2, hzEq]
      have hu_car : eVec u ∈ K'.carrier :=
        hSub_AL ((hVert_surf _ u).mp (Finset.mem_inter.mp (Finset.mem_filter.mp hu_V).1).1)
      have hv_car : eVec v ∈ K'.carrier :=
        hSub_AL ((hVert_surf _ v).mp (Finset.mem_inter.mp (Finset.mem_filter.mp hv_V).1).1)
      have he_eq : eVec u = eVec v := hInj_ref hu_car hv_car hι_eq
      by_contra huv
      have h1 : eVec u u = eVec v u := congrArg (fun f => f u) he_eq
      simp only [eVec, Pi.single_eq_same, Pi.single_eq_of_ne huv] at h1
      norm_num at h1

    have hChain_edge : ∀ e ∈ E_of σ, e.card = 2 ∧ e ⊆ V_of σ := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨he_LR, he_seam⟩
      rcases Finset.mem_inter.mp he_LR with ⟨heL, heR⟩
      rcases (Finset.mem_filter.mp heL).2 with ⟨he_card, fL, hfL, he_fL⟩
      rcases (Finset.mem_filter.mp heR).2 with ⟨_, fR, hfR, he_fR⟩
      refine ⟨he_card, ?_⟩
      intro u hu
      have hu_LR : u ∈ V_LR := Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, fL, hfL, he_fL hu⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ u, fR, hfR, he_fR hu⟩⟩
      have hu_seam : ι_ref (eVec u) ∈ E_box₁ '' Seam σ :=
        he_seam (Set.mem_image_of_mem ι_ref ((hVert_simp e u).mp hu))
      exact Finset.mem_filter.mpr ⟨hu_LR, hu_seam⟩

    
    have hEdge_line : ∀ e ∈ E_of σ, ∀ u ∈ e, ∀ v ∈ e, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ι_ref ((1 - t) • eVec u + t • eVec v) = γ ((1 - t) * z_σ u + t * z_σ v) := by
      intro e he u hu v hv t ht
      have he_LR : e ∈ E_LR := (Finset.mem_filter.mp he).1
      rcases hEdge_Q e he_LR with ⟨_, Q_e, hQe_inv, _⟩
      have hu_V : u ∈ V_of σ := (hChain_edge e he).2 hu
      have hv_V : v ∈ V_of σ := (hChain_edge e he).2 hv
      have hu_simp : eVec u ∈ simplexCarrier N e := (hVert_simp e u).mp hu
      have hv_simp : eVec v ∈ simplexCarrier N e := (hVert_simp e v).mp hv
      have hpt_simp : (1 - t) • eVec u + t • eVec v ∈ simplexCarrier N e :=
        hSeg_simp e u v t hu hv ht.1 ht.2
      have hQu : Q_e (eVec u) = mkPt (z_σ u) := by
        refine hE_inj (hCube_sub_78_1 (hQe_inv _ hu_simp).1)
          (hMaps_mkPt (hChain_bnd u hu_V)) ?_
        rw [(hQe_inv _ hu_simp).2, ← (hz_spec u hu_V).2]
      have hQv : Q_e (eVec v) = mkPt (z_σ v) := by
        refine hE_inj (hCube_sub_78_1 (hQe_inv _ hv_simp).1)
          (hMaps_mkPt (hChain_bnd v hv_V)) ?_
        rw [(hQe_inv _ hv_simp).2, ← (hz_spec v hv_V).2]
      have hQpt : Q_e ((1 - t) • eVec u + t • eVec v) = mkPt ((1 - t) * z_σ u + t * z_σ v) := by
        rw [hAffSeg Q_e (eVec u) (eVec v) t, hQu, hQv]
        ext i
        fin_cases i
        · change ((1 - t) • mkPt (z_σ u) + t • mkPt (z_σ v)) 0 = (mkPt ((1 - t) * z_σ u + t * z_σ v)) 0
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt, hmk0]; ring
        · change ((1 - t) • mkPt (z_σ u) + t • mkPt (z_σ v)) 1 = (mkPt ((1 - t) * z_σ u + t * z_σ v)) 1
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt, hmk1]; ring
        · change ((1 - t) • mkPt (z_σ u) + t • mkPt (z_σ v)) 2 = (mkPt ((1 - t) * z_σ u + t * z_σ v)) 2
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt, hmk2]
      rw [← (hQe_inv _ hpt_simp).2, hQpt]

    have hChain_cov : ∀ x ∈ Set.Icc (-(3 / 4 : ℝ)) (3 / 4),
        ∃ e ∈ E_of σ, ∃ u ∈ e, ∃ v ∈ e, z_σ u ≤ x ∧ x ≤ z_σ v := by
      intro x hx
      have hx_cov := hCover_all x hx
      simp only [C_seam, Set.mem_iUnion, exists_prop] at hx_cov
      rcases hx_cov with ⟨e, he, w, hw_e, hw_eq⟩
      rcases Finset.card_eq_two.mp (hChain_edge e he).1 with ⟨a, b, hab, rfl⟩
      have ha_V : a ∈ V_of σ := (hChain_edge _ he).2 (by simp)
      have hb_V : b ∈ V_of σ := (hChain_edge _ he).2 (by simp)
      have hsum_ab : w a + w b = 1 := by
        have hsub : ({a, b} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
        have hs1 : ∑ i ∈ ({a, b} : Finset (Fin N)), w i = ∑ i : Fin N, w i :=
          Finset.sum_subset hsub (fun i _ hi => hw_e.2.2 i hi)
        rw [Finset.sum_pair hab, hw_e.2.1] at hs1
        exact hs1
      have hwb_Icc : w b ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨hw_e.1 b, by linarith [hw_e.1 a]⟩
      have hw_comb : w = (1 - w b) • eVec a + (w b) • eVec b := by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eVec]
        by_cases hia : i = a
        · subst hia; simp [Pi.single_eq_same, Pi.single_eq_of_ne hab]; linarith
        · by_cases hib : i = b
          · subst hib; simp [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hab)]
          · have hi_not : i ∉ ({a, b} : Finset (Fin N)) := by simp [hia, hib]
            simp [Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib, hw_e.2.2 i hi_not]
      have hγ_comb : γ ((1 - w b) * z_σ a + w b * z_σ b) = γ x := by
        rw [← hEdge_line {a, b} he a (by simp) b (by simp) (w b) hwb_Icc, ← hw_comb, hw_eq]
      have hcomb_Icc : (1 - w b) * z_σ a + w b * z_σ b ∈ Set.Icc (-(3 / 4 : ℝ)) (3 / 4) := by
        have hza := hChain_bnd a ha_V
        have hzb := hChain_bnd b hb_V
        have h1wb : 0 ≤ 1 - w b := by linarith [hwb_Icc.2]
        exact ⟨by nlinarith [hwb_Icc.1], by nlinarith [hwb_Icc.1]⟩
      have hx_eq : x = (1 - w b) * z_σ a + w b * z_σ b :=
        (hInj_γ hcomb_Icc hx hγ_comb).symm
      have h1wb : 0 ≤ 1 - w b := by linarith [hwb_Icc.2]
      rcases le_total (z_σ a) (z_σ b) with hab_le | hba_le
      · refine ⟨{a, b}, he, a, by simp, b, by simp, ?_, ?_⟩ <;> rw [hx_eq] <;> nlinarith [hwb_Icc.1]
      · refine ⟨{a, b}, he, b, by simp, a, by simp, ?_, ?_⟩ <;> rw [hx_eq] <;> nlinarith [hwb_Icc.1]

    have hChain_noInt : ∀ e ∈ E_of σ, ∀ u ∈ e, ∀ v ∈ e, ∀ w ∈ V_of σ,
        ¬ (z_σ u < z_σ w ∧ z_σ w < z_σ v) := by
      rintro e he u hu v hv w hw ⟨hzu_lt, hzv_gt⟩
      have huv : u ≠ v := fun h => by rw [h] at hzu_lt; linarith
      have hden_pos : 0 < z_σ v - z_σ u := by linarith
      have hden_ne : z_σ v - z_σ u ≠ 0 := ne_of_gt hden_pos
      let t : ℝ := (z_σ w - z_σ u) / (z_σ v - z_σ u)
      have ht0 : 0 < t := div_pos (by linarith) hden_pos
      have ht1 : t < 1 := (div_lt_one hden_pos).mpr (by linarith)
      have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht0, le_of_lt ht1⟩
      have hlin_z : (1 - t) * z_σ u + t * z_σ v = z_σ w := by
        calc (1 - t) * z_σ u + t * z_σ v
            = z_σ u + t * (z_σ v - z_σ u) := by ring
          _ = z_σ u + (z_σ w - z_σ u) := by rw [div_mul_cancel₀ _ hden_ne]
          _ = z_σ w := by ring
      let p_t : Fin N → ℝ := (1 - t) • eVec u + t • eVec v
      have hι_eq : ι_ref p_t = ι_ref (eVec w) := by
        dsimp only [p_t]
        rw [hEdge_line e he u hu v hv t ht_Icc, hlin_z, (hz_spec w hw).2]
      have hpt_car : p_t ∈ K'.carrier := by
        have he_LR : e ∈ E_LR := (Finset.mem_filter.mp he).1
        have hp_simp : p_t ∈ simplexCarrier N e := hSeg_simp e u v t hu hv ht_Icc.1 ht_Icc.2
        exact hSub_AL (((hEdge_Q e he_LR).1 hp_simp).1)
      have hw_car : eVec w ∈ K'.carrier :=
        hSub_AL ((hVert_surf _ w).mp (Finset.mem_inter.mp (Finset.mem_filter.mp hw).1).1)
      have hpt_eq : p_t = eVec w := hInj_ref hpt_car hw_car hι_eq
      have hv_eval : p_t v = eVec w v := congrArg (fun f => f v) hpt_eq
      have hpt_v : p_t v = t := by
        simp only [p_t, eVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same, Pi.single_eq_of_ne huv.symm]
        ring
      rw [hpt_v] at hv_eval
      by_cases hvw : v = w
      · subst hvw
        simp only [eVec, Pi.single_eq_same] at hv_eval
        linarith
      · simp only [eVec, Pi.single_eq_of_ne hvw] at hv_eval
        linarith

    exact hIntervalCard (V_of σ) (E_of σ) z_σ (-(3 / 4 : ℝ)) (3 / 4) (by norm_num)
      hChain_bnd hChain_inj hChain_edge hChain_cov hChain_noInt

  have hCardNeg : (V_of (-(3 / 4 : ℝ))).card = (E_of (-(3 / 4 : ℝ))).card + 1 :=
    hSingleSeamCard (-(3 / 4 : ℝ)) (Or.inl rfl)
  have hCardPos : (V_of (3 / 4 : ℝ)).card = (E_of (3 / 4 : ℝ)).card + 1 :=
    hSingleSeamCard (3 / 4 : ℝ) (Or.inr rfl)

  have hSeam_LR :
      ((surf2Verts N tris_A_left ∩ surf2Verts N tris_A_right).card : ℤ) =
        ((surf2Edges N tris_A_left ∩ surf2Edges N tris_A_right).card : ℤ) + 2 := by
    change (V_LR.card : ℤ) = (E_LR.card : ℤ) + 2
    have hV_sum : V_LR.card = (V_of (-(3 / 4 : ℝ))).card + (V_of (3 / 4 : ℝ)).card := by
      rw [hEqV_LR, Finset.card_union_of_disjoint hDisjV_LR]
    have hE_sum : E_LR.card = (E_of (-(3 / 4 : ℝ))).card + (E_of (3 / 4 : ℝ)).card := by
      rw [hEqE_LR, Finset.card_union_of_disjoint hDisjE_LR]
    omega

  exact ⟨hDisjV_D, hDisjE_D, hSeam_LR, hRimV_eq, hRimE_eq⟩

