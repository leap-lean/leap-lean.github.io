import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part054

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem pecs_cbvh_nodup_master_link_and_pos3 : ∀ {N_tot E : ℕ}
      (K_f N_raw N_pos : ZHCombMan3) (u_f : Fin K_f.n → ℝ) (c_b : ℝ)
      (π_raw : (Fin N_raw.n → ℝ) →ₗ[ℝ] (Fin K_f.n → ℝ))
      (π_pos : (Fin N_pos.n → ℝ) →ₗ[ℝ] (Fin N_raw.n → ℝ))
      (cutList : List (Fin K_f.n × Fin K_f.n))
      (hLen : cutList.length = E)
      (secTris : List ((Fin E × Fin E × Fin E) × Bool))
      (inGuard : Fin E → Fin N_tot)
      (inNpos : Fin N_pos.n → Fin N_tot)
      (isInner : Bool)
      (B_comp : Set (Fin N_raw.n → ℝ)),
      IsFC1CombMan3 N_pos →
      PFGSPosBdrySubdivSpec N_raw N_pos π_pos →
      PFGSFCollarData K_f N_raw N_pos u_f c_b π_raw π_pos
        cutList hLen secTris inGuard inNpos isInner B_comp →
      (((pfgsOrientedBdryFaces N_pos).map pbtcTriFinset).Nodup ∧
       ∀ F : Finset (Fin N_pos.n),
         N_pos.isBdryFace F ↔
           ∃ f' ∈ pfgsOrientedBdryFaces N_pos, pbtcTriFinset f' = F) →
      (∀ (F_r : Finset (Fin N_raw.n)) (r_p r_q : Fin N_raw.n),
        N_raw.isBdryFace F_r →
        r_p ∈ F_r →
        r_q ∈ F_r →
        r_p ≠ r_q →
        let ev := pfgsEdgeChain N_raw N_pos π_pos r_p r_q
        2 ≤ ev.length ∧
        ev.Nodup ∧
        (∀ h0 : 0 < ev.length, π_pos (Pi.single (ev[0]'h0) 1) = Pi.single r_p 1) ∧
        (∀ k : ℕ, ∀ hk : k + 1 < ev.length,
          (π_pos (Pi.single (ev[k]'(Nat.lt_of_succ_lt hk)) 1)) r_q <
            (π_pos (Pi.single (ev[k + 1]'hk) 1)) r_q)) →
      let T_G := @pfgsCollarTets N_tot E K_f N_raw N_pos u_f c_b π_raw π_pos
        cutList hLen secTris inGuard inNpos isInner
      ∀ u : Fin N_pos.n,
        (∃ f_N : Finset (Fin N_pos.n), N_pos.isBdryFace f_N ∧ u ∈ f_N) →
        π_pos (Pi.single u 1) ∈ B_comp →
        let lk_N := (N_pos.tets.filter (fun t => decide (u ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {u})
        let C_u := surf2BdryEdges N_pos.n lk_N
        let V_Cu := Finset.univ.filter (fun x : Fin N_pos.n => ∃ e_c ∈ C_u, x ∈ e_c)
        (C_u.Nonempty ∧
         (∀ e_c : Finset (Fin N_pos.n),
           e_c ∈ C_u ↔ (e_c.card = 2 ∧ u ∉ e_c ∧ N_pos.isBdryFace (insert u e_c))) ∧
         (∀ x ∈ V_Cu, ∀ y ∈ V_Cu,
           Relation.ReflTransGen (fun a b => ∃ e_c ∈ C_u, a ∈ e_c ∧ b ∈ e_c) x y) ∧
         (∀ x ∈ V_Cu, (C_u.filter (fun e_c => x ∈ e_c)).card = 2)) →
        let D₂ := (T_G.filter (fun t => decide (inNpos u ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {inNpos u})
        let C_ι : Finset (Finset (Fin N_tot)) := C_u.image (Finset.image inNpos)
        let V_C : Finset (Fin N_tot) :=
          Finset.univ.filter (fun v : Fin N_tot => ∃ s ∈ C_ι, v ∈ s)
        D₂.Nodup ∧
        C_ι.Nonempty ∧
        (∀ s ∈ C_ι, s.card = 2) ∧
        (∀ x ∈ V_C, ∀ y ∈ V_C,
          Relation.ReflTransGen (fun a b => ∃ s ∈ C_ι, a ∈ s ∧ b ∈ s) x y) ∧
        (∀ v ∈ V_C, (C_ι.filter (fun s => v ∈ s)).card = 2) ∧
        (∀ a : Fin E, inGuard a ∉ V_C) ∧
        ∃ (r_of : Fin E → Fin N_raw.n)
          (u_of : Fin N_raw.n → Fin N_pos.n)
          (S_E : Finset (Fin E))
          (tp_of : Finset (Fin N_pos.n) → (Fin E × Fin E × Fin E) × Bool),
          1 ≤ S_E.card ∧
          S_E.card ≤ 3 ∧
          Function.Injective r_of ∧
          (∀ (r : Fin N_raw.n) (x : Fin N_pos.n),
            π_pos (Pi.single x 1) = Pi.single r 1 ↔ x = u_of r) ∧
          π_pos (Pi.single u 1) ∈ zhSimplexCarrier N_raw.n (S_E.image r_of) ∧
          (∀ r ∈ S_E.image r_of, 0 < (π_pos (Pi.single u 1)) r) ∧
          (∀ tp ∈ secTris,
            N_raw.isBdryFace ({r_of tp.1.1, r_of tp.1.2.1, r_of tp.1.2.2} :
              Finset (Fin N_raw.n))) ∧
          (∀ e_c ∈ C_u,
            tp_of e_c ∈ secTris ∧
            S_E ⊆ ({(tp_of e_c).1.1, (tp_of e_c).1.2.1, (tp_of e_c).1.2.2} : Finset (Fin E)) ∧
            ∀ x ∈ insert u e_c,
              π_pos (Pi.single x 1) ∈
                zhSimplexCarrier N_raw.n
                  ({r_of (tp_of e_c).1.1, r_of (tp_of e_c).1.2.1, r_of (tp_of e_c).1.2.2} :
                    Finset (Fin N_raw.n))) ∧
          (∀ tp ∈ secTris, ∀ e_c ∈ C_u,
            (∃ f' ∈ pfgsOrientedBdryFaces N_pos,
              (∀ x ∈ [f'.1, f'.2.1, f'.2.2],
                π_pos (Pi.single x 1) ∈
                  zhSimplexCarrier N_raw.n {r_of tp.1.1, r_of tp.1.2.1, r_of tp.1.2.2}) ∧
              pbtcTriFinset f' = insert u e_c) ↔
            tp_of e_c = tp) ∧
          (∀ f : Finset (Fin N_tot),
            f ∈ D₂ ↔
              (∃ e_c ∈ C_u, f = insert (inGuard (tp_of e_c).1.1) (e_c.image inNpos)) ∨
              (∃ tp ∈ secTris,
                let ev := pfgsEdgeChain N_raw N_pos π_pos (r_of tp.1.2.1) (r_of tp.1.2.2)
                ∃ k : ℕ, ∃ hk : k + 1 < ev.length,
                  (u = ev[k]'(Nat.lt_of_succ_lt hk) ∧
                    f = {inGuard tp.1.1, inGuard tp.1.2.1, inNpos (ev[k + 1]'hk)}) ∨
                  (u = ev[k + 1]'hk ∧
                    f = {inGuard tp.1.1, inGuard tp.1.2.1,
                      inNpos (ev[k]'(Nat.lt_of_succ_lt hk))})) ∨
              (∃ tp ∈ secTris,
                u = u_of (r_of tp.1.2.2) ∧
                f = {inGuard tp.1.1, inGuard tp.1.2.1, inGuard tp.1.2.2})) ∧
          (S_E.card = 3 →
            ∃ e₀ : Fin E,
              ∀ f : Finset (Fin N_tot), f ∈ D₂ ↔ ∃ s ∈ C_ι, f = insert (inGuard e₀) s) :=
by
  intro N_tot E K_f N_raw N_pos u_f c_b π_raw π_pos cutList hLen secTris
    inGuard inNpos isInner B_comp _hFC1_pos hSubdiv hCol hBdryFaces hEdge4
    T_G u _hu_bdry hu_Bcomp lk_N C_u V_Cu hCu_u D₂ C_ι V_C
  obtain ⟨hSub_u_uniq, -, hSub_face_uniq, -, -⟩ := hSubdiv
  obtain ⟨hInjG, hInjN, hDisjGN, hSecOrd, hSecNodup, -, -, -, -, -, hBcomp_dich,
    ⟨r_of, hr_inj, hAnchor_raw, hSec_props, hBcomp_to_sec⟩⟩ := hCol
  obtain ⟨hBdryNodup, hBdryLift⟩ := hBdryFaces
  obtain ⟨hCu_ne, hCu_iff, hCu_conn, hCu_reg2⟩ := hCu_u

  let triSet : (Fin E × Fin E × Fin E) × Bool → Finset (Fin E) :=
    fun tp => {tp.1.1, tp.1.2.1, tp.1.2.2}
  let F_r_of : (Fin E × Fin E × Fin E) × Bool → Finset (Fin N_raw.n) :=
    fun tp => {r_of tp.1.1, r_of tp.1.2.1, r_of tp.1.2.2}

  have hFr_eq_img : ∀ tp, F_r_of tp = (triSet tp).image r_of := by
    intro tp
    ext r
    simp [F_r_of, triSet]

  have hSecListNodup : secTris.Nodup := List.Nodup.of_map triSet hSecNodup
  have hTriSet_inj : ∀ tp₁ ∈ secTris, ∀ tp₂ ∈ secTris,
      triSet tp₁ = triSet tp₂ → tp₁ = tp₂ :=
    fun tp₁ h₁ tp₂ h₂ heq =>
      (List.nodup_map_iff_inj_on hSecListNodup).mp hSecNodup tp₁ h₁ tp₂ h₂ heq

  have hSecBdry : ∀ tp ∈ secTris, N_raw.isBdryFace (F_r_of tp) :=
    fun tp htp => (hSec_props tp htp).1

  
  let u_of : Fin N_raw.n → Fin N_pos.n := fun r => Classical.choose (hSub_u_uniq r)
  have hu_of_iff : ∀ (r : Fin N_raw.n) (x : Fin N_pos.n),
      π_pos (Pi.single x 1) = Pi.single r 1 ↔ x = u_of r := by
    intro r x
    exact ⟨fun hx => (Classical.choose_spec (hSub_u_uniq r)).2 x hx,
      fun h => h ▸ (Classical.choose_spec (hSub_u_uniq r)).1⟩

  have hAnchor_pos : ∀ r : Fin N_raw.n,
      pfgsAnchorVert π_pos (Pi.single r (1 : ℝ)) = some (u_of r) := by
    intro r
    unfold pfgsAnchorVert
    let p : Fin N_pos.n → Bool :=
      fun x => @decide (π_pos (Pi.single x 1) = Pi.single r (1 : ℝ)) (Classical.propDecidable _)
    have his : ((List.finRange N_pos.n).find? p).isSome = true := by
      rw [List.find?_isSome]
      exact ⟨u_of r, List.mem_finRange (u_of r),
        @decide_eq_true _ (Classical.propDecidable _) ((hu_of_iff r (u_of r)).mpr rfl)⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp his
    have hpy : p y = true := List.find?_some hy
    have hy_eq : y = u_of r :=
      (hu_of_iff r y).mp (@of_decide_eq_true _ (Classical.propDecidable _) hpy)
    rw [hy, hy_eq]

  have hCi_ne : C_ι.Nonempty := hCu_ne.image (Finset.image inNpos)

  have hCi_card2 : ∀ s ∈ C_ι, s.card = 2 := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨e_c, he_c, rfl⟩
    rw [Finset.card_image_of_injective e_c hInjN]
    exact ((hCu_iff e_c).mp he_c).1

  have hVC_eq : V_C = V_Cu.image inNpos := by
    ext v
    simp only [V_C, V_Cu, C_ι, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨s, ⟨e_c, he_c, rfl⟩, hv_s⟩
      rcases Finset.mem_image.mp hv_s with ⟨x, hx_ec, rfl⟩
      exact ⟨x, ⟨e_c, he_c, hx_ec⟩, rfl⟩
    · rintro ⟨x, ⟨e_c, he_c, hx_ec⟩, rfl⟩
      exact ⟨e_c.image inNpos, ⟨e_c, he_c, rfl⟩, Finset.mem_image_of_mem _ hx_ec⟩

  have hCi_disjG : ∀ a : Fin E, inGuard a ∉ V_C := by
    intro a ha
    rw [hVC_eq, Finset.mem_image] at ha
    rcases ha with ⟨x, _, hEq⟩
    exact hDisjGN a x hEq.symm

  have hCi_conn : ∀ x ∈ V_C, ∀ y ∈ V_C,
      Relation.ReflTransGen (fun a b => ∃ s ∈ C_ι, a ∈ s ∧ b ∈ s) x y := by
    intro x hx y hy
    rw [hVC_eq, Finset.mem_image] at hx hy
    rcases hx with ⟨x₀, hx₀, rfl⟩
    rcases hy with ⟨y₀, hy₀, rfl⟩
    refine Relation.ReflTransGen.lift inNpos ?_ x₀ y₀ (hCu_conn x₀ hx₀ y₀ hy₀)
    rintro a b ⟨e_c, he_c, ha, hb⟩
    exact ⟨e_c.image inNpos, Finset.mem_image_of_mem _ he_c,
      Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb⟩

  have hCi_reg2 : ∀ v ∈ V_C, (C_ι.filter (fun s => v ∈ s)).card = 2 := by
    intro v hv
    rw [hVC_eq, Finset.mem_image] at hv
    rcases hv with ⟨x, hx_VCu, rfl⟩
    dsimp only [C_ι]
    rw [Finset.filter_image]
    have hcongr : C_u.filter (fun e_c => inNpos x ∈ e_c.image inNpos) =
        C_u.filter (fun e_c => x ∈ e_c) := by
      refine Finset.filter_congr fun e_c _ => ?_
      simp [hInjN.eq_iff]
    rw [hcongr, Finset.card_image_of_injective _ (Finset.image_injective hInjN)]
    exact hCu_reg2 x hx_VCu

  
  have hSingle_mem : ∀ {n₀ : ℕ} {s : Finset (Fin n₀)} {v : Fin n₀},
      v ∈ s → (Pi.single v (1 : ℝ) : Fin n₀ → ℝ) ∈ zhSimplexCarrier n₀ s := by
    intro n₀ s v hv
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · by_cases h : i = v
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro i _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ v) h
    · have hne : i ≠ v := fun heq => hi (heq ▸ hv)
      simp [Pi.single_eq_of_ne hne]

  have hLin_maps_simplex : ∀ {s : Finset (Fin N_pos.n)} {F_r : Finset (Fin N_raw.n)},
      (∀ x ∈ s, π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n F_r) →
      π_pos '' zhSimplexCarrier N_pos.n s ⊆ zhSimplexCarrier N_raw.n F_r := by
    rintro s F_r hVerts _ ⟨w, hw, rfl⟩
    have hw_exp : w = ∑ x ∈ s, w x • (Pi.single x (1 : ℝ) : Fin N_pos.n → ℝ) := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j ∈ s
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hbj; rw [Pi.single_eq_of_ne (Ne.symm hbj), mul_zero]
        · intro hns; exact absurd hj hns
      · rw [hw.2.2 j hj, eq_comm]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hjb : j ≠ b := fun h => hj (h ▸ hb)
        rw [Pi.single_eq_of_ne hjb, mul_zero]
    have hπw : π_pos w = ∑ x ∈ s, w x • π_pos (Pi.single x (1 : ℝ)) := by
      conv_lhs => rw [hw_exp]
      rw [map_sum]
      exact Finset.sum_congr rfl fun x _ => map_smul π_pos (w x) _
    have hw_sum_s : ∑ x ∈ s, w x = 1 := by
      rw [← hw.2.1]
      exact Finset.sum_subset (Finset.subset_univ s) (fun x _ hx => hw.2.2 x hx)
    rw [hπw]
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun x hx => mul_nonneg (hw.1 x) ((hVerts x hx).1 i)
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      have h1 : ∀ x ∈ s, ∑ i : Fin N_raw.n, w x * (π_pos (Pi.single x 1)) i = w x := by
        intro x hx
        rw [← Finset.mul_sum, (hVerts x hx).2.1, mul_one]
      rw [Finset.sum_congr rfl h1, hw_sum_s]
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_eq_zero fun x hx => by rw [(hVerts x hx).2.2 i hi, mul_zero]

  have hOrientFix_finset : ∀ (tet : Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) (b : Bool),
      zhTetFinset (kstOrientFix tet b) = zhTetFinset tet := by
    intro tet b
    cases b <;> (ext z; simp [kstOrientFix, zhTetFinset]; try tauto)

  let effPar_of : ((Fin E × Fin E × Fin E) × Bool) → Bool :=
    fun tp => if isInner then tp.2 else !tp.2
  let tet31 : ((Fin E × Fin E × Fin E) × Bool) →
      List (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) :=
    fun tp => [kstOrientFix
      (inGuard tp.1.1, inGuard tp.1.2.1, inGuard tp.1.2.2, inNpos (u_of (r_of tp.1.2.2)))
      (effPar_of tp)]
  let ev_of : ((Fin E × Fin E × Fin E) × Bool) → List (Fin N_pos.n) :=
    fun tp => pfgsEdgeChain N_raw N_pos π_pos (r_of tp.1.2.1) (r_of tp.1.2.2)
  let tets22 : ((Fin E × Fin E × Fin E) × Bool) →
      List (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) :=
    fun tp => (List.range ((ev_of tp).length - 1)).filterMap (fun k =>
      if hk : k + 1 < (ev_of tp).length then
        some (kstOrientFix
          (inGuard tp.1.1, inGuard tp.1.2.1,
            inNpos ((ev_of tp)[k + 1]'hk),
            inNpos ((ev_of tp)[k]'(Nat.lt_of_succ_lt hk)))
          (effPar_of tp))
      else none)
  let subTris : ((Fin E × Fin E × Fin E) × Bool) →
      List (Fin N_pos.n × Fin N_pos.n × Fin N_pos.n) :=
    fun tp => (pfgsOrientedBdryFaces N_pos).filter (fun f =>
      @decide (π_pos (Pi.single f.1 1) ∈ zhSimplexCarrier N_raw.n (F_r_of tp) ∧
               π_pos (Pi.single f.2.1 1) ∈ zhSimplexCarrier N_raw.n (F_r_of tp) ∧
               π_pos (Pi.single f.2.2 1) ∈ zhSimplexCarrier N_raw.n (F_r_of tp))
        (Classical.propDecidable _))
  let tets13 : ((Fin E × Fin E × Fin E) × Bool) →
      List (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) :=
    fun tp => (subTris tp).map (fun f =>
      (inGuard tp.1.1, inNpos f.1, inNpos f.2.2, inNpos f.2.1))
  let secBlock : ((Fin E × Fin E × Fin E) × Bool) →
      List (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) :=
    fun tp => tet31 tp ++ tets22 tp ++ tets13 tp

  have hTG_eq : T_G = secTris.flatMap secBlock := by
    dsimp only [T_G, pfgsCollarTets]
    congr 1
    ext ⟨⟨e₀, e₁, e₂⟩, posPar⟩
    rw [(hAnchor_raw e₀).1, (hAnchor_raw e₁).1, (hAnchor_raw e₂).1]
    dsimp only
    rw [hAnchor_pos (r_of e₂)]

  let guardPre : Finset (Fin N_tot) → Finset (Fin E) :=
    fun S => Finset.univ.filter (fun a : Fin E => inGuard a ∈ S)
  let nposPre : Finset (Fin N_tot) → Finset (Fin N_pos.n) :=
    fun S => Finset.univ.filter (fun x : Fin N_pos.n => inNpos x ∈ S)

  have hGuardPre_union : ∀ (A : Finset (Fin E)) (B : Finset (Fin N_pos.n)),
      guardPre (A.image inGuard ∪ B.image inNpos) = A := by
    intro A B
    ext a
    simp only [guardPre, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image, hInjG.eq_iff, exists_eq_right]
    exact ⟨fun h => h.elim id (fun ⟨x, _, hx⟩ => absurd hx.symm (hDisjGN a x)), Or.inl⟩

  have hNposPre_union : ∀ (A : Finset (Fin E)) (B : Finset (Fin N_pos.n)),
      nposPre (A.image inGuard ∪ B.image inNpos) = B := by
    intro A B
    ext x
    simp only [nposPre, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image, hInjN.eq_iff, exists_eq_right]
    exact ⟨fun h => h.elim (fun ⟨a, _, ha⟩ => absurd ha (hDisjGN a x)) id, Or.inr⟩

  have hSet31 : ∀ (tp : (Fin E × Fin E × Fin E) × Bool), ∀ t ∈ tet31 tp,
      zhTetFinset t =
        (triSet tp).image inGuard ∪ ({u_of (r_of tp.1.2.2)} : Finset (Fin N_pos.n)).image inNpos := by
    intro tp t ht
    rw [List.mem_singleton] at ht
    subst ht
    rw [hOrientFix_finset]
    ext z
    simp [zhTetFinset, triSet]

  have hSet22 : ∀ (tp : (Fin E × Fin E × Fin E) × Bool), ∀ k : ℕ, ∀ hk : k + 1 < (ev_of tp).length,
      zhTetFinset (kstOrientFix
        (inGuard tp.1.1, inGuard tp.1.2.1,
          inNpos ((ev_of tp)[k + 1]'hk),
          inNpos ((ev_of tp)[k]'(Nat.lt_of_succ_lt hk)))
        (effPar_of tp)) =
      ({tp.1.1, tp.1.2.1} : Finset (Fin E)).image inGuard ∪
        ({(ev_of tp)[k]'(Nat.lt_of_succ_lt hk), (ev_of tp)[k + 1]'hk} :
          Finset (Fin N_pos.n)).image inNpos := by
    intro tp k hk
    rw [hOrientFix_finset]
    ext z
    simp [zhTetFinset]
    try tauto

  have hSet13 : ∀ (tp : (Fin E × Fin E × Fin E) × Bool), ∀ f : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n,
      zhTetFinset (inGuard tp.1.1, inNpos f.1, inNpos f.2.2, inNpos f.2.1) =
        ({tp.1.1} : Finset (Fin E)).image inGuard ∪ (pbtcTriFinset f).image inNpos := by
    intro tp f
    ext z
    simp [zhTetFinset, pbtcTriFinset]
    try tauto

  have hCard_triSet : ∀ tp ∈ secTris, (triSet tp).card = 3 := by
    intro tp htp
    obtain ⟨h01, h12⟩ := hSecOrd tp htp
    have hne01 : tp.1.1 ≠ tp.1.2.1 := ne_of_lt h01
    have hne02 : tp.1.1 ≠ tp.1.2.2 := ne_of_lt (lt_trans h01 h12)
    have hne12 : tp.1.2.1 ≠ tp.1.2.2 := ne_of_lt h12
    dsimp only [triSet]
    rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]),
      Finset.card_insert_of_notMem (by simp [hne12]), Finset.card_singleton]

  have hCard_pair01 : ∀ tp ∈ secTris, ({tp.1.1, tp.1.2.1} : Finset (Fin E)).card = 2 := by
    intro tp htp
    exact Finset.card_pair (ne_of_lt (hSecOrd tp htp).1)

  have hEv_props : ∀ tp ∈ secTris,
      2 ≤ (ev_of tp).length ∧
      (ev_of tp).Nodup ∧
      (∀ k : ℕ, ∀ hk : k + 1 < (ev_of tp).length,
        0 < (π_pos (Pi.single ((ev_of tp)[k + 1]'hk) 1)) (r_of tp.1.2.2)) := by
    intro tp htp
    have hFr := hSecBdry tp htp
    have hr1 : r_of tp.1.2.1 ∈ F_r_of tp := by simp [F_r_of]
    have hr2 : r_of tp.1.2.2 ∈ F_r_of tp := by simp [F_r_of]
    have hne12 : r_of tp.1.2.1 ≠ r_of tp.1.2.2 :=
      fun heq => (ne_of_lt (hSecOrd tp htp).2) (hr_inj heq)
    obtain ⟨hLen2, hNodup, hEv0, hEvMono⟩ :=
      hEdge4 (F_r_of tp) (r_of tp.1.2.1) (r_of tp.1.2.2) hFr hr1 hr2 hne12
    have hNonneg : ∀ k : ℕ, ∀ hk0 : k < (ev_of tp).length,
        0 ≤ (π_pos (Pi.single ((ev_of tp)[k]'hk0) 1)) (r_of tp.1.2.2) := by
      intro k
      induction k with
      | zero =>
        intro hk0
        dsimp only [ev_of]
        rw [hEv0 hk0, Pi.single_eq_of_ne hne12.symm]
      | succ k ih =>
        intro hk0
        exact le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hk0)) (hEvMono k hk0))
    exact ⟨hLen2, hNodup, fun k hk =>
      lt_of_le_of_lt (hNonneg k (Nat.lt_of_succ_lt hk)) (hEvMono k hk)⟩

  have hEv_mem_carrier : ∀ (r₁ r₂ : Fin N_raw.n) (x : Fin N_pos.n),
      x ∈ pfgsEdgeChain N_raw N_pos π_pos r₁ r₂ →
      π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂} := by
    intro r₁ r₂ x hx
    unfold pfgsEdgeChain at hx
    have hx_filt := (List.Perm.mem_iff (List.mergeSort_perm _ _)).mp hx
    rw [List.mem_filter] at hx_filt
    exact (@of_decide_eq_true _ (Classical.propDecidable _) hx_filt.2).2

  have hMem_secBlock : ∀ tp ∈ secTris, ∀ S ∈ (secBlock tp).map zhTetFinset,
      (S ∈ (tet31 tp).map zhTetFinset ∧ guardPre S = triSet tp ∧ (guardPre S).card = 3) ∨
      (S ∈ (tets22 tp).map zhTetFinset ∧
        guardPre S = {tp.1.1, tp.1.2.1} ∧ (guardPre S).card = 2 ∧
        ∃ k : ℕ, ∃ hk : k + 1 < (ev_of tp).length,
          nposPre S = {(ev_of tp)[k]'(Nat.lt_of_succ_lt hk), (ev_of tp)[k + 1]'hk}) ∨
      (S ∈ (tets13 tp).map zhTetFinset ∧
        guardPre S = {tp.1.1} ∧ (guardPre S).card = 1 ∧
        ∃ f ∈ subTris tp, nposPre S = pbtcTriFinset f) := by
    intro tp htp S hS
    dsimp only [secBlock] at hS
    rw [List.map_append, List.map_append, List.mem_append, List.mem_append] at hS
    rcases hS with (h31 | h22) | h13
    · left
      rcases List.mem_map.mp h31 with ⟨t, ht, rfl⟩
      have hgp : guardPre (zhTetFinset t) = triSet tp := by
        rw [hSet31 tp t ht, hGuardPre_union]
      exact ⟨h31, hgp, hgp.symm ▸ hCard_triSet tp htp⟩
    · right; left
      rcases List.mem_map.mp h22 with ⟨t, ht, rfl⟩
      rcases List.mem_filterMap.mp ht with ⟨k, _, hk_opt⟩
      split_ifs at hk_opt with hk
      injection hk_opt with ht_eq
      have hgp : guardPre (zhTetFinset t) = {tp.1.1, tp.1.2.1} := by
        rw [← ht_eq, hSet22 tp k hk, hGuardPre_union]
      have hnp : nposPre (zhTetFinset t) =
          {(ev_of tp)[k]'(Nat.lt_of_succ_lt hk), (ev_of tp)[k + 1]'hk} := by
        rw [← ht_eq, hSet22 tp k hk, hNposPre_union]
      exact ⟨h22, hgp, hgp.symm ▸ hCard_pair01 tp htp, k, hk, hnp⟩
    · right; right
      rcases List.mem_map.mp h13 with ⟨t, ht, rfl⟩
      rcases List.mem_map.mp ht with ⟨f, hf, ht_eq⟩
      have hgp : guardPre (zhTetFinset t) = {tp.1.1} := by
        rw [← ht_eq, hSet13 tp f, hGuardPre_union]
      have hnp : nposPre (zhTetFinset t) = pbtcTriFinset f := by
        rw [← ht_eq, hSet13 tp f, hNposPre_union]
      exact ⟨h13, hgp, by rw [hgp, Finset.card_singleton], f, hf, hnp⟩

  have hTG_nodup : (T_G.map zhTetFinset).Nodup := by
    rw [hTG_eq, List.map_flatMap, List.nodup_flatMap]
    refine ⟨?_, hSecListNodup.pairwise_of_forall_ne ?_⟩
    · intro tp htp
      have hNodup31 : ((tet31 tp).map zhTetFinset).Nodup := List.nodup_singleton _
      have hNodup22 : ((tets22 tp).map zhTetFinset).Nodup := by
        dsimp only [tets22]
        rw [List.map_filterMap]
        refine List.nodup_range.filterMap fun k₁ k₂ S hk₁_opt hk₂_opt => ?_
        rw [Option.mem_def, Option.map_eq_some_iff] at hk₁_opt hk₂_opt
        rcases hk₁_opt with ⟨t₁, hk₁_eq, hS₁⟩
        rcases hk₂_opt with ⟨t₂, hk₂_eq, hS₂⟩
        split_ifs at hk₁_eq with hk₁
        split_ifs at hk₂_eq with hk₂
        injection hk₁_eq with ht₁_eq; subst ht₁_eq
        injection hk₂_eq with ht₂_eq; subst ht₂_eq
        have hnp_eq : nposPre S = nposPre S := rfl
        conv_lhs at hnp_eq => rw [← hS₁, hSet22 tp k₁ hk₁, hNposPre_union]
        conv_rhs at hnp_eq => rw [← hS₂, hSet22 tp k₂ hk₂, hNposPre_union]
        have hEvNodup := (hEv_props tp htp).2.1
        have hm1 : (ev_of tp)[k₁]'(Nat.lt_of_succ_lt hk₁) ∈
            ({(ev_of tp)[k₂]'(Nat.lt_of_succ_lt hk₂), (ev_of tp)[k₂ + 1]'hk₂} :
              Finset (Fin N_pos.n)) := by
          rw [← hnp_eq]; simp
        have hm2 : (ev_of tp)[k₁ + 1]'hk₁ ∈
            ({(ev_of tp)[k₂]'(Nat.lt_of_succ_lt hk₂), (ev_of tp)[k₂ + 1]'hk₂} :
              Finset (Fin N_pos.n)) := by
          rw [← hnp_eq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton,
          List.Nodup.getElem_inj_iff hEvNodup] at hm1 hm2
        omega
      have hNodup13 : ((tets13 tp).map zhTetFinset).Nodup := by
        have hSubNodup : ((subTris tp).map pbtcTriFinset).Nodup :=
          List.Nodup.sublist (List.Sublist.map pbtcTriFinset List.filter_sublist) hBdryNodup
        have hEq13 : (tets13 tp).map zhTetFinset =
            ((subTris tp).map pbtcTriFinset).map
              (fun F => ({tp.1.1} : Finset (Fin E)).image inGuard ∪ F.image inNpos) := by
          dsimp only [tets13]
          rw [List.map_map, List.map_map]
          congr 1
          funext f
          exact hSet13 tp f
        rw [hEq13]
        refine hSubNodup.map fun F₁ F₂ hEq => ?_
        have := congrArg nposPre hEq
        rwa [hNposPre_union, hNposPre_union] at this
      dsimp only [secBlock]
      rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append]
      refine ⟨⟨hNodup31, hNodup22, ?_⟩, hNodup13, ?_⟩
      · rintro S hS31 _ hS22 rfl
        rcases List.mem_map.mp hS31 with ⟨t₁, ht₁, rfl⟩
        rcases List.mem_map.mp hS22 with ⟨t₂, ht₂, hEq⟩
        rcases List.mem_filterMap.mp ht₂ with ⟨k, _, hk_opt⟩
        split_ifs at hk_opt with hk
        injection hk_opt with ht₂_eq
        have h3 : (guardPre (zhTetFinset t₁)).card = 3 := by
          rw [hSet31 tp t₁ ht₁, hGuardPre_union, hCard_triSet tp htp]
        have h2 : (guardPre (zhTetFinset t₁)).card = 2 := by
          rw [← hEq, ← ht₂_eq, hSet22 tp k hk, hGuardPre_union, hCard_pair01 tp htp]
        omega
      · rintro S hS3122 _ hS13 rfl
        rcases List.mem_map.mp hS13 with ⟨t₃, ht₃, rfl⟩
        rcases List.mem_map.mp ht₃ with ⟨f, _, ht₃_eq⟩
        have h1 : (guardPre (zhTetFinset t₃)).card = 1 := by
          rw [← ht₃_eq, hSet13 tp f, hGuardPre_union, Finset.card_singleton]
        rcases List.mem_append.mp hS3122 with hS31 | hS22
        · rcases List.mem_map.mp hS31 with ⟨t₁, ht₁, hEq⟩
          have h3 : (guardPre (zhTetFinset t₁)).card = 3 := by
            rw [hSet31 tp t₁ ht₁, hGuardPre_union, hCard_triSet tp htp]
          rw [hEq] at h3; omega
        · rcases List.mem_map.mp hS22 with ⟨t₂, ht₂, hEq⟩
          rcases List.mem_filterMap.mp ht₂ with ⟨k, _, hk_opt⟩
          split_ifs at hk_opt with hk
          injection hk_opt with ht₂_eq
          have h2 : (guardPre (zhTetFinset t₂)).card = 2 := by
            rw [← ht₂_eq, hSet22 tp k hk, hGuardPre_union, hCard_pair01 tp htp]
          rw [hEq] at h2; omega
    · intro tp₁ htp₁ tp₂ htp₂ hne S hS₁ hS₂
      rcases hMem_secBlock tp₁ htp₁ S hS₁ with
          ⟨_, hgp₁, hc₁⟩ | ⟨_, hgp₁, hc₁, k₁, hk₁, hnp₁⟩ | ⟨_, _, hc₁, f₁, hf₁, hnp₁⟩ <;>
        rcases hMem_secBlock tp₂ htp₂ S hS₂ with
          ⟨_, hgp₂, hc₂⟩ | ⟨_, hgp₂, hc₂, k₂, hk₂, hnp₂⟩ | ⟨_, _, hc₂, f₂, hf₂, hnp₂⟩
      · exact hne (hTriSet_inj tp₁ htp₁ tp₂ htp₂ (hgp₁.symm.trans hgp₂))
      · omega
      · omega
      · omega
      · have hpair_eq : ({tp₁.1.1, tp₁.1.2.1} : Finset (Fin E)) = {tp₂.1.1, tp₂.1.2.1} :=
          hgp₁.symm.trans hgp₂
        have hlt₁ := (hSecOrd tp₁ htp₁).1
        have hlt₂ := (hSecOrd tp₂ htp₂).1
        have hm_a : tp₁.1.1 ∈ ({tp₂.1.1, tp₂.1.2.1} : Finset (Fin E)) := by
          rw [← hpair_eq]; simp
        have hm_b : tp₂.1.1 ∈ ({tp₁.1.1, tp₁.1.2.1} : Finset (Fin E)) := by
          rw [hpair_eq]; simp
        have hm_c : tp₁.1.2.1 ∈ ({tp₂.1.1, tp₂.1.2.1} : Finset (Fin E)) := by
          rw [← hpair_eq]; simp
        have hm_d : tp₂.1.2.1 ∈ ({tp₁.1.1, tp₁.1.2.1} : Finset (Fin E)) := by
          rw [hpair_eq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm_a hm_b hm_c hm_d
        have he0_eq : tp₁.1.1 = tp₂.1.1 := by
          rcases hm_a with h | h
          · exact h
          · rcases hm_b with h' | h'
            · exact h'.symm
            · exfalso; rw [h] at hlt₁; exact lt_asymm hlt₁ (h' ▸ hlt₂)
        have he1_eq : tp₁.1.2.1 = tp₂.1.2.1 := by
          rcases hm_c with h | h
          · exfalso; rw [h, ← he0_eq] at hlt₁; exact lt_irrefl _ hlt₁
          · exact h
        have hpos_r2 : 0 < (π_pos (Pi.single ((ev_of tp₁)[k₁ + 1]'hk₁) 1)) (r_of tp₁.1.2.2) :=
          (hEv_props tp₁ htp₁).2.2 k₁ hk₁
        have hx_in_np2 : (ev_of tp₁)[k₁ + 1]'hk₁ ∈
            ({(ev_of tp₂)[k₂]'(Nat.lt_of_succ_lt hk₂), (ev_of tp₂)[k₂ + 1]'hk₂} :
              Finset (Fin N_pos.n)) := by
          rw [← hnp₂, hnp₁]; simp
        have hx_in_ev2 : (ev_of tp₁)[k₁ + 1]'hk₁ ∈ ev_of tp₂ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in_np2
          rcases hx_in_np2 with hEq | hEq <;> (rw [hEq]; exact List.getElem_mem _)
        have hCarr := hEv_mem_carrier (r_of tp₂.1.2.1) (r_of tp₂.1.2.2) _ hx_in_ev2
        have hr2_mem : r_of tp₁.1.2.2 ∈ ({r_of tp₂.1.2.1, r_of tp₂.1.2.2} : Finset (Fin N_raw.n)) := by
          by_contra hnot
          have h0 := hCarr.2.2 (r_of tp₁.1.2.2) hnot
          linarith
        simp only [Finset.mem_insert, Finset.mem_singleton, hr_inj.eq_iff] at hr2_mem
        have he2_eq : tp₁.1.2.2 = tp₂.1.2.2 := by
          rcases hr2_mem with h | h
          · exfalso
            rw [← he1_eq] at h
            exact (ne_of_lt (hSecOrd tp₁ htp₁).2) h.symm
          · exact h
        have htri_eq : triSet tp₁ = triSet tp₂ := by
          dsimp only [triSet]
          rw [he0_eq, he1_eq, he2_eq]
        exact hne (hTriSet_inj tp₁ htp₁ tp₂ htp₂ htri_eq)
      · omega
      · omega
      · omega
      · have hf₁_filt := List.mem_filter.mp hf₁
        have hf₂_filt := List.mem_filter.mp hf₂
        have hf₁_verts := @of_decide_eq_true _ (Classical.propDecidable _) hf₁_filt.2
        have hf₂_verts := @of_decide_eq_true _ (Classical.propDecidable _) hf₂_filt.2
        have hTriEq : pbtcTriFinset f₁ = pbtcTriFinset f₂ := hnp₁.symm.trans hnp₂
        have hSub1 : π_pos '' zhSimplexCarrier N_pos.n {f₁.1, f₁.2.1, f₁.2.2} ⊆
            zhSimplexCarrier N_raw.n (F_r_of tp₁) := by
          refine hLin_maps_simplex fun x hx => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hf₁_verts.1
          · exact hf₁_verts.2.1
          · exact hf₁_verts.2.2
        have hSub2 : π_pos '' zhSimplexCarrier N_pos.n {f₁.1, f₁.2.1, f₁.2.2} ⊆
            zhSimplexCarrier N_raw.n (F_r_of tp₂) := by
          change π_pos '' zhSimplexCarrier N_pos.n (pbtcTriFinset f₁) ⊆ _
          rw [hTriEq]
          refine hLin_maps_simplex fun x hx => ?_
          simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hf₂_verts.1
          · exact hf₂_verts.2.1
          · exact hf₂_verts.2.2
        obtain ⟨F_uniq, _, hF_uniq⟩ := hSub_face_uniq f₁ hf₁_filt.1
        have hFr1 : F_r_of tp₁ = F_uniq := hF_uniq (F_r_of tp₁) ⟨hSecBdry tp₁ htp₁, hSub1⟩
        have hFr2 : F_r_of tp₂ = F_uniq := hF_uniq (F_r_of tp₂) ⟨hSecBdry tp₂ htp₂, hSub2⟩
        have hFr_eq : (triSet tp₁).image r_of = (triSet tp₂).image r_of := by
          rw [← hFr_eq_img, ← hFr_eq_img, hFr1, hFr2]
        exact hne (hTriSet_inj tp₁ htp₁ tp₂ htp₂ (Finset.image_injective hr_inj hFr_eq))

  have hD2_nodup : D₂.Nodup := by
    let L_u := T_G.filter (fun t => decide (inNpos u ∈ zhTetFinset t))
    have hLu_nodup : (L_u.map zhTetFinset).Nodup :=
      List.Nodup.sublist (List.Sublist.map zhTetFinset List.filter_sublist) hTG_nodup
    have hD2_eq : D₂ = (L_u.map zhTetFinset).map (fun S => S \ {inNpos u}) := by
      dsimp only [D₂, L_u]
      rw [List.map_map]
      rfl
    rw [hD2_eq]
    refine hLu_nodup.map_on fun S₁ hS₁ S₂ hS₂ hEq => ?_
    rcases List.mem_map.mp hS₁ with ⟨t₁, ht₁, rfl⟩
    rcases List.mem_map.mp hS₂ with ⟨t₂, ht₂, rfl⟩
    have hu₁ : inNpos u ∈ zhTetFinset t₁ := of_decide_eq_true (List.mem_filter.mp ht₁).2
    have hu₂ : inNpos u ∈ zhTetFinset t₂ := of_decide_eq_true (List.mem_filter.mp ht₂).2
    calc zhTetFinset t₁
        = insert (inNpos u) ((zhTetFinset t₁).erase (inNpos u)) := (Finset.insert_erase hu₁).symm
      _ = insert (inNpos u) (zhTetFinset t₁ \ {inNpos u}) := by rw [← Finset.sdiff_singleton_eq_erase]
      _ = insert (inNpos u) (zhTetFinset t₂ \ {inNpos u}) := by rw [hEq]
      _ = insert (inNpos u) ((zhTetFinset t₂).erase (inNpos u)) := by rw [Finset.sdiff_singleton_eq_erase]
      _ = zhTetFinset t₂ := Finset.insert_erase hu₂

  
  have hex_tp : ∀ e_c ∈ C_u,
      ∃ tp ∈ secTris, ∀ x ∈ insert u e_c,
        π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n (F_r_of tp) := by
    intro e_c he_c
    have hBdry_ins : N_pos.isBdryFace (insert u e_c) := ((hCu_iff e_c).mp he_c).2.2
    obtain ⟨f', hf'_mem, hf'_eq⟩ := (hBdryLift (insert u e_c)).mp hBdry_ins
    obtain ⟨F_r, ⟨hFr_bdry, hFr_sub⟩, _⟩ := hSub_face_uniq f' hf'_mem
    change π_pos '' zhSimplexCarrier N_pos.n (pbtcTriFinset f') ⊆ _ at hFr_sub
    rw [hf'_eq] at hFr_sub
    have hu_in_Fr : π_pos (Pi.single u 1) ∈ zhSimplexCarrier N_raw.n F_r :=
      hFr_sub ⟨Pi.single u 1, hSingle_mem (Finset.mem_insert_self u e_c), rfl⟩
    have hSub_Bcomp : zhSimplexCarrier N_raw.n F_r ⊆ B_comp := by
      rcases hBcomp_dich F_r hFr_bdry with hSub | hDisj
      · exact hSub
      · exact absurd hu_Bcomp (Set.disjoint_left.mp hDisj hu_in_Fr)
    obtain ⟨tp, htp_mem, rfl⟩ := hBcomp_to_sec F_r hFr_bdry hSub_Bcomp
    exact ⟨tp, htp_mem, fun x hx => hFr_sub ⟨Pi.single x 1, hSingle_mem hx, rfl⟩⟩

  have huniq_tp : ∀ e_c ∈ C_u, ∀ tp₁ ∈ secTris, ∀ tp₂ ∈ secTris,
      (∀ x ∈ insert u e_c, π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n (F_r_of tp₁)) →
      (∀ x ∈ insert u e_c, π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n (F_r_of tp₂)) →
      tp₁ = tp₂ := by
    intro e_c he_c tp₁ htp₁ tp₂ htp₂ h1 h2
    have hBdry_ins : N_pos.isBdryFace (insert u e_c) := ((hCu_iff e_c).mp he_c).2.2
    obtain ⟨f', hf'_mem, hf'_eq⟩ := (hBdryLift (insert u e_c)).mp hBdry_ins
    obtain ⟨F_uniq, _, hF_uniq⟩ := hSub_face_uniq f' hf'_mem
    have hSub1 : π_pos '' zhSimplexCarrier N_pos.n {f'.1, f'.2.1, f'.2.2} ⊆
        zhSimplexCarrier N_raw.n (F_r_of tp₁) := by
      change π_pos '' zhSimplexCarrier N_pos.n (pbtcTriFinset f') ⊆ _
      rw [hf'_eq]
      exact hLin_maps_simplex h1
    have hSub2 : π_pos '' zhSimplexCarrier N_pos.n {f'.1, f'.2.1, f'.2.2} ⊆
        zhSimplexCarrier N_raw.n (F_r_of tp₂) := by
      change π_pos '' zhSimplexCarrier N_pos.n (pbtcTriFinset f') ⊆ _
      rw [hf'_eq]
      exact hLin_maps_simplex h2
    have hEq1 : F_r_of tp₁ = F_uniq := hF_uniq (F_r_of tp₁) ⟨hSecBdry tp₁ htp₁, hSub1⟩
    have hEq2 : F_r_of tp₂ = F_uniq := hF_uniq (F_r_of tp₂) ⟨hSecBdry tp₂ htp₂, hSub2⟩
    have hImg_eq : (triSet tp₁).image r_of = (triSet tp₂).image r_of := by
      rw [← hFr_eq_img, ← hFr_eq_img, hEq1, hEq2]
    exact hTriSet_inj tp₁ htp₁ tp₂ htp₂ (Finset.image_injective hr_inj hImg_eq)

  obtain ⟨e_c0, he_c0⟩ := hCu_ne
  let tp₀ : (Fin E × Fin E × Fin E) × Bool := Classical.choose (hex_tp e_c0 he_c0)
  have htp₀_spec := Classical.choose_spec (hex_tp e_c0 he_c0)

  let tp_of : Finset (Fin N_pos.n) → (Fin E × Fin E × Fin E) × Bool :=
    fun e_c => if h : e_c ∈ C_u then Classical.choose (hex_tp e_c h) else tp₀

  have htp_of_basic : ∀ e_c ∈ C_u,
      tp_of e_c ∈ secTris ∧
      ∀ x ∈ insert u e_c, π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n (F_r_of (tp_of e_c)) := by
    intro e_c he_c
    have hEq : tp_of e_c = Classical.choose (hex_tp e_c he_c) := by
      simp only [tp_of, he_c, ↓reduceDIte]
    rw [hEq]
    exact Classical.choose_spec (hex_tp e_c he_c)

  have htp_iff : ∀ tp ∈ secTris, ∀ e_c ∈ C_u,
      (∃ f' ∈ pfgsOrientedBdryFaces N_pos,
        (∀ x ∈ [f'.1, f'.2.1, f'.2.2],
          π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n (F_r_of tp)) ∧
        pbtcTriFinset f' = insert u e_c) ↔
      tp_of e_c = tp := by
    intro tp htp e_c he_c
    constructor
    · rintro ⟨f', _, hf'_verts, hf'_eq⟩
      refine huniq_tp e_c he_c (tp_of e_c) (htp_of_basic e_c he_c).1 tp htp
        (htp_of_basic e_c he_c).2 ?_
      intro x hx
      rw [← hf'_eq] at hx
      simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hf'_verts f'.1 (by simp)
      · exact hf'_verts f'.2.1 (by simp)
      · exact hf'_verts f'.2.2 (by simp)
    · rintro rfl
      have hBdry_ins : N_pos.isBdryFace (insert u e_c) := ((hCu_iff e_c).mp he_c).2.2
      obtain ⟨f', hf'_mem, hf'_eq⟩ := (hBdryLift (insert u e_c)).mp hBdry_ins
      refine ⟨f', hf'_mem, ?_, hf'_eq⟩
      intro x hx
      refine (htp_of_basic e_c he_c).2 x ?_
      rw [← hf'_eq]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton]
      exact hx

  let w_u : Fin N_raw.n → ℝ := π_pos (Pi.single u 1)
  let posPred : Fin E → Prop := fun e => 0 < w_u (r_of e)
  let S_E : Finset (Fin E) :=
    @Finset.filter _ posPred (Classical.decPred posPred) (triSet tp₀)

  have hSE_mem_iff : ∀ e : Fin E, e ∈ S_E ↔ (e ∈ triSet tp₀ ∧ 0 < w_u (r_of e)) := by
    intro e
    exact @Finset.mem_filter _ posPred (Classical.decPred posPred) (triSet tp₀) e

  have hSE_sub_tp0 : S_E ⊆ triSet tp₀ := fun e he => ((hSE_mem_iff e).mp he).1

  have hSE_hi : S_E.card ≤ 3 := by
    calc S_E.card
        ≤ (triSet tp₀).card := Finset.card_le_card hSE_sub_tp0
      _ = 3 := hCard_triSet tp₀ htp₀_spec.1

  have hw_tp0 : w_u ∈ zhSimplexCarrier N_raw.n (F_r_of tp₀) :=
    htp₀_spec.2 u (Finset.mem_insert_self u e_c0)

  have hu_supp : w_u ∈ zhSimplexCarrier N_raw.n (S_E.image r_of) := by
    refine ⟨hw_tp0.1, hw_tp0.2.1, fun r hr_not => ?_⟩
    by_cases hr_in : r ∈ F_r_of tp₀
    · rw [hFr_eq_img, Finset.mem_image] at hr_in
      rcases hr_in with ⟨e, he_tri, rfl⟩
      have he_not_SE : e ∉ S_E := fun he => hr_not (Finset.mem_image_of_mem _ he)
      have hnot_pos : ¬ (0 < w_u (r_of e)) := fun hpos =>
        he_not_SE ((hSE_mem_iff e).mpr ⟨he_tri, hpos⟩)
      exact le_antisymm (not_lt.mp hnot_pos) (hw_tp0.1 (r_of e))
    · exact hw_tp0.2.2 r hr_in

  have hSE_lo : 1 ≤ S_E.card := by
    by_contra hlt
    have h0 : S_E.card = 0 := by omega
    have hEmpty : S_E = ∅ := Finset.card_eq_zero.mp h0
    have hSum0 : ∑ r : Fin N_raw.n, w_u r = 0 := by
      refine Finset.sum_eq_zero fun r _ => hu_supp.2.2 r ?_
      simp [hEmpty]
    linarith [hu_supp.2.1]

  have hu_pos : ∀ r ∈ S_E.image r_of, 0 < w_u r := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨e, he_SE, rfl⟩
    exact ((hSE_mem_iff e).mp he_SE).2

  have hSE_sub_all : ∀ e_c ∈ C_u, S_E ⊆ triSet (tp_of e_c) := by
    intro e_c he_c e he_SE
    have hpos : 0 < w_u (r_of e) := ((hSE_mem_iff e).mp he_SE).2
    have hw_ec : w_u ∈ zhSimplexCarrier N_raw.n (F_r_of (tp_of e_c)) :=
      (htp_of_basic e_c he_c).2 u (Finset.mem_insert_self u e_c)
    have hr_in : r_of e ∈ F_r_of (tp_of e_c) := by
      by_contra hnot
      linarith [hw_ec.2.2 (r_of e) hnot]
    rw [hFr_eq_img, Finset.mem_image] at hr_in
    rcases hr_in with ⟨e', he'_tri, heq⟩
    exact hr_inj heq ▸ he'_tri

  
  have hD2_master : ∀ f : Finset (Fin N_tot),
      f ∈ D₂ ↔
        (∃ e_c ∈ C_u, f = insert (inGuard (tp_of e_c).1.1) (e_c.image inNpos)) ∨
        (∃ tp ∈ secTris,
          let ev := pfgsEdgeChain N_raw N_pos π_pos (r_of tp.1.2.1) (r_of tp.1.2.2)
          ∃ k : ℕ, ∃ hk : k + 1 < ev.length,
            (u = ev[k]'(Nat.lt_of_succ_lt hk) ∧
              f = {inGuard tp.1.1, inGuard tp.1.2.1, inNpos (ev[k + 1]'hk)}) ∨
            (u = ev[k + 1]'hk ∧
              f = {inGuard tp.1.1, inGuard tp.1.2.1,
                inNpos (ev[k]'(Nat.lt_of_succ_lt hk))})) ∨
        (∃ tp ∈ secTris,
          u = u_of (r_of tp.1.2.2) ∧
          f = {inGuard tp.1.1, inGuard tp.1.2.1, inGuard tp.1.2.2}) := by
    intro f
    have hD2_unfold : f ∈ D₂ ↔
        ∃ tp ∈ secTris, ∃ t ∈ secBlock tp,
          inNpos u ∈ zhTetFinset t ∧ zhTetFinset t \ {inNpos u} = f := by
      dsimp only [D₂]
      rw [List.mem_map]
      simp only [List.mem_filter, decide_eq_true_eq, hTG_eq, List.mem_flatMap]
      constructor
      · rintro ⟨t, ⟨⟨tp, htp, ht⟩, hu_t⟩, hf_eq⟩
        exact ⟨tp, htp, t, ht, hu_t, hf_eq⟩
      · rintro ⟨tp, htp, t, ht, hu_t, hf_eq⟩
        exact ⟨t, ⟨⟨tp, htp, ht⟩, hu_t⟩, hf_eq⟩
    rw [hD2_unfold]
    constructor
    · rintro ⟨tp, htp, t, ht, hu_t, rfl⟩
      dsimp only [secBlock] at ht
      rw [List.mem_append, List.mem_append] at ht
      rcases ht with (ht31 | ht22) | ht13
      · right; right
        rw [hSet31 tp t ht31] at hu_t ⊢
        have hu_eq : u = u_of (r_of tp.1.2.2) := by
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
            exists_eq_left, hInjN.eq_iff] at hu_t
          rcases hu_t with ⟨a, _, ha⟩ | hu_eq
          · exact absurd ha (hDisjGN a u)
          · exact hu_eq.symm
        refine ⟨tp, htp, hu_eq, ?_⟩
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, triSet,
          Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
          ← hu_eq]
        constructor
        · rintro ⟨(rfl | rfl | rfl) | rfl, hne⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact absurd rfl hne
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inl (Or.inl rfl), hDisjGN _ u⟩
          · exact ⟨Or.inl (Or.inr (Or.inl rfl)), hDisjGN _ u⟩
          · exact ⟨Or.inl (Or.inr (Or.inr rfl)), hDisjGN _ u⟩
      · right; left
        rcases List.mem_filterMap.mp ht22 with ⟨k, _, hk_opt⟩
        split_ifs at hk_opt with hk
        injection hk_opt with ht_eq; subst ht_eq
        rw [hSet22 tp k hk] at hu_t ⊢
        have hEvNodup := (hEv_props tp htp).2.1
        have hne_ev : (ev_of tp)[k]'(Nat.lt_of_succ_lt hk) ≠ (ev_of tp)[k + 1]'hk :=
          (List.Nodup.getElem_inj_iff hEvNodup).not.mpr (by omega)
        have hu_or : u = (ev_of tp)[k]'(Nat.lt_of_succ_lt hk) ∨ u = (ev_of tp)[k + 1]'hk := by
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert,
            Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, hInjN.eq_iff] at hu_t
          rcases hu_t with (ha | ha) | (hk0 | hk1)
          · exact absurd ha (hDisjGN _ u)
          · exact absurd ha (hDisjGN _ u)
          · exact Or.inl hk0.symm
          · exact Or.inr hk1.symm
        refine ⟨tp, htp, k, hk, ?_⟩
        rcases hu_or with hu_k | hu_k1
        · left
          refine ⟨hu_k, ?_⟩
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image,
            Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, hu_k]
          constructor
          · rintro ⟨(rfl | rfl) | (rfl | rfl), hne⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact absurd rfl hne
            · exact Or.inr (Or.inr rfl)
          · rintro (rfl | rfl | rfl)
            · exact ⟨Or.inl (Or.inl rfl), hDisjGN _ _⟩
            · exact ⟨Or.inl (Or.inr rfl), hDisjGN _ _⟩
            · exact ⟨Or.inr (Or.inr rfl), fun h => hne_ev (hInjN h.symm)⟩
        · right
          refine ⟨hu_k1, ?_⟩
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image,
            Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, hu_k1]
          constructor
          · rintro ⟨(rfl | rfl) | (rfl | rfl), hne⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact absurd rfl hne
          · rintro (rfl | rfl | rfl)
            · exact ⟨Or.inl (Or.inl rfl), hDisjGN _ _⟩
            · exact ⟨Or.inl (Or.inr rfl), hDisjGN _ _⟩
            · exact ⟨Or.inr (Or.inl rfl), fun h => hne_ev (hInjN h)⟩
      · left
        rcases List.mem_map.mp ht13 with ⟨f', hf'_sub, rfl⟩
        rw [hSet13 tp f'] at hu_t ⊢
        have hu_f' : u ∈ pbtcTriFinset f' := by
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
            exists_eq_left, hInjN.eq_iff, exists_eq_right] at hu_t
          rcases hu_t with ha | hu_in
          · exact absurd ha (hDisjGN _ u)
          · exact hu_in
        have hf'_filt := List.mem_filter.mp hf'_sub
        have hf'_bdry : N_pos.isBdryFace (pbtcTriFinset f') :=
          (hBdryLift (pbtcTriFinset f')).mpr ⟨f', hf'_filt.1, rfl⟩
        let e_c : Finset (Fin N_pos.n) := pbtcTriFinset f' \ {u}
        have hins_ec : insert u e_c = pbtcTriFinset f' := by
          dsimp only [e_c]
          rw [Finset.sdiff_singleton_eq_erase]
          exact Finset.insert_erase hu_f'
        have hec_card : e_c.card = 2 := by
          dsimp only [e_c]
          rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hu_f', hf'_bdry.1]
        have hu_not_ec : u ∉ e_c := fun h =>
          (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self u)
        have he_c_mem : e_c ∈ C_u :=
          (hCu_iff e_c).mpr ⟨hec_card, hu_not_ec, hins_ec.symm ▸ hf'_bdry⟩
        have hf'_verts := @of_decide_eq_true _ (Classical.propDecidable _) hf'_filt.2
        have htp_eq : tp_of e_c = tp := by
          refine (htp_iff tp htp e_c he_c_mem).mp ⟨f', hf'_filt.1, ?_, hins_ec.symm⟩
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact hf'_verts.1
          · exact hf'_verts.2.1
          · exact hf'_verts.2.2
        refine ⟨e_c, he_c_mem, ?_⟩
        rw [htp_eq, ← hins_ec]
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image,
          Finset.mem_insert, Finset.mem_singleton, exists_eq_left]
        constructor
        · rintro ⟨rfl | ⟨x, rfl | hx_ec, rfl⟩, hne⟩
          · exact Or.inl rfl
          · exact absurd rfl hne
          · exact Or.inr ⟨x, hx_ec, rfl⟩
        · rintro (rfl | ⟨x, hx_ec, rfl⟩)
          · exact ⟨Or.inl rfl, hDisjGN _ u⟩
          · exact ⟨Or.inr ⟨x, Or.inr hx_ec, rfl⟩,
              fun h => hu_not_ec (hInjN h ▸ hx_ec)⟩
    · rintro (⟨e_c, he_c, rfl⟩ | ⟨tp, htp, k, hk, (⟨hu_k, rfl⟩ | ⟨hu_k1, rfl⟩)⟩ |
        ⟨tp, htp, hu_eq, rfl⟩)
      · set tp := tp_of e_c
        have htp_mem : tp ∈ secTris := (htp_of_basic e_c he_c).1
        obtain ⟨f', hf'_mem, hf'_verts, hf'_eq⟩ := (htp_iff tp htp_mem e_c he_c).mpr rfl
        have hf'_sub : f' ∈ subTris tp := by
          dsimp only [subTris]
          rw [List.mem_filter]
          refine ⟨hf'_mem, @decide_eq_true _ (Classical.propDecidable _) ⟨?_, ?_, ?_⟩⟩
          · exact hf'_verts f'.1 (by simp)
          · exact hf'_verts f'.2.1 (by simp)
          · exact hf'_verts f'.2.2 (by simp)
        let t := (inGuard tp.1.1, inNpos f'.1, inNpos f'.2.2, inNpos f'.2.1)
        have ht_mem : t ∈ secBlock tp := by
          dsimp only [secBlock]
          exact List.mem_append_right _ (List.mem_map_of_mem hf'_sub)
        have hu_not_ec : u ∉ e_c := ((hCu_iff e_c).mp he_c).2.1
        refine ⟨tp, htp_mem, t, ht_mem, ?_, ?_⟩
        · rw [hSet13 tp f', hf'_eq]
          exact Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_insert_self u e_c))
        · rw [hSet13 tp f', hf'_eq]
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image,
            Finset.mem_insert, Finset.mem_singleton, exists_eq_left]
          constructor
          · rintro ⟨rfl | ⟨x, rfl | hx_ec, rfl⟩, hne⟩
            · exact Or.inl rfl
            · exact absurd rfl hne
            · exact Or.inr ⟨x, hx_ec, rfl⟩
          · rintro (rfl | ⟨x, hx_ec, rfl⟩)
            · exact ⟨Or.inl rfl, hDisjGN _ u⟩
            · exact ⟨Or.inr ⟨x, Or.inr hx_ec, rfl⟩,
                fun h => hu_not_ec (hInjN h ▸ hx_ec)⟩
      · change k + 1 < (ev_of tp).length at hk
        change u = (ev_of tp)[k]'(Nat.lt_of_succ_lt hk) at hu_k
        let t := kstOrientFix
          (inGuard tp.1.1, inGuard tp.1.2.1,
            inNpos ((ev_of tp)[k + 1]'hk),
            inNpos ((ev_of tp)[k]'(Nat.lt_of_succ_lt hk)))
          (effPar_of tp)
        have ht22 : t ∈ tets22 tp := by
          dsimp only [tets22]
          rw [List.mem_filterMap]
          refine ⟨k, List.mem_range.mpr (by omega), ?_⟩
          simp only [hk, ↓reduceDIte]
          rfl
        have ht_mem : t ∈ secBlock tp :=
          List.mem_append_left _ (List.mem_append_right _ ht22)
        have hEvNodup := (hEv_props tp htp).2.1
        have hne_ev : (ev_of tp)[k]'(Nat.lt_of_succ_lt hk) ≠ (ev_of tp)[k + 1]'hk :=
          (List.Nodup.getElem_inj_iff hEvNodup).not.mpr (by omega)
        refine ⟨tp, htp, t, ht_mem, ?_, ?_⟩
        · rw [hSet22 tp k hk, hu_k]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp))
        · rw [hSet22 tp k hk]
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image,
            Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, hu_k]
          constructor
          · rintro ⟨(rfl | rfl) | (rfl | rfl), hne⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact absurd rfl hne
            · exact Or.inr (Or.inr rfl)
          · rintro (rfl | rfl | rfl)
            · exact ⟨Or.inl (Or.inl rfl), hDisjGN _ _⟩
            · exact ⟨Or.inl (Or.inr rfl), hDisjGN _ _⟩
            · exact ⟨Or.inr (Or.inr rfl), fun h => hne_ev (hInjN h.symm)⟩
      · change k + 1 < (ev_of tp).length at hk
        change u = (ev_of tp)[k + 1]'hk at hu_k1
        let t := kstOrientFix
          (inGuard tp.1.1, inGuard tp.1.2.1,
            inNpos ((ev_of tp)[k + 1]'hk),
            inNpos ((ev_of tp)[k]'(Nat.lt_of_succ_lt hk)))
          (effPar_of tp)
        have ht22 : t ∈ tets22 tp := by
          dsimp only [tets22]
          rw [List.mem_filterMap]
          refine ⟨k, List.mem_range.mpr (by omega), ?_⟩
          simp only [hk, ↓reduceDIte]
          rfl
        have ht_mem : t ∈ secBlock tp :=
          List.mem_append_left _ (List.mem_append_right _ ht22)
        have hEvNodup := (hEv_props tp htp).2.1
        have hne_ev : (ev_of tp)[k]'(Nat.lt_of_succ_lt hk) ≠ (ev_of tp)[k + 1]'hk :=
          (List.Nodup.getElem_inj_iff hEvNodup).not.mpr (by omega)
        refine ⟨tp, htp, t, ht_mem, ?_, ?_⟩
        · rw [hSet22 tp k hk, hu_k1]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp))
        · rw [hSet22 tp k hk]
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image,
            Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, hu_k1]
          constructor
          · rintro ⟨(rfl | rfl) | (rfl | rfl), hne⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact absurd rfl hne
          · rintro (rfl | rfl | rfl)
            · exact ⟨Or.inl (Or.inl rfl), hDisjGN _ _⟩
            · exact ⟨Or.inl (Or.inr rfl), hDisjGN _ _⟩
            · exact ⟨Or.inr (Or.inl rfl), fun h => hne_ev (hInjN h)⟩
      · let t := kstOrientFix
          (inGuard tp.1.1, inGuard tp.1.2.1, inGuard tp.1.2.2, inNpos (u_of (r_of tp.1.2.2)))
          (effPar_of tp)
        have ht31 : t ∈ tet31 tp := List.mem_singleton_self t
        have ht_mem : t ∈ secBlock tp :=
          List.mem_append_left _ (List.mem_append_left _ ht31)
        refine ⟨tp, htp, t, ht_mem, ?_, ?_⟩
        · rw [hSet31 tp t ht31, hu_eq]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp))
        · rw [hSet31 tp t ht31]
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, triSet,
            Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
            ← hu_eq]
          constructor
          · rintro ⟨(rfl | rfl | rfl) | rfl, hne⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact absurd rfl hne
          · rintro (rfl | rfl | rfl)
            · exact ⟨Or.inl (Or.inl rfl), hDisjGN _ u⟩
            · exact ⟨Or.inl (Or.inr (Or.inl rfl)), hDisjGN _ u⟩
            · exact ⟨Or.inl (Or.inr (Or.inr rfl)), hDisjGN _ u⟩

  
  have hPos3 : S_E.card = 3 →
      ∃ e₀ : Fin E, ∀ f : Finset (Fin N_tot), f ∈ D₂ ↔ ∃ s ∈ C_ι, f = insert (inGuard e₀) s := by
    intro hSE3
    refine ⟨tp₀.1.1, fun f => ?_⟩
    have hSE_eq_tp0 : S_E = triSet tp₀ :=
      Finset.eq_of_subset_of_card_le hSE_sub_tp0 (by rw [hCard_triSet tp₀ htp₀_spec.1, hSE3])
    have htp_const : ∀ e_c ∈ C_u, tp_of e_c = tp₀ := by
      intro e_c he_c
      have hSE_eq_ec : S_E = triSet (tp_of e_c) :=
        Finset.eq_of_subset_of_card_le (hSE_sub_all e_c he_c)
          (by rw [hCard_triSet (tp_of e_c) (htp_of_basic e_c he_c).1, hSE3])
      exact hTriSet_inj (tp_of e_c) (htp_of_basic e_c he_c).1 tp₀ htp₀_spec.1
        (hSE_eq_ec.symm.trans hSE_eq_tp0)
    have hImg3 : (S_E.image r_of).card = 3 := by
      rw [Finset.card_image_of_injective S_E hr_inj, hSE3]
    have hNo22 : ¬ ∃ tp ∈ secTris,
        let ev := pfgsEdgeChain N_raw N_pos π_pos (r_of tp.1.2.1) (r_of tp.1.2.2)
        ∃ k : ℕ, ∃ hk : k + 1 < ev.length,
          (u = ev[k]'(Nat.lt_of_succ_lt hk) ∧
            f = {inGuard tp.1.1, inGuard tp.1.2.1, inNpos (ev[k + 1]'hk)}) ∨
          (u = ev[k + 1]'hk ∧
            f = {inGuard tp.1.1, inGuard tp.1.2.1,
              inNpos (ev[k]'(Nat.lt_of_succ_lt hk))}) := by
      rintro ⟨tp, _, k, hk, ⟨hu_eq, _⟩ | ⟨hu_eq, _⟩⟩ <;> {
        have hu_mem : u ∈ pfgsEdgeChain N_raw N_pos π_pos (r_of tp.1.2.1) (r_of tp.1.2.2) := by
          rw [hu_eq]; exact List.getElem_mem _
        have hCarr := hEv_mem_carrier (r_of tp.1.2.1) (r_of tp.1.2.2) u hu_mem
        have hSub : S_E.image r_of ⊆ {r_of tp.1.2.1, r_of tp.1.2.2} := by
          intro r hr
          by_contra hnot
          linarith [hu_pos r hr, hCarr.2.2 r hnot]
        have hle2 : ({r_of tp.1.2.1, r_of tp.1.2.2} : Finset (Fin N_raw.n)).card ≤ 2 :=
          Finset.card_le_two
        have hcard_le := Finset.card_le_card hSub
        omega
      }
    have hNo31 : ¬ ∃ tp ∈ secTris,
        u = u_of (r_of tp.1.2.2) ∧
        f = {inGuard tp.1.1, inGuard tp.1.2.1, inGuard tp.1.2.2} := by
      rintro ⟨tp, _, hu_eq, _⟩
      have hw_single : w_u = Pi.single (r_of tp.1.2.2) 1 :=
        (hu_of_iff (r_of tp.1.2.2) u).mpr hu_eq
      have hSub : S_E.image r_of ⊆ {r_of tp.1.2.2} := by
        intro r hr
        rw [Finset.mem_singleton]
        by_contra hne
        have hpos := hu_pos r hr
        rw [hw_single, Pi.single_eq_of_ne hne] at hpos
        linarith
      have hcard_le := Finset.card_le_card hSub
      rw [Finset.card_singleton] at hcard_le
      omega
    rw [hD2_master f]
    constructor
    · rintro (⟨e_c, he_c, rfl⟩ | h22 | h31)
      · rw [htp_const e_c he_c]
        exact ⟨e_c.image inNpos, Finset.mem_image_of_mem _ he_c, rfl⟩
      · exact absurd h22 hNo22
      · exact absurd h31 hNo31
    · rintro ⟨s, hs, rfl⟩
      rcases Finset.mem_image.mp hs with ⟨e_c, he_c, rfl⟩
      left
      exact ⟨e_c, he_c, by rw [htp_const e_c he_c]⟩

  exact ⟨hD2_nodup, hCi_ne, hCi_card2, hCi_conn, hCi_reg2, hCi_disjG,
    r_of, u_of, S_E, tp_of,
    hSE_lo, hSE_hi, hr_inj, hu_of_iff, hu_supp, hu_pos, hSecBdry,
    fun e_c he_c => ⟨(htp_of_basic e_c he_c).1, hSE_sub_all e_c he_c, (htp_of_basic e_c he_c).2⟩,
    htp_iff, hD2_master, hPos3⟩


theorem pecs_cbvh_pos2_edge_fan_extract : ∀ {N_tot E : ℕ}
      (N_raw N_pos : ZHCombMan3)
      (π_pos : (Fin N_pos.n → ℝ) →ₗ[ℝ] (Fin N_raw.n → ℝ))
      (secTris : List ((Fin E × Fin E × Fin E) × Bool))
      (inGuard : Fin E → Fin N_tot)
      (inNpos : Fin N_pos.n → Fin N_tot)
      (u : Fin N_pos.n)
      (D₂ : List (Finset (Fin N_tot)))
      (C_u : Finset (Finset (Fin N_pos.n)))
      (r_of : Fin E → Fin N_raw.n)
      (u_of : Fin N_raw.n → Fin N_pos.n)
      (S_E : Finset (Fin E))
      (tp_of : Finset (Fin N_pos.n) → (Fin E × Fin E × Fin E) × Bool),
      (∃ f_N : Finset (Fin N_pos.n), N_pos.isBdryFace f_N ∧ u ∈ f_N) →
      Function.Injective inGuard →
      Function.Injective inNpos →
      (∀ (a : Fin E) (x : Fin N_pos.n), inGuard a ≠ inNpos x) →
      (∀ tp ∈ secTris, tp.1.1 < tp.1.2.1 ∧ tp.1.2.1 < tp.1.2.2) →
      (secTris.map (fun tp => ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)))).Nodup →
      (∀ s₂ ∈ surf2Edges E
          (secTris.map (fun tp => ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)))),
        (secTris.filter (fun tp =>
          decide (s₂ ⊆ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E))))).length = 2) →
      C_u.Nonempty →
      (∀ e_c : Finset (Fin N_pos.n),
        e_c ∈ C_u ↔ (e_c.card = 2 ∧ u ∉ e_c ∧ N_pos.isBdryFace (insert u e_c))) →
      (let C_ι := C_u.image (Finset.image inNpos)
       let V_C := Finset.univ.filter (fun v : Fin N_tot => ∃ s ∈ C_ι, v ∈ s)
       ∀ v ∈ V_C, (C_ι.filter (fun s => v ∈ s)).card = 2) →
      (∀ F : Finset (Fin N_pos.n),
        N_pos.isBdryFace F ↔
          ∃ f' ∈ pfgsOrientedBdryFaces N_pos, pbtcTriFinset f' = F) →
      (∀ (F_r : Finset (Fin N_raw.n)) (r_p r_q : Fin N_raw.n),
        N_raw.isBdryFace F_r →
        r_p ∈ F_r →
        r_q ∈ F_r →
        r_p ≠ r_q →
        let ev := pfgsEdgeChain N_raw N_pos π_pos r_p r_q
        2 ≤ ev.length ∧
        ev.Nodup ∧
        (∀ h0 : 0 < ev.length, π_pos (Pi.single (ev[0]'h0) 1) = Pi.single r_p 1) ∧
        (∀ hm : ev.length - 1 < ev.length,
          π_pos (Pi.single (ev[ev.length - 1]'hm) 1) = Pi.single r_q 1) ∧
        (∀ k : ℕ, ∀ hk : k + 1 < ev.length,
          (π_pos (Pi.single (ev[k]'(Nat.lt_of_succ_lt hk)) 1)) r_q <
            (π_pos (Pi.single (ev[k + 1]'hk) 1)) r_q) ∧
        (∀ k : ℕ, ∀ hk : k + 1 < ev.length,
          ∃ f' ∈ pfgsOrientedBdryFaces N_pos,
            (∀ x ∈ [f'.1, f'.2.1, f'.2.2],
              π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n F_r) ∧
            ({ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk} : Finset (Fin N_pos.n)) ⊆
              pbtcTriFinset f') ∧
        (∀ f' ∈ pfgsOrientedBdryFaces N_pos,
          (∀ x ∈ [f'.1, f'.2.1, f'.2.2],
            π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n F_r) →
          ∀ x ∈ pbtcTriFinset f', ∀ y ∈ pbtcTriFinset f',
            x ≠ y →
            π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r_p, r_q} →
            π_pos (Pi.single y 1) ∈ zhSimplexCarrier N_raw.n {r_p, r_q} →
            ∃ k : ℕ, ∃ hk : k + 1 < ev.length,
              ({x, y} : Finset (Fin N_pos.n)) =
                {ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk})) →
      Function.Injective r_of →
      (∀ (r : Fin N_raw.n) (x : Fin N_pos.n),
        π_pos (Pi.single x 1) = Pi.single r 1 ↔ x = u_of r) →
      S_E.card = 2 →
      π_pos (Pi.single u 1) ∈ zhSimplexCarrier N_raw.n (S_E.image r_of) →
      (∀ r ∈ S_E.image r_of, 0 < (π_pos (Pi.single u 1)) r) →
      (∀ tp ∈ secTris,
        N_raw.isBdryFace ({r_of tp.1.1, r_of tp.1.2.1, r_of tp.1.2.2} :
          Finset (Fin N_raw.n))) →
      (∀ e_c ∈ C_u,
        tp_of e_c ∈ secTris ∧
        S_E ⊆ ({(tp_of e_c).1.1, (tp_of e_c).1.2.1, (tp_of e_c).1.2.2} : Finset (Fin E)) ∧
        ∀ x ∈ insert u e_c,
          π_pos (Pi.single x 1) ∈
            zhSimplexCarrier N_raw.n
              ({r_of (tp_of e_c).1.1, r_of (tp_of e_c).1.2.1, r_of (tp_of e_c).1.2.2} :
                Finset (Fin N_raw.n))) →
      (∀ tp ∈ secTris, ∀ e_c ∈ C_u,
        (∃ f' ∈ pfgsOrientedBdryFaces N_pos,
          (∀ x ∈ [f'.1, f'.2.1, f'.2.2],
            π_pos (Pi.single x 1) ∈
              zhSimplexCarrier N_raw.n {r_of tp.1.1, r_of tp.1.2.1, r_of tp.1.2.2}) ∧
          pbtcTriFinset f' = insert u e_c) ↔
        tp_of e_c = tp) →
      (∀ f : Finset (Fin N_tot),
        f ∈ D₂ ↔
          (∃ e_c ∈ C_u, f = insert (inGuard (tp_of e_c).1.1) (e_c.image inNpos)) ∨
          (∃ tp ∈ secTris,
            let ev := pfgsEdgeChain N_raw N_pos π_pos (r_of tp.1.2.1) (r_of tp.1.2.2)
            ∃ k : ℕ, ∃ hk : k + 1 < ev.length,
              (u = ev[k]'(Nat.lt_of_succ_lt hk) ∧
                f = {inGuard tp.1.1, inGuard tp.1.2.1, inNpos (ev[k + 1]'hk)}) ∨
              (u = ev[k + 1]'hk ∧
                f = {inGuard tp.1.1, inGuard tp.1.2.1,
                  inNpos (ev[k]'(Nat.lt_of_succ_lt hk))})) ∨
          (∃ tp ∈ secTris,
            u = u_of (r_of tp.1.2.2) ∧
            f = {inGuard tp.1.1, inGuard tp.1.2.1, inGuard tp.1.2.2})) →
      let C_ι : Finset (Finset (Fin N_tot)) := C_u.image (Finset.image inNpos)
      ∃ (a m₁ m₂ : Fin E) (w_m w_p : Fin N_tot) (E₁ E₂ : Finset (Finset (Fin N_tot))),
        let V₁ := Finset.univ.filter (fun v : Fin N_tot => ∃ s ∈ E₁, v ∈ s)
        let V₂ := Finset.univ.filter (fun v : Fin N_tot => ∃ s ∈ E₂, v ∈ s)
        E₁ ⊆ C_ι ∧
        E₂ ⊆ C_ι ∧
        Disjoint E₁ E₂ ∧
        E₁ ∪ E₂ = C_ι ∧
        w_m ≠ w_p ∧
        V₁ ∩ V₂ = {w_m, w_p} ∧
        (∀ v ∈ V₁,
          (E₁.filter (fun s => v ∈ s)).card = if v = w_m ∨ v = w_p then 1 else 2) ∧
        (∀ v ∈ V₂,
          (E₂.filter (fun s => v ∈ s)).card = if v = w_m ∨ v = w_p then 1 else 2) ∧
        (inGuard m₁ ≠ inGuard a → inGuard m₂ ≠ inGuard a → inGuard m₁ ≠ inGuard m₂) ∧
        (∀ f : Finset (Fin N_tot),
          f ∈ D₂ ↔
            (∃ s ∈ E₁, f = insert (inGuard m₁) s) ∨
            (∃ s ∈ E₂, f = insert (inGuard m₂) s) ∨
            (inGuard m₁ ≠ inGuard a ∧
              (f = {inGuard m₁, inGuard a, w_m} ∨ f = {inGuard m₁, inGuard a, w_p})) ∨
            (inGuard m₂ ≠ inGuard a ∧
              (f = {inGuard m₂, inGuard a, w_m} ∨ f = {inGuard m₂, inGuard a, w_p}))) :=
by
  intro N_tot E N_raw N_pos π_pos secTris inGuard inNpos u D₂ C_u r_of u_of S_E tp_of
    hu_bdry hInjG hInjN _hDisjGN hSecOrd hSecNodup hSecEdge2 hCu_ne hCu_iff hC_reg2
    hBdryLift hEdgeUnord hr_inj hu_of_iff hSE_card hu_supp hu_pos hSecBdry
    htp_mem htp_iff hD₂_master C_ι

  
  have hSE_ord : ∃ a b : Fin E, a < b ∧ S_E = {a, b} := by
    obtain ⟨x, y, hxy, hSE_raw⟩ := Finset.card_eq_two.mp hSE_card
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact ⟨x, y, hlt, hSE_raw⟩
    · exact ⟨y, x, hgt, hSE_raw.trans (Finset.pair_comm x y)⟩
  obtain ⟨a, b, hab_lt, hSE_eq⟩ := hSE_ord
  have hab_ne : a ≠ b := ne_of_lt hab_lt
  let r_a : Fin N_raw.n := r_of a
  let r_b : Fin N_raw.n := r_of b
  have hr_ab_ne : r_a ≠ r_b := fun h => hab_ne (hr_inj h)
  have hSE_img : S_E.image r_of = {r_a, r_b} := by
    rw [hSE_eq, Finset.image_insert, Finset.image_singleton]
  have hu_ab_supp : π_pos (Pi.single u 1) ∈ zhSimplexCarrier N_raw.n {r_a, r_b} := by
    rwa [hSE_img] at hu_supp
  have hu_pos_a : 0 < (π_pos (Pi.single u 1)) r_a :=
    hu_pos r_a (by rw [hSE_img]; exact Finset.mem_insert_self r_a {r_b})
  have hu_pos_b : 0 < (π_pos (Pi.single u 1)) r_b :=
    hu_pos r_b (by rw [hSE_img]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self r_b))

  
  let triSet : ((Fin E × Fin E × Fin E) × Bool) → Finset (Fin E) :=
    fun tp => {tp.1.1, tp.1.2.1, tp.1.2.2}
  let F_r : ((Fin E × Fin E × Fin E) × Bool) → Finset (Fin N_raw.n) :=
    fun tp => {r_of tp.1.1, r_of tp.1.2.1, r_of tp.1.2.2}
  have hSecListNodup : secTris.Nodup := List.Nodup.of_map triSet hSecNodup
  have hTriSetInj : ∀ x ∈ secTris, ∀ y ∈ secTris, triSet x = triSet y → x = y :=
    (List.nodup_map_iff_inj_on hSecListNodup).mp hSecNodup
  have hSE_edge : S_E ∈ surf2Edges E (secTris.map triSet) := by
    obtain ⟨e_c0, he_c0⟩ := hCu_ne
    obtain ⟨htp₀_mem, hSE_sub₀, _⟩ := htp_mem e_c0 he_c0
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ S_E, hSE_card, triSet (tp_of e_c0),
       List.mem_map.mpr ⟨tp_of e_c0, htp₀_mem, rfl⟩, hSE_sub₀⟩
  let L_ab := secTris.filter (fun tp => decide (S_E ⊆ triSet tp))
  have hLab_len : L_ab.length = 2 := hSecEdge2 S_E hSE_edge
  have hLab_nodup : L_ab.Nodup := hSecListNodup.filter _
  have hLab_two : ∃ tp₁ tp₂, L_ab = [tp₁, tp₂] := by
    rcases h_eq : L_ab with _ | ⟨tp₁, _ | ⟨tp₂, _ | ⟨tp₃, tl⟩⟩⟩
    · simp [h_eq] at hLab_len
    · simp [h_eq] at hLab_len
    · exact ⟨tp₁, tp₂, rfl⟩
    · simp [h_eq] at hLab_len
  obtain ⟨tp₁, tp₂, hLab_eq⟩ := hLab_two
  have htp_ne : tp₁ ≠ tp₂ := by
    rw [hLab_eq, List.nodup_cons] at hLab_nodup
    intro hEq
    exact hLab_nodup.1 (by simp [hEq])
  have htp_char : ∀ tp, (tp ∈ secTris ∧ S_E ⊆ triSet tp) ↔ (tp = tp₁ ∨ tp = tp₂) := by
    intro tp
    have hMem : tp ∈ L_ab ↔ (tp ∈ secTris ∧ S_E ⊆ triSet tp) := by
      simp only [L_ab, List.mem_filter, decide_eq_true_eq]
    rw [← hMem, hLab_eq]
    simp
  have htp₁_both : tp₁ ∈ secTris ∧ S_E ⊆ triSet tp₁ := (htp_char tp₁).mpr (Or.inl rfl)
  have htp₂_both : tp₂ ∈ secTris ∧ S_E ⊆ triSet tp₂ := (htp_char tp₂).mpr (Or.inr rfl)
  have htp₁_mem : tp₁ ∈ secTris := htp₁_both.1
  have hSE_sub₁ : S_E ⊆ triSet tp₁ := htp₁_both.2
  have htp₂_mem : tp₂ ∈ secTris := htp₂_both.1
  have hSE_sub₂ : S_E ⊆ triSet tp₂ := htp₂_both.2
  have hTriCardLe3 : ∀ tp, (triSet tp).card ≤ 3 := fun tp =>
    le_trans (Finset.card_insert_le _ _)
      (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
  have hTriInter : triSet tp₁ ∩ triSet tp₂ = S_E := by
    have hSub : S_E ⊆ triSet tp₁ ∩ triSet tp₂ := Finset.subset_inter hSE_sub₁ hSE_sub₂
    have hCardLe2 : (triSet tp₁ ∩ triSet tp₂).card ≤ 2 := by
      by_contra hGt
      have hGe3 : 3 ≤ (triSet tp₁ ∩ triSet tp₂).card := by omega
      have hEq1 : triSet tp₁ ∩ triSet tp₂ = triSet tp₁ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          (le_trans (hTriCardLe3 tp₁) hGe3)
      have hEq2 : triSet tp₁ ∩ triSet tp₂ = triSet tp₂ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (le_trans (hTriCardLe3 tp₂) hGe3)
      exact htp_ne (hTriSetInj tp₁ htp₁_mem tp₂ htp₂_mem (hEq1.symm.trans hEq2))
    exact (Finset.eq_of_subset_of_card_le hSub (by omega)).symm
  have hFrEqImg : ∀ tp, (triSet tp).image r_of = F_r tp := fun tp => by
    simp only [triSet, F_r, Finset.image_insert, Finset.image_singleton]
  have hFrInter : F_r tp₁ ∩ F_r tp₂ = {r_a, r_b} := by
    rw [← hFrEqImg tp₁, ← hFrEqImg tp₂, ← Finset.image_inter (triSet tp₁) (triSet tp₂) hr_inj,
      hTriInter, hSE_img]
  have hSlotPin : ∀ tp ∈ secTris, S_E ⊆ triSet tp →
      (inGuard tp.1.1 ≠ inGuard a ↔ tp.1.2.1 = a ∧ tp.1.2.2 = b) := by
    intro tp htp hSub
    obtain ⟨h01, h12⟩ := hSecOrd tp htp
    constructor
    · intro hNeG
      have hne0 : tp.1.1 ≠ a := fun h => hNeG (congrArg inGuard h)
      have ha_mem : a ∈ triSet tp := hSub (by rw [hSE_eq]; simp)
      have hb_mem : b ∈ triSet tp := hSub (by rw [hSE_eq]; simp)
      simp only [triSet, Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
      rw [Fin.lt_def] at h01 h12 hab_lt
      have hne0_val : tp.1.1.val ≠ a.val := fun h => hne0 (Fin.ext h)
      have ha_val : a.val = tp.1.1.val ∨ a.val = tp.1.2.1.val ∨ a.val = tp.1.2.2.val := by
        rcases ha_mem with h | h | h
        · exact Or.inl (congrArg Fin.val h)
        · exact Or.inr (Or.inl (congrArg Fin.val h))
        · exact Or.inr (Or.inr (congrArg Fin.val h))
      have hb_val : b.val = tp.1.1.val ∨ b.val = tp.1.2.1.val ∨ b.val = tp.1.2.2.val := by
        rcases hb_mem with h | h | h
        · exact Or.inl (congrArg Fin.val h)
        · exact Or.inr (Or.inl (congrArg Fin.val h))
        · exact Or.inr (Or.inr (congrArg Fin.val h))
      exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · rintro ⟨h1a, _⟩ hEqG
      have h0a : tp.1.1 = a := hInjG hEqG
      rw [h0a, h1a] at h01
      exact lt_irrefl a h01
  let m₁ : Fin E := tp₁.1.1
  let m₂ : Fin E := tp₂.1.1
  have hGuardNe : inGuard m₁ ≠ inGuard a → inGuard m₂ ≠ inGuard a → inGuard m₁ ≠ inGuard m₂ := by
    intro hm₁ hm₂ hEqM
    have hm_eq : tp₁.1.1 = tp₂.1.1 := hInjG hEqM
    obtain ⟨h1_1, h1_2⟩ := (hSlotPin tp₁ htp₁_mem hSE_sub₁).mp hm₁
    obtain ⟨h2_1, h2_2⟩ := (hSlotPin tp₂ htp₂_mem hSE_sub₂).mp hm₂
    have hTriEq : triSet tp₁ = triSet tp₂ := by
      simp only [triSet, hm_eq, h1_1, h1_2, h2_1, h2_2]
    exact htp_ne (hTriSetInj tp₁ htp₁_mem tp₂ htp₂_mem hTriEq)

  
  let C₁ : Finset (Finset (Fin N_pos.n)) := C_u.filter (fun e_c => tp_of e_c = tp₁)
  let C₂ : Finset (Finset (Fin N_pos.n)) := C_u.filter (fun e_c => tp_of e_c = tp₂)
  let E₁ : Finset (Finset (Fin N_tot)) := C₁.image (Finset.image inNpos)
  let E₂ : Finset (Finset (Fin N_tot)) := C₂.image (Finset.image inNpos)
  have hE₁_sub : E₁ ⊆ C_ι := Finset.image_subset_image (Finset.filter_subset _ C_u)
  have hE₂_sub : E₂ ⊆ C_ι := Finset.image_subset_image (Finset.filter_subset _ C_u)
  have hDisjC : Disjoint C₁ C₂ := by
    rw [Finset.disjoint_left]
    intro e_c he₁ he₂
    have h1 : tp_of e_c = tp₁ := (Finset.mem_filter.mp he₁).2
    have h2 : tp_of e_c = tp₂ := (Finset.mem_filter.mp he₂).2
    exact htp_ne (h1.symm.trans h2)
  have hDisjE : Disjoint E₁ E₂ :=
    (Finset.disjoint_image (Finset.image_injective hInjN)).mpr hDisjC
  have hUnionC : C₁ ∪ C₂ = C_u := by
    ext e_c
    simp only [C₁, C₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    · intro he
      obtain ⟨htp_ec, hsub_ec, _⟩ := htp_mem e_c he
      rcases (htp_char (tp_of e_c)).mp ⟨htp_ec, hsub_ec⟩ with h1 | h2
      · exact Or.inl ⟨he, h1⟩
      · exact Or.inr ⟨he, h2⟩
  have hUnionE : E₁ ∪ E₂ = C_ι := by
    dsimp only [E₁, E₂, C_ι]
    rw [← Finset.image_union, hUnionC]

  
  have hMemEdgeChain : ∀ (r₁ r₂ : Fin N_raw.n) (x : Fin N_pos.n),
      x ∈ pfgsEdgeChain N_raw N_pos π_pos r₁ r₂ ↔
        (∃ f : Finset (Fin N_pos.n), N_pos.isBdryFace f ∧ x ∈ f) ∧
          π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂} := by
    intro r₁ r₂ x
    unfold pfgsEdgeChain
    rw [(List.mergeSort_perm _ _).mem_iff, List.mem_filter]
    simp only [List.mem_finRange, true_and, @decide_eq_true_eq _ (Classical.propDecidable _)]
  have hra_F₁ : r_a ∈ F_r tp₁ := by
    rw [← hFrEqImg tp₁]
    exact Finset.mem_image_of_mem r_of (hSE_sub₁ (by rw [hSE_eq]; simp))
  have hrb_F₁ : r_b ∈ F_r tp₁ := by
    rw [← hFrEqImg tp₁]
    exact Finset.mem_image_of_mem r_of (hSE_sub₁ (by rw [hSE_eq]; simp))
  have hra_F₂ : r_a ∈ F_r tp₂ := by
    rw [← hFrEqImg tp₂]
    exact Finset.mem_image_of_mem r_of (hSE_sub₂ (by rw [hSE_eq]; simp))
  have hrb_F₂ : r_b ∈ F_r tp₂ := by
    rw [← hFrEqImg tp₂]
    exact Finset.mem_image_of_mem r_of (hSE_sub₂ (by rw [hSE_eq]; simp))
  let ev := pfgsEdgeChain N_raw N_pos π_pos r_a r_b
  obtain ⟨_hev_len2, hev_nodup, hev_0, hev_last, _hev_mono, hev_sub₁, hev_conv₁⟩ :=
    hEdgeUnord (F_r tp₁) r_a r_b (hSecBdry tp₁ htp₁_mem) hra_F₁ hrb_F₁ hr_ab_ne
  have hev_sub₂ :=
    (hEdgeUnord (F_r tp₂) r_a r_b (hSecBdry tp₂ htp₂_mem) hra_F₂ hrb_F₂ hr_ab_ne).2.2.2.2.2.1
  have hu_mem_ev : u ∈ ev := (hMemEdgeChain r_a r_b u).mpr ⟨hu_bdry, hu_ab_supp⟩
  obtain ⟨k_u, hku_lt, hu_idx⟩ := List.mem_iff_getElem.mp hu_mem_ev
  have hku_pos : 1 ≤ k_u := by
    by_contra hk0_neg
    have hk0 : k_u = 0 := by omega
    have h0 : 0 < ev.length := by omega
    have hu_ev0 : ev[0]'h0 = u := (getElem_congr rfl hk0.symm h0).trans hu_idx
    have hSingle0 : π_pos (Pi.single u 1) = Pi.single r_a 1 := by
      rw [← hu_ev0]
      exact hev_0 h0
    have hZeroB : (π_pos (Pi.single u 1)) r_b = 0 := by
      rw [hSingle0]
      exact Pi.single_eq_of_ne hr_ab_ne.symm 1
    linarith [hu_pos_b]
  have hku_succ_lt : k_u + 1 < ev.length := by
    by_contra hkl_neg
    have hk_last : ev.length - 1 = k_u := by omega
    have hm : ev.length - 1 < ev.length := by omega
    have hu_evL : ev[ev.length - 1]'hm = u := (getElem_congr rfl hk_last hm).trans hu_idx
    have hSingleL : π_pos (Pi.single u 1) = Pi.single r_b 1 := by
      rw [← hu_evL]
      exact hev_last hm
    have hZeroA : (π_pos (Pi.single u 1)) r_a = 0 := by
      rw [hSingleL]
      exact Pi.single_eq_of_ne hr_ab_ne 1
    linarith [hu_pos_a]
  have hku_pred_lt : k_u - 1 < ev.length := by omega
  let x_m : Fin N_pos.n := ev[k_u - 1]'hku_pred_lt
  let x_p : Fin N_pos.n := ev[k_u + 1]'hku_succ_lt
  let w_m : Fin N_tot := inNpos x_m
  let w_p : Fin N_tot := inNpos x_p
  have hxm_ne_xp : x_m ≠ x_p := by
    intro hEq
    have hIdxEq : k_u - 1 = k_u + 1 := hev_nodup.getElem_inj_iff.mp hEq
    omega
  have hxm_ne_u : x_m ≠ u := by
    intro hEq
    have hIdxEq : k_u - 1 = k_u := hev_nodup.getElem_inj_iff.mp (hEq.trans hu_idx.symm)
    omega
  have hxp_ne_u : x_p ≠ u := by
    intro hEq
    have hIdxEq : k_u + 1 = k_u := hev_nodup.getElem_inj_iff.mp (hEq.trans hu_idx.symm)
    omega
  have hw_ne : w_m ≠ w_p := fun h => hxm_ne_xp (hInjN h)

  
  let V₁ : Finset (Fin N_tot) := Finset.univ.filter (fun v : Fin N_tot => ∃ s ∈ E₁, v ∈ s)
  let V₂ : Finset (Fin N_tot) := Finset.univ.filter (fun v : Fin N_tot => ∃ s ∈ E₂, v ∈ s)
  have hAdjInC : ∀ tp ∈ secTris,
      (∀ k : ℕ, ∀ hk : k + 1 < ev.length,
        ∃ f' ∈ pfgsOrientedBdryFaces N_pos,
          (∀ z ∈ [f'.1, f'.2.1, f'.2.2],
            π_pos (Pi.single z 1) ∈ zhSimplexCarrier N_raw.n (F_r tp)) ∧
          ({ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk} : Finset (Fin N_pos.n)) ⊆
            pbtcTriFinset f') →
      ∀ (k : ℕ) (hk : k + 1 < ev.length) (x_nb : Fin N_pos.n),
        x_nb ≠ u →
        u ∈ ({ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk} : Finset (Fin N_pos.n)) →
        x_nb ∈ ({ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk} : Finset (Fin N_pos.n)) →
        ∃ e_c ∈ C_u, tp_of e_c = tp ∧ x_nb ∈ e_c := by
    intro tp htp hSubChain k hk x_nb hx_ne hu_sub hx_sub
    obtain ⟨f', hf'_mem, hf'_supp, hf'_sub⟩ := hSubChain k hk
    have hu_F : u ∈ pbtcTriFinset f' := hf'_sub hu_sub
    have hx_F : x_nb ∈ pbtcTriFinset f' := hf'_sub hx_sub
    have hF_bdry : N_pos.isBdryFace (pbtcTriFinset f') :=
      (hBdryLift (pbtcTriFinset f')).mpr ⟨f', hf'_mem, rfl⟩
    have hF_card : (pbtcTriFinset f').card = 3 := hF_bdry.1
    let e_c := (pbtcTriFinset f').erase u
    have hIns : insert u e_c = pbtcTriFinset f' := Finset.insert_erase hu_F
    have he_card : e_c.card = 2 := by
      dsimp only [e_c]
      have := Finset.card_erase_add_one hu_F
      omega
    have he_c : e_c ∈ C_u :=
      (hCu_iff e_c).mpr ⟨he_card, Finset.notMem_erase u _, hIns.symm ▸ hF_bdry⟩
    have htp_ec : tp_of e_c = tp :=
      (htp_iff tp htp e_c he_c).mp ⟨f', hf'_mem, hf'_supp, hIns.symm⟩
    exact ⟨e_c, he_c, htp_ec, Finset.mem_erase.mpr ⟨hx_ne, hx_F⟩⟩
  have hk_pred_succ : (k_u - 1) + 1 < ev.length := by omega
  have hu_pred_pair :
      u ∈ ({ev[k_u - 1]'(Nat.lt_of_succ_lt hk_pred_succ),
            ev[(k_u - 1) + 1]'hk_pred_succ} : Finset (Fin N_pos.n)) := by
    have hEqU : ev[(k_u - 1) + 1]'hk_pred_succ = u :=
      (getElem_congr (rfl : ev = ev) (show (k_u - 1) + 1 = k_u by omega) hk_pred_succ).trans hu_idx
    rw [hEqU]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u)
  have hxm_pred_pair :
      x_m ∈ ({ev[k_u - 1]'(Nat.lt_of_succ_lt hk_pred_succ),
              ev[(k_u - 1) + 1]'hk_pred_succ} : Finset (Fin N_pos.n)) :=
    Finset.mem_insert_self _ _
  have hu_succ_pair :
      u ∈ ({ev[k_u]'(Nat.lt_of_succ_lt hku_succ_lt),
            ev[k_u + 1]'hku_succ_lt} : Finset (Fin N_pos.n)) := by
    have hEqU : ev[k_u]'(Nat.lt_of_succ_lt hku_succ_lt) = u := hu_idx
    rw [hEqU]
    exact Finset.mem_insert_self u _
  have hxp_succ_pair :
      x_p ∈ ({ev[k_u]'(Nat.lt_of_succ_lt hku_succ_lt),
              ev[k_u + 1]'hku_succ_lt} : Finset (Fin N_pos.n)) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hwm_V₁ : w_m ∈ V₁ := by
    obtain ⟨e_c, he_c, htp_ec, hxm_ec⟩ :=
      hAdjInC tp₁ htp₁_mem hev_sub₁ (k_u - 1) hk_pred_succ x_m hxm_ne_u hu_pred_pair hxm_pred_pair
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e_c.image inNpos,
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨he_c, htp_ec⟩),
      Finset.mem_image_of_mem inNpos hxm_ec⟩
  have hwm_V₂ : w_m ∈ V₂ := by
    obtain ⟨e_c, he_c, htp_ec, hxm_ec⟩ :=
      hAdjInC tp₂ htp₂_mem hev_sub₂ (k_u - 1) hk_pred_succ x_m hxm_ne_u hu_pred_pair hxm_pred_pair
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e_c.image inNpos,
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨he_c, htp_ec⟩),
      Finset.mem_image_of_mem inNpos hxm_ec⟩
  have hwp_V₁ : w_p ∈ V₁ := by
    obtain ⟨e_c, he_c, htp_ec, hxp_ec⟩ :=
      hAdjInC tp₁ htp₁_mem hev_sub₁ k_u hku_succ_lt x_p hxp_ne_u hu_succ_pair hxp_succ_pair
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e_c.image inNpos,
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨he_c, htp_ec⟩),
      Finset.mem_image_of_mem inNpos hxp_ec⟩
  have hwp_V₂ : w_p ∈ V₂ := by
    obtain ⟨e_c, he_c, htp_ec, hxp_ec⟩ :=
      hAdjInC tp₂ htp₂_mem hev_sub₂ k_u hku_succ_lt x_p hxp_ne_u hu_succ_pair hxp_succ_pair
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e_c.image inNpos,
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨he_c, htp_ec⟩),
      Finset.mem_image_of_mem inNpos hxp_ec⟩
  have hInterV : V₁ ∩ V₂ = {w_m, w_p} := by
    apply Finset.Subset.antisymm
    · intro v_tot hv_inter
      rcases Finset.mem_inter.mp hv_inter with ⟨hv₁, hv₂⟩
      obtain ⟨s₁, hs₁, hv_s₁⟩ := (Finset.mem_filter.mp hv₁).2
      obtain ⟨e_c1, he_c1_C1, rfl⟩ := Finset.mem_image.mp hs₁
      obtain ⟨he_c1, htp_ec1⟩ := Finset.mem_filter.mp he_c1_C1
      obtain ⟨v₁, hv₁_in, hv₁_eq⟩ := Finset.mem_image.mp hv_s₁
      obtain ⟨s₂, hs₂, hv_s₂⟩ := (Finset.mem_filter.mp hv₂).2
      obtain ⟨e_c2, he_c2_C2, rfl⟩ := Finset.mem_image.mp hs₂
      obtain ⟨he_c2, htp_ec2⟩ := Finset.mem_filter.mp he_c2_C2
      obtain ⟨v₂, hv₂_in, hv₂_eq⟩ := Finset.mem_image.mp hv_s₂
      have hv_eq : v₂ = v₁ := hInjN (hv₂_eq.trans hv₁_eq.symm)
      subst v₂
      subst v_tot
      have hu_not_ec1 : u ∉ e_c1 := ((hCu_iff e_c1).mp he_c1).2.1
      have hu_ne_v : u ≠ v₁ := fun h => hu_not_ec1 (h ▸ hv₁_in)
      have hw₁ : π_pos (Pi.single v₁ 1) ∈ zhSimplexCarrier N_raw.n (F_r tp₁) := by
        have h := (htp_mem e_c1 he_c1).2.2 v₁ (Finset.mem_insert_of_mem hv₁_in)
        rwa [htp_ec1] at h
      have hw₂ : π_pos (Pi.single v₁ 1) ∈ zhSimplexCarrier N_raw.n (F_r tp₂) := by
        have h := (htp_mem e_c2 he_c2).2.2 v₁ (Finset.mem_insert_of_mem hv₂_in)
        rwa [htp_ec2] at h
      have hv_inter_supp :
          π_pos (Pi.single v₁ 1) ∈ zhSimplexCarrier N_raw.n (F_r tp₁ ∩ F_r tp₂) := by
        refine ⟨hw₁.1, hw₁.2.1, fun r hr => ?_⟩
        rw [Finset.mem_inter, not_and_or] at hr
        rcases hr with hr1 | hr2
        · exact hw₁.2.2 r hr1
        · exact hw₂.2.2 r hr2
      have hv_ab_supp : π_pos (Pi.single v₁ 1) ∈ zhSimplexCarrier N_raw.n {r_a, r_b} := by
        rwa [hFrInter] at hv_inter_supp
      obtain ⟨f'₁, hf'₁_mem, hf'₁_supp, hf'₁_eq⟩ :=
        (htp_iff tp₁ htp₁_mem e_c1 he_c1).mpr htp_ec1
      have hu_f'₁ : u ∈ pbtcTriFinset f'₁ := by
        rw [hf'₁_eq]; exact Finset.mem_insert_self u e_c1
      have hv_f'₁ : v₁ ∈ pbtcTriFinset f'₁ := by
        rw [hf'₁_eq]; exact Finset.mem_insert_of_mem hv₁_in
      obtain ⟨k, hk, hPair⟩ :=
        hev_conv₁ f'₁ hf'₁_mem hf'₁_supp u hu_f'₁ v₁ hv_f'₁ hu_ne_v hu_ab_supp hv_ab_supp
      have hu_in_pair :
          u ∈ ({ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk} : Finset (Fin N_pos.n)) := by
        rw [← hPair]; exact Finset.mem_insert_self u {v₁}
      have hv_in_pair :
          v₁ ∈ ({ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk} : Finset (Fin N_pos.n)) := by
        rw [← hPair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in_pair hv_in_pair
      rcases hu_in_pair with hu_k | hu_k1
      · have hk_eq : k = k_u := hev_nodup.getElem_inj_iff.mp (hu_k.symm.trans hu_idx.symm)
        rcases hv_in_pair with hv_k | hv_k1
        · exact absurd (hu_k.trans hv_k.symm) hu_ne_v
        · have hv_xp : v₁ = x_p :=
            hv_k1.trans (getElem_congr (rfl : ev = ev) (congrArg (· + 1) hk_eq) hk)
          rw [hv_xp]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self w_p)
      · have hk1_eq : k + 1 = k_u := hev_nodup.getElem_inj_iff.mp (hu_k1.symm.trans hu_idx.symm)
        have hk_pred : k = k_u - 1 := by omega
        rcases hv_in_pair with hv_k | hv_k1
        · have hv_xm : v₁ = x_m :=
            hv_k.trans (getElem_congr (rfl : ev = ev) hk_pred (Nat.lt_of_succ_lt hk))
          rw [hv_xm]
          exact Finset.mem_insert_self w_m {w_p}
        · exact absurd (hu_k1.trans hv_k1.symm) hu_ne_v
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hwm_V₁, hwm_V₂⟩
      · exact Finset.mem_inter.mpr ⟨hwp_V₁, hwp_V₂⟩

  let V_C : Finset (Fin N_tot) := Finset.univ.filter (fun v : Fin N_tot => ∃ s ∈ C_ι, v ∈ s)
  have hDegSum : ∀ v : Fin N_tot,
      (E₁.filter (fun s => v ∈ s)).card + (E₂.filter (fun s => v ∈ s)).card =
        (C_ι.filter (fun s => v ∈ s)).card := by
    intro v
    have hDisjF : Disjoint (E₁.filter (fun s => v ∈ s)) (E₂.filter (fun s => v ∈ s)) :=
      hDisjE.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← Finset.card_union_of_disjoint hDisjF, ← Finset.filter_union, hUnionE]
  have hDegPos₁ : ∀ v ∈ V₁, 1 ≤ (E₁.filter (fun s => v ∈ s)).card := by
    intro v hv
    obtain ⟨s, hs, hvs⟩ := (Finset.mem_filter.mp hv).2
    exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hvs⟩⟩
  have hDegPos₂ : ∀ v ∈ V₂, 1 ≤ (E₂.filter (fun s => v ∈ s)).card := by
    intro v hv
    obtain ⟨s, hs, hvs⟩ := (Finset.mem_filter.mp hv).2
    exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hvs⟩⟩
  have hDegZero₁ : ∀ v ∉ V₁, (E₁.filter (fun s => v ∈ s)).card = 0 := by
    intro v hv
    have hEmp : E₁.filter (fun s => v ∈ s) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro s hs hvs
      exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, s, hs, hvs⟩)
    rw [hEmp, Finset.card_empty]
  have hDegZero₂ : ∀ v ∉ V₂, (E₂.filter (fun s => v ∈ s)).card = 0 := by
    intro v hv
    have hEmp : E₂.filter (fun s => v ∈ s) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro s hs hvs
      exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, s, hs, hvs⟩)
    rw [hEmp, Finset.card_empty]
  have hDeg₁ : ∀ v ∈ V₁,
      (E₁.filter (fun s => v ∈ s)).card = if v = w_m ∨ v = w_p then 1 else 2 := by
    intro v hv₁
    obtain ⟨s, hs, hvs⟩ := (Finset.mem_filter.mp hv₁).2
    have hvC : v ∈ V_C := Finset.mem_filter.mpr ⟨Finset.mem_univ v, s, hE₁_sub hs, hvs⟩
    have hTot : (C_ι.filter (fun s => v ∈ s)).card = 2 := hC_reg2 v hvC
    have hSum := hDegSum v
    have hPos₁ := hDegPos₁ v hv₁
    split_ifs with h_end
    · have hv_inter : v ∈ V₁ ∩ V₂ := by
        rw [hInterV]; simp [h_end]
      have hPos₂ := hDegPos₂ v (Finset.mem_inter.mp hv_inter).2
      omega
    · have hv_not₂ : v ∉ V₂ := by
        intro hv₂
        have hv_inter : v ∈ ({w_m, w_p} : Finset (Fin N_tot)) := by
          rw [← hInterV]; exact Finset.mem_inter.mpr ⟨hv₁, hv₂⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_inter
        exact h_end hv_inter
      have hZ₂ := hDegZero₂ v hv_not₂
      omega
  have hDeg₂ : ∀ v ∈ V₂,
      (E₂.filter (fun s => v ∈ s)).card = if v = w_m ∨ v = w_p then 1 else 2 := by
    intro v hv₂
    obtain ⟨s, hs, hvs⟩ := (Finset.mem_filter.mp hv₂).2
    have hvC : v ∈ V_C := Finset.mem_filter.mpr ⟨Finset.mem_univ v, s, hE₂_sub hs, hvs⟩
    have hTot : (C_ι.filter (fun s => v ∈ s)).card = 2 := hC_reg2 v hvC
    have hSum := hDegSum v
    have hPos₂ := hDegPos₂ v hv₂
    split_ifs with h_end
    · have hv_inter : v ∈ V₁ ∩ V₂ := by
        rw [hInterV]; simp [h_end]
      have hPos₁ := hDegPos₁ v (Finset.mem_inter.mp hv_inter).1
      omega
    · have hv_not₁ : v ∉ V₁ := by
        intro hv₁
        have hv_inter : v ∈ ({w_m, w_p} : Finset (Fin N_tot)) := by
          rw [← hInterV]; exact Finset.mem_inter.mpr ⟨hv₁, hv₂⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_inter
        exact h_end hv_inter
      have hZ₁ := hDegZero₁ v hv_not₁
      omega

  
  have hMakeM₂ : ∀ (f : Finset (Fin N_tot)) (tp : (Fin E × Fin E × Fin E) × Bool),
      tp ∈ secTris →
      tp.1.2.1 = a →
      tp.1.2.2 = b →
      (f = {inGuard tp.1.1, inGuard a, w_m} ∨ f = {inGuard tp.1.1, inGuard a, w_p}) →
      ∃ tp' ∈ secTris,
        let ev' := pfgsEdgeChain N_raw N_pos π_pos (r_of tp'.1.2.1) (r_of tp'.1.2.2)
        ∃ k : ℕ, ∃ hk : k + 1 < ev'.length,
          (u = ev'[k]'(Nat.lt_of_succ_lt hk) ∧
            f = {inGuard tp'.1.1, inGuard tp'.1.2.1, inNpos (ev'[k + 1]'hk)}) ∨
          (u = ev'[k + 1]'hk ∧
            f = {inGuard tp'.1.1, inGuard tp'.1.2.1,
              inNpos (ev'[k]'(Nat.lt_of_succ_lt hk))}) := by
    intro f tp htp he₁ he₂ hf
    rcases tp with ⟨⟨e₀, e₁, e₂⟩, posPar⟩
    dsimp only at he₁ he₂ hf
    subst e₁; subst e₂
    rcases hf with rfl | rfl
    · refine ⟨((e₀, a, b), posPar), htp, k_u - 1, hk_pred_succ, Or.inr ⟨?_, rfl⟩⟩
      exact ((getElem_congr (rfl : ev = ev) (show (k_u - 1) + 1 = k_u by omega) hk_pred_succ).trans hu_idx).symm
    · exact ⟨((e₀, a, b), posPar), htp, k_u, hku_succ_lt, Or.inl ⟨hu_idx.symm, rfl⟩⟩

  have hD₂_iff : ∀ f : Finset (Fin N_tot),
      f ∈ D₂ ↔
        (∃ s ∈ E₁, f = insert (inGuard m₁) s) ∨
        (∃ s ∈ E₂, f = insert (inGuard m₂) s) ∨
        (inGuard m₁ ≠ inGuard a ∧
          (f = {inGuard m₁, inGuard a, w_m} ∨ f = {inGuard m₁, inGuard a, w_p})) ∨
        (inGuard m₂ ≠ inGuard a ∧
          (f = {inGuard m₂, inGuard a, w_m} ∨ f = {inGuard m₂, inGuard a, w_p})) := by
    intro f
    rw [hD₂_master f]
    constructor
    · rintro (hM₁ | hM₂ | hM₃)
      · rcases hM₁ with ⟨e_c, he_c, rfl⟩
        have he_union : e_c ∈ C₁ ∪ C₂ := by rwa [hUnionC]
        rcases Finset.mem_union.mp he_union with he₁ | he₂
        · have htp_ec : tp_of e_c = tp₁ := (Finset.mem_filter.mp he₁).2
          exact Or.inl ⟨e_c.image inNpos, Finset.mem_image_of_mem _ he₁, by rw [htp_ec]⟩
        · have htp_ec : tp_of e_c = tp₂ := (Finset.mem_filter.mp he₂).2
          exact Or.inr (Or.inl ⟨e_c.image inNpos, Finset.mem_image_of_mem _ he₂, by rw [htp_ec]⟩)
      · rcases hM₂ with ⟨⟨⟨e₀, e₁, e₂⟩, posPar⟩, htp, k, hk, hCases⟩
        dsimp only at hk hCases
        have hu_mem' : u ∈ pfgsEdgeChain N_raw N_pos π_pos (r_of e₁) (r_of e₂) := by
          rcases hCases with ⟨hu_k, _⟩ | ⟨hu_k1, _⟩
          · rw [hu_k]; exact List.getElem_mem _
          · rw [hu_k1]; exact List.getElem_mem _
        have hu_supp' :
            π_pos (Pi.single u 1) ∈ zhSimplexCarrier N_raw.n {r_of e₁, r_of e₂} :=
          ((hMemEdgeChain (r_of e₁) (r_of e₂) u).mp hu_mem').2
        have hra_mem : r_a ∈ ({r_of e₁, r_of e₂} : Finset (Fin N_raw.n)) := by
          by_contra hnr
          have h0 := hu_supp'.2.2 r_a hnr
          linarith [hu_pos_a]
        have hrb_mem : r_b ∈ ({r_of e₁, r_of e₂} : Finset (Fin N_raw.n)) := by
          by_contra hnr
          have h0 := hu_supp'.2.2 r_b hnr
          linarith [hu_pos_b]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hra_mem hrb_mem
        have ha_12 : a.val = e₁.val ∨ a.val = e₂.val := by
          rcases hra_mem with h | h
          · exact Or.inl (congrArg Fin.val (hr_inj h))
          · exact Or.inr (congrArg Fin.val (hr_inj h))
        have hb_12 : b.val = e₁.val ∨ b.val = e₂.val := by
          rcases hrb_mem with h | h
          · exact Or.inl (congrArg Fin.val (hr_inj h))
          · exact Or.inr (congrArg Fin.val (hr_inj h))
        obtain ⟨he01, he12⟩ := hSecOrd ((e₀, e₁, e₂), posPar) htp
        dsimp only at he01 he12
        have hab_val : a.val < b.val := Fin.lt_def.mp hab_lt
        have he12_val : e₁.val < e₂.val := Fin.lt_def.mp he12
        have he₁ : e₁ = a := Fin.ext (by omega)
        have he₂ : e₂ = b := Fin.ext (by omega)
        subst e₁; subst e₂
        have hg_ne : inGuard e₀ ≠ inGuard a := fun h => ne_of_lt he01 (hInjG h)
        have hSub_eab : S_E ⊆ triSet ((e₀, a, b), posPar) := by
          intro x hx
          rw [hSE_eq] at hx
          simp only [triSet, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        have htp_12 : ((e₀, a, b), posPar) = tp₁ ∨ ((e₀, a, b), posPar) = tp₂ :=
          (htp_char ((e₀, a, b), posPar)).mp ⟨htp, hSub_eab⟩
        have hf_bridge :
            f = {inGuard e₀, inGuard a, w_m} ∨ f = {inGuard e₀, inGuard a, w_p} := by
          rcases hCases with ⟨hu_k, rfl⟩ | ⟨hu_k1, rfl⟩
          · have hk_eq : k = k_u := hev_nodup.getElem_inj_iff.mp (hu_k.symm.trans hu_idx.symm)
            have hxp_eq : ev[k + 1]'hk = x_p :=
              getElem_congr (rfl : ev = ev) (congrArg (· + 1) hk_eq) hk
            rw [hxp_eq]
            exact Or.inr rfl
          · have hk1_eq : k + 1 = k_u := hev_nodup.getElem_inj_iff.mp (hu_k1.symm.trans hu_idx.symm)
            have hk_pred : k = k_u - 1 := by omega
            have hxm_eq : ev[k]'(Nat.lt_of_succ_lt hk) = x_m :=
              getElem_congr (rfl : ev = ev) hk_pred (Nat.lt_of_succ_lt hk)
            rw [hxm_eq]
            exact Or.inl rfl
        rcases htp_12 with h_eq1 | h_eq2
        · have he0_m1 : e₀ = m₁ := congrArg (fun q => q.1.1) h_eq1
          rw [he0_m1] at hg_ne hf_bridge
          exact Or.inr (Or.inr (Or.inl ⟨hg_ne, hf_bridge⟩))
        · have he0_m2 : e₀ = m₂ := congrArg (fun q => q.1.1) h_eq2
          rw [he0_m2] at hg_ne hf_bridge
          exact Or.inr (Or.inr (Or.inr ⟨hg_ne, hf_bridge⟩))
      · exfalso
        rcases hM₃ with ⟨tp, _htp, hu_eq, _hf⟩
        have hSingle : π_pos (Pi.single u 1) = Pi.single (r_of tp.1.2.2) 1 :=
          (hu_of_iff (r_of tp.1.2.2) u).mpr hu_eq
        have hra_eq : r_a = r_of tp.1.2.2 := by
          by_contra hne
          have h0 : (π_pos (Pi.single u 1)) r_a = 0 := by
            rw [hSingle]; exact Pi.single_eq_of_ne hne 1
          linarith [hu_pos_a]
        have hrb_eq : r_b = r_of tp.1.2.2 := by
          by_contra hne
          have h0 : (π_pos (Pi.single u 1)) r_b = 0 := by
            rw [hSingle]; exact Pi.single_eq_of_ne hne 1
          linarith [hu_pos_b]
        exact hr_ab_ne (hra_eq.trans hrb_eq.symm)
    · rintro (hT₁ | hT₂ | ⟨hm₁, hf₁⟩ | ⟨hm₂, hf₂⟩)
      · rcases hT₁ with ⟨s, hs, rfl⟩
        obtain ⟨e_c, he_c1, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨he_c, htp_ec⟩ := Finset.mem_filter.mp he_c1
        exact Or.inl ⟨e_c, he_c, by rw [htp_ec]⟩
      · rcases hT₂ with ⟨s, hs, rfl⟩
        obtain ⟨e_c, he_c2, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨he_c, htp_ec⟩ := Finset.mem_filter.mp he_c2
        exact Or.inl ⟨e_c, he_c, by rw [htp_ec]⟩
      · obtain ⟨h1a, h1b⟩ := (hSlotPin tp₁ htp₁_mem hSE_sub₁).mp hm₁
        exact Or.inr (Or.inl (hMakeM₂ f tp₁ htp₁_mem h1a h1b hf₁))
      · obtain ⟨h2a, h2b⟩ := (hSlotPin tp₂ htp₂_mem hSE_sub₂).mp hm₂
        exact Or.inr (Or.inl (hMakeM₂ f tp₂ htp₂_mem h2a h2b hf₂))

  exact ⟨a, m₁, m₂, w_m, w_p, E₁, E₂, hE₁_sub, hE₂_sub, hDisjE, hUnionE,
    hw_ne, hInterV, hDeg₁, hDeg₂, hGuardNe, hD₂_iff⟩


theorem pecs_cbvh_pos1_wheel_extract : ∀ {N_tot E : ℕ}
      (N_raw N_pos : ZHCombMan3)
      (π_pos : (Fin N_pos.n → ℝ) →ₗ[ℝ] (Fin N_raw.n → ℝ))
      (secTris : List ((Fin E × Fin E × Fin E) × Bool))
      (inGuard : Fin E → Fin N_tot)
      (inNpos : Fin N_pos.n → Fin N_tot)
      (u : Fin N_pos.n)
      (D₂ : List (Finset (Fin N_tot)))
      (C_u : Finset (Finset (Fin N_pos.n)))
      (r_of : Fin E → Fin N_raw.n)
      (u_of : Fin N_raw.n → Fin N_pos.n)
      (S_E : Finset (Fin E))
      (tp_of : Finset (Fin N_pos.n) → (Fin E × Fin E × Fin E) × Bool),
      Function.Injective inGuard →
      Function.Injective inNpos →
      (∀ (a : Fin E) (x : Fin N_pos.n), inGuard a ≠ inNpos x) →
      (∀ tp ∈ secTris, tp.1.1 < tp.1.2.1 ∧ tp.1.2.1 < tp.1.2.2) →
      (secTris.map (fun tp => ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)))).Nodup →
      (∀ e : Fin E, ∃ tp ∈ secTris, e ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E))) →
      (∀ e : Fin E,
        let trisE := secTris.map (fun tp => ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)))
        let lkEdges := (trisE.filter (fun f => decide (e ∈ f))).map (fun f => f \ {e})
        let lkVerts := Finset.univ.filter (fun q => ∃ s ∈ lkEdges, q ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ∀ q ∈ lkVerts, (lkEdges.filter (fun s => decide (q ∈ s))).length = 2) →
      (∀ e_c : Finset (Fin N_pos.n),
        e_c ∈ C_u ↔ (e_c.card = 2 ∧ u ∉ e_c ∧ N_pos.isBdryFace (insert u e_c))) →
      (let C_ι := C_u.image (Finset.image inNpos)
       let V_C := Finset.univ.filter (fun v : Fin N_tot => ∃ s ∈ C_ι, v ∈ s)
       ∀ v ∈ V_C, (C_ι.filter (fun s => v ∈ s)).card = 2) →
      (∀ F : Finset (Fin N_pos.n),
        N_pos.isBdryFace F ↔
          ∃ f' ∈ pfgsOrientedBdryFaces N_pos, pbtcTriFinset f' = F) →
      (∀ r₁ r₂ : Fin N_raw.n, r₁ ≠ r₂ →
        pfgsEdgeChain N_raw N_pos π_pos r₁ r₂ =
          (pfgsEdgeChain N_raw N_pos π_pos r₂ r₁).reverse) →
      (∀ (F_r : Finset (Fin N_raw.n)) (r_p r_q : Fin N_raw.n),
        N_raw.isBdryFace F_r →
        r_p ∈ F_r →
        r_q ∈ F_r →
        r_p ≠ r_q →
        let ev := pfgsEdgeChain N_raw N_pos π_pos r_p r_q
        2 ≤ ev.length ∧
        ev.Nodup ∧
        (∀ h0 : 0 < ev.length, π_pos (Pi.single (ev[0]'h0) 1) = Pi.single r_p 1) ∧
        (∀ hm : ev.length - 1 < ev.length,
          π_pos (Pi.single (ev[ev.length - 1]'hm) 1) = Pi.single r_q 1) ∧
        (∀ k : ℕ, ∀ hk : k + 1 < ev.length,
          (π_pos (Pi.single (ev[k]'(Nat.lt_of_succ_lt hk)) 1)) r_q <
            (π_pos (Pi.single (ev[k + 1]'hk) 1)) r_q) ∧
        (∀ k : ℕ, ∀ hk : k + 1 < ev.length,
          ∃ f' ∈ pfgsOrientedBdryFaces N_pos,
            (∀ x ∈ [f'.1, f'.2.1, f'.2.2],
              π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n F_r) ∧
            ({ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk} : Finset (Fin N_pos.n)) ⊆
              pbtcTriFinset f') ∧
        (∀ f' ∈ pfgsOrientedBdryFaces N_pos,
          (∀ x ∈ [f'.1, f'.2.1, f'.2.2],
            π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n F_r) →
          ∀ x ∈ pbtcTriFinset f', ∀ y ∈ pbtcTriFinset f',
            x ≠ y →
            π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r_p, r_q} →
            π_pos (Pi.single y 1) ∈ zhSimplexCarrier N_raw.n {r_p, r_q} →
            ∃ k : ℕ, ∃ hk : k + 1 < ev.length,
              ({x, y} : Finset (Fin N_pos.n)) =
                {ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk})) →
      Function.Injective r_of →
      (∀ (r : Fin N_raw.n) (x : Fin N_pos.n),
        π_pos (Pi.single x 1) = Pi.single r 1 ↔ x = u_of r) →
      S_E.card = 1 →
      π_pos (Pi.single u 1) ∈ zhSimplexCarrier N_raw.n (S_E.image r_of) →
      (∀ r ∈ S_E.image r_of, 0 < (π_pos (Pi.single u 1)) r) →
      (∀ tp ∈ secTris,
        N_raw.isBdryFace ({r_of tp.1.1, r_of tp.1.2.1, r_of tp.1.2.2} :
          Finset (Fin N_raw.n))) →
      (∀ e_c ∈ C_u,
        tp_of e_c ∈ secTris ∧
        S_E ⊆ ({(tp_of e_c).1.1, (tp_of e_c).1.2.1, (tp_of e_c).1.2.2} : Finset (Fin E)) ∧
        ∀ x ∈ insert u e_c,
          π_pos (Pi.single x 1) ∈
            zhSimplexCarrier N_raw.n
              ({r_of (tp_of e_c).1.1, r_of (tp_of e_c).1.2.1, r_of (tp_of e_c).1.2.2} :
                Finset (Fin N_raw.n))) →
      (∀ tp ∈ secTris, ∀ e_c ∈ C_u,
        (∃ f' ∈ pfgsOrientedBdryFaces N_pos,
          (∀ x ∈ [f'.1, f'.2.1, f'.2.2],
            π_pos (Pi.single x 1) ∈
              zhSimplexCarrier N_raw.n {r_of tp.1.1, r_of tp.1.2.1, r_of tp.1.2.2}) ∧
          pbtcTriFinset f' = insert u e_c) ↔
        tp_of e_c = tp) →
      (∀ f : Finset (Fin N_tot),
        f ∈ D₂ ↔
          (∃ e_c ∈ C_u, f = insert (inGuard (tp_of e_c).1.1) (e_c.image inNpos)) ∨
          (∃ tp ∈ secTris,
            let ev := pfgsEdgeChain N_raw N_pos π_pos (r_of tp.1.2.1) (r_of tp.1.2.2)
            ∃ k : ℕ, ∃ hk : k + 1 < ev.length,
              (u = ev[k]'(Nat.lt_of_succ_lt hk) ∧
                f = {inGuard tp.1.1, inGuard tp.1.2.1, inNpos (ev[k + 1]'hk)}) ∨
              (u = ev[k + 1]'hk ∧
                f = {inGuard tp.1.1, inGuard tp.1.2.1,
                  inNpos (ev[k]'(Nat.lt_of_succ_lt hk))})) ∨
          (∃ tp ∈ secTris,
            u = u_of (r_of tp.1.2.2) ∧
            f = {inGuard tp.1.1, inGuard tp.1.2.1, inGuard tp.1.2.2})) →
      let C_ι : Finset (Finset (Fin N_tot)) := C_u.image (Finset.image inNpos)
      ∃ (e : Fin E) (S_e : Finset ((Fin E × Fin E × Fin E) × Bool))
        (E_of : ((Fin E × Fin E × Fin E) × Bool) → Finset (Finset (Fin N_tot)))
        (w_of : Fin E → Fin N_tot),
        let N_Sig := Finset.univ.filter (fun q : Fin E =>
          q ≠ e ∧ ∃ tp ∈ S_e, q ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)))
        let V_of := fun tp => Finset.univ.filter (fun v : Fin N_tot => ∃ s ∈ E_of tp, v ∈ s)
        S_e.Nonempty ∧
        (∀ tp ∈ S_e, tp.1.1 < tp.1.2.1 ∧ tp.1.2.1 < tp.1.2.2) ∧
        (∀ tp ∈ S_e, e ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E))) ∧
        (∀ tp₁ ∈ S_e, ∀ tp₂ ∈ S_e,
          ({tp₁.1.1, tp₁.1.2.1, tp₁.1.2.2} : Finset (Fin E)) =
            {tp₂.1.1, tp₂.1.2.1, tp₂.1.2.2} → tp₁ = tp₂) ∧
        (∀ q₁ ∈ N_Sig, ∀ q₂ ∈ N_Sig,
          Relation.ReflTransGen (fun a b =>
            ∃ tp ∈ S_e,
              a ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)) \ {e} ∧
              b ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)) \ {e}) q₁ q₂) ∧
        (∀ q ∈ N_Sig,
          (S_e.filter (fun tp =>
            q ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)))).card = 2) ∧
        (∀ q₁ ∈ N_Sig, ∀ q₂ ∈ N_Sig, w_of q₁ = w_of q₂ → q₁ = q₂) ∧
        C_ι = S_e.biUnion E_of ∧
        (∀ tp ∈ S_e, E_of tp ⊆ C_ι) ∧
        (∀ tp₁ ∈ S_e, ∀ tp₂ ∈ S_e, tp₁ ≠ tp₂ → Disjoint (E_of tp₁) (E_of tp₂)) ∧
        (∀ tp ∈ S_e,
          ∃ q₁ q₂ : Fin E,
            q₁ ≠ q₂ ∧
            ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)) \ {e} = {q₁, q₂} ∧
            w_of q₁ ∈ V_of tp ∧
            w_of q₂ ∈ V_of tp ∧
            ∀ v ∈ V_of tp,
              ((E_of tp).filter (fun s => v ∈ s)).card =
                if v = w_of q₁ ∨ v = w_of q₂ then 1 else 2) ∧
        (∀ tp₁ ∈ S_e, ∀ tp₂ ∈ S_e, tp₁ ≠ tp₂ →
          V_of tp₁ ∩ V_of tp₂ =
            ((({tp₁.1.1, tp₁.1.2.1, tp₁.1.2.2} : Finset (Fin E)) \ {e}) ∩
             (({tp₂.1.1, tp₂.1.2.1, tp₂.1.2.2} : Finset (Fin E)) \ {e})).image w_of) ∧
        (∀ f : Finset (Fin N_tot),
          f ∈ D₂ ↔
            (∃ tp ∈ S_e, ∃ s ∈ E_of tp, f = insert (inGuard tp.1.1) s) ∨
            (∃ tp ∈ S_e, tp.1.2.1 = e ∧ f = {inGuard tp.1.1, inGuard e, w_of tp.1.2.2}) ∨
            (∃ tp ∈ S_e, tp.1.2.2 = e ∧
              (f = {inGuard tp.1.1, inGuard tp.1.2.1, w_of tp.1.2.1} ∨
               f = {inGuard tp.1.1, inGuard tp.1.2.1, inGuard e}))) :=
by
  intro N_tot E N_raw N_pos π_pos secTris inGuard inNpos u D₂ C_u r_of u_of S_E tp_of
    _hInjG hInjN _hDisjGN hSecOrd hSecNodup hSecCov hSecLk
    hCu_iff hC_reg2 hBdryLift hChainRev hEdgeUnord
    hr_inj hu_of_iff hSE1 hu_supp _hu_pos hSecBdry htp_mem htp_iff hD₂_master C_ι

  have hSingletonCarrier : ∀ (w : Fin N_raw.n → ℝ) (r₀ : Fin N_raw.n),
      w ∈ zhSimplexCarrier N_raw.n {r₀} → w = Pi.single r₀ 1 := by
    intro w r₀ hw
    have hw_out : ∀ i : Fin N_raw.n, i ≠ r₀ → w i = 0 := by
      intro i hi
      exact hw.2.2 i (by simp [hi])
    have hw_r₀ : w r₀ = 1 := by
      have hsum := hw.2.1
      rw [Finset.sum_eq_single r₀ (fun b _ hb => hw_out b hb)
        (fun h => absurd (Finset.mem_univ r₀) h)] at hsum
      exact hsum
    ext i
    by_cases hi : i = r₀
    · rw [hi, Pi.single_eq_same]
      exact hw_r₀
    · rw [Pi.single_eq_of_ne hi]
      exact hw_out i hi

  have hSingle_mem : ∀ {s : Finset (Fin N_raw.n)} {r₀ : Fin N_raw.n},
      r₀ ∈ s → (Pi.single r₀ (1 : ℝ) : Fin N_raw.n → ℝ) ∈ zhSimplexCarrier N_raw.n s := by
    intro s r₀ hr₀
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · by_cases h : i = r₀
      · rw [h, Pi.single_eq_same]; norm_num
      · rw [Pi.single_eq_of_ne h]
    · rw [Finset.sum_eq_single r₀]
      · simp
      · intro i _ hne; exact Pi.single_eq_of_ne hne 1
      · intro h; exact absurd (Finset.mem_univ r₀) h
    · have hne : i ≠ r₀ := fun heq => hi (heq ▸ hr₀)
      exact Pi.single_eq_of_ne hne 1

  have hMemEdgeChainCarrier : ∀ (r₁ r₂ : Fin N_raw.n) (x : Fin N_pos.n),
      x ∈ pfgsEdgeChain N_raw N_pos π_pos r₁ r₂ →
      π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂} := by
    intro r₁ r₂ x hx
    unfold pfgsEdgeChain at hx
    have hx_filt := (List.mergeSort_perm _ _).mem_iff.mp hx
    have hx_dec := (List.mem_filter.mp hx_filt).2
    exact (@of_decide_eq_true _ (Classical.propDecidable _) hx_dec).2

  
  obtain ⟨e, hSE_eq⟩ := Finset.card_eq_one.mp hSE1
  have hu_supp_e : π_pos (Pi.single u 1) ∈ zhSimplexCarrier N_raw.n {r_of e} := by
    simpa only [hSE_eq, Finset.image_singleton] using hu_supp
  have hu_unit : π_pos (Pi.single u 1) = Pi.single (r_of e) 1 :=
    hSingletonCarrier (π_pos (Pi.single u 1)) (r_of e) hu_supp_e
  have hu_eq : u = u_of (r_of e) :=
    (hu_of_iff (r_of e) u).mp hu_unit

  let triSet : ((Fin E × Fin E × Fin E) × Bool) → Finset (Fin E) :=
    fun tp => ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E))
  let L_e : List ((Fin E × Fin E × Fin E) × Bool) :=
    secTris.filter (fun tp => decide (e ∈ triSet tp))
  let S_e : Finset ((Fin E × Fin E × Fin E) × Bool) := L_e.toFinset
  let E_of : ((Fin E × Fin E × Fin E) × Bool) → Finset (Finset (Fin N_tot)) :=
    fun tp => (C_u.filter (fun e_c => tp_of e_c = tp)).image (Finset.image inNpos)
  let w_of : Fin E → Fin N_tot :=
    fun q =>
      let ev_q := pfgsEdgeChain N_raw N_pos π_pos (r_of e) (r_of q)
      if h : 1 < ev_q.length then inNpos (ev_q[1]'h) else inNpos u

  let N_Sig : Finset (Fin E) := Finset.univ.filter (fun q : Fin E =>
    q ≠ e ∧ ∃ tp ∈ S_e, q ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)))
  let V_of : ((Fin E × Fin E × Fin E) × Bool) → Finset (Fin N_tot) :=
    fun tp => Finset.univ.filter (fun v : Fin N_tot => ∃ s ∈ E_of tp, v ∈ s)

  have hMem_Se : ∀ tp, tp ∈ S_e ↔ tp ∈ secTris ∧ e ∈ triSet tp := by
    intro tp
    simp only [S_e, L_e, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]

  have htp_e : ∀ e_c ∈ C_u, tp_of e_c ∈ S_e := by
    intro e_c he_c
    obtain ⟨htp_sec, hsub, _⟩ := htp_mem e_c he_c
    rw [hSE_eq, Finset.singleton_subset_iff] at hsub
    exact (hMem_Se (tp_of e_c)).mpr ⟨htp_sec, hsub⟩

  
  have hSe_ne : S_e.Nonempty := by
    obtain ⟨tp₀, htp₀_sec, he_tp₀⟩ := hSecCov e
    exact ⟨tp₀, (hMem_Se tp₀).mpr ⟨htp₀_sec, he_tp₀⟩⟩

  have hSe_ord : ∀ tp ∈ S_e, tp.1.1 < tp.1.2.1 ∧ tp.1.2.1 < tp.1.2.2 :=
    fun tp htp => hSecOrd tp ((hMem_Se tp).mp htp).1

  have hSe_has_e : ∀ tp ∈ S_e, e ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)) :=
    fun tp htp => ((hMem_Se tp).mp htp).2

  have hSec_nodup : secTris.Nodup :=
    List.Nodup.of_map triSet hSecNodup

  have hTri_inj_sec : ∀ tp₁ ∈ secTris, ∀ tp₂ ∈ secTris,
      triSet tp₁ = triSet tp₂ → tp₁ = tp₂ :=
    (List.nodup_map_iff_inj_on hSec_nodup).mp hSecNodup

  have hSe_inj : ∀ tp₁ ∈ S_e, ∀ tp₂ ∈ S_e,
      ({tp₁.1.1, tp₁.1.2.1, tp₁.1.2.2} : Finset (Fin E)) =
        {tp₂.1.1, tp₂.1.2.1, tp₂.1.2.2} → tp₁ = tp₂ :=
    fun tp₁ htp₁ tp₂ htp₂ hEq =>
      hTri_inj_sec tp₁ ((hMem_Se tp₁).mp htp₁).1 tp₂ ((hMem_Se tp₂).mp htp₂).1 hEq

  let trisE := secTris.map triSet
  let lkEdges := (trisE.filter (fun f => decide (e ∈ f))).map (fun f => f \ {e})
  let lkVerts := Finset.univ.filter (fun q : Fin E => ∃ s ∈ lkEdges, q ∈ s)
  have hLk_e : IsSimpleGraphConn lkVerts lkEdges ∧
      ∀ q ∈ lkVerts, (lkEdges.filter (fun s => decide (q ∈ s))).length = 2 :=
    hSecLk e

  have hLkEdges_eq : lkEdges = L_e.map (fun tp => triSet tp \ {e}) := by
    dsimp only [lkEdges, trisE, L_e]
    rw [List.filter_map, List.map_map]
    rfl

  have hNSig_eq : N_Sig = lkVerts := by
    ext q
    simp only [N_Sig, lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hq_ne, tp, htp_Se, hq_tp⟩
      refine ⟨triSet tp \ {e}, ?_,
        Finset.mem_sdiff.mpr ⟨hq_tp, Finset.notMem_singleton.mpr hq_ne⟩⟩
      rw [hLkEdges_eq]
      exact List.mem_map.mpr ⟨tp, List.mem_toFinset.mp htp_Se, rfl⟩
    · rintro ⟨s, hs_lk, hq_s⟩
      rw [hLkEdges_eq, List.mem_map] at hs_lk
      rcases hs_lk with ⟨tp, htp_L, rfl⟩
      rcases Finset.mem_sdiff.mp hq_s with ⟨hq_tp, hq_ne_sing⟩
      exact ⟨Finset.notMem_singleton.mp hq_ne_sing, tp, List.mem_toFinset.mpr htp_L, hq_tp⟩

  have hNSig_conn : ∀ q₁ ∈ N_Sig, ∀ q₂ ∈ N_Sig,
      Relation.ReflTransGen (fun a b =>
        ∃ tp ∈ S_e,
          a ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)) \ {e} ∧
          b ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)) \ {e}) q₁ q₂ := by
    intro q₁ hq₁ q₂ hq₂
    have hq₁_lk : q₁ ∈ lkVerts := hNSig_eq ▸ hq₁
    have hq₂_lk : q₂ ∈ lkVerts := hNSig_eq ▸ hq₂
    have hWalk := hLk_e.1.2 q₁ hq₁_lk q₂ hq₂_lk
    clear hq₂ hq₂_lk
    induction hWalk with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨s, hs_lk, ha, hb⟩
      rw [hLkEdges_eq, List.mem_map] at hs_lk
      rcases hs_lk with ⟨tp, htp_L, rfl⟩
      exact Relation.ReflTransGen.tail ih ⟨tp, List.mem_toFinset.mpr htp_L, ha, hb⟩

  have hNSig_deg2 : ∀ q ∈ N_Sig,
      (S_e.filter (fun tp =>
        q ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)))).card = 2 := by
    intro q hq
    have hq_ne : q ≠ e := (Finset.mem_filter.mp hq).2.1
    have hq_lk : q ∈ lkVerts := hNSig_eq ▸ hq
    have hlen2 : (lkEdges.filter (fun s => decide (q ∈ s))).length = 2 :=
      hLk_e.2 q hq_lk
    rw [hLkEdges_eq, List.filter_map, List.length_map] at hlen2
    have hpred_eq :
        ((fun s : Finset (Fin E) => decide (q ∈ s)) ∘ (fun tp => triSet tp \ {e})) =
        (fun tp => decide (q ∈ triSet tp)) := by
      funext tp
      simp [Function.comp_apply, hq_ne]
    rw [hpred_eq] at hlen2
    have hNodup_L_q : (L_e.filter (fun tp => decide (q ∈ triSet tp))).Nodup :=
      (hSec_nodup.filter _).filter _
    have hFinset_eq :
        (L_e.filter (fun tp => decide (q ∈ triSet tp))).toFinset =
        S_e.filter (fun tp => q ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E))) := by
      ext tp
      simp [S_e, triSet]
    rw [← hFinset_eq, List.toFinset_card_of_nodup hNodup_L_q]
    exact hlen2

  have hRimPair : ∀ tp ∈ S_e,
      ∃ q₁ q₂ : Fin E,
        q₁ ≠ q₂ ∧ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)) \ {e} = {q₁, q₂} := by
    intro tp htp
    let a := tp.1.1
    let b := tp.1.2.1
    let c := tp.1.2.2
    obtain ⟨hab, hbc⟩ := hSe_ord tp htp
    have hab_ne : a ≠ b := ne_of_lt hab
    have hbc_ne : b ≠ c := ne_of_lt hbc
    have hac_ne : a ≠ c := ne_of_lt (lt_trans hab hbc)
    have he_mem : e ∈ ({a, b, c} : Finset (Fin E)) := hSe_has_e tp htp
    simp only [Finset.mem_insert, Finset.mem_singleton] at he_mem
    rcases he_mem with he_a | he_b | he_c
    · refine ⟨b, c, hbc_ne, ?_⟩
      rw [he_a]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hne⟩
        · exact absurd rfl hne
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hab_ne.symm⟩
        · exact ⟨Or.inr (Or.inr rfl), hac_ne.symm⟩
    · refine ⟨a, c, hac_ne, ?_⟩
      rw [he_b]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hne⟩
        · exact Or.inl rfl
        · exact absurd rfl hne
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hab_ne⟩
        · exact ⟨Or.inr (Or.inr rfl), hbc_ne.symm⟩
    · refine ⟨a, b, hab_ne, ?_⟩
      rw [he_c]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hne⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hne
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hac_ne⟩
        · exact ⟨Or.inr (Or.inl rfl), hbc_ne⟩

  
  have hFr_mem_of_triSet : ∀ (tp : (Fin E × Fin E × Fin E) × Bool) (p : Fin E),
      p ∈ triSet tp →
      r_of p ∈ ({r_of tp.1.1, r_of tp.1.2.1, r_of tp.1.2.2} : Finset (Fin N_raw.n)) := by
    intro tp p hp
    simp only [triSet, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    rcases hp with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

  have hSpokeChain : ∀ tp ∈ S_e, ∀ q : Fin E,
      q ∈ triSet tp → q ≠ e →
      let F_r : Finset (Fin N_raw.n) := {r_of tp.1.1, r_of tp.1.2.1, r_of tp.1.2.2}
      let ev_q := pfgsEdgeChain N_raw N_pos π_pos (r_of e) (r_of q)
      2 ≤ ev_q.length ∧
      ev_q.Nodup ∧
      (∀ h0 : 0 < ev_q.length, ev_q[0]'h0 = u) ∧
      (∀ h1 : 1 < ev_q.length,
        w_of q = inNpos (ev_q[1]'h1) ∧
        (0 : ℝ) < (π_pos (Pi.single (ev_q[1]'h1) 1)) (r_of q) ∧
        π_pos (Pi.single (ev_q[1]'h1) 1) ∈ zhSimplexCarrier N_raw.n {r_of e, r_of q}) ∧
      (∃ f' ∈ pfgsOrientedBdryFaces N_pos,
        (∀ x ∈ [f'.1, f'.2.1, f'.2.2],
          π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n F_r) ∧
        ∀ h1 : 1 < ev_q.length,
          ({u, ev_q[1]'h1} : Finset (Fin N_pos.n)) ⊆ pbtcTriFinset f') := by
    intro tp htp q hq_tp hq_ne
    let F_r : Finset (Fin N_raw.n) := {r_of tp.1.1, r_of tp.1.2.1, r_of tp.1.2.2}
    have hFr_bdry : N_raw.isBdryFace F_r := hSecBdry tp ((hMem_Se tp).mp htp).1
    have he_Fr : r_of e ∈ F_r := hFr_mem_of_triSet tp e (hSe_has_e tp htp)
    have hq_Fr : r_of q ∈ F_r := hFr_mem_of_triSet tp q hq_tp
    have hne_rq : r_of e ≠ r_of q := fun h => hq_ne (hr_inj h.symm)
    obtain ⟨h2, hnodup, h0_unit, _, hmono, hsub_f, _⟩ :=
      hEdgeUnord F_r (r_of e) (r_of q) hFr_bdry he_Fr hq_Fr hne_rq
    let ev_q := pfgsEdgeChain N_raw N_pos π_pos (r_of e) (r_of q)
    have h0_lt : 0 < ev_q.length := Nat.lt_of_lt_of_le (by decide : 0 < 2) h2
    have h1_lt : 1 < ev_q.length := Nat.lt_of_lt_of_le (by decide : 1 < 2) h2
    have hev0_eq : ∀ h0 : 0 < ev_q.length, ev_q[0]'h0 = u := by
      intro h0
      have hu0 : ev_q[0]'h0 = u_of (r_of e) :=
        (hu_of_iff (r_of e) (ev_q[0]'h0)).mp (h0_unit h0)
      exact hu0.trans hu_eq.symm
    obtain ⟨f', hf'_mem, hf'_carr, hf'_sub⟩ := hsub_f 0 h1_lt
    refine ⟨h2, hnodup, hev0_eq, ?_, ⟨f', hf'_mem, hf'_carr, ?_⟩⟩
    · intro h1
      have hw_eq : w_of q = inNpos (ev_q[1]'h1) := by
        dsimp only [w_of]
        rw [dif_pos h1]
      have hlt_q : (π_pos (Pi.single (ev_q[0]'h0_lt) 1)) (r_of q) <
          (π_pos (Pi.single (ev_q[1]'h1) 1)) (r_of q) :=
        hmono 0 h1
      rw [h0_unit h0_lt, Pi.single_eq_of_ne hne_rq.symm 1] at hlt_q
      have hcarr1 : π_pos (Pi.single (ev_q[1]'h1) 1) ∈
          zhSimplexCarrier N_raw.n {r_of e, r_of q} :=
        hMemEdgeChainCarrier (r_of e) (r_of q) (ev_q[1]'h1) (List.getElem_mem h1)
      exact ⟨hw_eq, hlt_q, hcarr1⟩
    · intro h1
      have h0' : ev_q[0]'(Nat.lt_of_succ_lt h1_lt) = u := hev0_eq _
      have h1' : ev_q[0 + 1]'h1_lt = ev_q[1]'h1 := rfl
      rw [h0', h1'] at hf'_sub
      exact hf'_sub

  have hw_inj : ∀ q₁ ∈ N_Sig, ∀ q₂ ∈ N_Sig, w_of q₁ = w_of q₂ → q₁ = q₂ := by
    have hSpokeChar : ∀ q ∈ N_Sig, ∃ x_q : Fin N_pos.n,
        w_of q = inNpos x_q ∧
        (0 : ℝ) < (π_pos (Pi.single x_q 1)) (r_of q) ∧
        (∀ r : Fin N_raw.n, r ≠ r_of e → (0 : ℝ) < (π_pos (Pi.single x_q 1)) r → r = r_of q) := by
      intro q hq
      rcases (Finset.mem_filter.mp hq).2 with ⟨hq_ne, tp, htp, hq_tp⟩
      obtain ⟨h2, _, _, hstep1, _⟩ := hSpokeChain tp htp q hq_tp hq_ne
      let ev_q := pfgsEdgeChain N_raw N_pos π_pos (r_of e) (r_of q)
      have h1 : 1 < ev_q.length := Nat.lt_of_lt_of_le (by decide : 1 < 2) h2
      obtain ⟨hw_eq, hpos_q, hcarr⟩ := hstep1 h1
      refine ⟨ev_q[1]'h1, hw_eq, hpos_q, ?_⟩
      intro r hr_ne hpos_r
      have hr_mem : r ∈ ({r_of e, r_of q} : Finset (Fin N_raw.n)) := by
        by_contra hnr
        have hzero := hcarr.2.2 r hnr
        linarith
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
      rcases hr_mem with hr_e | hr_q
      · exact absurd hr_e hr_ne
      · exact hr_q
    intro q₁ hq₁ q₂ hq₂ hw_eq
    have hq₁_ne : q₁ ≠ e := (Finset.mem_filter.mp hq₁).2.1
    have hr₁_ne : r_of q₁ ≠ r_of e := fun h => hq₁_ne (hr_inj h)
    obtain ⟨x₁, hw₁, hpos₁, _⟩ := hSpokeChar q₁ hq₁
    obtain ⟨x₂, hw₂, _, hchar₂⟩ := hSpokeChar q₂ hq₂
    have hx_eq : x₁ = x₂ := hInjN (hw₁.symm.trans (hw_eq.trans hw₂))
    rw [hx_eq] at hpos₁
    exact hr_inj (hchar₂ (r_of q₁) hr₁_ne hpos₁)

  have hEndMem : ∀ tp ∈ S_e, ∀ q ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)) \ {e},
      w_of q ∈ V_of tp := by
    intro tp htp q hq_sdiff
    rcases Finset.mem_sdiff.mp hq_sdiff with ⟨hq_tp, hq_ne_sing⟩
    have hq_ne : q ≠ e := Finset.notMem_singleton.mp hq_ne_sing
    obtain ⟨h2, hnodup, hev0_eq, hstep1, ⟨f', hf'_mem, hf'_carr, hf'_sub⟩⟩ :=
      hSpokeChain tp htp q hq_tp hq_ne
    let ev_q := pfgsEdgeChain N_raw N_pos π_pos (r_of e) (r_of q)
    have h0 : 0 < ev_q.length := Nat.lt_of_lt_of_le (by decide : 0 < 2) h2
    have h1 : 1 < ev_q.length := Nat.lt_of_lt_of_le (by decide : 1 < 2) h2
    let x_q := ev_q[1]'h1
    obtain ⟨hw_eq, _, _⟩ := hstep1 h1
    have hsub_ux : ({u, x_q} : Finset (Fin N_pos.n)) ⊆ pbtcTriFinset f' := hf'_sub h1
    let F := pbtcTriFinset f'
    have hF_bdry : N_pos.isBdryFace F := (hBdryLift F).mpr ⟨f', hf'_mem, rfl⟩
    have hF_card3 : F.card = 3 := hF_bdry.1
    have hu_F : u ∈ F := hsub_ux (by simp)
    have hxq_F : x_q ∈ F := hsub_ux (by simp)
    have hxq_ne_u : x_q ≠ u := by
      intro heq
      have h01 : ev_q[1]'h1 = ev_q[0]'h0 := heq.trans (hev0_eq h0).symm
      have hidx := hnodup.getElem_inj_iff.mp h01
      omega
    let e_c := F.erase u
    have hins_ec : insert u e_c = F := Finset.insert_erase hu_F
    have hu_not_ec : u ∉ e_c := Finset.notMem_erase u F
    have hec_card2 : e_c.card = 2 := by
      dsimp only [e_c]
      rw [Finset.card_erase_of_mem hu_F, hF_card3]
    have he_c : e_c ∈ C_u :=
      (hCu_iff e_c).mpr ⟨hec_card2, hu_not_ec, hins_ec.symm ▸ hF_bdry⟩
    have htp_ec : tp_of e_c = tp :=
      (htp_iff tp ((hMem_Se tp).mp htp).1 e_c he_c).mp
        ⟨f', hf'_mem, hf'_carr, hins_ec.symm⟩
    have hxq_ec : x_q ∈ e_c := Finset.mem_erase.mpr ⟨hxq_ne_u, hxq_F⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, e_c.image inNpos, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨e_c, Finset.mem_filter.mpr ⟨he_c, htp_ec⟩, rfl⟩
    · rw [hw_eq]
      exact Finset.mem_image_of_mem inNpos hxq_ec

  have hV_inter : ∀ tp₁ ∈ S_e, ∀ tp₂ ∈ S_e, tp₁ ≠ tp₂ →
      V_of tp₁ ∩ V_of tp₂ =
        ((({tp₁.1.1, tp₁.1.2.1, tp₁.1.2.2} : Finset (Fin E)) \ {e}) ∩
         (({tp₂.1.1, tp₂.1.2.1, tp₂.1.2.2} : Finset (Fin E)) \ {e})).image w_of := by
    intro tp₁ htp₁ tp₂ htp₂ hne_tp
    let s₁ := triSet tp₁
    let s₂ := triSet tp₂
    let I_rim := (s₁ \ {e}) ∩ (s₂ \ {e})
    ext v_tot
    constructor
    · intro hv_inter
      rcases Finset.mem_inter.mp hv_inter with ⟨hv₁_mem, hv₂_mem⟩
      obtain ⟨s_a, hs_a, hv_sa⟩ := (Finset.mem_filter.mp hv₁_mem).2
      obtain ⟨s_b, hs_b, hv_sb⟩ := (Finset.mem_filter.mp hv₂_mem).2
      rcases Finset.mem_image.mp hs_a with ⟨e₁, he₁_filt, rfl⟩
      rcases Finset.mem_image.mp hs_b with ⟨e₂, he₂_filt, rfl⟩
      rcases Finset.mem_filter.mp he₁_filt with ⟨he₁, htp_e₁⟩
      rcases Finset.mem_filter.mp he₂_filt with ⟨he₂, htp_e₂⟩
      rcases Finset.mem_image.mp hv_sa with ⟨v₁, hv₁_e₁, hv₁_tot⟩
      rcases Finset.mem_image.mp hv_sb with ⟨v₂, hv₂_e₂, hv₂_tot⟩
      have hv₁₂ : v₂ = v₁ := hInjN (hv₂_tot.trans hv₁_tot.symm)
      rw [hv₁₂] at hv₂_e₂
      have hv₁_ne_u : v₁ ≠ u := fun heq => ((hCu_iff e₁).mp he₁).2.1 (heq ▸ hv₁_e₁)
      have hFr_eq : ∀ tp : (Fin E × Fin E × Fin E) × Bool,
          ({r_of tp.1.1, r_of tp.1.2.1, r_of tp.1.2.2} : Finset (Fin N_raw.n)) =
          (triSet tp).image r_of := by
        intro tp
        simp only [triSet, Finset.image_insert, Finset.image_singleton]
      have hv_carr₁ : π_pos (Pi.single v₁ 1) ∈ zhSimplexCarrier N_raw.n (s₁.image r_of) := by
        have hc := (htp_mem e₁ he₁).2.2 v₁ (Finset.mem_insert_of_mem hv₁_e₁)
        rwa [htp_e₁, hFr_eq tp₁] at hc
      have hv_carr₂ : π_pos (Pi.single v₁ 1) ∈ zhSimplexCarrier N_raw.n (s₂.image r_of) := by
        have hc := (htp_mem e₂ he₂).2.2 v₁ (Finset.mem_insert_of_mem hv₂_e₂)
        rwa [htp_e₂, hFr_eq tp₂] at hc
      have hv_carr_inter :
          π_pos (Pi.single v₁ 1) ∈ zhSimplexCarrier N_raw.n ((s₁ ∩ s₂).image r_of) := by
        refine ⟨hv_carr₁.1, hv_carr₁.2.1, fun i hi => ?_⟩
        rw [Finset.image_inter s₁ s₂ hr_inj, Finset.mem_inter, not_and_or] at hi
        rcases hi with hi₁ | hi₂
        · exact hv_carr₁.2.2 i hi₁
        · exact hv_carr₂.2.2 i hi₂
      obtain ⟨q₁a, q₁b, hq₁_ne, hs₁_sdiff⟩ := hRimPair tp₁ htp₁
      obtain ⟨q₂a, q₂b, hq₂_ne, hs₂_sdiff⟩ := hRimPair tp₂ htp₂
      have hs₁_card2 : (s₁ \ {e}).card = 2 := by
        dsimp only [s₁, triSet]
        rw [hs₁_sdiff, Finset.card_pair hq₁_ne]
      have hs₂_card2 : (s₂ \ {e}).card = 2 := by
        dsimp only [s₂, triSet]
        rw [hs₂_sdiff, Finset.card_pair hq₂_ne]
      have hI_le2 : I_rim.card ≤ 2 := by
        calc I_rim.card ≤ (s₁ \ {e}).card := Finset.card_le_card Finset.inter_subset_left
          _ = 2 := hs₁_card2
      have hI_ne2 : I_rim.card ≠ 2 := by
        intro hI2
        have hEq₁ : I_rim = s₁ \ {e} :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have hEq₂ : I_rim = s₂ \ {e} :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        have hsdiff_eq : s₁ \ {e} = s₂ \ {e} := hEq₁.symm.trans hEq₂
        have hs₁_ins : insert e (s₁ \ {e}) = s₁ := by
          rw [Finset.sdiff_singleton_eq_erase]
          exact Finset.insert_erase (hSe_has_e tp₁ htp₁)
        have hs₂_ins : insert e (s₂ \ {e}) = s₂ := by
          rw [Finset.sdiff_singleton_eq_erase]
          exact Finset.insert_erase (hSe_has_e tp₂ htp₂)
        have hs₁₂ : s₁ = s₂ := by rw [← hs₁_ins, hsdiff_eq, hs₂_ins]
        exact hne_tp (hSe_inj tp₁ htp₁ tp₂ htp₂ hs₁₂)
      have hI_cases : I_rim.card = 0 ∨ I_rim.card = 1 := by omega
      rcases hI_cases with hI0 | hI1
      · exfalso
        have hI_emp : I_rim = ∅ := Finset.card_eq_zero.mp hI0
        have hs_inter_e : s₁ ∩ s₂ = {e} := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_singleton]
          constructor
          · rintro ⟨hx₁, hx₂⟩
            by_contra hxe
            have hx_I : x ∈ I_rim :=
              Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx₁, Finset.notMem_singleton.mpr hxe⟩,
                Finset.mem_sdiff.mpr ⟨hx₂, Finset.notMem_singleton.mpr hxe⟩⟩
            rw [hI_emp] at hx_I
            exact Finset.notMem_empty x hx_I
          · rintro rfl
            exact ⟨hSe_has_e tp₁ htp₁, hSe_has_e tp₂ htp₂⟩
        rw [hs_inter_e, Finset.image_singleton] at hv_carr_inter
        have hv₁_unit := hSingletonCarrier (π_pos (Pi.single v₁ 1)) (r_of e) hv_carr_inter
        have hv₁_eq_u : v₁ = u := ((hu_of_iff (r_of e) v₁).mp hv₁_unit).trans hu_eq.symm
        exact hv₁_ne_u hv₁_eq_u
      · obtain ⟨q, hI_eq_q⟩ := Finset.card_eq_one.mp hI1
        have hq_I : q ∈ I_rim := by rw [hI_eq_q]; exact Finset.mem_singleton_self q
        have hq_s₁_sdiff : q ∈ s₁ \ {e} := (Finset.mem_inter.mp hq_I).1
        rcases Finset.mem_sdiff.mp hq_s₁_sdiff with ⟨hq_s₁, hq_ne_sing⟩
        have hq_ne : q ≠ e := Finset.notMem_singleton.mp hq_ne_sing
        have hs_inter_eq : s₁ ∩ s₂ = {e, q} := by
          ext x
          constructor
          · intro hx
            rcases Finset.mem_inter.mp hx with ⟨hx₁, hx₂⟩
            by_cases hxe : x = e
            · exact Finset.mem_insert.mpr (Or.inl hxe)
            · have hx_I : x ∈ I_rim :=
                Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx₁, Finset.notMem_singleton.mpr hxe⟩,
                  Finset.mem_sdiff.mpr ⟨hx₂, Finset.notMem_singleton.mpr hxe⟩⟩
              rw [hI_eq_q, Finset.mem_singleton] at hx_I
              exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hx_I))
          · intro hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hSe_has_e tp₁ htp₁, hSe_has_e tp₂ htp₂⟩
            · exact Finset.mem_inter.mpr
                ⟨hq_s₁, (Finset.mem_sdiff.mp (Finset.mem_inter.mp hq_I).2).1⟩
        rw [hs_inter_eq, Finset.image_insert, Finset.image_singleton] at hv_carr_inter
        have hu_carr_eq : π_pos (Pi.single u 1) ∈ zhSimplexCarrier N_raw.n {r_of e, r_of q} := by
          rw [hu_unit]
          exact hSingle_mem (by simp)
        let F_r₁ : Finset (Fin N_raw.n) := {r_of tp₁.1.1, r_of tp₁.1.2.1, r_of tp₁.1.2.2}
        have htp₁_sec : tp₁ ∈ secTris := ((hMem_Se tp₁).mp htp₁).1
        have hFr₁_bdry : N_raw.isBdryFace F_r₁ := hSecBdry tp₁ htp₁_sec
        have he_Fr₁ : r_of e ∈ F_r₁ := hFr_mem_of_triSet tp₁ e (hSe_has_e tp₁ htp₁)
        have hq_Fr₁ : r_of q ∈ F_r₁ := hFr_mem_of_triSet tp₁ q hq_s₁
        have hne_rq : r_of e ≠ r_of q := fun h => hq_ne (hr_inj h.symm)
        obtain ⟨h2_ev, hnodup_ev, _, _, _, _, hconv_ev⟩ :=
          hEdgeUnord F_r₁ (r_of e) (r_of q) hFr₁_bdry he_Fr₁ hq_Fr₁ hne_rq
        obtain ⟨_, _, hev0_eq, hstep1, _⟩ := hSpokeChain tp₁ htp₁ q hq_s₁ hq_ne
        let ev_q := pfgsEdgeChain N_raw N_pos π_pos (r_of e) (r_of q)
        have h0_ev : 0 < ev_q.length := Nat.lt_of_lt_of_le (by decide : 0 < 2) h2_ev
        have h1_ev : 1 < ev_q.length := Nat.lt_of_lt_of_le (by decide : 1 < 2) h2_ev
        obtain ⟨f'₁, hf'₁_mem, hf'₁_carr, hf'₁_set⟩ :=
          (htp_iff tp₁ htp₁_sec e₁ he₁).mpr htp_e₁
        have hu_f'₁ : u ∈ pbtcTriFinset f'₁ := by rw [hf'₁_set]; exact Finset.mem_insert_self u e₁
        have hv₁_f'₁ : v₁ ∈ pbtcTriFinset f'₁ := by
          rw [hf'₁_set]; exact Finset.mem_insert_of_mem hv₁_e₁
        obtain ⟨k, hk, hpair_eq⟩ :=
          hconv_ev f'₁ hf'₁_mem hf'₁_carr u hu_f'₁ v₁ hv₁_f'₁ hv₁_ne_u.symm hu_carr_eq hv_carr_inter
        have hu_pair : u ∈ ({ev_q[k]'(Nat.lt_of_succ_lt hk), ev_q[k + 1]'hk} : Finset (Fin N_pos.n)) := by
          rw [← hpair_eq]; exact Finset.mem_insert_self u {v₁}
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_pair
        have hk0 : k = 0 := by
          rcases hu_pair with hu_k | hu_k1
          · have h0k : ev_q[0]'h0_ev = ev_q[k]'(Nat.lt_of_succ_lt hk) :=
              (hev0_eq h0_ev).trans hu_k
            exact (hnodup_ev.getElem_inj_iff.mp h0k).symm
          · exfalso
            have h0k1 : ev_q[0]'h0_ev = ev_q[k + 1]'hk := (hev0_eq h0_ev).trans hu_k1
            have := hnodup_ev.getElem_inj_iff.mp h0k1
            omega
        subst hk0
        have hv₁_pair : v₁ ∈ ({ev_q[0]'(Nat.lt_of_succ_lt hk), ev_q[0 + 1]'hk} : Finset (Fin N_pos.n)) := by
          rw [← hpair_eq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv₁_pair
        have hv₁_ev1 : v₁ = ev_q[1]'h1_ev := by
          rcases hv₁_pair with hv₁_0 | hv₁_1
          · exact absurd (hv₁_0.trans (hev0_eq _)) hv₁_ne_u
          · exact hv₁_1
        have hwq_eq : w_of q = v_tot := by
          rw [(hstep1 h1_ev).1, ← hv₁_ev1, hv₁_tot]
        change v_tot ∈ I_rim.image w_of
        rw [hI_eq_q, Finset.image_singleton, Finset.mem_singleton]
        exact hwq_eq.symm
    · intro hv_img
      change v_tot ∈ I_rim.image w_of at hv_img
      rcases Finset.mem_image.mp hv_img with ⟨q, hq_I, rfl⟩
      rcases Finset.mem_inter.mp hq_I with ⟨hq₁, hq₂⟩
      exact Finset.mem_inter.mpr ⟨hEndMem tp₁ htp₁ q hq₁, hEndMem tp₂ htp₂ q hq₂⟩

  
  have hRevIdx : ∀ (l : List (Fin N_pos.n)) (h2 : 2 ≤ l.length),
      l.reverse[l.reverse.length - 1]'(by rw [List.length_reverse]; omega) =
        l[0]'(by omega) ∧
      l.reverse[l.reverse.length - 2]'(by rw [List.length_reverse]; omega) =
        l[1]'(by omega) := by
    intro l h2
    constructor <;> · simp only [List.getElem_reverse, List.length_reverse]; congr 1; omega

  have hEqRevIdx : ∀ (l₁ l₂ : List (Fin N_pos.n)),
      l₁ = l₂.reverse → ∀ h2 : 2 ≤ l₂.length,
      (∀ hm1 : l₁.length - 1 < l₁.length, ∀ h0 : 0 < l₂.length,
        l₁[l₁.length - 1]'hm1 = l₂[0]'h0) ∧
      (∀ hm2 : l₁.length - 2 < l₁.length, ∀ h1 : 1 < l₂.length,
        l₁[l₁.length - 2]'hm2 = l₂[1]'h1) := by
    rintro _ l₂ rfl h2
    exact ⟨fun _ _ => (hRevIdx l₂ h2).1, fun _ _ => (hRevIdx l₂ h2).2⟩

  have hD₂_iff : ∀ f : Finset (Fin N_tot),
      f ∈ D₂ ↔
        (∃ tp ∈ S_e, ∃ s ∈ E_of tp, f = insert (inGuard tp.1.1) s) ∨
        (∃ tp ∈ S_e, tp.1.2.1 = e ∧ f = {inGuard tp.1.1, inGuard e, w_of tp.1.2.2}) ∨
        (∃ tp ∈ S_e, tp.1.2.2 = e ∧
          (f = {inGuard tp.1.1, inGuard tp.1.2.1, w_of tp.1.2.1} ∨
           f = {inGuard tp.1.1, inGuard tp.1.2.1, inGuard e})) := by
    intro f
    rw [hD₂_master f]
    constructor
    · rintro (⟨e_c, he_c, hf⟩ | ⟨tp, htp_sec, k, hk, h22⟩ | ⟨tp, htp_sec, hu2, hf⟩)
      · left
        refine ⟨tp_of e_c, htp_e e_c he_c, e_c.image inNpos, ?_, hf⟩
        exact Finset.mem_image.mpr ⟨e_c, Finset.mem_filter.mpr ⟨he_c, rfl⟩, rfl⟩
      · rcases tp with ⟨⟨e₀, e₁, e₂⟩, posPar⟩
        dsimp only at hk h22
        have hu_mem_ev : u ∈ pfgsEdgeChain N_raw N_pos π_pos (r_of e₁) (r_of e₂) := by
          rcases h22 with ⟨hu_k, _⟩ | ⟨hu_k1, _⟩
          · rw [hu_k]; exact List.getElem_mem (Nat.lt_of_succ_lt hk)
          · rw [hu_k1]; exact List.getElem_mem hk
        have hu_carr12 : π_pos (Pi.single u 1) ∈ zhSimplexCarrier N_raw.n {r_of e₁, r_of e₂} :=
          hMemEdgeChainCarrier (r_of e₁) (r_of e₂) u hu_mem_ev
        have he_mem12 : r_of e ∈ ({r_of e₁, r_of e₂} : Finset (Fin N_raw.n)) := by
          by_contra hnr
          have h0 := hu_carr12.2.2 (r_of e) hnr
          rw [hu_unit, Pi.single_eq_same] at h0
          norm_num at h0
        simp only [Finset.mem_insert, Finset.mem_singleton] at he_mem12
        have he_cases : e₁ = e ∨ e₂ = e := by
          rcases he_mem12 with h1 | h2
          · exact Or.inl (hr_inj h1.symm)
          · exact Or.inr (hr_inj h2.symm)
        rcases he_cases with he₁_eq | he₂_eq
        · subst he₁_eq
          let ev := pfgsEdgeChain N_raw N_pos π_pos (r_of e₁) (r_of e₂)
          change k + 1 < ev.length at hk
          have htp_Se : ((e₀, e₁, e₂), posPar) ∈ S_e :=
            (hMem_Se _).mpr ⟨htp_sec, by simp [triSet]⟩
          obtain ⟨_, he₁₂⟩ := hSecOrd ((e₀, e₁, e₂), posPar) htp_sec
          have he₂_ne : e₂ ≠ e₁ := (ne_of_lt he₁₂).symm
          obtain ⟨h2_ev, hnodup_ev, hev0_eq, hstep1, _⟩ :=
            hSpokeChain ((e₀, e₁, e₂), posPar) htp_Se e₂ (by simp [triSet]) he₂_ne
          have h0_ev : 0 < ev.length := Nat.lt_of_lt_of_le (by decide : 0 < 2) h2_ev
          have h1_ev : 1 < ev.length := Nat.lt_of_lt_of_le (by decide : 1 < 2) h2_ev
          rcases h22 with ⟨hu_k, hf⟩ | ⟨hu_k1, _⟩
          · have h0k : ev[0]'h0_ev = ev[k]'(Nat.lt_of_succ_lt hk) :=
              (hev0_eq h0_ev).trans hu_k
            have hk0 : k = 0 := (hnodup_ev.getElem_inj_iff.mp h0k).symm
            subst hk0
            right; left
            refine ⟨((e₀, e₁, e₂), posPar), htp_Se, rfl, ?_⟩
            rw [hf, (hstep1 h1_ev).1]
          · exfalso
            have h0k1 : ev[0]'h0_ev = ev[k + 1]'hk := (hev0_eq h0_ev).trans hu_k1
            have := hnodup_ev.getElem_inj_iff.mp h0k1
            omega
        · subst he₂_eq
          let ev := pfgsEdgeChain N_raw N_pos π_pos (r_of e₁) (r_of e₂)
          change k + 1 < ev.length at hk
          have htp_Se : ((e₀, e₁, e₂), posPar) ∈ S_e :=
            (hMem_Se _).mpr ⟨htp_sec, by simp [triSet]⟩
          obtain ⟨_, he₁₂⟩ := hSecOrd ((e₀, e₁, e₂), posPar) htp_sec
          have he₁_ne : e₁ ≠ e₂ := ne_of_lt he₁₂
          have hr₁₂_ne : r_of e₁ ≠ r_of e₂ := fun h => he₁_ne (hr_inj h)
          let ev_q := pfgsEdgeChain N_raw N_pos π_pos (r_of e₂) (r_of e₁)
          have hRev : ev = ev_q.reverse := hChainRev (r_of e₁) (r_of e₂) hr₁₂_ne
          obtain ⟨h2_q, hnodup_q, hevq0_eq, hstep1_q, _⟩ :=
            hSpokeChain ((e₀, e₁, e₂), posPar) htp_Se e₁ (by simp [triSet]) he₁_ne
          have h0_q : 0 < ev_q.length := Nat.lt_of_lt_of_le (by decide : 0 < 2) h2_q
          have h1_q : 1 < ev_q.length := Nat.lt_of_lt_of_le (by decide : 1 < 2) h2_q
          have h2_ev : 2 ≤ ev.length := by rw [hRev, List.length_reverse]; exact h2_q
          have hnodup_ev : ev.Nodup := by rw [hRev]; exact List.nodup_reverse.mpr hnodup_q
          have hm1 : ev.length - 1 < ev.length := by omega
          have hm2 : ev.length - 2 < ev.length := by omega
          obtain ⟨hLast, hPenult⟩ := hEqRevIdx ev ev_q hRev h2_q
          have hev_last : ev[ev.length - 1]'hm1 = u :=
            (hLast hm1 h0_q).trans (hevq0_eq h0_q)
          have hev_penult : ev[ev.length - 2]'hm2 = ev_q[1]'h1_q :=
            hPenult hm2 h1_q
          rcases h22 with ⟨hu_k, _⟩ | ⟨hu_k1, hf⟩
          · exfalso
            have hlast_k : ev[ev.length - 1]'hm1 = ev[k]'(Nat.lt_of_succ_lt hk) :=
              hev_last.trans hu_k
            have := hnodup_ev.getElem_inj_iff.mp hlast_k
            omega
          · have hlast_k1 : ev[ev.length - 1]'hm1 = ev[k + 1]'hk :=
              hev_last.trans hu_k1
            have hk1_eq : ev.length - 1 = k + 1 := hnodup_ev.getElem_inj_iff.mp hlast_k1
            have hk_eq : k = ev.length - 2 := by omega
            have hevk_eq : ev[k]'(Nat.lt_of_succ_lt hk) = ev_q[1]'h1_q := by
              have hcongr : ev[k]'(Nat.lt_of_succ_lt hk) = ev[ev.length - 2]'hm2 := by
                congr 1
              exact hcongr.trans hev_penult
            right; right
            refine ⟨((e₀, e₁, e₂), posPar), htp_Se, rfl, Or.inl ?_⟩
            rw [hf, hevk_eq, (hstep1_q h1_q).1]
      · have hu2_unit : π_pos (Pi.single u 1) = Pi.single (r_of tp.1.2.2) 1 :=
          (hu_of_iff (r_of tp.1.2.2) u).mpr hu2
        have hSing_eq := congrFun (hu_unit.symm.trans hu2_unit) (r_of e)
        rw [Pi.single_eq_same] at hSing_eq
        have hr_eq : r_of tp.1.2.2 = r_of e := by
          by_contra hne
          rw [Pi.single_eq_of_ne (Ne.symm hne) 1] at hSing_eq
          norm_num at hSing_eq
        have he2_eq : tp.1.2.2 = e := hr_inj hr_eq
        have htp_Se : tp ∈ S_e :=
          (hMem_Se tp).mpr ⟨htp_sec, by simp [triSet, he2_eq]⟩
        right; right
        refine ⟨tp, htp_Se, he2_eq, Or.inr ?_⟩
        rw [hf, he2_eq]
    · rintro (⟨tp, _, s, hs_E, hf⟩ | ⟨tp, htp_Se, he1_eq, hf⟩ |
        ⟨tp, htp_Se, he2_eq, hf_w | hf_g⟩)
      · left
        rcases Finset.mem_image.mp hs_E with ⟨e_c, he_c_filt, rfl⟩
        rcases Finset.mem_filter.mp he_c_filt with ⟨he_c, htp_ec⟩
        exact ⟨e_c, he_c, by rw [hf, htp_ec]⟩
      · right; left
        have htp_sec : tp ∈ secTris := ((hMem_Se tp).mp htp_Se).1
        rcases tp with ⟨⟨e₀, e₁, e₂⟩, posPar⟩
        dsimp only at he1_eq
        subst he1_eq
        obtain ⟨_, he₁₂⟩ := hSecOrd ((e₀, e₁, e₂), posPar) htp_sec
        have he₂_ne : e₂ ≠ e₁ := (ne_of_lt he₁₂).symm
        obtain ⟨h2_ev, _, hev0_eq, hstep1, _⟩ :=
          hSpokeChain ((e₀, e₁, e₂), posPar) htp_Se e₂ (by simp [triSet]) he₂_ne
        let ev := pfgsEdgeChain N_raw N_pos π_pos (r_of e₁) (r_of e₂)
        have h0_ev : 0 < ev.length := Nat.lt_of_lt_of_le (by decide : 0 < 2) h2_ev
        have h1_ev : 1 < ev.length := Nat.lt_of_lt_of_le (by decide : 1 < 2) h2_ev
        refine ⟨((e₀, e₁, e₂), posPar), htp_sec, 0, h1_ev, Or.inl ⟨(hev0_eq h0_ev).symm, ?_⟩⟩
        rw [hf, (hstep1 h1_ev).1]
      · right; left
        have htp_sec : tp ∈ secTris := ((hMem_Se tp).mp htp_Se).1
        rcases tp with ⟨⟨e₀, e₁, e₂⟩, posPar⟩
        dsimp only at he2_eq
        subst he2_eq
        obtain ⟨_, he₁₂⟩ := hSecOrd ((e₀, e₁, e₂), posPar) htp_sec
        have he₁_ne : e₁ ≠ e₂ := ne_of_lt he₁₂
        have hr₁₂_ne : r_of e₁ ≠ r_of e₂ := fun h => he₁_ne (hr_inj h)
        let ev := pfgsEdgeChain N_raw N_pos π_pos (r_of e₁) (r_of e₂)
        let ev_q := pfgsEdgeChain N_raw N_pos π_pos (r_of e₂) (r_of e₁)
        have hRev : ev = ev_q.reverse := hChainRev (r_of e₁) (r_of e₂) hr₁₂_ne
        obtain ⟨h2_q, _, hevq0_eq, hstep1_q, _⟩ :=
          hSpokeChain ((e₀, e₁, e₂), posPar) htp_Se e₁ (by simp [triSet]) he₁_ne
        have h0_q : 0 < ev_q.length := Nat.lt_of_lt_of_le (by decide : 0 < 2) h2_q
        have h1_q : 1 < ev_q.length := Nat.lt_of_lt_of_le (by decide : 1 < 2) h2_q
        have h2_ev : 2 ≤ ev.length := by rw [hRev, List.length_reverse]; exact h2_q
        have hk_lt : (ev.length - 2) + 1 < ev.length := by omega
        have hm1 : ev.length - 1 < ev.length := by omega
        have hm2 : ev.length - 2 < ev.length := by omega
        obtain ⟨hLast, hPenult⟩ := hEqRevIdx ev ev_q hRev h2_q
        have hev_k1 : ev[(ev.length - 2) + 1]'hk_lt = u := by
          have hcongr : ev[(ev.length - 2) + 1]'hk_lt = ev[ev.length - 1]'hm1 := by
            congr 1; omega
          exact hcongr.trans ((hLast hm1 h0_q).trans (hevq0_eq h0_q))
        have hev_k : ev[ev.length - 2]'(Nat.lt_of_succ_lt hk_lt) = ev_q[1]'h1_q :=
          hPenult hm2 h1_q
        refine ⟨((e₀, e₁, e₂), posPar), htp_sec, ev.length - 2, hk_lt,
          Or.inr ⟨hev_k1.symm, ?_⟩⟩
        rw [hf_w, (hstep1_q h1_q).1, hev_k]
      · right; right
        have htp_sec : tp ∈ secTris := ((hMem_Se tp).mp htp_Se).1
        refine ⟨tp, htp_sec, ?_, ?_⟩
        · rw [he2_eq]; exact hu_eq
        · rw [hf_g, he2_eq]

  
  have hE_sub : ∀ tp ∈ S_e, E_of tp ⊆ C_ι := by
    intro tp _ s hs
    rcases Finset.mem_image.mp hs with ⟨e_c, he_c_filt, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp he_c_filt).1

  have hC_eq_biU : C_ι = S_e.biUnion E_of := by
    ext s
    constructor
    · intro hs
      rcases Finset.mem_image.mp hs with ⟨e_c, he_c, rfl⟩
      refine Finset.mem_biUnion.mpr ⟨tp_of e_c, htp_e e_c he_c, ?_⟩
      exact Finset.mem_image.mpr ⟨e_c, Finset.mem_filter.mpr ⟨he_c, rfl⟩, rfl⟩
    · intro hs
      rcases Finset.mem_biUnion.mp hs with ⟨tp, htp, hs_tp⟩
      exact hE_sub tp htp hs_tp

  have hE_disj : ∀ tp₁ ∈ S_e, ∀ tp₂ ∈ S_e, tp₁ ≠ tp₂ → Disjoint (E_of tp₁) (E_of tp₂) := by
    intro tp₁ _ tp₂ _ hne
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    rcases Finset.mem_image.mp hs₁ with ⟨e₁, he₁_filt, he₁_img⟩
    rcases Finset.mem_image.mp hs₂ with ⟨e₂, he₂_filt, he₂_img⟩
    have he₁₂ : e₁ = e₂ := Finset.image_injective hInjN (he₁_img.trans he₂_img.symm)
    have htp₁_eq : tp_of e₁ = tp₁ := (Finset.mem_filter.mp he₁_filt).2
    have htp₂_eq : tp_of e₂ = tp₂ := (Finset.mem_filter.mp he₂_filt).2
    exact hne (htp₁_eq.symm.trans (by rw [he₁₂]; exact htp₂_eq))

  
  have hDegSum2 : ∀ v : Fin N_tot,
      (∃ s ∈ C_ι, v ∈ s) →
      ∑ tp' ∈ S_e, ((E_of tp').filter (fun s => v ∈ s)).card = 2 := by
    intro v hv_ex
    have hv_VC : v ∈ Finset.univ.filter (fun w : Fin N_tot => ∃ s ∈ C_ι, w ∈ s) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ex⟩
    have hcard2 : (C_ι.filter (fun s => v ∈ s)).card = 2 := hC_reg2 v hv_VC
    have hfilt_biU :
        C_ι.filter (fun s => v ∈ s) =
        S_e.biUnion (fun tp' => (E_of tp').filter (fun s => v ∈ s)) := by
      rw [hC_eq_biU, Finset.filter_biUnion]
    have hdisj_filt :
        ∀ x ∈ S_e, ∀ y ∈ S_e, x ≠ y →
          Disjoint ((E_of x).filter (fun s => v ∈ s)) ((E_of y).filter (fun s => v ∈ s)) :=
      fun x hx y hy hxy =>
        (hE_disj x hx y hy hxy).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [hfilt_biU, Finset.card_biUnion hdisj_filt] at hcard2
    exact hcard2

  have hEnds_deg : ∀ tp ∈ S_e,
      ∃ q₁ q₂ : Fin E,
        q₁ ≠ q₂ ∧
        ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)) \ {e} = {q₁, q₂} ∧
        w_of q₁ ∈ V_of tp ∧
        w_of q₂ ∈ V_of tp ∧
        ∀ v ∈ V_of tp,
          ((E_of tp).filter (fun s => v ∈ s)).card =
            if v = w_of q₁ ∨ v = w_of q₂ then 1 else 2 := by
    intro tp htp
    obtain ⟨q₁, q₂, hq_ne, hs_eq⟩ := hRimPair tp htp
    have hq₁_sdiff : q₁ ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)) \ {e} := by
      rw [hs_eq]; exact Finset.mem_insert_self q₁ {q₂}
    have hq₂_sdiff : q₂ ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)) \ {e} := by
      rw [hs_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂)
    have hw₁_V : w_of q₁ ∈ V_of tp := hEndMem tp htp q₁ hq₁_sdiff
    have hw₂_V : w_of q₂ ∈ V_of tp := hEndMem tp htp q₂ hq₂_sdiff
    refine ⟨q₁, q₂, hq_ne, hs_eq, hw₁_V, hw₂_V, ?_⟩
    intro v hv_V
    obtain ⟨s₀, hs₀, hv_s₀⟩ := (Finset.mem_filter.mp hv_V).2
    have hSum2 : ∑ tp' ∈ S_e, ((E_of tp').filter (fun s => v ∈ s)).card = 2 :=
      hDegSum2 v ⟨s₀, hE_sub tp htp hs₀, hv_s₀⟩
    have hd_tp_pos : 1 ≤ ((E_of tp).filter (fun s => v ∈ s)).card :=
      Finset.card_pos.mpr ⟨s₀, Finset.mem_filter.mpr ⟨hs₀, hv_s₀⟩⟩
    have hDegEnd : ∀ q₀ ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)) \ {e},
        v = w_of q₀ → ((E_of tp).filter (fun s => v ∈ s)).card = 1 := by
      intro q₀ hq₀_sdiff hv_eq
      rcases Finset.mem_sdiff.mp hq₀_sdiff with ⟨hq₀_tp, hq₀_ne_sing⟩
      have hq₀_ne : q₀ ≠ e := Finset.notMem_singleton.mp hq₀_ne_sing
      have hq₀_NSig : q₀ ∈ N_Sig :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, hq₀_ne, tp, htp, hq₀_tp⟩
      have hcard_q₀ :
          (S_e.filter (fun tp' =>
            q₀ ∈ ({tp'.1.1, tp'.1.2.1, tp'.1.2.2} : Finset (Fin E)))).card = 2 :=
        hNSig_deg2 q₀ hq₀_NSig
      obtain ⟨tp', htp'_filt, htp'_ne⟩ :=
        Finset.exists_mem_ne (by omega : 1 < (S_e.filter (fun tp' =>
          q₀ ∈ ({tp'.1.1, tp'.1.2.1, tp'.1.2.2} : Finset (Fin E)))).card) tp
      rcases Finset.mem_filter.mp htp'_filt with ⟨htp'_Se, hq₀_tp'⟩
      have hq₀_sdiff' : q₀ ∈ ({tp'.1.1, tp'.1.2.1, tp'.1.2.2} : Finset (Fin E)) \ {e} :=
        Finset.mem_sdiff.mpr ⟨hq₀_tp', hq₀_ne_sing⟩
      have hv_V' : v ∈ V_of tp' := by
        rw [hv_eq]
        exact hEndMem tp' htp'_Se q₀ hq₀_sdiff'
      obtain ⟨s', hs', hv_s'⟩ := (Finset.mem_filter.mp hv_V').2
      have hd_tp'_pos : 1 ≤ ((E_of tp').filter (fun s => v ∈ s)).card :=
        Finset.card_pos.mpr ⟨s', Finset.mem_filter.mpr ⟨hs', hv_s'⟩⟩
      let deg_v : ((Fin E × Fin E × Fin E) × Bool) → ℕ :=
        fun tp'' => ((E_of tp'').filter (fun s => v ∈ s)).card
      have hAddLe : deg_v tp + deg_v tp' ≤ ∑ tp'' ∈ S_e, deg_v tp'' :=
        Finset.add_le_sum (f := deg_v) (fun x _ => Nat.zero_le (deg_v x)) htp htp'_Se htp'_ne.symm
      dsimp only [deg_v] at hAddLe
      rw [hSum2] at hAddLe
      omega
    by_cases hv_end : v = w_of q₁ ∨ v = w_of q₂
    · rw [if_pos hv_end]
      rcases hv_end with hv₁ | hv₂
      · exact hDegEnd q₁ hq₁_sdiff hv₁
      · exact hDegEnd q₂ hq₂_sdiff hv₂
    · rw [if_neg hv_end]
      have hOtherZero : ∀ tp' ∈ S_e, tp' ≠ tp →
          ((E_of tp').filter (fun s => v ∈ s)).card = 0 := by
        intro tp' htp'_Se htp'_ne
        by_contra hne0
        obtain ⟨s', hs'_filt⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
        rcases Finset.mem_filter.mp hs'_filt with ⟨hs', hv_s'⟩
        have hv_V' : v ∈ V_of tp' :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, s', hs', hv_s'⟩
        have hv_int : v ∈ V_of tp ∩ V_of tp' := Finset.mem_inter.mpr ⟨hv_V, hv_V'⟩
        rw [hV_inter tp htp tp' htp'_Se htp'_ne.symm] at hv_int
        rcases Finset.mem_image.mp hv_int with ⟨q, hq_int, hv_wq⟩
        have hq_lhs : q ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)) \ {e} :=
          (Finset.mem_inter.mp hq_int).1
        rw [hs_eq, Finset.mem_insert, Finset.mem_singleton] at hq_lhs
        rcases hq_lhs with rfl | rfl
        · exact hv_end (Or.inl hv_wq.symm)
        · exact hv_end (Or.inr hv_wq.symm)
      rw [Finset.sum_eq_single tp hOtherZero (fun h => absurd htp h)] at hSum2
      exact hSum2

  exact ⟨e, S_e, E_of, w_of,
    hSe_ne, hSe_ord, hSe_has_e, hSe_inj, hNSig_conn, hNSig_deg2,
    hw_inj, hC_eq_biU, hE_sub, hE_disj, hEnds_deg, hV_inter, hD₂_iff⟩


theorem pecs_cbvh_collar_link_nodup_and_strata_extract : ∀ {N_tot E : ℕ}
      (K_f N_raw N_pos : ZHCombMan3) (u_f : Fin K_f.n → ℝ) (c_b : ℝ)
      (π_raw : (Fin N_raw.n → ℝ) →ₗ[ℝ] (Fin K_f.n → ℝ))
      (π_pos : (Fin N_pos.n → ℝ) →ₗ[ℝ] (Fin N_raw.n → ℝ))
      (cutList : List (Fin K_f.n × Fin K_f.n))
      (hLen : cutList.length = E)
      (secTris : List ((Fin E × Fin E × Fin E) × Bool))
      (inGuard : Fin E → Fin N_tot)
      (inNpos : Fin N_pos.n → Fin N_tot)
      (isInner : Bool)
      (B_comp : Set (Fin N_raw.n → ℝ)),
      IsFC1CombMan3 N_raw →
      IsFC1CombMan3 N_pos →
      Set.InjOn π_pos N_pos.carrier →
      PFGSPosBdrySubdivSpec N_raw N_pos π_pos →
      PFGSFCollarData K_f N_raw N_pos u_f c_b π_raw π_pos
        cutList hLen secTris inGuard inNpos isInner B_comp →
      let T_G := @pfgsCollarTets N_tot E K_f N_raw N_pos u_f c_b π_raw π_pos
        cutList hLen secTris inGuard inNpos isInner
      ∀ u : Fin N_pos.n,
        (∃ f_N : Finset (Fin N_pos.n), N_pos.isBdryFace f_N ∧ u ∈ f_N) →
        π_pos (Pi.single u 1) ∈ B_comp →
        let D₂ := (T_G.filter (fun t => decide (inNpos u ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {inNpos u})
        let lk_N := (N_pos.tets.filter (fun t => decide (u ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {u})
        let C_ι : Finset (Finset (Fin N_tot)) :=
          (surf2BdryEdges N_pos.n lk_N).image (Finset.image inNpos)
        let V_C : Finset (Fin N_tot) :=
          Finset.univ.filter (fun v : Fin N_tot => ∃ s ∈ C_ι, v ∈ s)
        D₂.Nodup ∧
        C_ι.Nonempty ∧
        (∀ s ∈ C_ι, s.card = 2) ∧
        (∀ x ∈ V_C, ∀ y ∈ V_C,
          Relation.ReflTransGen (fun a b => ∃ s ∈ C_ι, a ∈ s ∧ b ∈ s) x y) ∧
        (∀ v ∈ V_C, (C_ι.filter (fun s => v ∈ s)).card = 2) ∧
        (∀ a : Fin E, inGuard a ∉ V_C) ∧
        ((∃ e₀ : Fin E,
            ∀ f : Finset (Fin N_tot), f ∈ D₂ ↔ ∃ s ∈ C_ι, f = insert (inGuard e₀) s) ∨
         (∃ (a m₁ m₂ : Fin E) (w_m w_p : Fin N_tot) (E₁ E₂ : Finset (Finset (Fin N_tot))),
            let V₁ := Finset.univ.filter (fun v : Fin N_tot => ∃ s ∈ E₁, v ∈ s)
            let V₂ := Finset.univ.filter (fun v : Fin N_tot => ∃ s ∈ E₂, v ∈ s)
            E₁ ⊆ C_ι ∧
            E₂ ⊆ C_ι ∧
            Disjoint E₁ E₂ ∧
            E₁ ∪ E₂ = C_ι ∧
            w_m ≠ w_p ∧
            V₁ ∩ V₂ = {w_m, w_p} ∧
            (∀ v ∈ V₁,
              (E₁.filter (fun s => v ∈ s)).card = if v = w_m ∨ v = w_p then 1 else 2) ∧
            (∀ v ∈ V₂,
              (E₂.filter (fun s => v ∈ s)).card = if v = w_m ∨ v = w_p then 1 else 2) ∧
            (inGuard m₁ ≠ inGuard a → inGuard m₂ ≠ inGuard a → inGuard m₁ ≠ inGuard m₂) ∧
            (∀ f : Finset (Fin N_tot),
              f ∈ D₂ ↔
                (∃ s ∈ E₁, f = insert (inGuard m₁) s) ∨
                (∃ s ∈ E₂, f = insert (inGuard m₂) s) ∨
                (inGuard m₁ ≠ inGuard a ∧
                  (f = {inGuard m₁, inGuard a, w_m} ∨ f = {inGuard m₁, inGuard a, w_p})) ∨
                (inGuard m₂ ≠ inGuard a ∧
                  (f = {inGuard m₂, inGuard a, w_m} ∨ f = {inGuard m₂, inGuard a, w_p})))) ∨
         (∃ (e : Fin E) (S_e : Finset ((Fin E × Fin E × Fin E) × Bool))
            (E_of : ((Fin E × Fin E × Fin E) × Bool) → Finset (Finset (Fin N_tot)))
            (w_of : Fin E → Fin N_tot),
            let N_Sig := Finset.univ.filter (fun q : Fin E =>
              q ≠ e ∧ ∃ tp ∈ S_e, q ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)))
            let V_of := fun tp => Finset.univ.filter (fun v : Fin N_tot => ∃ s ∈ E_of tp, v ∈ s)
            S_e.Nonempty ∧
            (∀ tp ∈ S_e, tp.1.1 < tp.1.2.1 ∧ tp.1.2.1 < tp.1.2.2) ∧
            (∀ tp ∈ S_e, e ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E))) ∧
            (∀ tp₁ ∈ S_e, ∀ tp₂ ∈ S_e,
              ({tp₁.1.1, tp₁.1.2.1, tp₁.1.2.2} : Finset (Fin E)) =
                {tp₂.1.1, tp₂.1.2.1, tp₂.1.2.2} → tp₁ = tp₂) ∧
            (∀ q₁ ∈ N_Sig, ∀ q₂ ∈ N_Sig,
              Relation.ReflTransGen (fun a b =>
                ∃ tp ∈ S_e,
                  a ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)) \ {e} ∧
                  b ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)) \ {e}) q₁ q₂) ∧
            (∀ q ∈ N_Sig,
              (S_e.filter (fun tp =>
                q ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)))).card = 2) ∧
            (∀ q₁ ∈ N_Sig, ∀ q₂ ∈ N_Sig, w_of q₁ = w_of q₂ → q₁ = q₂) ∧
            C_ι = S_e.biUnion E_of ∧
            (∀ tp ∈ S_e, E_of tp ⊆ C_ι) ∧
            (∀ tp₁ ∈ S_e, ∀ tp₂ ∈ S_e, tp₁ ≠ tp₂ → Disjoint (E_of tp₁) (E_of tp₂)) ∧
            (∀ tp ∈ S_e,
              ∃ q₁ q₂ : Fin E,
                q₁ ≠ q₂ ∧
                ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)) \ {e} = {q₁, q₂} ∧
                w_of q₁ ∈ V_of tp ∧
                w_of q₂ ∈ V_of tp ∧
                ∀ v ∈ V_of tp,
                  ((E_of tp).filter (fun s => v ∈ s)).card =
                    if v = w_of q₁ ∨ v = w_of q₂ then 1 else 2) ∧
            (∀ tp₁ ∈ S_e, ∀ tp₂ ∈ S_e, tp₁ ≠ tp₂ →
              V_of tp₁ ∩ V_of tp₂ =
                ((({tp₁.1.1, tp₁.1.2.1, tp₁.1.2.2} : Finset (Fin E)) \ {e}) ∩
                 (({tp₂.1.1, tp₂.1.2.1, tp₂.1.2.2} : Finset (Fin E)) \ {e})).image w_of) ∧
            (∀ f : Finset (Fin N_tot),
              f ∈ D₂ ↔
                (∃ tp ∈ S_e, ∃ s ∈ E_of tp, f = insert (inGuard tp.1.1) s) ∨
                (∃ tp ∈ S_e, tp.1.2.1 = e ∧ f = {inGuard tp.1.1, inGuard e, w_of tp.1.2.2}) ∨
                (∃ tp ∈ S_e, tp.1.2.2 = e ∧
                  (f = {inGuard tp.1.1, inGuard tp.1.2.1, w_of tp.1.2.1} ∨
                   f = {inGuard tp.1.1, inGuard tp.1.2.1, inGuard e}))))) :=
by
  intro N_tot E K_f N_raw N_pos u_f c_b π_raw π_pos cutList hLen secTris
    inGuard inNpos isInner B_comp hFC1_raw hFC1_pos hInj_pos hSubdiv hCol
  dsimp only
  intro u hu_bdry hu_Bcomp
  obtain ⟨hBdryFaces, hCu_all, hChainRev, hEdgeUnord⟩ :=
    pecs_cbvh_pos_bdry_cycle_and_edge_chain_unord N_raw N_pos π_pos
      hFC1_raw hFC1_pos hInj_pos hSubdiv
  have hEdge4 : ∀ (F_r : Finset (Fin N_raw.n)) (r_p r_q : Fin N_raw.n),
      N_raw.isBdryFace F_r →
      r_p ∈ F_r →
      r_q ∈ F_r →
      r_p ≠ r_q →
      let ev := pfgsEdgeChain N_raw N_pos π_pos r_p r_q
      2 ≤ ev.length ∧
      ev.Nodup ∧
      (∀ h0 : 0 < ev.length, π_pos (Pi.single (ev[0]'h0) 1) = Pi.single r_p 1) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < ev.length,
        (π_pos (Pi.single (ev[k]'(Nat.lt_of_succ_lt hk)) 1)) r_q <
          (π_pos (Pi.single (ev[k + 1]'hk) 1)) r_q) := by
    intro F_r r_p r_q hF hrp hrq hpq
    obtain ⟨hc1, hc2, hc3, _, hc5, _, _⟩ := hEdgeUnord F_r r_p r_q hF hrp hrq hpq
    exact ⟨hc1, hc2, hc3, hc5⟩
  have hCu_u := hCu_all u hu_bdry
  obtain ⟨hNodup, hC_ne, hC_card2, hC_conn, hC_reg2, hDisj_GV,
    r_of, u_of, S_E, tp_of,
    hSE_lo, hSE_hi, hr_inj, hu_of_iff, hu_supp, hu_pos, hSecBdry,
    htp_mem, htp_iff, hD₂_master, hPos3_of_3⟩ :=
    pecs_cbvh_nodup_master_link_and_pos3 K_f N_raw N_pos u_f c_b π_raw π_pos
      cutList hLen secTris inGuard inNpos isInner B_comp
      hFC1_pos hSubdiv hCol hBdryFaces hEdge4 u hu_bdry hu_Bcomp hCu_u
  obtain ⟨hInjG, hInjN, hDisjGN, hSecOrd, hSecNodup, hSecCov, hSecEdge2, _, hSecLk, _, _, _⟩ :=
    hCol
  let T_G := @pfgsCollarTets N_tot E K_f N_raw N_pos u_f c_b π_raw π_pos
    cutList hLen secTris inGuard inNpos isInner
  let D₂ := (T_G.filter (fun t => decide (inNpos u ∈ zhTetFinset t))).map
    (fun t => zhTetFinset t \ {inNpos u})
  let lk_N := (N_pos.tets.filter (fun t => decide (u ∈ zhTetFinset t))).map
    (fun t => zhTetFinset t \ {u})
  let C_u := surf2BdryEdges N_pos.n lk_N
  refine ⟨hNodup, hC_ne, hC_card2, hC_conn, hC_reg2, hDisj_GV, ?_⟩
  have hTri : S_E.card = 3 ∨ S_E.card = 2 ∨ S_E.card = 1 := by omega
  rcases hTri with hSE3 | hSE2 | hSE1
  · exact Or.inl (hPos3_of_3 hSE3)
  · exact Or.inr (Or.inl (pecs_cbvh_pos2_edge_fan_extract
      N_raw N_pos π_pos secTris inGuard inNpos u D₂ C_u r_of u_of S_E tp_of
      hu_bdry hInjG hInjN hDisjGN hSecOrd hSecNodup hSecEdge2
      hCu_u.1 hCu_u.2.1 hC_reg2 hBdryFaces.2 hEdgeUnord
      hr_inj hu_of_iff hSE2 hu_supp hu_pos hSecBdry htp_mem htp_iff hD₂_master))
  · exact Or.inr (Or.inr (pecs_cbvh_pos1_wheel_extract
      N_raw N_pos π_pos secTris inGuard inNpos u D₂ C_u r_of u_of S_E tp_of
      hInjG hInjN hDisjGN hSecOrd hSecNodup hSecCov hSecLk
      hCu_u.2.1 hC_reg2 hBdryFaces.2 hChainRev hEdgeUnord
      hr_inj hu_of_iff hSE1 hu_supp hu_pos hSecBdry htp_mem htp_iff hD₂_master))


theorem pecs_cbvh_two_sector_fan_half_link_disk : ∀ {N : ℕ} (D₂ : List (Finset (Fin N))) (E₁ E₂ : Finset (Finset (Fin N)))
      (g_a g₁ g₂ w_m w_p : Fin N),
      let V₁ := Finset.univ.filter (fun v : Fin N => ∃ s ∈ E₁, v ∈ s)
      let V₂ := Finset.univ.filter (fun v : Fin N => ∃ s ∈ E₂, v ∈ s)
      D₂.Nodup →
      E₁.Nonempty →
      E₂.Nonempty →
      Disjoint E₁ E₂ →
      (∀ s ∈ E₁, s.card = 2) →
      (∀ s ∈ E₂, s.card = 2) →
      w_m ≠ w_p →
      V₁ ∩ V₂ = {w_m, w_p} →
      (∀ x ∈ V₁, ∀ y ∈ V₁,
        Relation.ReflTransGen (fun a b => ∃ s ∈ E₁, a ∈ s ∧ b ∈ s) x y) →
      (∀ x ∈ V₂, ∀ y ∈ V₂,
        Relation.ReflTransGen (fun a b => ∃ s ∈ E₂, a ∈ s ∧ b ∈ s) x y) →
      V₁.card = E₁.card + 1 →
      V₂.card = E₂.card + 1 →
      (∀ v ∈ V₁, (E₁.filter (fun s => v ∈ s)).card = if v = w_m ∨ v = w_p then 1 else 2) →
      (∀ v ∈ V₂, (E₂.filter (fun s => v ∈ s)).card = if v = w_m ∨ v = w_p then 1 else 2) →
      g_a ∉ V₁ ∪ V₂ →
      g₁ ∉ V₁ ∪ V₂ →
      g₂ ∉ V₁ ∪ V₂ →
      (g₁ ≠ g_a → g₂ ≠ g_a → g₁ ≠ g₂) →
      (∀ f : Finset (Fin N),
        f ∈ D₂ ↔
          (∃ s ∈ E₁, f = insert g₁ s) ∨
          (∃ s ∈ E₂, f = insert g₂ s) ∨
          (g₁ ≠ g_a ∧ (f = {g₁, g_a, w_m} ∨ f = {g₁, g_a, w_p})) ∨
          (g₂ ≠ g_a ∧ (f = {g₂, g_a, w_m} ∨ f = {g₂, g_a, w_p}))) →
      PFGSFHalfLinkDisk N D₂ :=
by
  intro N D₂ E₁ E₂ g_a g₁ g₂ w_m w_p V₁ V₂
    hNodup _hE₁_ne _hE₂_ne hDisj hCard₁ hCard₂ hw_ne hInter
    hConn₁ hConn₂ hV₁_card hV₂_card _hDeg₁ _hDeg₂
    hga_not hg₁_not hg₂_not hg_ne hD₂
  let V_C : Finset (Fin N) := V₁ ∪ V₂
  let G : Finset (Fin N) := {g_a, g₁, g₂}
  let G' : Finset (Fin N) := G.erase g_a
  let W : Finset (Fin N) := {w_m, w_p}
  have hSubV₁ : ∀ s ∈ E₁, s ⊆ V₁ := by
    intro s hs v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, s, hs, hv⟩
  have hSubV₂ : ∀ s ∈ E₂, s ⊆ V₂ := by
    intro s hs v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, s, hs, hv⟩
  have hSubVC₁ : ∀ s ∈ E₁, s ⊆ V_C :=
    fun s hs v hv => Finset.mem_union_left V₂ (hSubV₁ s hs hv)
  have hSubVC₂ : ∀ s ∈ E₂, s ⊆ V_C :=
    fun s hs v hv => Finset.mem_union_right V₁ (hSubV₂ s hs hv)
  have hDisjGV : Disjoint G V_C := by
    rw [Finset.disjoint_left]
    intro x hxG hxV
    simp only [G, Finset.mem_insert, Finset.mem_singleton] at hxG
    rcases hxG with rfl | rfl | rfl
    · exact hga_not hxV
    · exact hg₁_not hxV
    · exact hg₂_not hxV
  have hNotVC_of_G : ∀ x ∈ G, x ∉ V_C :=
    fun x hx => Finset.disjoint_left.mp hDisjGV hx
  have hNotG_of_VC : ∀ x ∈ V_C, x ∉ G :=
    fun x hx hxG => hNotVC_of_G x hxG hx
  have hNe_GV : ∀ g ∈ G, ∀ v ∈ V_C, g ≠ v :=
    fun g hg v hv heq => hNotVC_of_G g hg (heq ▸ hv)
  have hg_a_G : g_a ∈ G := by simp [G]
  have hg₁_G : g₁ ∈ G := by simp [G]
  have hg₂_G : g₂ ∈ G := by simp [G]
  have hwm_inter : w_m ∈ V₁ ∩ V₂ := by rw [hInter]; simp
  have hwp_inter : w_p ∈ V₁ ∩ V₂ := by rw [hInter]; simp
  have hwm₁ : w_m ∈ V₁ := (Finset.mem_inter.mp hwm_inter).1
  have hwm₂ : w_m ∈ V₂ := (Finset.mem_inter.mp hwm_inter).2
  have hwp₁ : w_p ∈ V₁ := (Finset.mem_inter.mp hwp_inter).1
  have hwp₂ : w_p ∈ V₂ := (Finset.mem_inter.mp hwp_inter).2
  have hwm_VC : w_m ∈ V_C := Finset.mem_union_left V₂ hwm₁
  have hwp_VC : w_p ∈ V_C := Finset.mem_union_left V₂ hwp₁
  have hW_sub₁ : W ⊆ V₁ := by
    intro x hx
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hW_sub₂ : W ⊆ V₂ := by
    intro x hx
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hW_subC : W ⊆ V_C := fun x hx => Finset.mem_union_left V₂ (hW_sub₁ hx)
  obtain ⟨s₁₀, hs₁₀, hwm_s₁₀⟩ := (Finset.mem_filter.mp hwm₁).2
  obtain ⟨s₂₀, hs₂₀, hwm_s₂₀⟩ := (Finset.mem_filter.mp hwm₂).2
  have hMemG' : ∀ x : Fin N, x ∈ G' ↔ (g₁ ≠ g_a ∧ x = g₁) ∨ (g₂ ≠ g_a ∧ x = g₂) := by
    intro x
    simp only [G', G, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl⟩
      · exact absurd rfl hne
      · exact Or.inl ⟨hne, rfl⟩
      · exact Or.inr ⟨hne, rfl⟩
    · rintro (⟨h1, rfl⟩ | ⟨h2, rfl⟩)
      · exact ⟨h1, Or.inr (Or.inl rfl)⟩
      · exact ⟨h2, Or.inr (Or.inr rfl)⟩
  have hG'_sub : G' ⊆ G := Finset.erase_subset g_a G
  have hG'_card : G'.card + 1 = G.card := Finset.card_erase_add_one hg_a_G
  have hW_card : W.card = 2 := Finset.card_pair hw_ne
  have hVC_card : V_C.card = E₁.card + E₂.card := by
    have hU := Finset.card_union_add_card_inter V₁ V₂
    change V_C.card + (V₁ ∩ V₂).card = V₁.card + V₂.card at hU
    rw [hInter] at hU
    change V_C.card + W.card = V₁.card + V₂.card at hU
    omega
  have hSdiff₁_card : (V₁ \ W).card + 1 = E₁.card := by
    have hS := Finset.card_sdiff_add_card_eq_card hW_sub₁
    omega
  have hSdiff₂_card : (V₂ \ W).card + 1 = E₂.card := by
    have hS := Finset.card_sdiff_add_card_eq_card hW_sub₂
    omega
  have hConeInterVC : ∀ g ∈ G, ∀ s : Finset (Fin N), s ⊆ V_C → (insert g s) ∩ V_C = s := by
    intro g hg s hs
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hzs, hzV⟩
      · exact absurd hzV (hNotVC_of_G z hg)
      · exact hzs
    · intro hzs
      exact ⟨Or.inr hzs, hs hzs⟩
  have hConeInterG : ∀ g ∈ G, ∀ s : Finset (Fin N), s ⊆ V_C → (insert g s) ∩ G = {g} := by
    intro g hg s hs
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hzs, hzG⟩
      · rfl
      · exact absurd hzG (hNotG_of_VC z (hs hzs))
    · rintro rfl
      exact ⟨Or.inl rfl, hg⟩
  have hBridgeInterVC : ∀ x ∈ G', ∀ u ∈ V_C, ({x, g_a, u} : Finset (Fin N)) ∩ V_C = {u} := by
    intro x hx u hu
    have hxG : x ∈ G := hG'_sub hx
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hzV⟩
      · exact absurd hzV (hNotVC_of_G z hxG)
      · exact absurd hzV (hNotVC_of_G z hg_a_G)
      · rfl
    · rintro rfl
      exact ⟨Or.inr (Or.inr rfl), hu⟩
  have hBridgeInterG : ∀ x ∈ G', ∀ u ∈ V_C, ({x, g_a, u} : Finset (Fin N)) ∩ G = {x, g_a} := by
    intro x hx u hu
    have hxG : x ∈ G := hG'_sub hx
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hzG⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hzG (hNotG_of_VC z hu)
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hxG⟩
      · exact ⟨Or.inr (Or.inl rfl), hg_a_G⟩
  have hBridgeInterG' : ∀ x ∈ G', ∀ u ∈ V_C, ({x, g_a, u} : Finset (Fin N)) ∩ G' = {x} := by
    intro x hx u hu
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hzG'⟩
      · rfl
      · exact False.elim ((Finset.mem_erase.mp hzG').1 rfl)
      · exact absurd (hG'_sub hzG') (hNotG_of_VC z hu)
    · rintro rfl
      exact ⟨Or.inl rfl, hx⟩
  have hFaceSub : ∀ f ∈ D₂, f ⊆ G ∪ V_C := by
    intro f hf z hz
    rcases (hD₂ f).mp hf with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ |
        ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩
    · rcases Finset.mem_insert.mp hz with rfl | hzs
      · exact Finset.mem_union_left _ hg₁_G
      · exact Finset.mem_union_right _ (hSubVC₁ s hs hzs)
    · rcases Finset.mem_insert.mp hz with rfl | hzs
      · exact Finset.mem_union_left _ hg₂_G
      · exact Finset.mem_union_right _ (hSubVC₂ s hs hzs)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Finset.mem_union_left _ hg₁_G
      · exact Finset.mem_union_left _ hg_a_G
      · exact Finset.mem_union_right _ hwm_VC
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Finset.mem_union_left _ hg₁_G
      · exact Finset.mem_union_left _ hg_a_G
      · exact Finset.mem_union_right _ hwp_VC
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Finset.mem_union_left _ hg₂_G
      · exact Finset.mem_union_left _ hg_a_G
      · exact Finset.mem_union_right _ hwm_VC
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Finset.mem_union_left _ hg₂_G
      · exact Finset.mem_union_left _ hg_a_G
      · exact Finset.mem_union_right _ hwp_VC
  have hf₁₀_mem : insert g₁ s₁₀ ∈ D₂ := (hD₂ _).mpr (Or.inl ⟨s₁₀, hs₁₀, rfl⟩)
  have hf₂₀_mem : insert g₂ s₂₀ ∈ D₂ := (hD₂ _).mpr (Or.inr (Or.inl ⟨s₂₀, hs₂₀, rfl⟩))
  have hVerts_eq : surf2Verts N D₂ = G ∪ V_C := by
    ext x
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨f, hf, hxf⟩
      exact hFaceSub f hf hxf
    · intro hx
      rcases Finset.mem_union.mp hx with hxG | hxVC
      · simp only [G, Finset.mem_insert, Finset.mem_singleton] at hxG
        rcases hxG with hx_eq | hx_eq | hx_eq <;> rw [hx_eq]
        · by_cases h1 : g₁ = g_a
          · rw [← h1]
            exact ⟨insert g₁ s₁₀, hf₁₀_mem, Finset.mem_insert_self _ _⟩
          · exact ⟨{g₁, g_a, w_m},
              (hD₂ _).mpr (Or.inr (Or.inr (Or.inl ⟨h1, Or.inl rfl⟩))), by simp⟩
        · exact ⟨insert g₁ s₁₀, hf₁₀_mem, Finset.mem_insert_self _ _⟩
        · exact ⟨insert g₂ s₂₀, hf₂₀_mem, Finset.mem_insert_self _ _⟩
      · rcases Finset.mem_union.mp hxVC with hx₁ | hx₂
        · obtain ⟨s, hs, hxs⟩ := (Finset.mem_filter.mp hx₁).2
          exact ⟨insert g₁ s, (hD₂ _).mpr (Or.inl ⟨s, hs, rfl⟩), Finset.mem_insert_of_mem hxs⟩
        · obtain ⟨s, hs, hxs⟩ := (Finset.mem_filter.mp hx₂).2
          exact ⟨insert g₂ s, (hD₂ _).mpr (Or.inr (Or.inl ⟨s, hs, rfl⟩)),
            Finset.mem_insert_of_mem hxs⟩
  have hVerts_card : (surf2Verts N D₂).card = E₁.card + E₂.card + G'.card + 1 := by
    rw [hVerts_eq, Finset.card_union_of_disjoint hDisjGV]
    omega
  let F₁ : Finset (Finset (Fin N)) := E₁.image (insert g₁)
  let F₂ : Finset (Finset (Fin N)) := E₂.image (insert g₂)
  let F_bridge : Finset (Finset (Fin N)) :=
    (G' ×ˢ W).image (fun p => ({p.1, g_a, p.2} : Finset (Fin N)))
  have hFaces_eq : D₂.toFinset = (F₁ ∪ F₂) ∪ F_bridge := by
    ext f
    simp only [List.mem_toFinset, hD₂, F₁, F₂, F_bridge, Finset.mem_union, Finset.mem_image,
      Finset.mem_product, Prod.exists]
    constructor
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨h1, rfl | rfl⟩ | ⟨h2, rfl | rfl⟩)
      · exact Or.inl (Or.inl ⟨s, hs, rfl⟩)
      · exact Or.inl (Or.inr ⟨s, hs, rfl⟩)
      · exact Or.inr ⟨g₁, w_m, ⟨(hMemG' g₁).mpr (Or.inl ⟨h1, rfl⟩), by simp [W]⟩, rfl⟩
      · exact Or.inr ⟨g₁, w_p, ⟨(hMemG' g₁).mpr (Or.inl ⟨h1, rfl⟩), by simp [W]⟩, rfl⟩
      · exact Or.inr ⟨g₂, w_m, ⟨(hMemG' g₂).mpr (Or.inr ⟨h2, rfl⟩), by simp [W]⟩, rfl⟩
      · exact Or.inr ⟨g₂, w_p, ⟨(hMemG' g₂).mpr (Or.inr ⟨h2, rfl⟩), by simp [W]⟩, rfl⟩
    · rintro ((⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨a, b, ⟨ha, hb⟩, rfl⟩)
      · exact Or.inl ⟨s, hs, rfl⟩
      · exact Or.inr (Or.inl ⟨s, hs, rfl⟩)
      · simp only [W, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases (hMemG' a).mp ha with ⟨h1, rfl⟩ | ⟨h2, rfl⟩
        · rcases hb with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl ⟨h1, Or.inl rfl⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨h1, Or.inr rfl⟩))
        · rcases hb with rfl | rfl
          · exact Or.inr (Or.inr (Or.inr ⟨h2, Or.inl rfl⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨h2, Or.inr rfl⟩))
  have hF₁_card : F₁.card = E₁.card := by
    refine Finset.card_image_of_injOn ?_
    intro s hs s' hs' heq
    have h1 := hConeInterVC g₁ hg₁_G s (hSubVC₁ s hs)
    have h2 := hConeInterVC g₁ hg₁_G s' (hSubVC₁ s' hs')
    rw [← h1, ← h2, heq]
  have hF₂_card : F₂.card = E₂.card := by
    refine Finset.card_image_of_injOn ?_
    intro s hs s' hs' heq
    have h1 := hConeInterVC g₂ hg₂_G s (hSubVC₂ s hs)
    have h2 := hConeInterVC g₂ hg₂_G s' (hSubVC₂ s' hs')
    rw [← h1, ← h2, heq]
  have hFbridge_card : F_bridge.card = G'.card * 2 := by
    have hinj : Set.InjOn (fun p : Fin N × Fin N => ({p.1, g_a, p.2} : Finset (Fin N)))
        ↑(G' ×ˢ W) := by
      rintro ⟨x₁, u₁⟩ hp₁ ⟨x₂, u₂⟩ hp₂ heq
      rcases Finset.mem_product.mp hp₁ with ⟨hx₁, hu₁⟩
      rcases Finset.mem_product.mp hp₂ with ⟨hx₂, hu₂⟩
      dsimp only at heq
      have hx_eq : ({x₁} : Finset (Fin N)) = {x₂} := by
        rw [← hBridgeInterG' x₁ hx₁ u₁ (hW_subC hu₁),
          ← hBridgeInterG' x₂ hx₂ u₂ (hW_subC hu₂), heq]
      have hu_eq : ({u₁} : Finset (Fin N)) = {u₂} := by
        rw [← hBridgeInterVC x₁ hx₁ u₁ (hW_subC hu₁),
          ← hBridgeInterVC x₂ hx₂ u₂ (hW_subC hu₂), heq]
      exact Prod.ext (Finset.singleton_inj.mp hx_eq) (Finset.singleton_inj.mp hu_eq)
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, hW_card]
  have hDisj_F₁₂ : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    rcases Finset.mem_image.mp hf₁ with ⟨s₁, hs₁, rfl⟩
    rcases Finset.mem_image.mp hf₂ with ⟨s₂, hs₂, heq⟩
    have hs_eq : s₂ = s₁ := by
      rw [← hConeInterVC g₂ hg₂_G s₂ (hSubVC₂ s₂ hs₂),
        ← hConeInterVC g₁ hg₁_G s₁ (hSubVC₁ s₁ hs₁), heq]
    exact Finset.disjoint_left.mp hDisj hs₁ (hs_eq ▸ hs₂)
  have hDisj_Fcone_bridge : Disjoint (F₁ ∪ F₂) F_bridge := by
    rw [Finset.disjoint_left]
    intro f hf_cone hf_br
    have hcard1 : (f ∩ G).card = 1 := by
      rcases Finset.mem_union.mp hf_cone with hf₁ | hf₂
      · rcases Finset.mem_image.mp hf₁ with ⟨s, hs, rfl⟩
        rw [hConeInterG g₁ hg₁_G s (hSubVC₁ s hs), Finset.card_singleton]
      · rcases Finset.mem_image.mp hf₂ with ⟨s, hs, rfl⟩
        rw [hConeInterG g₂ hg₂_G s (hSubVC₂ s hs), Finset.card_singleton]
    have hcard2 : (f ∩ G).card = 2 := by
      rcases Finset.mem_image.mp hf_br with ⟨⟨x, u⟩, hxu, rfl⟩
      rcases Finset.mem_product.mp hxu with ⟨hx, hu⟩
      rw [hBridgeInterG x hx u (hW_subC hu), Finset.card_pair (Finset.mem_erase.mp hx).1]
    omega
  have hFaces_card : D₂.length = E₁.card + E₂.card + 2 * G'.card := by
    have htf := List.toFinset_card_of_nodup hNodup
    rw [hFaces_eq, Finset.card_union_of_disjoint hDisj_Fcone_bridge,
      Finset.card_union_of_disjoint hDisj_F₁₂, hF₁_card, hF₂_card, hFbridge_card] at htf
    omega
  let E₀₂ : Finset (Finset (Fin N)) := E₁ ∪ E₂
  let E₂₀ : Finset (Finset (Fin N)) := G'.image (fun x => ({x, g_a} : Finset (Fin N)))
  let P₁₁_a : Finset (Fin N × Fin N) := (V₁ \ W).image (fun v => (g₁, v))
  let P₁₁_b : Finset (Fin N × Fin N) := (V₂ \ W).image (fun v => (g₂, v))
  let P₁₁_c : Finset (Fin N × Fin N) := G ×ˢ W
  let P₁₁ : Finset (Fin N × Fin N) := (P₁₁_a ∪ P₁₁_b) ∪ P₁₁_c
  let E₁₁ : Finset (Finset (Fin N)) :=
    P₁₁.image (fun p => ({p.1, p.2} : Finset (Fin N)))
  have hP₁₁_sub : P₁₁ ⊆ G ×ˢ V_C := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpab | hpc
    · rcases Finset.mem_union.mp hpab with hpa | hpb
      · rcases Finset.mem_image.mp hpa with ⟨v, hv, rfl⟩
        exact Finset.mem_product.mpr ⟨hg₁_G, Finset.mem_union_left _ (Finset.mem_sdiff.mp hv).1⟩
      · rcases Finset.mem_image.mp hpb with ⟨v, hv, rfl⟩
        exact Finset.mem_product.mpr ⟨hg₂_G, Finset.mem_union_right _ (Finset.mem_sdiff.mp hv).1⟩
    · rcases Finset.mem_product.mp hpc with ⟨hg, hw⟩
      exact Finset.mem_product.mpr ⟨hg, hW_subC hw⟩
  have hMixedEdge : ∀ g ∈ G, ∀ v ∈ V_C, ∀ f ∈ D₂,
      ({g, v} : Finset (Fin N)) ⊆ f → ({g, v} : Finset (Fin N)) ∈ E₁₁ := by
    intro g hg v hv f hf hsub
    have hgf : g ∈ f := hsub (by simp)
    have hvf : v ∈ f := hsub (by simp)
    by_cases hvW : v ∈ W
    · exact Finset.mem_image.mpr ⟨(g, v),
        Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hg, hvW⟩), rfl⟩
    · rcases (hD₂ f).mp hf with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ |
          ⟨h1, rfl | rfl⟩ | ⟨h2, rfl | rfl⟩
      · have hg_eq : g = g₁ := by
          have hm : g ∈ (insert g₁ s) ∩ G := Finset.mem_inter.mpr ⟨hgf, hg⟩
          rw [hConeInterG g₁ hg₁_G s (hSubVC₁ s hs), Finset.mem_singleton] at hm
          exact hm
        have hvs : v ∈ s := by
          have hm : v ∈ (insert g₁ s) ∩ V_C := Finset.mem_inter.mpr ⟨hvf, hv⟩
          rwa [hConeInterVC g₁ hg₁_G s (hSubVC₁ s hs)] at hm
        subst hg_eq
        refine Finset.mem_image.mpr ⟨(g, v), Finset.mem_union_left _ (Finset.mem_union_left _ ?_), rfl⟩
        exact Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hSubV₁ s hs hvs, hvW⟩, rfl⟩
      · have hg_eq : g = g₂ := by
          have hm : g ∈ (insert g₂ s) ∩ G := Finset.mem_inter.mpr ⟨hgf, hg⟩
          rw [hConeInterG g₂ hg₂_G s (hSubVC₂ s hs), Finset.mem_singleton] at hm
          exact hm
        have hvs : v ∈ s := by
          have hm : v ∈ (insert g₂ s) ∩ V_C := Finset.mem_inter.mpr ⟨hvf, hv⟩
          rwa [hConeInterVC g₂ hg₂_G s (hSubVC₂ s hs)] at hm
        subst hg_eq
        refine Finset.mem_image.mpr ⟨(g, v), Finset.mem_union_left _ (Finset.mem_union_right _ ?_), rfl⟩
        exact Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hSubV₂ s hs hvs, hvW⟩, rfl⟩
      · have hm : v ∈ ({g₁, g_a, w_m} : Finset (Fin N)) ∩ V_C := Finset.mem_inter.mpr ⟨hvf, hv⟩
        rw [hBridgeInterVC g₁ ((hMemG' g₁).mpr (Or.inl ⟨h1, rfl⟩)) w_m hwm_VC,
          Finset.mem_singleton] at hm
        exact absurd (hm ▸ (by simp [W] : w_m ∈ W)) hvW
      · have hm : v ∈ ({g₁, g_a, w_p} : Finset (Fin N)) ∩ V_C := Finset.mem_inter.mpr ⟨hvf, hv⟩
        rw [hBridgeInterVC g₁ ((hMemG' g₁).mpr (Or.inl ⟨h1, rfl⟩)) w_p hwp_VC,
          Finset.mem_singleton] at hm
        exact absurd (hm ▸ (by simp [W] : w_p ∈ W)) hvW
      · have hm : v ∈ ({g₂, g_a, w_m} : Finset (Fin N)) ∩ V_C := Finset.mem_inter.mpr ⟨hvf, hv⟩
        rw [hBridgeInterVC g₂ ((hMemG' g₂).mpr (Or.inr ⟨h2, rfl⟩)) w_m hwm_VC,
          Finset.mem_singleton] at hm
        exact absurd (hm ▸ (by simp [W] : w_m ∈ W)) hvW
      · have hm : v ∈ ({g₂, g_a, w_p} : Finset (Fin N)) ∩ V_C := Finset.mem_inter.mpr ⟨hvf, hv⟩
        rw [hBridgeInterVC g₂ ((hMemG' g₂).mpr (Or.inr ⟨h2, rfl⟩)) w_p hwp_VC,
          Finset.mem_singleton] at hm
        exact absurd (hm ▸ (by simp [W] : w_p ∈ W)) hvW
  have hEdges_eq : surf2Edges N D₂ = (E₀₂ ∪ E₂₀) ∪ E₁₁ := by
    ext e
    simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨he_card, f, hf, he_sub⟩
      obtain ⟨a, b, hab_ne, rfl⟩ := Finset.card_eq_two.mp he_card
      have hab_sub : ({a, b} : Finset (Fin N)) ⊆ G ∪ V_C := fun z hz => hFaceSub f hf (he_sub hz)
      have ha_mem : a ∈ G ∪ V_C := hab_sub (by simp)
      have hb_mem : b ∈ G ∪ V_C := hab_sub (by simp)
      by_cases haG : a ∈ G
      · by_cases hbG : b ∈ G
        · have hsubG : ({a, b} : Finset (Fin N)) ⊆ f ∩ G := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨he_sub (by simp), haG⟩
            · exact Finset.mem_inter.mpr ⟨he_sub (by simp), hbG⟩
          rcases (hD₂ f).mp hf with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ |
              ⟨h1, rfl | rfl⟩ | ⟨h2, rfl | rfl⟩
          · rw [hConeInterG g₁ hg₁_G s (hSubVC₁ s hs)] at hsubG
            have hle := Finset.card_le_card hsubG
            rw [he_card, Finset.card_singleton] at hle; omega
          · rw [hConeInterG g₂ hg₂_G s (hSubVC₂ s hs)] at hsubG
            have hle := Finset.card_le_card hsubG
            rw [he_card, Finset.card_singleton] at hle; omega
          · rw [hBridgeInterG g₁ ((hMemG' g₁).mpr (Or.inl ⟨h1, rfl⟩)) w_m hwm_VC] at hsubG
            have heq := Finset.eq_of_subset_of_card_le hsubG
              (by rw [Finset.card_pair h1, he_card])
            rw [heq]
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨g₁, (hMemG' g₁).mpr (Or.inl ⟨h1, rfl⟩), rfl⟩))
          · rw [hBridgeInterG g₁ ((hMemG' g₁).mpr (Or.inl ⟨h1, rfl⟩)) w_p hwp_VC] at hsubG
            have heq := Finset.eq_of_subset_of_card_le hsubG
              (by rw [Finset.card_pair h1, he_card])
            rw [heq]
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨g₁, (hMemG' g₁).mpr (Or.inl ⟨h1, rfl⟩), rfl⟩))
          · rw [hBridgeInterG g₂ ((hMemG' g₂).mpr (Or.inr ⟨h2, rfl⟩)) w_m hwm_VC] at hsubG
            have heq := Finset.eq_of_subset_of_card_le hsubG
              (by rw [Finset.card_pair h2, he_card])
            rw [heq]
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨g₂, (hMemG' g₂).mpr (Or.inr ⟨h2, rfl⟩), rfl⟩))
          · rw [hBridgeInterG g₂ ((hMemG' g₂).mpr (Or.inr ⟨h2, rfl⟩)) w_p hwp_VC] at hsubG
            have heq := Finset.eq_of_subset_of_card_le hsubG
              (by rw [Finset.card_pair h2, he_card])
            rw [heq]
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨g₂, (hMemG' g₂).mpr (Or.inr ⟨h2, rfl⟩), rfl⟩))
        · have hbVC : b ∈ V_C := (Finset.mem_union.mp hb_mem).resolve_left hbG
          exact Finset.mem_union_right _ (hMixedEdge a haG b hbVC f hf he_sub)
      · have haVC : a ∈ V_C := (Finset.mem_union.mp ha_mem).resolve_left haG
        by_cases hbG : b ∈ G
        · rw [Finset.pair_comm a b] at he_sub ⊢
          exact Finset.mem_union_right _ (hMixedEdge b hbG a haVC f hf he_sub)
        · have hbVC : b ∈ V_C := (Finset.mem_union.mp hb_mem).resolve_left hbG
          have hsubVC : ({a, b} : Finset (Fin N)) ⊆ f ∩ V_C := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨he_sub (by simp), haVC⟩
            · exact Finset.mem_inter.mpr ⟨he_sub (by simp), hbVC⟩
          rcases (hD₂ f).mp hf with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ |
              ⟨h1, rfl | rfl⟩ | ⟨h2, rfl | rfl⟩
          · rw [hConeInterVC g₁ hg₁_G s (hSubVC₁ s hs)] at hsubVC
            have heq := Finset.eq_of_subset_of_card_le hsubVC (by rw [hCard₁ s hs, he_card])
            rw [heq]
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hs))
          · rw [hConeInterVC g₂ hg₂_G s (hSubVC₂ s hs)] at hsubVC
            have heq := Finset.eq_of_subset_of_card_le hsubVC (by rw [hCard₂ s hs, he_card])
            rw [heq]
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hs))
          · rw [hBridgeInterVC g₁ ((hMemG' g₁).mpr (Or.inl ⟨h1, rfl⟩)) w_m hwm_VC] at hsubVC
            have hle := Finset.card_le_card hsubVC
            rw [he_card, Finset.card_singleton] at hle; omega
          · rw [hBridgeInterVC g₁ ((hMemG' g₁).mpr (Or.inl ⟨h1, rfl⟩)) w_p hwp_VC] at hsubVC
            have hle := Finset.card_le_card hsubVC
            rw [he_card, Finset.card_singleton] at hle; omega
          · rw [hBridgeInterVC g₂ ((hMemG' g₂).mpr (Or.inr ⟨h2, rfl⟩)) w_m hwm_VC] at hsubVC
            have hle := Finset.card_le_card hsubVC
            rw [he_card, Finset.card_singleton] at hle; omega
          · rw [hBridgeInterVC g₂ ((hMemG' g₂).mpr (Or.inr ⟨h2, rfl⟩)) w_p hwp_VC] at hsubVC
            have hle := Finset.card_le_card hsubVC
            rw [he_card, Finset.card_singleton] at hle; omega
    · intro he
      rcases Finset.mem_union.mp he with he02_20 | he11
      · rcases Finset.mem_union.mp he02_20 with he02 | he20
        · rcases Finset.mem_union.mp he02 with he1 | he2
          · exact ⟨hCard₁ e he1, insert g₁ e, (hD₂ _).mpr (Or.inl ⟨e, he1, rfl⟩),
              Finset.subset_insert _ _⟩
          · exact ⟨hCard₂ e he2, insert g₂ e, (hD₂ _).mpr (Or.inr (Or.inl ⟨e, he2, rfl⟩)),
              Finset.subset_insert _ _⟩
        · rcases Finset.mem_image.mp he20 with ⟨x, hx, rfl⟩
          refine ⟨Finset.card_pair (Finset.mem_erase.mp hx).1, {x, g_a, w_m}, ?_, ?_⟩
          · rw [← List.mem_toFinset, hFaces_eq]
            exact Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(x, w_m), Finset.mem_product.mpr ⟨hx, by simp [W]⟩, rfl⟩)
          · intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
      · rcases Finset.mem_image.mp he11 with ⟨⟨g, v⟩, hgv, rfl⟩
        rcases Finset.mem_product.mp (hP₁₁_sub hgv) with ⟨hgG, hvVC⟩
        refine ⟨Finset.card_pair (hNe_GV g hgG v hvVC), ?_⟩
        rcases Finset.mem_union.mp hgv with hgab | hgc
        · rcases Finset.mem_union.mp hgab with hga | hgb
          · rcases Finset.mem_image.mp hga with ⟨v', hv', heq_p⟩
            rcases Prod.mk.inj heq_p with ⟨rfl, rfl⟩
            obtain ⟨s, hs, hvs⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv').1).2
            refine ⟨insert g₁ s, (hD₂ _).mpr (Or.inl ⟨s, hs, rfl⟩), ?_⟩
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzv
            · exact Finset.mem_insert_self _ _
            · rw [Finset.mem_singleton.mp hzv]
              exact Finset.mem_insert_of_mem hvs
          · rcases Finset.mem_image.mp hgb with ⟨v', hv', heq_p⟩
            rcases Prod.mk.inj heq_p with ⟨rfl, rfl⟩
            obtain ⟨s, hs, hvs⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv').1).2
            refine ⟨insert g₂ s, (hD₂ _).mpr (Or.inr (Or.inl ⟨s, hs, rfl⟩)), ?_⟩
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzv
            · exact Finset.mem_insert_self _ _
            · rw [Finset.mem_singleton.mp hzv]
              exact Finset.mem_insert_of_mem hvs
        · rcases Finset.mem_product.mp hgc with ⟨hgG', hvW⟩
          simp only [G, Finset.mem_insert, Finset.mem_singleton] at hgG'
          rcases hgG' with rfl | rfl | rfl
          · by_cases h1 : g₁ = g
            · subst h1
              obtain ⟨s, hs, hvs⟩ := (Finset.mem_filter.mp (hW_sub₁ hvW)).2
              refine ⟨insert g₁ s, (hD₂ _).mpr (Or.inl ⟨s, hs, rfl⟩), ?_⟩
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hzv
              · exact Finset.mem_insert_self _ _
              · rw [Finset.mem_singleton.mp hzv]
                exact Finset.mem_insert_of_mem hvs
            · simp only [W, Finset.mem_insert, Finset.mem_singleton] at hvW
              refine ⟨{g₁, g, v}, ?_, ?_⟩
              · rcases hvW with rfl | rfl
                · exact (hD₂ _).mpr (Or.inr (Or.inr (Or.inl ⟨h1, Or.inl rfl⟩)))
                · exact (hD₂ _).mpr (Or.inr (Or.inr (Or.inl ⟨h1, Or.inr rfl⟩)))
              · intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
                rcases hz with rfl | rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
          · obtain ⟨s, hs, hvs⟩ := (Finset.mem_filter.mp (hW_sub₁ hvW)).2
            refine ⟨insert g s, (hD₂ _).mpr (Or.inl ⟨s, hs, rfl⟩), ?_⟩
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzv
            · exact Finset.mem_insert_self _ _
            · rw [Finset.mem_singleton.mp hzv]
              exact Finset.mem_insert_of_mem hvs
          · obtain ⟨s, hs, hvs⟩ := (Finset.mem_filter.mp (hW_sub₂ hvW)).2
            refine ⟨insert g s, (hD₂ _).mpr (Or.inr (Or.inl ⟨s, hs, rfl⟩)), ?_⟩
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzv
            · exact Finset.mem_insert_self _ _
            · rw [Finset.mem_singleton.mp hzv]
              exact Finset.mem_insert_of_mem hvs
  have hE₀₂_interG : ∀ e ∈ E₀₂, (e ∩ G).card = 0 := by
    intro e he
    have heVC : e ⊆ V_C := by
      rcases Finset.mem_union.mp he with he1 | he2
      · exact hSubVC₁ e he1
      · exact hSubVC₂ e he2
    have hEmpty : e ∩ G = ∅ := by
      ext z
      simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hze hzG
      exact hNotG_of_VC z (heVC hze) hzG
    rw [hEmpty, Finset.card_empty]
  have hE₂₀_interG : ∀ e ∈ E₂₀, (e ∩ G).card = 2 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
    have heq : ({x, g_a} : Finset (Fin N)) ∩ G = {x, g_a} := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h => h.1
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hG'_sub hx⟩
        · exact ⟨Or.inr rfl, hg_a_G⟩
    rw [heq, Finset.card_pair (Finset.mem_erase.mp hx).1]
  have hE₁₁_interG : ∀ e ∈ E₁₁, (e ∩ G).card = 1 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨g, v⟩, hgv, rfl⟩
    rcases Finset.mem_product.mp (hP₁₁_sub hgv) with ⟨hgG, hvVC⟩
    have hv_sub : ({v} : Finset (Fin N)) ⊆ V_C := Finset.singleton_subset_iff.mpr hvVC
    rw [hConeInterG g hgG {v} hv_sub, Finset.card_singleton]
  have hDisj_E₀₂_E₂₀ : Disjoint E₀₂ E₂₀ := by
    rw [Finset.disjoint_left]
    intro e he02 he20
    have h0 := hE₀₂_interG e he02
    have h2 := hE₂₀_interG e he20
    omega
  have hDisj_E₀₂₂₀_E₁₁ : Disjoint (E₀₂ ∪ E₂₀) E₁₁ := by
    rw [Finset.disjoint_left]
    intro e he0220 he11
    have h1 := hE₁₁_interG e he11
    rcases Finset.mem_union.mp he0220 with he02 | he20
    · have h0 := hE₀₂_interG e he02; omega
    · have h2 := hE₂₀_interG e he20; omega
  have hE₀₂_card : E₀₂.card = E₁.card + E₂.card :=
    Finset.card_union_of_disjoint hDisj
  have hE₂₀_card : E₂₀.card = G'.card := by
    refine Finset.card_image_of_injOn ?_
    intro x₁ hx₁ x₂ hx₂ heq
    dsimp only at heq
    have hInv : ∀ x ∈ G', ({x, g_a} : Finset (Fin N)) ∩ G' = {x} := by
      intro x hx
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hzG'⟩
        · rfl
        · exact False.elim ((Finset.mem_erase.mp hzG').1 rfl)
      · rintro rfl
        exact ⟨Or.inl rfl, hx⟩
    have hx_eq : ({x₁} : Finset (Fin N)) = {x₂} := by
      rw [← hInv x₁ hx₁, ← hInv x₂ hx₂, heq]
    exact Finset.singleton_inj.mp hx_eq
  have hDisj_Pab : Disjoint P₁₁_a P₁₁_b := by
    rw [Finset.disjoint_left]
    intro p hpa hpb
    rcases Finset.mem_image.mp hpa with ⟨v₁, hv₁, rfl⟩
    rcases Finset.mem_image.mp hpb with ⟨v₂, hv₂, heq⟩
    rcases Prod.mk.inj heq with ⟨_, rfl⟩
    have hv_in : v₂ ∈ V₁ ∩ V₂ :=
      Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hv₁).1, (Finset.mem_sdiff.mp hv₂).1⟩
    rw [hInter] at hv_in
    exact (Finset.mem_sdiff.mp hv₁).2 hv_in
  have hDisj_Pabc : Disjoint (P₁₁_a ∪ P₁₁_b) P₁₁_c := by
    rw [Finset.disjoint_left]
    intro p hpab hpc
    have hpW : p.2 ∈ W := (Finset.mem_product.mp hpc).2
    rcases Finset.mem_union.mp hpab with hpa | hpb
    · rcases Finset.mem_image.mp hpa with ⟨v, hv, rfl⟩
      exact (Finset.mem_sdiff.mp hv).2 hpW
    · rcases Finset.mem_image.mp hpb with ⟨v, hv, rfl⟩
      exact (Finset.mem_sdiff.mp hv).2 hpW
  have hP₁₁_card : P₁₁.card = (V₁ \ W).card + (V₂ \ W).card + G.card * 2 := by
    have hcard_a : P₁₁_a.card = (V₁ \ W).card :=
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    have hcard_b : P₁₁_b.card = (V₂ \ W).card :=
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    have hcard_c : P₁₁_c.card = G.card * 2 := by
      rw [Finset.card_product, hW_card]
    rw [Finset.card_union_of_disjoint hDisj_Pabc,
      Finset.card_union_of_disjoint hDisj_Pab, hcard_a, hcard_b, hcard_c]
  have hE₁₁_card : E₁₁.card = P₁₁.card := by
    refine Finset.card_image_of_injOn ?_
    rintro ⟨g₁', v₁'⟩ hp₁ ⟨g₂', v₂'⟩ hp₂ heq
    rcases Finset.mem_product.mp (hP₁₁_sub hp₁) with ⟨hg₁', hv₁'⟩
    rcases Finset.mem_product.mp (hP₁₁_sub hp₂) with ⟨hg₂', hv₂'⟩
    dsimp only at heq
    have hg_eq : ({g₁'} : Finset (Fin N)) = {g₂'} := by
      rw [← hConeInterG g₁' hg₁' {v₁'} (Finset.singleton_subset_iff.mpr hv₁'),
        ← hConeInterG g₂' hg₂' {v₂'} (Finset.singleton_subset_iff.mpr hv₂'), heq]
    have hv_eq : ({v₁'} : Finset (Fin N)) = {v₂'} := by
      rw [← hConeInterVC g₁' hg₁' {v₁'} (Finset.singleton_subset_iff.mpr hv₁'),
        ← hConeInterVC g₂' hg₂' {v₂'} (Finset.singleton_subset_iff.mpr hv₂'), heq]
    exact Prod.ext (Finset.singleton_inj.mp hg_eq) (Finset.singleton_inj.mp hv_eq)
  have hEdges_card : (surf2Edges N D₂).card = 2 * (E₁.card + E₂.card) + 3 * G'.card := by
    rw [hEdges_eq, Finset.card_union_of_disjoint hDisj_E₀₂₂₀_E₁₁,
      Finset.card_union_of_disjoint hDisj_E₀₂_E₂₀,
      hE₀₂_card, hE₂₀_card, hE₁₁_card, hP₁₁_card]
    omega
  have hEulerEq :
      ((surf2Verts N D₂).card : ℤ) - ((surf2Edges N D₂).card : ℤ) + (D₂.length : ℤ) = 1 := by
    omega
  have hConnOfHub : ∀ (V : Finset (Fin N)) (L : List (Finset (Fin N))) (hub : Fin N),
      hub ∈ V →
      (∀ u ∈ V, Relation.ReflTransGen (fun a b => ∃ c ∈ L, a ∈ c ∧ b ∈ c) u hub) →
      IsSimpleGraphConn V L := by
    intro V L hub hhub hTo
    have hRev : ∀ {x y : Fin N},
        Relation.ReflTransGen (fun a b => ∃ c ∈ L, a ∈ c ∧ b ∈ c) x y →
        Relation.ReflTransGen (fun a b => ∃ c ∈ L, a ∈ c ∧ b ∈ c) y x := by
      intro x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih =>
        rcases hbc with ⟨c, hc, hb, hc'⟩
        exact Relation.ReflTransGen.head ⟨c, hc, hc', hb⟩ ih
    exact ⟨⟨hub, hhub⟩, fun u hu v hv =>
      Relation.ReflTransGen.trans (hTo u hu) (hRev (hTo v hv))⟩
  have hLiftWalk : ∀ (E₀ : Finset (Finset (Fin N))) (L : List (Finset (Fin N))),
      (∀ s ∈ E₀, s ∈ L) →
      ∀ {x y : Fin N},
        Relation.ReflTransGen (fun a b => ∃ s ∈ E₀, a ∈ s ∧ b ∈ s) x y →
        Relation.ReflTransGen (fun a b => ∃ s ∈ L, a ∈ s ∧ b ∈ s) x y := by
    intro E₀ L hSubL x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      rcases hbc with ⟨s, hs, hb, hc⟩
      exact Relation.ReflTransGen.tail ih ⟨s, hSubL s hs, hb, hc⟩
  have hGlobConn : IsSimpleGraphConn (surf2Verts N D₂) D₂ := by
    have hwm_surf : w_m ∈ surf2Verts N D₂ := by
      rw [hVerts_eq]
      exact Finset.mem_union_right _ hwm_VC
    refine hConnOfHub (surf2Verts N D₂) D₂ w_m hwm_surf ?_
    have hg₁_wm : Relation.ReflTransGen (fun a b => ∃ c ∈ D₂, a ∈ c ∧ b ∈ c) g₁ w_m :=
      Relation.ReflTransGen.single
        ⟨insert g₁ s₁₀, hf₁₀_mem, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hwm_s₁₀⟩
    have hg₂_wm : Relation.ReflTransGen (fun a b => ∃ c ∈ D₂, a ∈ c ∧ b ∈ c) g₂ w_m :=
      Relation.ReflTransGen.single
        ⟨insert g₂ s₂₀, hf₂₀_mem, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hwm_s₂₀⟩
    intro u hu
    rw [hVerts_eq] at hu
    rcases Finset.mem_union.mp hu with huG | huVC
    · simp only [G, Finset.mem_insert, Finset.mem_singleton] at huG
      rcases huG with rfl | rfl | rfl
      · by_cases h1 : g₁ = u
        · subst h1; exact hg₁_wm
        · exact Relation.ReflTransGen.single
            ⟨{g₁, u, w_m}, (hD₂ _).mpr (Or.inr (Or.inr (Or.inl ⟨h1, Or.inl rfl⟩))),
              by simp, by simp⟩
      · exact hg₁_wm
      · exact hg₂_wm
    · rcases Finset.mem_union.mp huVC with hu₁ | hu₂
      · obtain ⟨s, hs, hus⟩ := (Finset.mem_filter.mp hu₁).2
        exact Relation.ReflTransGen.head
          ⟨insert g₁ s, (hD₂ _).mpr (Or.inl ⟨s, hs, rfl⟩),
            Finset.mem_insert_of_mem hus, Finset.mem_insert_self _ _⟩ hg₁_wm
      · obtain ⟨s, hs, hus⟩ := (Finset.mem_filter.mp hu₂).2
        exact Relation.ReflTransGen.head
          ⟨insert g₂ s, (hD₂ _).mpr (Or.inr (Or.inl ⟨s, hs, rfl⟩)),
            Finset.mem_insert_of_mem hus, Finset.mem_insert_self _ _⟩ hg₂_wm
  have hMemLkE : ∀ (w : Fin N) (f : Finset (Fin N)),
      f ∈ D₂ → w ∈ f →
      f \ {w} ∈ (D₂.filter (fun f' => decide (w ∈ f'))).map (fun f' => f' \ {w}) := by
    intro w f hf hwf
    exact List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true hwf⟩, rfl⟩
  have hMemSdiffSing : ∀ {a w : Fin N} {f : Finset (Fin N)},
      a ∈ f → a ≠ w → a ∈ f \ {w} :=
    fun haf haw => Finset.mem_sdiff.mpr ⟨haf, fun h => haw (Finset.mem_singleton.mp h)⟩
  have hLkAnchor :
      let lkE := (D₂.filter (fun f => decide (g_a ∈ f))).map (fun f => f \ {g_a})
      let lkV := Finset.univ.filter (fun u => ∃ s ∈ lkE, u ∈ s)
      IsSimpleGraphConn lkV lkE := by
    intro lkE lkV
    have hwm_ne_ga : w_m ≠ g_a := (hNe_GV g_a hg_a_G w_m hwm_VC).symm
    have hwp_ne_ga : w_p ≠ g_a := (hNe_GV g_a hg_a_G w_p hwp_VC).symm
    have hwm_lkV : w_m ∈ lkV := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_cases h1 : g₁ = g_a
      · subst h1
        exact ⟨(insert g₁ s₁₀) \ {g₁},
          hMemLkE g₁ (insert g₁ s₁₀) hf₁₀_mem (Finset.mem_insert_self _ _),
          hMemSdiffSing (Finset.mem_insert_of_mem hwm_s₁₀) hwm_ne_ga⟩
      · have hfb : ({g₁, g_a, w_m} : Finset (Fin N)) ∈ D₂ :=
          (hD₂ _).mpr (Or.inr (Or.inr (Or.inl ⟨h1, Or.inl rfl⟩)))
        exact ⟨({g₁, g_a, w_m} : Finset (Fin N)) \ {g_a},
          hMemLkE g_a _ hfb (by simp), hMemSdiffSing (by simp) hwm_ne_ga⟩
    have hSec₁_eq : g₁ = g_a → ∀ x ∈ V₁,
        Relation.ReflTransGen (fun a b => ∃ s ∈ lkE, a ∈ s ∧ b ∈ s) x w_m := by
      intro h1 x hx
      refine hLiftWalk E₁ lkE ?_ (hConn₁ x hx w_m hwm₁)
      intro s hs
      have hf : insert g_a s ∈ D₂ := h1 ▸ (hD₂ _).mpr (Or.inl ⟨s, hs, rfl⟩)
      have hsdiff : (insert g_a s) \ {g_a} = s := by
        rw [Finset.sdiff_singleton_eq_erase,
          Finset.erase_insert (fun h => hNotVC_of_G g_a hg_a_G (hSubVC₁ s hs h))]
      rw [← hsdiff]
      exact hMemLkE g_a (insert g_a s) hf (Finset.mem_insert_self _ _)
    have hSec₂_eq : g₂ = g_a → ∀ x ∈ V₂,
        Relation.ReflTransGen (fun a b => ∃ s ∈ lkE, a ∈ s ∧ b ∈ s) x w_m := by
      intro h2 x hx
      refine hLiftWalk E₂ lkE ?_ (hConn₂ x hx w_m hwm₂)
      intro s hs
      have hf : insert g_a s ∈ D₂ := h2 ▸ (hD₂ _).mpr (Or.inr (Or.inl ⟨s, hs, rfl⟩))
      have hsdiff : (insert g_a s) \ {g_a} = s := by
        rw [Finset.sdiff_singleton_eq_erase,
          Finset.erase_insert (fun h => hNotVC_of_G g_a hg_a_G (hSubVC₂ s hs h))]
      rw [← hsdiff]
      exact hMemLkE g_a (insert g_a s) hf (Finset.mem_insert_self _ _)
    have hSec₁_ne : g₁ ≠ g_a →
        Relation.ReflTransGen (fun a b => ∃ s ∈ lkE, a ∈ s ∧ b ∈ s) g₁ w_m ∧
        Relation.ReflTransGen (fun a b => ∃ s ∈ lkE, a ∈ s ∧ b ∈ s) w_p w_m := by
      intro h1
      have hfm : ({g₁, g_a, w_m} : Finset (Fin N)) ∈ D₂ :=
        (hD₂ _).mpr (Or.inr (Or.inr (Or.inl ⟨h1, Or.inl rfl⟩)))
      have hfp : ({g₁, g_a, w_p} : Finset (Fin N)) ∈ D₂ :=
        (hD₂ _).mpr (Or.inr (Or.inr (Or.inl ⟨h1, Or.inr rfl⟩)))
      have hg₁_wm : Relation.ReflTransGen (fun a b => ∃ s ∈ lkE, a ∈ s ∧ b ∈ s) g₁ w_m :=
        Relation.ReflTransGen.single
          ⟨({g₁, g_a, w_m} : Finset (Fin N)) \ {g_a}, hMemLkE g_a _ hfm (by simp),
            hMemSdiffSing (by simp) h1, hMemSdiffSing (by simp) hwm_ne_ga⟩
      have hwp_wm : Relation.ReflTransGen (fun a b => ∃ s ∈ lkE, a ∈ s ∧ b ∈ s) w_p w_m :=
        Relation.ReflTransGen.head
          ⟨({g₁, g_a, w_p} : Finset (Fin N)) \ {g_a}, hMemLkE g_a _ hfp (by simp),
            hMemSdiffSing (by simp) hwp_ne_ga, hMemSdiffSing (by simp) h1⟩ hg₁_wm
      exact ⟨hg₁_wm, hwp_wm⟩
    have hSec₂_ne : g₂ ≠ g_a →
        Relation.ReflTransGen (fun a b => ∃ s ∈ lkE, a ∈ s ∧ b ∈ s) g₂ w_m ∧
        Relation.ReflTransGen (fun a b => ∃ s ∈ lkE, a ∈ s ∧ b ∈ s) w_p w_m := by
      intro h2
      have hfm : ({g₂, g_a, w_m} : Finset (Fin N)) ∈ D₂ :=
        (hD₂ _).mpr (Or.inr (Or.inr (Or.inr ⟨h2, Or.inl rfl⟩)))
      have hfp : ({g₂, g_a, w_p} : Finset (Fin N)) ∈ D₂ :=
        (hD₂ _).mpr (Or.inr (Or.inr (Or.inr ⟨h2, Or.inr rfl⟩)))
      have hg₂_wm : Relation.ReflTransGen (fun a b => ∃ s ∈ lkE, a ∈ s ∧ b ∈ s) g₂ w_m :=
        Relation.ReflTransGen.single
          ⟨({g₂, g_a, w_m} : Finset (Fin N)) \ {g_a}, hMemLkE g_a _ hfm (by simp),
            hMemSdiffSing (by simp) h2, hMemSdiffSing (by simp) hwm_ne_ga⟩
      have hwp_wm : Relation.ReflTransGen (fun a b => ∃ s ∈ lkE, a ∈ s ∧ b ∈ s) w_p w_m :=
        Relation.ReflTransGen.head
          ⟨({g₂, g_a, w_p} : Finset (Fin N)) \ {g_a}, hMemLkE g_a _ hfp (by simp),
            hMemSdiffSing (by simp) hwp_ne_ga, hMemSdiffSing (by simp) h2⟩ hg₂_wm
      exact ⟨hg₂_wm, hwp_wm⟩
    refine hConnOfHub lkV lkE w_m hwm_lkV ?_
    intro u hu
    obtain ⟨s', hs', hus'⟩ := (Finset.mem_filter.mp hu).2
    rcases List.mem_map.mp hs' with ⟨f, hf_filt, rfl⟩
    rcases List.mem_filter.mp hf_filt with ⟨hf, hdec⟩
    have hga_f : g_a ∈ f := of_decide_eq_true hdec
    rcases Finset.mem_sdiff.mp hus' with ⟨huf, hu_not_ga⟩
    have hu_ne_ga : u ≠ g_a := fun h => hu_not_ga (Finset.mem_singleton.mpr h)
    rcases (hD₂ f).mp hf with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ |
        ⟨h1, rfl | rfl⟩ | ⟨h2, rfl | rfl⟩
    · have h1 : g₁ = g_a := by
        have hm : g_a ∈ (insert g₁ s) ∩ G := Finset.mem_inter.mpr ⟨hga_f, hg_a_G⟩
        rw [hConeInterG g₁ hg₁_G s (hSubVC₁ s hs), Finset.mem_singleton] at hm
        exact hm.symm
      have hus : u ∈ s := (Finset.mem_insert.mp huf).resolve_left (h1 ▸ hu_ne_ga)
      exact hSec₁_eq h1 u (hSubV₁ s hs hus)
    · have h2 : g₂ = g_a := by
        have hm : g_a ∈ (insert g₂ s) ∩ G := Finset.mem_inter.mpr ⟨hga_f, hg_a_G⟩
        rw [hConeInterG g₂ hg₂_G s (hSubVC₂ s hs), Finset.mem_singleton] at hm
        exact hm.symm
      have hus : u ∈ s := (Finset.mem_insert.mp huf).resolve_left (h2 ▸ hu_ne_ga)
      exact hSec₂_eq h2 u (hSubV₂ s hs hus)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at huf
      rcases huf with rfl | rfl | rfl
      · exact (hSec₁_ne h1).1
      · exact absurd rfl hu_ne_ga
      · exact Relation.ReflTransGen.refl
    · simp only [Finset.mem_insert, Finset.mem_singleton] at huf
      rcases huf with rfl | rfl | rfl
      · exact (hSec₁_ne h1).1
      · exact absurd rfl hu_ne_ga
      · exact (hSec₁_ne h1).2
    · simp only [Finset.mem_insert, Finset.mem_singleton] at huf
      rcases huf with rfl | rfl | rfl
      · exact (hSec₂_ne h2).1
      · exact absurd rfl hu_ne_ga
      · exact Relation.ReflTransGen.refl
    · simp only [Finset.mem_insert, Finset.mem_singleton] at huf
      rcases huf with rfl | rfl | rfl
      · exact (hSec₂_ne h2).1
      · exact absurd rfl hu_ne_ga
      · exact (hSec₂_ne h2).2
  have hLkSideGuard : ∀ (E_A E_B : Finset (Finset (Fin N))) (g_A g_B : Fin N),
      let V_A := Finset.univ.filter (fun v : Fin N => ∃ s ∈ E_A, v ∈ s)
      let V_B := Finset.univ.filter (fun v : Fin N => ∃ s ∈ E_B, v ∈ s)
      w_m ∈ V_A →
      w_p ∈ V_A →
      (∀ x ∈ V_A, ∀ y ∈ V_A,
        Relation.ReflTransGen (fun a b => ∃ s ∈ E_A, a ∈ s ∧ b ∈ s) x y) →
      g_A ∉ V_A →
      g_A ∉ V_B →
      g_A ≠ g_a →
      g_A ≠ g_B →
      (∀ f : Finset (Fin N),
        f ∈ D₂ ↔
          (∃ s ∈ E_A, f = insert g_A s) ∨
          (∃ s ∈ E_B, f = insert g_B s) ∨
          (g_A ≠ g_a ∧ (f = {g_A, g_a, w_m} ∨ f = {g_A, g_a, w_p})) ∨
          (g_B ≠ g_a ∧ (f = {g_B, g_a, w_m} ∨ f = {g_B, g_a, w_p}))) →
      let lkE := (D₂.filter (fun f => decide (g_A ∈ f))).map (fun f => f \ {g_A})
      let lkV := Finset.univ.filter (fun u => ∃ s ∈ lkE, u ∈ s)
      IsSimpleGraphConn lkV lkE := by
    intro E_A E_B g_A g_B V_A V_B hwm_A hwp_A hConn_A hgA_notA hgA_notB hgA_ne_ga hgA_ne_gB
      hD₂_AB lkE lkV
    have hSub_A : ∀ s ∈ E_A, s ⊆ V_A :=
      fun s hs v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, s, hs, hv⟩
    have hSub_B : ∀ s ∈ E_B, s ⊆ V_B :=
      fun s hs v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, s, hs, hv⟩
    have hwm_ne_gA : w_m ≠ g_A := fun heq => hgA_notA (heq ▸ hwm_A)
    have hwp_ne_gA : w_p ≠ g_A := fun heq => hgA_notA (heq ▸ hwp_A)
    have hfm_mem : ({g_A, g_a, w_m} : Finset (Fin N)) ∈ D₂ :=
      (hD₂_AB _).mpr (Or.inr (Or.inr (Or.inl ⟨hgA_ne_ga, Or.inl rfl⟩)))
    have hwm_lkV : w_m ∈ lkV :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ({g_A, g_a, w_m} : Finset (Fin N)) \ {g_A},
        hMemLkE g_A _ hfm_mem (by simp), hMemSdiffSing (by simp) hwm_ne_gA⟩
    have hga_wm : Relation.ReflTransGen (fun a b => ∃ s ∈ lkE, a ∈ s ∧ b ∈ s) g_a w_m :=
      Relation.ReflTransGen.single
        ⟨({g_A, g_a, w_m} : Finset (Fin N)) \ {g_A}, hMemLkE g_A _ hfm_mem (by simp),
          hMemSdiffSing (by simp) hgA_ne_ga.symm, hMemSdiffSing (by simp) hwm_ne_gA⟩
    have hVA_wm : ∀ x ∈ V_A,
        Relation.ReflTransGen (fun a b => ∃ s ∈ lkE, a ∈ s ∧ b ∈ s) x w_m := by
      intro x hx
      refine hLiftWalk E_A lkE ?_ (hConn_A x hx w_m hwm_A)
      intro s hs
      have hf : insert g_A s ∈ D₂ := (hD₂_AB _).mpr (Or.inl ⟨s, hs, rfl⟩)
      have hsdiff : (insert g_A s) \ {g_A} = s := by
        rw [Finset.sdiff_singleton_eq_erase,
          Finset.erase_insert (fun h => hgA_notA (hSub_A s hs h))]
      rw [← hsdiff]
      exact hMemLkE g_A (insert g_A s) hf (Finset.mem_insert_self _ _)
    refine hConnOfHub lkV lkE w_m hwm_lkV ?_
    intro u hu
    obtain ⟨s', hs', hus'⟩ := (Finset.mem_filter.mp hu).2
    rcases List.mem_map.mp hs' with ⟨f, hf_filt, rfl⟩
    rcases List.mem_filter.mp hf_filt with ⟨hf, hdec⟩
    have hgA_f : g_A ∈ f := of_decide_eq_true hdec
    rcases Finset.mem_sdiff.mp hus' with ⟨huf, hu_not_gA⟩
    have hu_ne_gA : u ≠ g_A := fun h => hu_not_gA (Finset.mem_singleton.mpr h)
    rcases (hD₂_AB f).mp hf with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ |
        ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩
    · have hus : u ∈ s := (Finset.mem_insert.mp huf).resolve_left hu_ne_gA
      exact hVA_wm u (hSub_A s hs hus)
    · exfalso
      rcases Finset.mem_insert.mp hgA_f with heq | hgAs
      · exact hgA_ne_gB heq
      · exact hgA_notB (hSub_B s hs hgAs)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at huf
      rcases huf with rfl | rfl | rfl
      · exact absurd rfl hu_ne_gA
      · exact hga_wm
      · exact Relation.ReflTransGen.refl
    · simp only [Finset.mem_insert, Finset.mem_singleton] at huf
      rcases huf with rfl | rfl | rfl
      · exact absurd rfl hu_ne_gA
      · exact hga_wm
      · exact hVA_wm u hwp_A
    · exfalso
      simp only [Finset.mem_insert, Finset.mem_singleton] at hgA_f
      rcases hgA_f with heq | heq | heq
      · exact hgA_ne_gB heq
      · exact hgA_ne_ga heq
      · exact hwm_ne_gA heq.symm
    · exfalso
      simp only [Finset.mem_insert, Finset.mem_singleton] at hgA_f
      rcases hgA_f with heq | heq | heq
      · exact hgA_ne_gB heq
      · exact hgA_ne_ga heq
      · exact hwp_ne_gA heq.symm
  have hAllLinks : ∀ w ∈ surf2Verts N D₂,
      let lkE := (D₂.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
      let lkV := Finset.univ.filter (fun u => ∃ s ∈ lkE, u ∈ s)
      IsSimpleGraphConn lkV lkE := by
    intro w hw lkE lkV
    rw [hVerts_eq] at hw
    rcases Finset.mem_union.mp hw with hwG | hwVC
    · simp only [G, Finset.mem_insert, Finset.mem_singleton] at hwG
      rcases hwG with rfl | rfl | rfl
      · exact hLkAnchor
      · by_cases h1 : w = g_a
        · subst h1; exact hLkAnchor
        · have hg₁₂ : w ≠ g₂ := fun heq => hg_ne h1 (heq ▸ h1) heq
          exact hLkSideGuard E₁ E₂ w g₂ hwm₁ hwp₁ hConn₁
            (fun h => hg₁_not (Finset.mem_union_left _ h))
            (fun h => hg₁_not (Finset.mem_union_right _ h))
            h1 hg₁₂ hD₂
      · by_cases h2 : w = g_a
        · subst h2; exact hLkAnchor
        · have hg₂₁ : w ≠ g₁ := fun heq => hg_ne (heq ▸ h2) h2 heq.symm
          refine hLkSideGuard E₂ E₁ w g₁ hwm₂ hwp₂ hConn₂
            (fun h => hg₂_not (Finset.mem_union_right _ h))
            (fun h => hg₂_not (Finset.mem_union_left _ h))
            h2 hg₂₁ ?_
          intro f
          rw [hD₂ f]
          constructor
          · rintro (hA | hB | hC | hD)
            · exact Or.inr (Or.inl hA)
            · exact Or.inl hB
            · exact Or.inr (Or.inr (Or.inr hC))
            · exact Or.inr (Or.inr (Or.inl hD))
          · rintro (hB | hA | hD | hC)
            · exact Or.inr (Or.inl hB)
            · exact Or.inl hA
            · exact Or.inr (Or.inr (Or.inr hD))
            · exact Or.inr (Or.inr (Or.inl hC))
    · have hw_not_G : w ∉ G := hNotG_of_VC w hwVC
      have hg₁_ne_w : g₁ ≠ w := hNe_GV g₁ hg₁_G w hwVC
      have hg₂_ne_w : g₂ ≠ w := hNe_GV g₂ hg₂_G w hwVC
      have hga_ne_w : g_a ≠ w := hNe_GV g_a hg_a_G w hwVC
      by_cases hw₁ : w ∈ V₁
      · by_cases hw₂ : w ∈ V₂
        · have hwW : w ∈ W := by
            have hi : w ∈ V₁ ∩ V₂ := Finset.mem_inter.mpr ⟨hw₁, hw₂⟩
            rwa [hInter] at hi
          have hw_or : w = w_m ∨ w = w_p := by
            simpa only [W, Finset.mem_insert, Finset.mem_singleton] using hwW
          have hg₁_ga : Relation.ReflTransGen (fun a b => ∃ s ∈ lkE, a ∈ s ∧ b ∈ s) g₁ g_a := by
            by_cases h1 : g₁ = g_a
            · subst h1; exact Relation.ReflTransGen.refl
            · have hfb : ({g₁, g_a, w} : Finset (Fin N)) ∈ D₂ := by
                rcases hw_or with rfl | rfl
                · exact (hD₂ _).mpr (Or.inr (Or.inr (Or.inl ⟨h1, Or.inl rfl⟩)))
                · exact (hD₂ _).mpr (Or.inr (Or.inr (Or.inl ⟨h1, Or.inr rfl⟩)))
              exact Relation.ReflTransGen.single
                ⟨({g₁, g_a, w} : Finset (Fin N)) \ {w}, hMemLkE w _ hfb (by simp),
                  hMemSdiffSing (by simp) hg₁_ne_w, hMemSdiffSing (by simp) hga_ne_w⟩
          have hg₂_ga : Relation.ReflTransGen (fun a b => ∃ s ∈ lkE, a ∈ s ∧ b ∈ s) g₂ g_a := by
            by_cases h2 : g₂ = g_a
            · subst h2; exact Relation.ReflTransGen.refl
            · have hfb : ({g₂, g_a, w} : Finset (Fin N)) ∈ D₂ := by
                rcases hw_or with rfl | rfl
                · exact (hD₂ _).mpr (Or.inr (Or.inr (Or.inr ⟨h2, Or.inl rfl⟩)))
                · exact (hD₂ _).mpr (Or.inr (Or.inr (Or.inr ⟨h2, Or.inr rfl⟩)))
              exact Relation.ReflTransGen.single
                ⟨({g₂, g_a, w} : Finset (Fin N)) \ {w}, hMemLkE w _ hfb (by simp),
                  hMemSdiffSing (by simp) hg₂_ne_w, hMemSdiffSing (by simp) hga_ne_w⟩
          have hga_lkV : g_a ∈ lkV := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            by_cases h1 : g₁ = g_a
            · subst h1
              obtain ⟨s₀, hs₀, hws₀⟩ := (Finset.mem_filter.mp hw₁).2
              have hf₀ : insert g₁ s₀ ∈ D₂ := (hD₂ _).mpr (Or.inl ⟨s₀, hs₀, rfl⟩)
              exact ⟨(insert g₁ s₀) \ {w},
                hMemLkE w _ hf₀ (Finset.mem_insert_of_mem hws₀),
                hMemSdiffSing (Finset.mem_insert_self _ _) hg₁_ne_w⟩
            · have hfb : ({g₁, g_a, w} : Finset (Fin N)) ∈ D₂ := by
                rcases hw_or with rfl | rfl
                · exact (hD₂ _).mpr (Or.inr (Or.inr (Or.inl ⟨h1, Or.inl rfl⟩)))
                · exact (hD₂ _).mpr (Or.inr (Or.inr (Or.inl ⟨h1, Or.inr rfl⟩)))
              exact ⟨({g₁, g_a, w} : Finset (Fin N)) \ {w},
                hMemLkE w _ hfb (by simp), hMemSdiffSing (by simp) hga_ne_w⟩
          refine hConnOfHub lkV lkE g_a hga_lkV ?_
          intro u hu
          obtain ⟨s', hs', hus'⟩ := (Finset.mem_filter.mp hu).2
          rcases List.mem_map.mp hs' with ⟨f, hf_filt, rfl⟩
          rcases List.mem_filter.mp hf_filt with ⟨hf, hdec⟩
          have hwf : w ∈ f := of_decide_eq_true hdec
          rcases (hD₂ f).mp hf with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ |
              ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩
          · exact Relation.ReflTransGen.head
              ⟨(insert g₁ s) \ {w}, hMemLkE w _ hf hwf, hus',
                hMemSdiffSing (Finset.mem_insert_self _ _) hg₁_ne_w⟩ hg₁_ga
          · exact Relation.ReflTransGen.head
              ⟨(insert g₂ s) \ {w}, hMemLkE w _ hf hwf, hus',
                hMemSdiffSing (Finset.mem_insert_self _ _) hg₂_ne_w⟩ hg₂_ga
          · exact Relation.ReflTransGen.head
              ⟨({g₁, g_a, w_m} : Finset (Fin N)) \ {w}, hMemLkE w _ hf hwf, hus',
                hMemSdiffSing (by simp) hg₁_ne_w⟩ hg₁_ga
          · exact Relation.ReflTransGen.head
              ⟨({g₁, g_a, w_p} : Finset (Fin N)) \ {w}, hMemLkE w _ hf hwf, hus',
                hMemSdiffSing (by simp) hg₁_ne_w⟩ hg₁_ga
          · exact Relation.ReflTransGen.head
              ⟨({g₂, g_a, w_m} : Finset (Fin N)) \ {w}, hMemLkE w _ hf hwf, hus',
                hMemSdiffSing (by simp) hg₂_ne_w⟩ hg₂_ga
          · exact Relation.ReflTransGen.head
              ⟨({g₂, g_a, w_p} : Finset (Fin N)) \ {w}, hMemLkE w _ hf hwf, hus',
                hMemSdiffSing (by simp) hg₂_ne_w⟩ hg₂_ga
        · have hw_not_W : w ∉ W := fun h => hw₂ (hW_sub₂ h)
          obtain ⟨s₀, hs₀, hws₀⟩ := (Finset.mem_filter.mp hw₁).2
          have hf₀ : insert g₁ s₀ ∈ D₂ := (hD₂ _).mpr (Or.inl ⟨s₀, hs₀, rfl⟩)
          have hg₁_lkV : g₁ ∈ lkV :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (insert g₁ s₀) \ {w},
              hMemLkE w _ hf₀ (Finset.mem_insert_of_mem hws₀),
              hMemSdiffSing (Finset.mem_insert_self _ _) hg₁_ne_w⟩
          refine hConnOfHub lkV lkE g₁ hg₁_lkV ?_
          intro u hu
          obtain ⟨s', hs', hus'⟩ := (Finset.mem_filter.mp hu).2
          rcases List.mem_map.mp hs' with ⟨f, hf_filt, rfl⟩
          rcases List.mem_filter.mp hf_filt with ⟨hf, hdec⟩
          have hwf : w ∈ f := of_decide_eq_true hdec
          rcases (hD₂ f).mp hf with ⟨s, _, rfl⟩ | ⟨s, hs, rfl⟩ |
              ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩
          · exact Relation.ReflTransGen.single
              ⟨(insert g₁ s) \ {w}, hMemLkE w _ hf hwf, hus',
                hMemSdiffSing (Finset.mem_insert_self _ _) hg₁_ne_w⟩
          · exfalso
            rcases Finset.mem_insert.mp hwf with rfl | hws
            · exact hw_not_G hg₂_G
            · exact hw₂ (hSubV₂ s hs hws)
          · exfalso
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
            rcases hwf with rfl | rfl | rfl
            · exact hw_not_G hg₁_G
            · exact hw_not_G hg_a_G
            · exact hw_not_W (by simp [W])
          · exfalso
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
            rcases hwf with rfl | rfl | rfl
            · exact hw_not_G hg₁_G
            · exact hw_not_G hg_a_G
            · exact hw_not_W (by simp [W])
          · exfalso
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
            rcases hwf with rfl | rfl | rfl
            · exact hw_not_G hg₂_G
            · exact hw_not_G hg_a_G
            · exact hw_not_W (by simp [W])
          · exfalso
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
            rcases hwf with rfl | rfl | rfl
            · exact hw_not_G hg₂_G
            · exact hw_not_G hg_a_G
            · exact hw_not_W (by simp [W])
      · have hw₂ : w ∈ V₂ := (Finset.mem_union.mp hwVC).resolve_left hw₁
        have hw_not_W : w ∉ W := fun h => hw₁ (hW_sub₁ h)
        obtain ⟨s₀, hs₀, hws₀⟩ := (Finset.mem_filter.mp hw₂).2
        have hf₀ : insert g₂ s₀ ∈ D₂ := (hD₂ _).mpr (Or.inr (Or.inl ⟨s₀, hs₀, rfl⟩))
        have hg₂_lkV : g₂ ∈ lkV :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (insert g₂ s₀) \ {w},
            hMemLkE w _ hf₀ (Finset.mem_insert_of_mem hws₀),
            hMemSdiffSing (Finset.mem_insert_self _ _) hg₂_ne_w⟩
        refine hConnOfHub lkV lkE g₂ hg₂_lkV ?_
        intro u hu
        obtain ⟨s', hs', hus'⟩ := (Finset.mem_filter.mp hu).2
        rcases List.mem_map.mp hs' with ⟨f, hf_filt, rfl⟩
        rcases List.mem_filter.mp hf_filt with ⟨hf, hdec⟩
        have hwf : w ∈ f := of_decide_eq_true hdec
        rcases (hD₂ f).mp hf with ⟨s, hs, rfl⟩ | ⟨s, _, rfl⟩ |
            ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩
        · exfalso
          rcases Finset.mem_insert.mp hwf with rfl | hws
          · exact hw_not_G hg₁_G
          · exact hw₁ (hSubV₁ s hs hws)
        · exact Relation.ReflTransGen.single
            ⟨(insert g₂ s) \ {w}, hMemLkE w _ hf hwf, hus',
              hMemSdiffSing (Finset.mem_insert_self _ _) hg₂_ne_w⟩
        · exfalso
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
          rcases hwf with rfl | rfl | rfl
          · exact hw_not_G hg₁_G
          · exact hw_not_G hg_a_G
          · exact hw_not_W (by simp [W])
        · exfalso
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
          rcases hwf with rfl | rfl | rfl
          · exact hw_not_G hg₁_G
          · exact hw_not_G hg_a_G
          · exact hw_not_W (by simp [W])
        · exfalso
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
          rcases hwf with rfl | rfl | rfl
          · exact hw_not_G hg₂_G
          · exact hw_not_G hg_a_G
          · exact hw_not_W (by simp [W])
        · exfalso
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
          rcases hwf with rfl | rfl | rfl
          · exact hw_not_G hg₂_G
          · exact hw_not_G hg_a_G
          · exact hw_not_W (by simp [W])
  exact ⟨hGlobConn, hAllLinks, hEulerEq⟩


theorem pecs_cbvh_wheel_sector_half_link_disk : ∀ {N E : ℕ} (D₂ : List (Finset (Fin N))) (e : Fin E) (inGuard : Fin E → Fin N)
      (S_e : Finset ((Fin E × Fin E × Fin E) × Bool))
      (E_of : ((Fin E × Fin E × Fin E) × Bool) → Finset (Finset (Fin N)))
      (w_of : Fin E → Fin N),
      let N_Sig := Finset.univ.filter (fun q : Fin E =>
        q ≠ e ∧ ∃ tp ∈ S_e, q ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)))
      let V_of := fun tp => Finset.univ.filter (fun v : Fin N => ∃ s ∈ E_of tp, v ∈ s)
      let C_ι := S_e.biUnion E_of
      let V_C := Finset.univ.filter (fun v : Fin N => ∃ s ∈ C_ι, v ∈ s)
      D₂.Nodup →
      Function.Injective inGuard →
      S_e.Nonempty →
      (∀ tp ∈ S_e, tp.1.1 < tp.1.2.1 ∧ tp.1.2.1 < tp.1.2.2) →
      (∀ tp ∈ S_e, e ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E))) →
      (∀ tp₁ ∈ S_e, ∀ tp₂ ∈ S_e,
        ({tp₁.1.1, tp₁.1.2.1, tp₁.1.2.2} : Finset (Fin E)) =
          {tp₂.1.1, tp₂.1.2.1, tp₂.1.2.2} → tp₁ = tp₂) →
      (∀ q₁ ∈ N_Sig, ∀ q₂ ∈ N_Sig,
        Relation.ReflTransGen (fun a b =>
          ∃ tp ∈ S_e,
            a ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)) \ {e} ∧
            b ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)) \ {e}) q₁ q₂) →
      (∀ q ∈ N_Sig,
        (S_e.filter (fun tp =>
          q ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)))).card = 2) →
      (∀ a : Fin E, inGuard a ∉ V_C) →
      (∀ q₁ ∈ N_Sig, ∀ q₂ ∈ N_Sig, w_of q₁ = w_of q₂ → q₁ = q₂) →
      (∀ tp ∈ S_e, (E_of tp).Nonempty) →
      (∀ tp ∈ S_e, ∀ s ∈ E_of tp, s.card = 2) →
      (∀ tp₁ ∈ S_e, ∀ tp₂ ∈ S_e, tp₁ ≠ tp₂ → Disjoint (E_of tp₁) (E_of tp₂)) →
      (∀ tp ∈ S_e,
        ∀ q ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)) \ {e}, w_of q ∈ V_of tp) →
      (∀ tp₁ ∈ S_e, ∀ tp₂ ∈ S_e, tp₁ ≠ tp₂ →
        V_of tp₁ ∩ V_of tp₂ =
          ((({tp₁.1.1, tp₁.1.2.1, tp₁.1.2.2} : Finset (Fin E)) \ {e}) ∩
           (({tp₂.1.1, tp₂.1.2.1, tp₂.1.2.2} : Finset (Fin E)) \ {e})).image w_of) →
      (∀ tp ∈ S_e, ∀ x ∈ V_of tp, ∀ y ∈ V_of tp,
        Relation.ReflTransGen (fun a b => ∃ s ∈ E_of tp, a ∈ s ∧ b ∈ s) x y) →
      (∀ tp ∈ S_e, (V_of tp).card = (E_of tp).card + 1) →
      V_C.card = C_ι.card →
      (∀ f : Finset (Fin N),
        f ∈ D₂ ↔
          (∃ tp ∈ S_e, ∃ s ∈ E_of tp, f = insert (inGuard tp.1.1) s) ∨
          (∃ tp ∈ S_e, tp.1.2.1 = e ∧ f = {inGuard tp.1.1, inGuard e, w_of tp.1.2.2}) ∨
          (∃ tp ∈ S_e, tp.1.2.2 = e ∧
            (f = {inGuard tp.1.1, inGuard tp.1.2.1, w_of tp.1.2.1} ∨
             f = {inGuard tp.1.1, inGuard tp.1.2.1, inGuard e}))) →
      PFGSFHalfLinkDisk N D₂ :=
by
  intro N E D₂ e inGuard S_e E_of w_of N_Sig V_of C_ι V_C
    hNodup hInjG hSe_ne hSe_ord hSe_has_e hSe_inj hNSig_conn _hNSig_deg2
    hDisj_GV hw_inj hE_ne hE_card2 hE_disj hV_ends hV_inter hE_conn _hV_card
    hVC_card hD₂_mem

  
  let F_of : ((Fin E × Fin E × Fin E) × Bool) → Finset (Fin E) :=
    fun tp => {tp.1.1, tp.1.2.1, tp.1.2.2}
  let s_of : ((Fin E × Fin E × Fin E) × Bool) → Finset (Fin E) :=
    fun tp => F_of tp \ {e}
  let N_Sig_lt : Finset (Fin E) := N_Sig.filter (fun q => q < e)
  let S_e1 : Finset ((Fin E × Fin E × Fin E) × Bool) := S_e.filter (fun tp => tp.1.2.1 = e)
  let S_e2 : Finset ((Fin E × Fin E × Fin E) × Bool) := S_e.filter (fun tp => tp.1.2.2 = e)
  let G : Finset (Fin N) := Finset.univ.image inGuard
  let V_int : ((Fin E × Fin E × Fin E) × Bool) → Finset (Fin N) :=
    fun tp => V_of tp \ ((s_of tp).image w_of)

  have hInG : ∀ a : Fin E, inGuard a ∈ G :=
    fun a => Finset.mem_image_of_mem _ (Finset.mem_univ a)

  have hNotG_of_VC : ∀ {v : Fin N}, v ∈ V_C → v ∉ G := by
    intro v hv hG
    rcases Finset.mem_image.mp hG with ⟨a, _, rfl⟩
    exact hDisj_GV a hv

  have hGuard_ne_VC : ∀ (a : Fin E) {v : Fin N}, v ∈ V_C → inGuard a ≠ v := by
    intro a v hv heq
    exact hDisj_GV a (heq ▸ hv)

  have hDisj_G_VC : Disjoint G V_C :=
    Finset.disjoint_left.mpr (fun _ hx hvc => hNotG_of_VC hvc hx)

  have hEdge_sub_Vof : ∀ {tp s}, s ∈ E_of tp → s ⊆ V_of tp := by
    intro tp s hs x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, s, hs, hx⟩

  have hV_sub_VC : ∀ {tp}, tp ∈ S_e → V_of tp ⊆ V_C := by
    intro tp htp x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨s, hs, hxs⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, s, Finset.mem_biUnion.mpr ⟨tp, htp, hs⟩, hxs⟩

  have hCard3 : ∀ {x y z : Fin N}, x ≠ y → x ≠ z → y ≠ z →
      ({x, y, z} : Finset (Fin N)).card = 3 := by
    intro x y z hxy hxz hyz
    rw [Finset.card_insert_of_notMem, Finset.card_pair hyz]
    simp [hxy, hxz]

  have hSlot_trich : ∀ {tp}, tp ∈ S_e →
      (tp.1.1 = e ∧ e < tp.1.2.1 ∧ tp.1.2.1 < tp.1.2.2 ∧ s_of tp = {tp.1.2.1, tp.1.2.2}) ∨
      (tp.1.2.1 = e ∧ tp.1.1 < e ∧ e < tp.1.2.2 ∧ s_of tp = {tp.1.1, tp.1.2.2}) ∨
      (tp.1.2.2 = e ∧ tp.1.1 < tp.1.2.1 ∧ tp.1.2.1 < e ∧ s_of tp = {tp.1.1, tp.1.2.1}) := by
    intro tp htp
    obtain ⟨h12, h23⟩ := hSe_ord tp htp
    have h13 : tp.1.1 < tp.1.2.2 := lt_trans h12 h23
    have he_mem := hSe_has_e tp htp
    simp only [Finset.mem_insert, Finset.mem_singleton] at he_mem
    rcases he_mem with rfl | rfl | rfl
    · left
      refine ⟨rfl, h12, h23, ?_⟩
      ext x
      simp only [s_of, F_of, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hne⟩
        · exact absurd rfl hne
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), ne_of_gt h12⟩
        · exact ⟨Or.inr (Or.inr rfl), ne_of_gt h13⟩
    · right; left
      refine ⟨rfl, h12, h23, ?_⟩
      ext x
      simp only [s_of, F_of, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hne⟩
        · exact Or.inl rfl
        · exact absurd rfl hne
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, ne_of_lt h12⟩
        · exact ⟨Or.inr (Or.inr rfl), ne_of_gt h23⟩
    · right; right
      refine ⟨rfl, h12, h23, ?_⟩
      ext x
      simp only [s_of, F_of, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hne⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hne
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, ne_of_lt h13⟩
        · exact ⟨Or.inr (Or.inl rfl), ne_of_lt h23⟩

  have hMem_NSig : ∀ {tp}, tp ∈ S_e → ∀ {q}, q ∈ s_of tp → q ∈ N_Sig := by
    intro tp htp q hq
    rcases Finset.mem_sdiff.mp hq with ⟨hqF, hq_ne⟩
    rw [Finset.mem_singleton] at hq_ne
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq_ne, tp, htp, hqF⟩

  have hNSig_iff : ∀ {q : Fin E}, q ∈ N_Sig ↔ ∃ tp ∈ S_e, q ∈ s_of tp := by
    intro q
    constructor
    · intro hq
      rcases (Finset.mem_filter.mp hq).2 with ⟨hq_ne, tp, htp, hqF⟩
      exact ⟨tp, htp, Finset.mem_sdiff.mpr ⟨hqF, Finset.mem_singleton.not.mpr hq_ne⟩⟩
    · rintro ⟨tp, htp, hq⟩
      exact hMem_NSig htp hq

  have hNSig_lt_witness : ∀ {q}, q ∈ N_Sig_lt →
      (∃ tp ∈ S_e, tp.1.2.1 = e ∧ q = tp.1.1) ∨
      (∃ tp ∈ S_e, tp.1.2.2 = e ∧ (q = tp.1.1 ∨ q = tp.1.2.1)) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq_NSig, hq_lt⟩
    obtain ⟨tp, htp, hq_s⟩ := hNSig_iff.mp hq_NSig
    rcases hSlot_trich htp with ⟨_, h1, h2, hs_eq⟩ | ⟨he, _, h2, hs_eq⟩ | ⟨he, _, _, hs_eq⟩
    · rw [hs_eq, Finset.mem_insert, Finset.mem_singleton] at hq_s
      rcases hq_s with rfl | rfl
      · exact absurd hq_lt (not_lt_of_gt h1)
      · exact absurd hq_lt (not_lt_of_gt (lt_trans h1 h2))
    · rw [hs_eq, Finset.mem_insert, Finset.mem_singleton] at hq_s
      rcases hq_s with rfl | rfl
      · exact Or.inl ⟨tp, htp, he, rfl⟩
      · exact absurd hq_lt (not_lt_of_gt h2)
    · rw [hs_eq, Finset.mem_insert, Finset.mem_singleton] at hq_s
      exact Or.inr ⟨tp, htp, he, hq_s⟩

  have hSpoke_VC : ∀ {q}, q ∈ N_Sig → w_of q ∈ V_C := by
    intro q hq
    obtain ⟨tp, htp, hq_s⟩ := hNSig_iff.mp hq
    exact hV_sub_VC htp (hV_ends tp htp q hq_s)

  have hSpoke_iso : ∀ {tp}, tp ∈ S_e → ∀ {q}, q ∈ N_Sig →
      (w_of q ∈ V_of tp ↔ q ∈ s_of tp) := by
    intro tp htp q hq
    constructor
    · intro hw
      obtain ⟨tp', htp', hq_s'⟩ := hNSig_iff.mp hq
      by_cases hEq : tp = tp'
      · exact hEq ▸ hq_s'
      · have hinter : w_of q ∈ V_of tp ∩ V_of tp' :=
          Finset.mem_inter.mpr ⟨hw, hV_ends tp' htp' q hq_s'⟩
        rw [hV_inter tp htp tp' htp' hEq] at hinter
        rcases Finset.mem_image.mp hinter with ⟨q', hq'_inter, hweq⟩
        rcases Finset.mem_inter.mp hq'_inter with ⟨hq'_s, _⟩
        have hq'_NSig : q' ∈ N_Sig := hMem_NSig htp hq'_s
        exact (hw_inj q' hq'_NSig q hq hweq) ▸ hq'_s
    · exact fun hq_s => hV_ends tp htp q hq_s

  
  have hDisj_Vint_pair : ∀ {tp₁}, tp₁ ∈ S_e → ∀ {tp₂}, tp₂ ∈ S_e → tp₁ ≠ tp₂ →
      Disjoint (V_int tp₁) (V_int tp₂) := by
    intro tp₁ htp₁ tp₂ htp₂ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => ?_
    rcases Finset.mem_sdiff.mp hv₁ with ⟨hv_V₁, hv_not₁⟩
    rcases Finset.mem_sdiff.mp hv₂ with ⟨hv_V₂, _⟩
    have hinter : v ∈ V_of tp₁ ∩ V_of tp₂ := Finset.mem_inter.mpr ⟨hv_V₁, hv_V₂⟩
    rw [hV_inter tp₁ htp₁ tp₂ htp₂ hne] at hinter
    rcases Finset.mem_image.mp hinter with ⟨q, hq_inter, rfl⟩
    exact hv_not₁ (Finset.mem_image_of_mem _ (Finset.mem_inter.mp hq_inter).1)

  have hDisj_spoke_Vint : Disjoint (N_Sig.image w_of) (S_e.biUnion V_int) := by
    refine Finset.disjoint_left.mpr fun v hv_sp hv_bi => ?_
    rcases Finset.mem_image.mp hv_sp with ⟨q, hq, rfl⟩
    rcases Finset.mem_biUnion.mp hv_bi with ⟨tp, htp, hv_int⟩
    rcases Finset.mem_sdiff.mp hv_int with ⟨hv_V, hv_not⟩
    have hq_s : q ∈ s_of tp := (hSpoke_iso htp hq).mp hv_V
    exact hv_not (Finset.mem_image_of_mem _ hq_s)

  have hVC_decomp : V_C = N_Sig.image w_of ∪ S_e.biUnion V_int := by
    ext v
    simp only [Finset.mem_union]
    constructor
    · intro hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨s, hs_C, hvs⟩
      rcases Finset.mem_biUnion.mp hs_C with ⟨tp, htp, hs_E⟩
      have hv_V : v ∈ V_of tp := hEdge_sub_Vof hs_E hvs
      by_cases hv_sp : v ∈ (s_of tp).image w_of
      · left
        rcases Finset.mem_image.mp hv_sp with ⟨q, hq_s, rfl⟩
        exact Finset.mem_image_of_mem _ (hMem_NSig htp hq_s)
      · right
        exact Finset.mem_biUnion.mpr ⟨tp, htp, Finset.mem_sdiff.mpr ⟨hv_V, hv_sp⟩⟩
    · rintro (hv_sp | hv_bi)
      · rcases Finset.mem_image.mp hv_sp with ⟨q, hq, rfl⟩
        exact hSpoke_VC hq
      · rcases Finset.mem_biUnion.mp hv_bi with ⟨tp, htp, hv_int⟩
        exact hV_sub_VC htp (Finset.mem_sdiff.mp hv_int).1

  have hw_injOn : Set.InjOn w_of N_Sig := fun q₁ hq₁ q₂ hq₂ h => hw_inj q₁ hq₁ q₂ hq₂ h

  have hVC_sum_card : V_C.card = N_Sig.card + ∑ tp ∈ S_e, (V_int tp).card := by
    have h1 : V_C.card = (N_Sig.image w_of).card + (S_e.biUnion V_int).card := by
      rw [hVC_decomp]
      exact Finset.card_union_of_disjoint hDisj_spoke_Vint
    have h2 : (N_Sig.image w_of).card = N_Sig.card :=
      Finset.card_image_of_injOn hw_injOn
    have h3 : (S_e.biUnion V_int).card = ∑ tp ∈ S_e, (V_int tp).card :=
      Finset.card_biUnion (fun tp₁ htp₁ tp₂ htp₂ hne => hDisj_Vint_pair htp₁ htp₂ hne)
    rw [h1, h2, h3]

  
  have hInter_ins1 : ∀ (a : Fin E) {s : Finset (Fin N)}, s ⊆ V_C →
      (insert (inGuard a) s) ∩ G = {inGuard a} ∧
      (insert (inGuard a) s) ∩ V_C = s := by
    intro a s hs
    constructor
    · ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hxs, hxG⟩
        · rfl
        · exact absurd hxG (hNotG_of_VC (hs hxs))
      · rintro rfl
        exact ⟨Or.inl rfl, hInG a⟩
    · ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hxs, hxVC⟩
        · exact absurd hxVC (hDisj_GV a)
        · exact hxs
      · intro hxs
        exact ⟨Or.inr hxs, hs hxs⟩

  have hInter_21 : ∀ (a b : Fin E) {v : Fin N}, v ∈ V_C →
      ({inGuard a, inGuard b, v} : Finset (Fin N)) ∩ G = {inGuard a, inGuard b} ∧
      ({inGuard a, inGuard b, v} : Finset (Fin N)) ∩ V_C = {v} := by
    intro a b v hv
    constructor
    · ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hxG⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hxG (hNotG_of_VC hv)
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hInG a⟩
        · exact ⟨Or.inr (Or.inl rfl), hInG b⟩
    · ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hxVC⟩
        · exact absurd hxVC (hDisj_GV a)
        · exact absurd hxVC (hDisj_GV b)
        · rfl
      · rintro rfl
        exact ⟨Or.inr (Or.inr rfl), hv⟩

  
  have hVerts_eq : surf2Verts N D₂ = insert (inGuard e) (N_Sig_lt.image inGuard) ∪ V_C := by
    ext x
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro ⟨f, hf, hxf⟩
      rcases (hD₂_mem f).mp hf with
        ⟨tp, htp, s, hs, rfl⟩ |
        ⟨tp, htp, he, rfl⟩ |
        ⟨tp, htp, he, rfl | rfl⟩
      · rw [Finset.mem_insert] at hxf
        rcases hxf with rfl | hxs
        · rcases hSlot_trich htp with ⟨he, _, _, _⟩ | ⟨_, h1, _, hs_eq⟩ | ⟨_, _, h2, hs_eq⟩
          · exact Or.inl (Or.inl (congrArg inGuard he))
          · have hq_s : tp.1.1 ∈ s_of tp := by rw [hs_eq]; simp
            exact Or.inl (Or.inr (Finset.mem_image_of_mem _
              (Finset.mem_filter.mpr ⟨hMem_NSig htp hq_s, h1⟩)))
          · obtain ⟨h12, _⟩ := hSe_ord tp htp
            have hq_s : tp.1.1 ∈ s_of tp := by rw [hs_eq]; simp
            exact Or.inl (Or.inr (Finset.mem_image_of_mem _
              (Finset.mem_filter.mpr ⟨hMem_NSig htp hq_s, lt_trans h12 h2⟩)))
        · exact Or.inr (hV_sub_VC htp (hEdge_sub_Vof hs hxs))
      · obtain ⟨h12, h23⟩ := hSe_ord tp htp
        rw [he] at h12 h23
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxf
        rcases hxf with rfl | rfl | rfl
        · have hq_NSig : tp.1.1 ∈ N_Sig :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt h12, tp, htp, by simp⟩
          exact Or.inl (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hq_NSig, h12⟩)))
        · exact Or.inl (Or.inl rfl)
        · have hq_NSig : tp.1.2.2 ∈ N_Sig :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt h23, tp, htp, by simp⟩
          exact Or.inr (hSpoke_VC hq_NSig)
      · obtain ⟨h12, h23⟩ := hSe_ord tp htp
        rw [he] at h23
        have h1e : tp.1.1 < e := lt_trans h12 h23
        have h1_NSig : tp.1.1 ∈ N_Sig :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt h1e, tp, htp, by simp⟩
        have h2_NSig : tp.1.2.1 ∈ N_Sig :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt h23, tp, htp, by simp⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxf
        rcases hxf with rfl | rfl | rfl
        · exact Or.inl (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨h1_NSig, h1e⟩)))
        · exact Or.inl (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨h2_NSig, h23⟩)))
        · exact Or.inr (hSpoke_VC h2_NSig)
      · obtain ⟨h12, h23⟩ := hSe_ord tp htp
        rw [he] at h23
        have h1e : tp.1.1 < e := lt_trans h12 h23
        have h1_NSig : tp.1.1 ∈ N_Sig :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt h1e, tp, htp, by simp⟩
        have h2_NSig : tp.1.2.1 ∈ N_Sig :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt h23, tp, htp, by simp⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxf
        rcases hxf with rfl | rfl | rfl
        · exact Or.inl (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨h1_NSig, h1e⟩)))
        · exact Or.inl (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨h2_NSig, h23⟩)))
        · exact Or.inl (Or.inl rfl)
    · rintro ((rfl | hx_lt) | hx_VC)
      · obtain ⟨tp₀, htp₀⟩ := hSe_ne
        rcases hSlot_trich htp₀ with ⟨he, _, _, _⟩ | ⟨he, _, _, _⟩ | ⟨he, _, _, _⟩
        · obtain ⟨s₀, hs₀⟩ := hE_ne tp₀ htp₀
          refine ⟨insert (inGuard tp₀.1.1) s₀,
            (hD₂_mem _).mpr (Or.inl ⟨tp₀, htp₀, s₀, hs₀, rfl⟩), ?_⟩
          rw [he]; exact Finset.mem_insert_self _ _
        · refine ⟨{inGuard tp₀.1.1, inGuard e, w_of tp₀.1.2.2},
            (hD₂_mem _).mpr (Or.inr (Or.inl ⟨tp₀, htp₀, he, rfl⟩)), by simp⟩
        · refine ⟨{inGuard tp₀.1.1, inGuard tp₀.1.2.1, inGuard e},
            (hD₂_mem _).mpr (Or.inr (Or.inr ⟨tp₀, htp₀, he, Or.inr rfl⟩)), by simp⟩
      · rcases Finset.mem_image.mp hx_lt with ⟨q, hq_lt, rfl⟩
        rcases hNSig_lt_witness hq_lt with
          ⟨tp, htp, he, rfl⟩ | ⟨tp, htp, he, rfl | rfl⟩
        · exact ⟨{inGuard tp.1.1, inGuard e, w_of tp.1.2.2},
            (hD₂_mem _).mpr (Or.inr (Or.inl ⟨tp, htp, he, rfl⟩)), by simp⟩
        · exact ⟨{inGuard tp.1.1, inGuard tp.1.2.1, inGuard e},
            (hD₂_mem _).mpr (Or.inr (Or.inr ⟨tp, htp, he, Or.inr rfl⟩)), by simp⟩
        · exact ⟨{inGuard tp.1.1, inGuard tp.1.2.1, inGuard e},
            (hD₂_mem _).mpr (Or.inr (Or.inr ⟨tp, htp, he, Or.inr rfl⟩)), by simp⟩
      · rcases (Finset.mem_filter.mp hx_VC).2 with ⟨s, hs_C, hxs⟩
        rcases Finset.mem_biUnion.mp hs_C with ⟨tp, htp, hs_E⟩
        exact ⟨insert (inGuard tp.1.1) s,
          (hD₂_mem _).mpr (Or.inl ⟨tp, htp, s, hs_E, rfl⟩),
          Finset.mem_insert_of_mem hxs⟩

  have hVerts_card : (surf2Verts N D₂).card = 1 + N_Sig_lt.card + V_C.card := by
    have hDisj_ins : Disjoint (insert (inGuard e) (N_Sig_lt.image inGuard)) V_C := by
      refine Finset.disjoint_left.mpr fun x hx hvc => ?_
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx_img
      · exact hDisj_GV e hvc
      · rcases Finset.mem_image.mp hx_img with ⟨q, _, rfl⟩
        exact hDisj_GV q hvc
    have hNotMem_e : inGuard e ∉ N_Sig_lt.image inGuard := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨q, hq, heq⟩
      have hqe : q = e := hInjG heq
      exact lt_irrefl e (hqe ▸ (Finset.mem_filter.mp hq).2)
    rw [hVerts_eq, Finset.card_union_of_disjoint hDisj_ins,
      Finset.card_insert_of_notMem hNotMem_e, Finset.card_image_of_injective _ hInjG]
    omega

  
  let F₁ : Finset (Finset (Fin N)) :=
    S_e.biUnion (fun tp => (E_of tp).image (fun s => insert (inGuard tp.1.1) s))
  let F₂ : Finset (Finset (Fin N)) :=
    S_e1.image (fun tp => ({inGuard tp.1.1, inGuard e, w_of tp.1.2.2} : Finset (Fin N)))
  let F₃ₐ : Finset (Finset (Fin N)) :=
    S_e2.image (fun tp => ({inGuard tp.1.1, inGuard tp.1.2.1, w_of tp.1.2.1} : Finset (Fin N)))
  let F₃ᵦ : Finset (Finset (Fin N)) :=
    S_e2.image (fun tp => ({inGuard tp.1.1, inGuard tp.1.2.1, inGuard e} : Finset (Fin N)))

  have hD₂_toFinset : D₂.toFinset = (F₁ ∪ F₂) ∪ (F₃ₐ ∪ F₃ᵦ) := by
    ext f
    simp only [List.mem_toFinset, hD₂_mem, F₁, F₂, F₃ₐ, F₃ᵦ, S_e1, S_e2,
      Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro (⟨tp, htp, s, hs, rfl⟩ | ⟨tp, htp, he, rfl⟩ | ⟨tp, htp, he, rfl | rfl⟩)
      · exact Or.inl (Or.inl ⟨tp, htp, s, hs, rfl⟩)
      · exact Or.inl (Or.inr ⟨tp, ⟨htp, he⟩, rfl⟩)
      · exact Or.inr (Or.inl ⟨tp, ⟨htp, he⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨tp, ⟨htp, he⟩, rfl⟩)
    · rintro ((⟨tp, htp, s, hs, rfl⟩ | ⟨tp, ⟨htp, he⟩, rfl⟩) |
              (⟨tp, ⟨htp, he⟩, rfl⟩ | ⟨tp, ⟨htp, he⟩, rfl⟩))
      · exact Or.inl ⟨tp, htp, s, hs, rfl⟩
      · exact Or.inr (Or.inl ⟨tp, htp, he, rfl⟩)
      · exact Or.inr (Or.inr ⟨tp, htp, he, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨tp, htp, he, Or.inr rfl⟩)

  have hSig_F₁ : ∀ {f}, f ∈ F₁ → (f ∩ G).card = 1 := by
    intro f hf
    rcases Finset.mem_biUnion.mp hf with ⟨tp, htp, hf_img⟩
    rcases Finset.mem_image.mp hf_img with ⟨s, hs, rfl⟩
    rw [(hInter_ins1 tp.1.1 (Set.Subset.trans (hEdge_sub_Vof hs) (hV_sub_VC htp))).1]
    exact Finset.card_singleton _

  have hSig_F₂ : ∀ {f}, f ∈ F₂ → (f ∩ G).card = 2 ∧ inGuard e ∈ f := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨tp, htp1, rfl⟩
    rcases Finset.mem_filter.mp htp1 with ⟨htp, he⟩
    obtain ⟨h12, h23⟩ := hSe_ord tp htp
    rw [he] at h12 h23
    have hw_VC : w_of tp.1.2.2 ∈ V_C :=
      hSpoke_VC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt h23, tp, htp, by simp⟩)
    rw [(hInter_21 tp.1.1 e hw_VC).1, Finset.card_pair (hInjG.ne (ne_of_lt h12))]
    exact ⟨rfl, by simp⟩

  have hSig_F₃ₐ : ∀ {f}, f ∈ F₃ₐ → (f ∩ G).card = 2 ∧ inGuard e ∉ f := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨tp, htp2, rfl⟩
    rcases Finset.mem_filter.mp htp2 with ⟨htp, he⟩
    obtain ⟨h12, h23⟩ := hSe_ord tp htp
    rw [he] at h23
    have h1e : tp.1.1 < e := lt_trans h12 h23
    have hw_VC : w_of tp.1.2.1 ∈ V_C :=
      hSpoke_VC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt h23, tp, htp, by simp⟩)
    rw [(hInter_21 tp.1.1 tp.1.2.1 hw_VC).1, Finset.card_pair (hInjG.ne (ne_of_lt h12))]
    refine ⟨rfl, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (hge | hge | hge)
    · exact ne_of_lt h1e (hInjG hge).symm
    · exact ne_of_lt h23 (hInjG hge).symm
    · exact hGuard_ne_VC e hw_VC hge

  have hSig_F₃ᵦ : ∀ {f}, f ∈ F₃ᵦ → (f ∩ G).card = 3 := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨tp, htp2, rfl⟩
    rcases Finset.mem_filter.mp htp2 with ⟨htp, he⟩
    obtain ⟨h12, h23⟩ := hSe_ord tp htp
    rw [he] at h23
    have h1e : tp.1.1 < e := lt_trans h12 h23
    have hSubG : ({inGuard tp.1.1, inGuard tp.1.2.1, inGuard e} : Finset (Fin N)) ∩ G =
        {inGuard tp.1.1, inGuard tp.1.2.1, inGuard e} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl | rfl <;> exact hInG _⟩⟩
    rw [hSubG]
    exact hCard3 (hInjG.ne (ne_of_lt h12)) (hInjG.ne (ne_of_lt h1e)) (hInjG.ne (ne_of_lt h23))

  have hF₁_card : F₁.card = C_ι.card := by
    have hC_card : C_ι.card = ∑ tp ∈ S_e, (E_of tp).card :=
      Finset.card_biUnion (fun tp₁ htp₁ tp₂ htp₂ hne => hE_disj tp₁ htp₁ tp₂ htp₂ hne)
    have hF₁_bi : F₁.card =
        ∑ tp ∈ S_e, ((E_of tp).image (fun s => insert (inGuard tp.1.1) s)).card := by
      refine Finset.card_biUnion (fun tp₁ htp₁ tp₂ htp₂ hne => Finset.disjoint_left.mpr ?_)
      intro f hf₁ hf₂
      rcases Finset.mem_image.mp hf₁ with ⟨s₁, hs₁, rfl⟩
      rcases Finset.mem_image.mp hf₂ with ⟨s₂, hs₂, heq⟩
      have hi₁ := (hInter_ins1 tp₁.1.1 (Set.Subset.trans (hEdge_sub_Vof hs₁) (hV_sub_VC htp₁))).2
      have hi₂ := (hInter_ins1 tp₂.1.1 (Set.Subset.trans (hEdge_sub_Vof hs₂) (hV_sub_VC htp₂))).2
      have hs_eq : s₁ = s₂ := by rw [← hi₁, ← hi₂, heq]
      exact Finset.disjoint_left.mp (hE_disj tp₁ htp₁ tp₂ htp₂ hne) hs₁ (hs_eq ▸ hs₂)
    rw [hF₁_bi, hC_card]
    refine Finset.sum_congr rfl fun tp htp => Finset.card_image_of_injOn fun s₁ hs₁ s₂ hs₂ heq => ?_
    have hi₁ := (hInter_ins1 tp.1.1 (Set.Subset.trans (hEdge_sub_Vof hs₁) (hV_sub_VC htp))).2
    have hi₂ := (hInter_ins1 tp.1.1 (Set.Subset.trans (hEdge_sub_Vof hs₂) (hV_sub_VC htp))).2
    rw [← hi₁, ← hi₂, heq]

  have hF₂_card : F₂.card = S_e1.card := by
    refine Finset.card_image_of_injOn fun tp₁ htp₁_f tp₂ htp₂_f heq => ?_
    rcases Finset.mem_filter.mp htp₁_f with ⟨htp₁, he₁⟩
    rcases Finset.mem_filter.mp htp₂_f with ⟨htp₂, he₂⟩
    obtain ⟨h12_1, h23_1⟩ := hSe_ord tp₁ htp₁
    obtain ⟨h12_2, h23_2⟩ := hSe_ord tp₂ htp₂
    rw [he₁] at h12_1 h23_1
    rw [he₂] at h12_2 h23_2
    have hq₁_NSig : tp₁.1.2.2 ∈ N_Sig :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt h23_1, tp₁, htp₁, by simp⟩
    have hq₂_NSig : tp₂.1.2.2 ∈ N_Sig :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt h23_2, tp₂, htp₂, by simp⟩
    have hi₁ := hInter_21 tp₁.1.1 e (hSpoke_VC hq₁_NSig)
    have hi₂ := hInter_21 tp₂.1.1 e (hSpoke_VC hq₂_NSig)
    have hw_eq : ({w_of tp₁.1.2.2} : Finset (Fin N)) = {w_of tp₂.1.2.2} := by
      rw [← hi₁.2, ← hi₂.2, heq]
    have h3_eq : tp₁.1.2.2 = tp₂.1.2.2 :=
      hw_inj _ hq₁_NSig _ hq₂_NSig (Finset.singleton_injective hw_eq)
    have hg_eq : ({inGuard tp₁.1.1, inGuard e} : Finset (Fin N)) =
        {inGuard tp₂.1.1, inGuard e} := by
      rw [← hi₁.1, ← hi₂.1, heq]
    have hm : inGuard tp₁.1.1 ∈ ({inGuard tp₂.1.1, inGuard e} : Finset (Fin N)) := by
      rw [← hg_eq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have h1_eq : tp₁.1.1 = tp₂.1.1 := by
      rcases hm with h | h
      · exact hInjG h
      · exact absurd (hInjG h) (ne_of_lt h12_1)
    refine hSe_inj tp₁ htp₁ tp₂ htp₂ ?_
    rw [h1_eq, he₁, he₂, h3_eq]

  have hSe2_pair_inj : ∀ {tp₁ tp₂}, tp₁ ∈ S_e2 → tp₂ ∈ S_e2 →
      ({inGuard tp₁.1.1, inGuard tp₁.1.2.1, inGuard e} : Finset (Fin N)) =
        {inGuard tp₂.1.1, inGuard tp₂.1.2.1, inGuard e} → tp₁ = tp₂ := by
    intro tp₁ tp₂ htp₁_f htp₂_f heq
    rcases Finset.mem_filter.mp htp₁_f with ⟨htp₁, he₁⟩
    rcases Finset.mem_filter.mp htp₂_f with ⟨htp₂, he₂⟩
    have hImg₁ : (F_of tp₁).image inGuard = {inGuard tp₁.1.1, inGuard tp₁.1.2.1, inGuard e} := by
      simp [F_of, he₁]
    have hImg₂ : (F_of tp₂).image inGuard = {inGuard tp₂.1.1, inGuard tp₂.1.2.1, inGuard e} := by
      simp [F_of, he₂]
    have hF_eq : F_of tp₁ = F_of tp₂ :=
      Finset.image_injective hInjG (by rw [hImg₁, hImg₂, heq])
    exact hSe_inj tp₁ htp₁ tp₂ htp₂ hF_eq

  have hF₃ₐ_card : F₃ₐ.card = S_e2.card := by
    refine Finset.card_image_of_injOn fun tp₁ htp₁_f tp₂ htp₂_f heq => ?_
    rcases Finset.mem_filter.mp htp₁_f with ⟨htp₁, he₁⟩
    rcases Finset.mem_filter.mp htp₂_f with ⟨htp₂, he₂⟩
    obtain ⟨_, h23_1⟩ := hSe_ord tp₁ htp₁
    obtain ⟨_, h23_2⟩ := hSe_ord tp₂ htp₂
    rw [he₁] at h23_1; rw [he₂] at h23_2
    have hq₁_NSig : tp₁.1.2.1 ∈ N_Sig :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt h23_1, tp₁, htp₁, by simp⟩
    have hq₂_NSig : tp₂.1.2.1 ∈ N_Sig :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt h23_2, tp₂, htp₂, by simp⟩
    have hg_eq : ({inGuard tp₁.1.1, inGuard tp₁.1.2.1} : Finset (Fin N)) =
        {inGuard tp₂.1.1, inGuard tp₂.1.2.1} := by
      rw [← (hInter_21 tp₁.1.1 tp₁.1.2.1 (hSpoke_VC hq₁_NSig)).1,
          ← (hInter_21 tp₂.1.1 tp₂.1.2.1 (hSpoke_VC hq₂_NSig)).1, heq]
    have h3_eq : ({inGuard tp₁.1.1, inGuard tp₁.1.2.1, inGuard e} : Finset (Fin N)) =
        {inGuard tp₂.1.1, inGuard tp₂.1.2.1, inGuard e} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · have hm : inGuard tp₁.1.1 ∈ ({inGuard tp₂.1.1, inGuard tp₂.1.2.1} : Finset (Fin N)) := by
            rw [← hg_eq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · have hm : inGuard tp₁.1.2.1 ∈ ({inGuard tp₂.1.1, inGuard tp₂.1.2.1} : Finset (Fin N)) := by
            rw [← hg_eq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · have hm : inGuard tp₂.1.1 ∈ ({inGuard tp₁.1.1, inGuard tp₁.1.2.1} : Finset (Fin N)) := by
            rw [hg_eq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · have hm : inGuard tp₂.1.2.1 ∈ ({inGuard tp₁.1.1, inGuard tp₁.1.2.1} : Finset (Fin N)) := by
            rw [hg_eq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr rfl)
    exact hSe2_pair_inj htp₁_f htp₂_f h3_eq

  have hF₃ᵦ_card : F₃ᵦ.card = S_e2.card :=
    Finset.card_image_of_injOn (fun _ h₁ _ h₂ heq => hSe2_pair_inj h₁ h₂ heq)

  have hFaces_len : D₂.length = C_ι.card + S_e1.card + 2 * S_e2.card := by
    have hDisj12 : Disjoint F₁ F₂ := by
      refine Finset.disjoint_left.mpr fun f hf₁ hf₂ => ?_
      have c1 := hSig_F₁ hf₁; have c2 := (hSig_F₂ hf₂).1; omega
    have hDisj3ab : Disjoint F₃ₐ F₃ᵦ := by
      refine Finset.disjoint_left.mpr fun f hf₁ hf₂ => ?_
      have c1 := (hSig_F₃ₐ hf₁).1; have c2 := hSig_F₃ᵦ hf₂; omega
    have hDisj_12_3ab : Disjoint (F₁ ∪ F₂) (F₃ₐ ∪ F₃ᵦ) := by
      refine Finset.disjoint_left.mpr fun f hf₁₂ hf₃ => ?_
      rcases Finset.mem_union.mp hf₁₂ with hf₁ | hf₂ <;>
        rcases Finset.mem_union.mp hf₃ with hf₃ₐ | hf₃ᵦ
      · have c1 := hSig_F₁ hf₁; have c2 := (hSig_F₃ₐ hf₃ₐ).1; omega
      · have c1 := hSig_F₁ hf₁; have c2 := hSig_F₃ᵦ hf₃ᵦ; omega
      · exact (hSig_F₃ₐ hf₃ₐ).2 (hSig_F₂ hf₂).2
      · have c1 := (hSig_F₂ hf₂).1; have c2 := hSig_F₃ᵦ hf₃ᵦ; omega
    rw [← List.toFinset_card_of_nodup hNodup, hD₂_toFinset,
      Finset.card_union_of_disjoint hDisj_12_3ab,
      Finset.card_union_of_disjoint hDisj12,
      Finset.card_union_of_disjoint hDisj3ab,
      hF₁_card, hF₂_card, hF₃ₐ_card, hF₃ᵦ_card]
    omega

  
  have hTri_sub_GVC : ∀ {f}, f ∈ D₂ → f ⊆ G ∪ V_C := by
    intro f hf x hxf
    have hxV : x ∈ surf2Verts N D₂ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, f, hf, hxf⟩
    rw [hVerts_eq, Finset.mem_union, Finset.mem_insert] at hxV
    rcases hxV with (rfl | hx_lt) | hx_VC
    · exact Finset.mem_union_left _ (hInG e)
    · rcases Finset.mem_image.mp hx_lt with ⟨q, _, rfl⟩
      exact Finset.mem_union_left _ (hInG q)
    · exact Finset.mem_union_right _ hx_VC

  have hEdge_split : ∀ {d}, d ∈ surf2Edges N D₂ →
      d = (d ∩ G) ∪ (d ∩ V_C) ∧ (d ∩ G).card + (d ∩ V_C).card = 2 := by
    intro d hd
    rcases (Finset.mem_filter.mp hd).2 with ⟨hd_card, f, hf, hdf⟩
    have hSub : d ⊆ G ∪ V_C := Set.Subset.trans hdf (hTri_sub_GVC hf)
    have hEq : d = (d ∩ G) ∪ (d ∩ V_C) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hx
        rcases Finset.mem_union.mp (hSub hx) with hxG | hxVC
        · exact Or.inl ⟨hx, hxG⟩
        · exact Or.inr ⟨hx, hxVC⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hDisj : Disjoint (d ∩ G) (d ∩ V_C) :=
      Finset.disjoint_left.mpr fun x hxG hxVC =>
        Finset.disjoint_left.mp hDisj_G_VC (Finset.mem_inter.mp hxG).2 (Finset.mem_inter.mp hxVC).2
    refine ⟨hEq, ?_⟩
    rw [← Finset.card_union_of_disjoint hDisj, ← hEq, hd_card]

  let E₀₂ := (surf2Edges N D₂).filter (fun d => (d ∩ G).card = 0)
  let E₁₁ := (surf2Edges N D₂).filter (fun d => (d ∩ G).card = 1)
  let E₂₀ := (surf2Edges N D₂).filter (fun d => (d ∩ G).card = 2)

  have hEdges_part : surf2Edges N D₂ = (E₀₂ ∪ E₁₁) ∪ E₂₀ := by
    ext d
    simp only [E₀₂, E₁₁, E₂₀, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hd
      have hsum := (hEdge_split hd).2
      have h012 : (d ∩ G).card = 0 ∨ (d ∩ G).card = 1 ∨ (d ∩ G).card = 2 := by omega
      rcases h012 with h0 | h1 | h2
      · exact Or.inl (Or.inl ⟨hd, h0⟩)
      · exact Or.inl (Or.inr ⟨hd, h1⟩)
      · exact Or.inr ⟨hd, h2⟩
    · rintro ((⟨hd, _⟩ | ⟨hd, _⟩) | ⟨hd, _⟩) <;> exact hd

  
  have hE₀₂_eq : E₀₂ = C_ι := by
    ext d
    simp only [E₀₂, Finset.mem_filter]
    constructor
    · rintro ⟨hd, hdG0⟩
      obtain ⟨hd_eq, hsum⟩ := hEdge_split hd
      rw [Finset.card_eq_zero.mp hdG0, Finset.empty_union] at hd_eq
      rcases (Finset.mem_filter.mp hd).2 with ⟨hd_card, f, hf, hdf⟩
      have hd_sub_fVC : d ⊆ f ∩ V_C := by
        intro x hx
        refine Finset.mem_inter.mpr ⟨hdf hx, ?_⟩
        rw [hd_eq] at hx
        exact (Finset.mem_inter.mp hx).2
      rcases (hD₂_mem f).mp hf with
        ⟨tp, htp, s, hs, rfl⟩ |
        ⟨tp, htp, he, rfl⟩ |
        ⟨tp, htp, he, rfl | rfl⟩
      · rw [(hInter_ins1 tp.1.1 (Set.Subset.trans (hEdge_sub_Vof hs) (hV_sub_VC htp))).2] at hd_sub_fVC
        have hs_card : s.card ≤ d.card := by rw [hE_card2 tp htp s hs, hd_card]
        rw [Finset.eq_of_subset_of_card_le hd_sub_fVC hs_card]
        exact Finset.mem_biUnion.mpr ⟨tp, htp, hs⟩
      · obtain ⟨_, h23⟩ := hSe_ord tp htp; rw [he] at h23
        have hw_VC : w_of tp.1.2.2 ∈ V_C :=
          hSpoke_VC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt h23, tp, htp, by simp⟩)
        rw [(hInter_21 tp.1.1 e hw_VC).2] at hd_sub_fVC
        have hle := Finset.card_le_card hd_sub_fVC
        rw [hd_card, Finset.card_singleton] at hle; omega
      · obtain ⟨_, h23⟩ := hSe_ord tp htp; rw [he] at h23
        have hw_VC : w_of tp.1.2.1 ∈ V_C :=
          hSpoke_VC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt h23, tp, htp, by simp⟩)
        rw [(hInter_21 tp.1.1 tp.1.2.1 hw_VC).2] at hd_sub_fVC
        have hle := Finset.card_le_card hd_sub_fVC
        rw [hd_card, Finset.card_singleton] at hle; omega
      · have hfVC_empty : ({inGuard tp.1.1, inGuard tp.1.2.1, inGuard e} : Finset (Fin N)) ∩ V_C = ∅ := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
            iff_false, not_and]
          rintro (rfl | rfl | rfl) <;> exact hDisj_GV _
        rw [hfVC_empty] at hd_sub_fVC
        have hle := Finset.card_le_card hd_sub_fVC
        rw [hd_card, Finset.card_empty] at hle; omega
    · intro hd_C
      rcases Finset.mem_biUnion.mp hd_C with ⟨tp, htp, hd_E⟩
      have hd_sub_VC : d ⊆ V_C := Set.Subset.trans (hEdge_sub_Vof hd_E) (hV_sub_VC htp)
      have hdG_empty : d ∩ G = ∅ := by
        ext x
        simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
        exact fun hx => hNotG_of_VC (hd_sub_VC hx)
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ d, hE_card2 tp htp d hd_E,
        insert (inGuard tp.1.1) d, (hD₂_mem _).mpr (Or.inl ⟨tp, htp, d, hd_E, rfl⟩),
        Finset.subset_insert _ _⟩, ?_⟩
      rw [hdG_empty, Finset.card_empty]

  
  let E₂₀ₐ := N_Sig_lt.image (fun q => ({inGuard q, inGuard e} : Finset (Fin N)))
  let E₂₀ᵦ := S_e2.image (fun tp => ({inGuard tp.1.1, inGuard tp.1.2.1} : Finset (Fin N)))

  have hE₂₀_eq : E₂₀ = E₂₀ₐ ∪ E₂₀ᵦ := by
    ext d
    simp only [E₂₀, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hd, hdG2⟩
      rcases (Finset.mem_filter.mp hd).2 with ⟨hd_card, f, hf, hdf⟩
      have hd_eq_G : d ∩ G = d :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hdG2, hd_card])
      have hd_sub_fG : d ⊆ f ∩ G := by
        rw [← hd_eq_G]
        exact fun x hx => Finset.mem_inter.mpr ⟨hdf (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩
      rcases (hD₂_mem f).mp hf with
        ⟨tp, htp, s, hs, rfl⟩ |
        ⟨tp, htp, he, rfl⟩ |
        ⟨tp, htp, he, rfl | rfl⟩
      · rw [(hInter_ins1 tp.1.1 (Set.Subset.trans (hEdge_sub_Vof hs) (hV_sub_VC htp))).1] at hd_sub_fG
        have hle := Finset.card_le_card hd_sub_fG
        rw [hd_card, Finset.card_singleton] at hle; omega
      · obtain ⟨h12, h23⟩ := hSe_ord tp htp; rw [he] at h12 h23
        have hw_VC : w_of tp.1.2.2 ∈ V_C :=
          hSpoke_VC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt h23, tp, htp, by simp⟩)
        rw [(hInter_21 tp.1.1 e hw_VC).1] at hd_sub_fG
        have hd_eq : d = {inGuard tp.1.1, inGuard e} :=
          Finset.eq_of_subset_of_card_le hd_sub_fG
            (by rw [hd_card, Finset.card_pair (hInjG.ne (ne_of_lt h12))])
        left
        rw [hd_eq]
        have hq_NSig : tp.1.1 ∈ N_Sig :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt h12, tp, htp, by simp⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hq_NSig, h12⟩)
      · obtain ⟨h12, h23⟩ := hSe_ord tp htp; rw [he] at h23
        have hw_VC : w_of tp.1.2.1 ∈ V_C :=
          hSpoke_VC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt h23, tp, htp, by simp⟩)
        rw [(hInter_21 tp.1.1 tp.1.2.1 hw_VC).1] at hd_sub_fG
        have hd_eq : d = {inGuard tp.1.1, inGuard tp.1.2.1} :=
          Finset.eq_of_subset_of_card_le hd_sub_fG
            (by rw [hd_card, Finset.card_pair (hInjG.ne (ne_of_lt h12))])
        right
        rw [hd_eq]
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨htp, he⟩)
      · obtain ⟨h12, h23⟩ := hSe_ord tp htp; rw [he] at h23
        have h1e : tp.1.1 < e := lt_trans h12 h23
        by_cases hge : inGuard e ∈ d
        · left
          have hcard_er : (d.erase (inGuard e)).card = 1 := by
            rw [Finset.card_erase_of_mem hge, hd_card]
          obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hcard_er
          have hy_mem : y ∈ d.erase (inGuard e) := by rw [hy_eq]; simp
          have hy_d : y ∈ d := Finset.mem_of_mem_erase hy_mem
          have hy_ne : y ≠ inGuard e := Finset.ne_of_mem_erase hy_mem
          have hd_eq : d = {y, inGuard e} := by
            symm
            refine Finset.eq_of_subset_of_card_le ?_ (by rw [hd_card, Finset.card_pair hy_ne])
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have hy_f : y ∈ ({inGuard tp.1.1, inGuard tp.1.2.1, inGuard e} : Finset (Fin N)) := hdf hy_d
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy_f
          rcases hy_f with rfl | rfl | rfl
          · rw [hd_eq]
            have h1_NSig : tp.1.1 ∈ N_Sig :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt h1e, tp, htp, by simp⟩
            exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨h1_NSig, h1e⟩)
          · rw [hd_eq]
            have h2_NSig : tp.1.2.1 ∈ N_Sig :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt h23, tp, htp, by simp⟩
            exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨h2_NSig, h23⟩)
          · exact absurd rfl hy_ne
        · right
          have hd_sub12 : d ⊆ {inGuard tp.1.1, inGuard tp.1.2.1} := by
            intro z hz
            have hzf := hdf hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzf ⊢
            rcases hzf with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hz hge
          have hd_eq : d = {inGuard tp.1.1, inGuard tp.1.2.1} :=
            Finset.eq_of_subset_of_card_le hd_sub12
              (by rw [hd_card, Finset.card_pair (hInjG.ne (ne_of_lt h12))])
          rw [hd_eq]
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨htp, he⟩)
    · rintro (hd_a | hd_b)
      · rcases Finset.mem_image.mp hd_a with ⟨q, hq_lt, rfl⟩
        have hq_lt_e : q < e := (Finset.mem_filter.mp hq_lt).2
        have hd_card : ({inGuard q, inGuard e} : Finset (Fin N)).card = 2 :=
          Finset.card_pair (hInjG.ne (ne_of_lt hq_lt_e))
        have hd_inter : ({inGuard q, inGuard e} : Finset (Fin N)) ∩ G = {inGuard q, inGuard e} := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl <;> exact hInG _⟩⟩
        have hex_f : ∃ f ∈ D₂, ({inGuard q, inGuard e} : Finset (Fin N)) ⊆ f := by
          rcases hNSig_lt_witness hq_lt with
            ⟨tp, htp, he, rfl⟩ | ⟨tp, htp, he, rfl | rfl⟩
          · refine ⟨{inGuard tp.1.1, inGuard e, w_of tp.1.2.2},
              (hD₂_mem _).mpr (Or.inr (Or.inl ⟨tp, htp, he, rfl⟩)), ?_⟩
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | rfl <;> simp
          · refine ⟨{inGuard tp.1.1, inGuard tp.1.2.1, inGuard e},
              (hD₂_mem _).mpr (Or.inr (Or.inr ⟨tp, htp, he, Or.inr rfl⟩)), ?_⟩
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | rfl <;> simp
          · refine ⟨{inGuard tp.1.1, inGuard tp.1.2.1, inGuard e},
              (hD₂_mem _).mpr (Or.inr (Or.inr ⟨tp, htp, he, Or.inr rfl⟩)), ?_⟩
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | rfl <;> simp
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_card, hex_f⟩, by rw [hd_inter, hd_card]⟩
      · rcases Finset.mem_image.mp hd_b with ⟨tp, htp2, rfl⟩
        rcases Finset.mem_filter.mp htp2 with ⟨htp, he⟩
        obtain ⟨h12, _⟩ := hSe_ord tp htp
        have hd_card : ({inGuard tp.1.1, inGuard tp.1.2.1} : Finset (Fin N)).card = 2 :=
          Finset.card_pair (hInjG.ne (ne_of_lt h12))
        have hd_inter : ({inGuard tp.1.1, inGuard tp.1.2.1} : Finset (Fin N)) ∩ G =
            {inGuard tp.1.1, inGuard tp.1.2.1} := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl <;> exact hInG _⟩⟩
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_card,
          {inGuard tp.1.1, inGuard tp.1.2.1, inGuard e},
          (hD₂_mem _).mpr (Or.inr (Or.inr ⟨tp, htp, he, Or.inr rfl⟩)), ?_⟩,
          by rw [hd_inter, hd_card]⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl <;> simp

  have hE₂₀_card : E₂₀.card = N_Sig_lt.card + S_e2.card := by
    have hDisj_ab : Disjoint E₂₀ₐ E₂₀ᵦ := by
      refine Finset.disjoint_left.mpr fun d hda hdb => ?_
      rcases Finset.mem_image.mp hda with ⟨q, _, rfl⟩
      rcases Finset.mem_image.mp hdb with ⟨tp, htp2, heq⟩
      rcases Finset.mem_filter.mp htp2 with ⟨htp, he⟩
      obtain ⟨h12, h23⟩ := hSe_ord tp htp; rw [he] at h23
      have hge : inGuard e ∈ ({inGuard tp.1.1, inGuard tp.1.2.1} : Finset (Fin N)) := by
        rw [heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hge
      rcases hge with h | h
      · exact ne_of_lt (lt_trans h12 h23) (hInjG h).symm
      · exact ne_of_lt h23 (hInjG h).symm
    have ha_card : E₂₀ₐ.card = N_Sig_lt.card := by
      refine Finset.card_image_of_injOn fun q₁ hq₁ q₂ hq₂ heq => ?_
      have hq₁_lt : q₁ < e := (Finset.mem_filter.mp hq₁).2
      have hm : inGuard q₁ ∈ ({inGuard q₂, inGuard e} : Finset (Fin N)) := by
        rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · exact hInjG h
      · exact absurd (hInjG h) (ne_of_lt hq₁_lt)
    have hb_card : E₂₀ᵦ.card = S_e2.card := by
      refine Finset.card_image_of_injOn fun tp₁ htp₁_f tp₂ htp₂_f heq => ?_
      have h3_eq : ({inGuard tp₁.1.1, inGuard tp₁.1.2.1, inGuard e} : Finset (Fin N)) =
          {inGuard tp₂.1.1, inGuard tp₂.1.2.1, inGuard e} := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl)
          · have hm : inGuard tp₁.1.1 ∈ ({inGuard tp₂.1.1, inGuard tp₂.1.2.1} : Finset (Fin N)) := by
              rw [← heq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            exact hm.imp id Or.inl
          · have hm : inGuard tp₁.1.2.1 ∈ ({inGuard tp₂.1.1, inGuard tp₂.1.2.1} : Finset (Fin N)) := by
              rw [← heq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            exact hm.imp id Or.inl
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · have hm : inGuard tp₂.1.1 ∈ ({inGuard tp₁.1.1, inGuard tp₁.1.2.1} : Finset (Fin N)) := by
              rw [heq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            exact hm.imp id Or.inl
          · have hm : inGuard tp₂.1.2.1 ∈ ({inGuard tp₁.1.1, inGuard tp₁.1.2.1} : Finset (Fin N)) := by
              rw [heq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            exact hm.imp id Or.inl
          · exact Or.inr (Or.inr rfl)
      exact hSe2_pair_inj htp₁_f htp₂_f h3_eq
    rw [hE₂₀_eq, Finset.card_union_of_disjoint hDisj_ab, ha_card, hb_card]

  
  let Φ : Fin E × Fin N → Finset (Fin N) := fun p => {inGuard p.1, p.2}
  let P_int : Finset (Fin E × Fin N) :=
    S_e.biUnion (fun tp => (V_int tp).image (fun v => (tp.1.1, v)))
  let P_base : Finset (Fin E × Fin N) :=
    N_Sig.image (fun q => (min e q, w_of q))
  let P_s1 : Finset (Fin E × Fin N) :=
    S_e1.image (fun tp => (tp.1.1, w_of tp.1.2.2))
  let P_s2 : Finset (Fin E × Fin N) :=
    S_e2.image (fun tp => (tp.1.1, w_of tp.1.2.1))
  let P_all : Finset (Fin E × Fin N) := (P_int ∪ P_base) ∪ (P_s1 ∪ P_s2)

  have hΦ_inter : ∀ {a : Fin E} {v : Fin N}, v ∈ V_C →
      Φ (a, v) ∩ G = {inGuard a} ∧ Φ (a, v) ∩ V_C = {v} := by
    intro a v hv
    have hs : ({v} : Finset (Fin N)) ⊆ V_C := Finset.singleton_subset_iff.mpr hv
    exact hInter_ins1 a hs

  have hΦ_injOn : Set.InjOn Φ ((Finset.univ ×ˢ V_C : Finset (Fin E × Fin N)) : Set (Fin E × Fin N)) := by
    rintro ⟨a₁, v₁⟩ hp₁ ⟨a₂, v₂⟩ hp₂ heq
    have hv₁ : v₁ ∈ V_C := (Finset.mem_product.mp hp₁).2
    have hv₂ : v₂ ∈ V_C := (Finset.mem_product.mp hp₂).2
    have hg_eq : ({inGuard a₁} : Finset (Fin N)) = {inGuard a₂} := by
      rw [← (hΦ_inter hv₁).1, ← (hΦ_inter hv₂).1, heq]
    have hv_eq : ({v₁} : Finset (Fin N)) = {v₂} := by
      rw [← (hΦ_inter hv₁).2, ← (hΦ_inter hv₂).2, heq]
    exact Prod.ext (hInjG (Finset.singleton_injective hg_eq)) (Finset.singleton_injective hv_eq)

  have hPall_sub : P_all ⊆ Finset.univ ×ˢ V_C := by
    intro p hp
    refine Finset.mem_product.mpr ⟨Finset.mem_univ p.1, ?_⟩
    simp only [P_all, P_int, P_base, P_s1, P_s2, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_image] at hp
    rcases hp with ((⟨tp, htp, v, hv_int, rfl⟩ | ⟨q, hq, rfl⟩) |
                    (⟨tp, htp1, rfl⟩ | ⟨tp, htp2, rfl⟩))
    · exact hV_sub_VC htp (Finset.mem_sdiff.mp hv_int).1
    · exact hSpoke_VC hq
    · rcases Finset.mem_filter.mp htp1 with ⟨htp, he⟩
      obtain ⟨_, h23⟩ := hSe_ord tp htp; rw [he] at h23
      exact hSpoke_VC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt h23, tp, htp, by simp⟩)
    · rcases Finset.mem_filter.mp htp2 with ⟨htp, he⟩
      obtain ⟨_, h23⟩ := hSe_ord tp htp; rw [he] at h23
      exact hSpoke_VC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt h23, tp, htp, by simp⟩)

  have hPair_iff : ∀ (a : Fin E) {v : Fin N}, v ∈ V_C →
      ((∃ f ∈ D₂, inGuard a ∈ f ∧ v ∈ f) ↔ (a, v) ∈ P_all) := by
    intro a v hv_VC
    constructor
    · rintro ⟨f, hf, haf, hvf⟩
      rcases (hD₂_mem f).mp hf with
        ⟨tp, htp, s, hs, rfl⟩ |
        ⟨tp, htp, he, rfl⟩ |
        ⟨tp, htp, he, rfl | rfl⟩
      · have hs_VC : s ⊆ V_C := Set.Subset.trans (hEdge_sub_Vof hs) (hV_sub_VC htp)
        rw [Finset.mem_insert] at haf hvf
        have ha_eq : a = tp.1.1 := by
          rcases haf with h | h
          · exact hInjG h
          · exact absurd (hs_VC h) (hDisj_GV a)
        subst ha_eq
        have hvs : v ∈ s := by
          rcases hvf with rfl | h
          · exact absurd hv_VC (hDisj_GV tp.1.1)
          · exact h
        have hv_V : v ∈ V_of tp := hEdge_sub_Vof hs hvs
        by_cases hv_sp : v ∈ (s_of tp).image w_of
        · rcases Finset.mem_image.mp hv_sp with ⟨q, hq_s, rfl⟩
          have hq_NSig : q ∈ N_Sig := hMem_NSig htp hq_s
          rcases hSlot_trich htp with
            ⟨he, h1, h2, hs_eq⟩ | ⟨he, h1, _, hs_eq⟩ | ⟨he, h12, h2, hs_eq⟩
          · rw [hs_eq, Finset.mem_insert, Finset.mem_singleton] at hq_s
            have he_lt_q : e < q := by
              rcases hq_s with rfl | rfl
              · exact h1
              · exact lt_trans h1 h2
            have hmin : min e q = tp.1.1 := by rw [min_eq_left (le_of_lt he_lt_q), he]
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨q, hq_NSig, Prod.ext hmin rfl⟩))
          · rw [hs_eq, Finset.mem_insert, Finset.mem_singleton] at hq_s
            rcases hq_s with rfl | rfl
            · have hmin : min e tp.1.1 = tp.1.1 := min_eq_right (le_of_lt h1)
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨tp.1.1, hq_NSig, Prod.ext hmin rfl⟩))
            · exact Finset.mem_union_right _ (Finset.mem_union_left _
                (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨htp, he⟩)))
          · rw [hs_eq, Finset.mem_insert, Finset.mem_singleton] at hq_s
            rcases hq_s with rfl | rfl
            · have hmin : min e tp.1.1 = tp.1.1 := min_eq_right (le_of_lt (lt_trans h12 h2))
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨tp.1.1, hq_NSig, Prod.ext hmin rfl⟩))
            · exact Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨htp, he⟩)))
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
          exact Finset.mem_biUnion.mpr ⟨tp, htp,
            Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hv_V, hv_sp⟩)⟩
      · obtain ⟨_, h23⟩ := hSe_ord tp htp; rw [he] at h23
        have hq_NSig : tp.1.2.2 ∈ N_Sig :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt h23, tp, htp, by simp⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at haf hvf
        have hv_eq : v = w_of tp.1.2.2 := by
          rcases hvf with rfl | rfl | rfl
          · exact absurd hv_VC (hDisj_GV _)
          · exact absurd hv_VC (hDisj_GV _)
          · rfl
        subst hv_eq
        rcases haf with ha | ha | ha
        · rw [hInjG ha]
          exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨htp, he⟩)))
        · rw [hInjG ha]
          have hmin : min e tp.1.2.2 = e := min_eq_left (le_of_lt h23)
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨tp.1.2.2, hq_NSig, Prod.ext hmin rfl⟩))
        · exact absurd hv_VC (ha ▸ hDisj_GV a)
      · obtain ⟨_, h23⟩ := hSe_ord tp htp; rw [he] at h23
        have hq_NSig : tp.1.2.1 ∈ N_Sig :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt h23, tp, htp, by simp⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at haf hvf
        have hv_eq : v = w_of tp.1.2.1 := by
          rcases hvf with rfl | rfl | rfl
          · exact absurd hv_VC (hDisj_GV _)
          · exact absurd hv_VC (hDisj_GV _)
          · rfl
        subst hv_eq
        rcases haf with ha | ha | ha
        · rw [hInjG ha]
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨htp, he⟩)))
        · rw [hInjG ha]
          have hmin : min e tp.1.2.1 = tp.1.2.1 := min_eq_right (le_of_lt h23)
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨tp.1.2.1, hq_NSig, Prod.ext hmin rfl⟩))
        · exact absurd hv_VC (ha ▸ hDisj_GV a)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
        rcases hvf with rfl | rfl | rfl <;> exact absurd hv_VC (hDisj_GV _)
    · intro hp
      simp only [P_all, P_int, P_base, P_s1, P_s2, Finset.mem_union,
        Finset.mem_biUnion, Finset.mem_image] at hp
      rcases hp with ((⟨tp, htp, v', hv'_int, heq⟩ | ⟨q, hq, heq⟩) |
                      (⟨tp, htp1, heq⟩ | ⟨tp, htp2, heq⟩))
      · injection heq with ha hv'; subst ha; subst hv'
        rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv'_int).1).2 with ⟨s, hs, hvs⟩
        exact ⟨insert (inGuard tp.1.1) s,
          (hD₂_mem _).mpr (Or.inl ⟨tp, htp, s, hs, rfl⟩),
          Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hvs⟩
      · injection heq with ha hv'; subst ha; subst hv'
        obtain ⟨tp, htp, hq_s⟩ := hNSig_iff.mp hq
        rcases hSlot_trich htp with
          ⟨he, h1, h2, hs_eq⟩ | ⟨he, h1, _, hs_eq⟩ | ⟨he, h12, h2, hs_eq⟩
        · have hw_V : w_of q ∈ V_of tp := hV_ends tp htp q hq_s
          rw [hs_eq, Finset.mem_insert, Finset.mem_singleton] at hq_s
          have he_lt_q : e < q := by
            rcases hq_s with rfl | rfl
            · exact h1
            · exact lt_trans h1 h2
          have hmin : min e q = tp.1.1 := by rw [min_eq_left (le_of_lt he_lt_q), he]
          rcases (Finset.mem_filter.mp hw_V).2 with ⟨s, hs, hws⟩
          rw [hmin]
          exact ⟨insert (inGuard tp.1.1) s,
            (hD₂_mem _).mpr (Or.inl ⟨tp, htp, s, hs, rfl⟩),
            Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hws⟩
        · have hw_V : w_of q ∈ V_of tp := hV_ends tp htp q hq_s
          rw [hs_eq, Finset.mem_insert, Finset.mem_singleton] at hq_s
          rcases hq_s with rfl | rfl
          · rw [min_eq_right (le_of_lt h1)]
            rcases (Finset.mem_filter.mp hw_V).2 with ⟨s, hs, hws⟩
            exact ⟨insert (inGuard tp.1.1) s,
              (hD₂_mem _).mpr (Or.inl ⟨tp, htp, s, hs, rfl⟩),
              Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hws⟩
          · obtain ⟨_, h23⟩ := hSe_ord tp htp; rw [he] at h23
            rw [min_eq_left (le_of_lt h23)]
            exact ⟨{inGuard tp.1.1, inGuard e, w_of tp.1.2.2},
              (hD₂_mem _).mpr (Or.inr (Or.inl ⟨tp, htp, he, rfl⟩)), by simp, by simp⟩
        · have hw_V : w_of q ∈ V_of tp := hV_ends tp htp q hq_s
          rw [hs_eq, Finset.mem_insert, Finset.mem_singleton] at hq_s
          rcases hq_s with rfl | rfl
          · rw [min_eq_right (le_of_lt (lt_trans h12 h2))]
            rcases (Finset.mem_filter.mp hw_V).2 with ⟨s, hs, hws⟩
            exact ⟨insert (inGuard tp.1.1) s,
              (hD₂_mem _).mpr (Or.inl ⟨tp, htp, s, hs, rfl⟩),
              Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hws⟩
          · rw [min_eq_right (le_of_lt h2)]
            exact ⟨{inGuard tp.1.1, inGuard tp.1.2.1, w_of tp.1.2.1},
              (hD₂_mem _).mpr (Or.inr (Or.inr ⟨tp, htp, he, Or.inl rfl⟩)), by simp, by simp⟩
      · injection heq with ha hv'; subst ha; subst hv'
        rcases Finset.mem_filter.mp htp1 with ⟨htp, he⟩
        exact ⟨{inGuard tp.1.1, inGuard e, w_of tp.1.2.2},
          (hD₂_mem _).mpr (Or.inr (Or.inl ⟨tp, htp, he, rfl⟩)), by simp, by simp⟩
      · injection heq with ha hv'; subst ha; subst hv'
        rcases Finset.mem_filter.mp htp2 with ⟨htp, he⟩
        exact ⟨{inGuard tp.1.1, inGuard tp.1.2.1, w_of tp.1.2.1},
          (hD₂_mem _).mpr (Or.inr (Or.inr ⟨tp, htp, he, Or.inl rfl⟩)), by simp, by simp⟩

  have hE₁₁_eq : E₁₁ = P_all.image Φ := by
    ext d
    simp only [E₁₁, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hd, hdG1⟩
      obtain ⟨hd_eq, hsum⟩ := hEdge_split hd
      have hdVC1 : (d ∩ V_C).card = 1 := by omega
      obtain ⟨g₀, hg₀_eq⟩ := Finset.card_eq_one.mp hdG1
      obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hdVC1
      have hg₀_mem : g₀ ∈ d ∩ G := by rw [hg₀_eq]; simp
      have hv_mem : v ∈ d ∩ V_C := by rw [hv_eq]; simp
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hg₀_mem).2 with ⟨a, _, rfl⟩
      have hv_VC : v ∈ V_C := (Finset.mem_inter.mp hv_mem).2
      have hd_Φ : d = Φ (a, v) := by
        rw [hd_eq, hg₀_eq, hv_eq]
        ext x; simp [Φ]
      rcases (Finset.mem_filter.mp hd).2 with ⟨_, f, hf, hdf⟩
      have hex : ∃ f ∈ D₂, inGuard a ∈ f ∧ v ∈ f := by
        refine ⟨f, hf, hdf ?_, hdf ?_⟩
        · rw [hd_Φ]; simp [Φ]
        · rw [hd_Φ]; simp [Φ]
      exact ⟨(a, v), (hPair_iff a hv_VC).mp hex, hd_Φ.symm⟩
    · rintro ⟨⟨a, v⟩, hp, rfl⟩
      have hv_VC : v ∈ V_C := (Finset.mem_product.mp (hPall_sub hp)).2
      obtain ⟨f, hf, haf, hvf⟩ := (hPair_iff a hv_VC).mpr hp
      have hd_card : (Φ (a, v)).card = 2 := Finset.card_pair (hGuard_ne_VC a hv_VC)
      have hd_sub : Φ (a, v) ⊆ f := by
        intro x hx
        simp only [Φ, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_card, f, hf, hd_sub⟩,
        by rw [(hΦ_inter hv_VC).1, Finset.card_singleton]⟩

  have hE₁₁_card : E₁₁.card = C_ι.card + S_e1.card + S_e2.card := by
    have hPint_card : P_int.card = ∑ tp ∈ S_e, (V_int tp).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun tp _ =>
          Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      · intro tp₁ htp₁ tp₂ htp₂ hne
        refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
        rcases Finset.mem_image.mp hp₁ with ⟨v₁, hv₁, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨v₂, hv₂, heq⟩
        exact Finset.disjoint_left.mp (hDisj_Vint_pair htp₁ htp₂ hne) hv₁ ((Prod.mk.inj heq).2 ▸ hv₂)
    have hPbase_card : P_base.card = N_Sig.card :=
      Finset.card_image_of_injOn fun q₁ hq₁ q₂ hq₂ heq =>
        hw_inj q₁ hq₁ q₂ hq₂ (Prod.mk.inj heq).2
    have hPs1_card : P_s1.card = S_e1.card := by
      refine Finset.card_image_of_injOn fun tp₁ htp₁_f tp₂ htp₂_f heq => ?_
      rcases Finset.mem_filter.mp htp₁_f with ⟨htp₁, he₁⟩
      rcases Finset.mem_filter.mp htp₂_f with ⟨htp₂, he₂⟩
      obtain ⟨_, h23_1⟩ := hSe_ord tp₁ htp₁; rw [he₁] at h23_1
      obtain ⟨_, h23_2⟩ := hSe_ord tp₂ htp₂; rw [he₂] at h23_2
      have hq₁ : tp₁.1.2.2 ∈ N_Sig :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt h23_1, tp₁, htp₁, by simp⟩
      have hq₂ : tp₂.1.2.2 ∈ N_Sig :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt h23_2, tp₂, htp₂, by simp⟩
      have h1_eq : tp₁.1.1 = tp₂.1.1 := (Prod.mk.inj heq).1
      have h3_eq : tp₁.1.2.2 = tp₂.1.2.2 := hw_inj _ hq₁ _ hq₂ (Prod.mk.inj heq).2
      refine hSe_inj tp₁ htp₁ tp₂ htp₂ ?_
      rw [h1_eq, he₁, he₂, h3_eq]
    have hPs2_card : P_s2.card = S_e2.card := by
      refine Finset.card_image_of_injOn fun tp₁ htp₁_f tp₂ htp₂_f heq => ?_
      rcases Finset.mem_filter.mp htp₁_f with ⟨htp₁, he₁⟩
      rcases Finset.mem_filter.mp htp₂_f with ⟨htp₂, he₂⟩
      obtain ⟨_, h23_1⟩ := hSe_ord tp₁ htp₁; rw [he₁] at h23_1
      obtain ⟨_, h23_2⟩ := hSe_ord tp₂ htp₂; rw [he₂] at h23_2
      have hq₁ : tp₁.1.2.1 ∈ N_Sig :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt h23_1, tp₁, htp₁, by simp⟩
      have hq₂ : tp₂.1.2.1 ∈ N_Sig :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt h23_2, tp₂, htp₂, by simp⟩
      have h1_eq : tp₁.1.1 = tp₂.1.1 := (Prod.mk.inj heq).1
      have h2_eq : tp₁.1.2.1 = tp₂.1.2.1 := hw_inj _ hq₁ _ hq₂ (Prod.mk.inj heq).2
      refine hSe_inj tp₁ htp₁ tp₂ htp₂ ?_
      rw [h1_eq, h2_eq, he₁, he₂]
    have hSpoke_spec : ∀ {p}, p ∈ P_base ∪ (P_s1 ∪ P_s2) → p.2 ∈ N_Sig.image w_of := by
      intro p hp
      simp only [P_base, P_s1, P_s2, Finset.mem_union, Finset.mem_image] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨tp, htp1, rfl⟩ | ⟨tp, htp2, rfl⟩
      · exact Finset.mem_image_of_mem _ hq
      · rcases Finset.mem_filter.mp htp1 with ⟨htp, he⟩
        obtain ⟨_, h23⟩ := hSe_ord tp htp; rw [he] at h23
        exact Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt h23, tp, htp, by simp⟩)
      · rcases Finset.mem_filter.mp htp2 with ⟨htp, he⟩
        obtain ⟨_, h23⟩ := hSe_ord tp htp; rw [he] at h23
        exact Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt h23, tp, htp, by simp⟩)
    have hDisj_int_sp : Disjoint P_int (P_base ∪ (P_s1 ∪ P_s2)) := by
      refine Finset.disjoint_left.mpr fun p hp_int hp_sp => ?_
      rcases Finset.mem_biUnion.mp hp_int with ⟨tp, htp, hp_img⟩
      rcases Finset.mem_image.mp hp_img with ⟨v, hv_int, rfl⟩
      exact Finset.disjoint_left.mp hDisj_spoke_Vint (hSpoke_spec hp_sp)
        (Finset.mem_biUnion.mpr ⟨tp, htp, hv_int⟩)
    have hDisj_base_s12 : Disjoint P_base (P_s1 ∪ P_s2) := by
      refine Finset.disjoint_left.mpr fun p hp_b hp_s => ?_
      rcases Finset.mem_image.mp hp_b with ⟨q, hq, rfl⟩
      rcases Finset.mem_union.mp hp_s with hp1 | hp2
      · rcases Finset.mem_image.mp hp1 with ⟨tp, htp1, heq⟩
        rcases Finset.mem_filter.mp htp1 with ⟨htp, he⟩
        obtain ⟨h12, h23⟩ := hSe_ord tp htp; rw [he] at h12 h23
        have hq' : tp.1.2.2 ∈ N_Sig :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt h23, tp, htp, by simp⟩
        have hqq : tp.1.2.2 = q := hw_inj _ hq' q hq (Prod.mk.inj heq).2
        subst hqq
        have ha : tp.1.1 = min e tp.1.2.2 := (Prod.mk.inj heq).1
        rw [min_eq_left (le_of_lt h23)] at ha
        exact ne_of_lt h12 ha
      · rcases Finset.mem_image.mp hp2 with ⟨tp, htp2, heq⟩
        rcases Finset.mem_filter.mp htp2 with ⟨htp, he⟩
        obtain ⟨h12, h23⟩ := hSe_ord tp htp; rw [he] at h23
        have hq' : tp.1.2.1 ∈ N_Sig :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt h23, tp, htp, by simp⟩
        have hqq : tp.1.2.1 = q := hw_inj _ hq' q hq (Prod.mk.inj heq).2
        subst hqq
        have ha : tp.1.1 = min e tp.1.2.1 := (Prod.mk.inj heq).1
        rw [min_eq_right (le_of_lt h23)] at ha
        exact ne_of_lt h12 ha
    have hDisj_s1_s2 : Disjoint P_s1 P_s2 := by
      refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
      rcases Finset.mem_image.mp hp1 with ⟨tp₁, htp₁_f, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨tp₂, htp₂_f, heq⟩
      rcases Finset.mem_filter.mp htp₁_f with ⟨htp₁, he₁⟩
      rcases Finset.mem_filter.mp htp₂_f with ⟨htp₂, he₂⟩
      obtain ⟨_, h23_1⟩ := hSe_ord tp₁ htp₁; rw [he₁] at h23_1
      obtain ⟨_, h23_2⟩ := hSe_ord tp₂ htp₂; rw [he₂] at h23_2
      have hq₁ : tp₁.1.2.2 ∈ N_Sig :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt h23_1, tp₁, htp₁, by simp⟩
      have hq₂ : tp₂.1.2.1 ∈ N_Sig :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt h23_2, tp₂, htp₂, by simp⟩
      have hqq : tp₂.1.2.1 = tp₁.1.2.2 := hw_inj _ hq₂ _ hq₁ (Prod.mk.inj heq).2
      exact lt_asymm h23_1 (hqq ▸ h23_2)
    have hPall_reassoc : P_all = P_int ∪ (P_base ∪ (P_s1 ∪ P_s2)) := by
      ext p; simp [P_all]
    rw [hE₁₁_eq, Finset.card_image_of_injOn (hΦ_injOn.mono hPall_sub), hPall_reassoc,
      Finset.card_union_of_disjoint hDisj_int_sp,
      Finset.card_union_of_disjoint hDisj_base_s12,
      Finset.card_union_of_disjoint hDisj_s1_s2,
      hPint_card, hPbase_card, hPs1_card, hPs2_card]
    omega

  have hEdges_card : (surf2Edges N D₂).card =
      2 * C_ι.card + N_Sig_lt.card + S_e1.card + 2 * S_e2.card := by
    have hDisj01 : Disjoint E₀₂ E₁₁ := by
      refine Finset.disjoint_left.mpr fun d h0 h1 => ?_
      have c0 := (Finset.mem_filter.mp h0).2; have c1 := (Finset.mem_filter.mp h1).2; omega
    have hDisj01_2 : Disjoint (E₀₂ ∪ E₁₁) E₂₀ := by
      refine Finset.disjoint_left.mpr fun d h01 h2 => ?_
      have c2 := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have c0 := (Finset.mem_filter.mp h0).2; omega
      · have c1 := (Finset.mem_filter.mp h1).2; omega
    rw [hEdges_part, Finset.card_union_of_disjoint hDisj01_2,
      Finset.card_union_of_disjoint hDisj01, hE₀₂_eq, hE₁₁_card, hE₂₀_card]
    omega

  
  have hStarHub : ∀ (verts : Finset (Fin N)) (cells : List (Finset (Fin N))) (h₀ : Fin N),
      verts.Nonempty →
      (∀ u ∈ verts, Relation.ReflTransGen (fun a b => ∃ c ∈ cells, a ∈ c ∧ b ∈ c) u h₀) →
      IsSimpleGraphConn verts cells := by
    intro verts cells h₀ hne hHub
    have hRev : ∀ {x y : Fin N},
        Relation.ReflTransGen (fun a b => ∃ c ∈ cells, a ∈ c ∧ b ∈ c) x y →
        Relation.ReflTransGen (fun a b => ∃ c ∈ cells, a ∈ c ∧ b ∈ c) y x := by
      intro x y hxy
      induction hxy with
      | refl => exact .refl
      | tail _ hbc ih =>
          rcases hbc with ⟨c, hc, hb, hc'⟩
          exact Relation.ReflTransGen.head ⟨c, hc, hc', hb⟩ ih
    exact ⟨hne, fun u hu v hv => Relation.ReflTransGen.trans (hHub u hu) (hRev (hHub v hv))⟩

  have hGuard_lt_to_e : ∀ {q}, q ∈ N_Sig_lt →
      Relation.ReflTransGen (fun a b => ∃ c ∈ D₂, a ∈ c ∧ b ∈ c) (inGuard q) (inGuard e) := by
    intro q hq
    rcases hNSig_lt_witness hq with
      ⟨tp, htp, he, rfl⟩ | ⟨tp, htp, he, rfl | rfl⟩
    · exact .single ⟨{inGuard tp.1.1, inGuard e, w_of tp.1.2.2},
        (hD₂_mem _).mpr (Or.inr (Or.inl ⟨tp, htp, he, rfl⟩)), by simp, by simp⟩
    · exact .single ⟨{inGuard tp.1.1, inGuard tp.1.2.1, inGuard e},
        (hD₂_mem _).mpr (Or.inr (Or.inr ⟨tp, htp, he, Or.inr rfl⟩)), by simp, by simp⟩
    · exact .single ⟨{inGuard tp.1.1, inGuard tp.1.2.1, inGuard e},
        (hD₂_mem _).mpr (Or.inr (Or.inr ⟨tp, htp, he, Or.inr rfl⟩)), by simp, by simp⟩

  have hGlobalConn : IsSimpleGraphConn (surf2Verts N D₂) D₂ := by
    have hge_mem : inGuard e ∈ surf2Verts N D₂ := by
      rw [hVerts_eq]; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    refine hStarHub (surf2Verts N D₂) D₂ (inGuard e) ⟨inGuard e, hge_mem⟩ fun u hu => ?_
    rw [hVerts_eq, Finset.mem_union, Finset.mem_insert] at hu
    rcases hu with (rfl | hu_lt) | hu_VC
    · exact .refl
    · rcases Finset.mem_image.mp hu_lt with ⟨q, hq, rfl⟩
      exact hGuard_lt_to_e hq
    · rcases (Finset.mem_filter.mp hu_VC).2 with ⟨s, hs_C, hus⟩
      rcases Finset.mem_biUnion.mp hs_C with ⟨tp, htp, hs_E⟩
      have hStep1 : Relation.ReflTransGen (fun a b => ∃ c ∈ D₂, a ∈ c ∧ b ∈ c)
          u (inGuard tp.1.1) :=
        .single ⟨insert (inGuard tp.1.1) s,
          (hD₂_mem _).mpr (Or.inl ⟨tp, htp, s, hs_E, rfl⟩),
          Finset.mem_insert_of_mem hus, Finset.mem_insert_self _ _⟩
      rcases hSlot_trich htp with ⟨he, _, _, _⟩ | ⟨_, h1, _, hs_eq⟩ | ⟨_, h12, h2, hs_eq⟩
      · rw [he] at hStep1; exact hStep1
      · have hq_lt : tp.1.1 ∈ N_Sig_lt :=
          Finset.mem_filter.mpr ⟨hMem_NSig htp (by rw [hs_eq]; simp), h1⟩
        exact hStep1.trans (hGuard_lt_to_e hq_lt)
      · have hq_lt : tp.1.1 ∈ N_Sig_lt :=
          Finset.mem_filter.mpr ⟨hMem_NSig htp (by rw [hs_eq]; simp), lt_trans h12 h2⟩
        exact hStep1.trans (hGuard_lt_to_e hq_lt)

  
  have hTri_card3 : ∀ {f}, f ∈ D₂ → f.card = 3 := by
    intro f hf
    rcases (hD₂_mem f).mp hf with
      ⟨tp, htp, s, hs, rfl⟩ |
      ⟨tp, htp, he, rfl⟩ |
      ⟨tp, htp, he, rfl | rfl⟩
    · have hnot : inGuard tp.1.1 ∉ s := fun hm =>
        hDisj_GV tp.1.1 (hV_sub_VC htp (hEdge_sub_Vof hs hm))
      rw [Finset.card_insert_of_notMem hnot, hE_card2 tp htp s hs]
    · obtain ⟨h12, h23⟩ := hSe_ord tp htp; rw [he] at h12 h23
      have hw_VC : w_of tp.1.2.2 ∈ V_C :=
        hSpoke_VC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt h23, tp, htp, by simp⟩)
      exact hCard3 (hInjG.ne (ne_of_lt h12)) (hGuard_ne_VC tp.1.1 hw_VC) (hGuard_ne_VC e hw_VC)
    · obtain ⟨h12, h23⟩ := hSe_ord tp htp; rw [he] at h23
      have hw_VC : w_of tp.1.2.1 ∈ V_C :=
        hSpoke_VC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt h23, tp, htp, by simp⟩)
      exact hCard3 (hInjG.ne (ne_of_lt h12)) (hGuard_ne_VC tp.1.1 hw_VC) (hGuard_ne_VC tp.1.2.1 hw_VC)
    · obtain ⟨h12, h23⟩ := hSe_ord tp htp; rw [he] at h23
      exact hCard3 (hInjG.ne (ne_of_lt h12)) (hInjG.ne (ne_of_lt (lt_trans h12 h23)))
        (hInjG.ne (ne_of_lt h23))

  have hPath1_lk : ∀ {w a b : Fin N} {f : Finset (Fin N)},
      f ∈ D₂ → w ∈ f → a ∈ f → a ≠ w → b ∈ f → b ≠ w →
      Relation.ReflTransGen
        (fun x y => ∃ c ∈ (D₂.filter (fun g => decide (w ∈ g))).map (fun g => g \ {w}),
          x ∈ c ∧ y ∈ c) a b := by
    intro w a b f hf hwf haf haw hbf hbw
    refine .single ⟨f \ {w}, List.mem_map_of_mem (List.mem_filter.mpr ⟨hf, decide_eq_true hwf⟩),
      Finset.mem_sdiff.mpr ⟨haf, Finset.mem_singleton.not.mpr haw⟩,
      Finset.mem_sdiff.mpr ⟨hbf, Finset.mem_singleton.not.mpr hbw⟩⟩

  have hSector_lk : ∀ {q : Fin E} {tp}, tp ∈ S_e → tp.1.1 = q →
      ∀ {x y : Fin N}, x ∈ V_of tp → y ∈ V_of tp →
      Relation.ReflTransGen
        (fun a b => ∃ c ∈ (D₂.filter (fun g => decide (inGuard q ∈ g))).map
          (fun g => g \ {inGuard q}), a ∈ c ∧ b ∈ c) x y := by
    intro q tp htp h1q x y hx hy
    have hChain := hE_conn tp htp x hx y hy
    induction hChain with
    | refl => exact .refl
    | tail _ hbc ih =>
        rcases hbc with ⟨s, hs, has, hbs⟩
        have hf : insert (inGuard tp.1.1) s ∈ D₂ := (hD₂_mem _).mpr (Or.inl ⟨tp, htp, s, hs, rfl⟩)
        rw [h1q] at hf
        have ha_VC : _ ∈ V_C := hV_sub_VC htp (hEdge_sub_Vof hs has)
        have hb_VC : _ ∈ V_C := hV_sub_VC htp (hEdge_sub_Vof hs hbs)
        exact (ih (hEdge_sub_Vof hs has)).tail ⟨insert (inGuard q) s \ {inGuard q},
          List.mem_map_of_mem (List.mem_filter.mpr ⟨hf, decide_eq_true (Finset.mem_insert_self _ _)⟩),
          Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem has,
            Finset.mem_singleton.not.mpr (hGuard_ne_VC q ha_VC).symm⟩,
          Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hbs,
            Finset.mem_singleton.not.mpr (hGuard_ne_VC q hb_VC).symm⟩⟩

  have hLinksConn : ∀ w ∈ surf2Verts N D₂,
      let lkE := (D₂.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
      let lkV := Finset.univ.filter (fun u => ∃ s ∈ lkE, u ∈ s)
      IsSimpleGraphConn lkV lkE := by
    intro w hw_verts
    dsimp only
    let lkE := (D₂.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
    let lkV := Finset.univ.filter (fun u => ∃ s ∈ lkE, u ∈ s)
    have hlkV_ne : lkV.Nonempty := by
      rcases (Finset.mem_filter.mp hw_verts).2 with ⟨f₀, hf₀, hwf₀⟩
      have hpos : 0 < (f₀ \ {w}).card := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hwf₀, hTri_card3 hf₀]
        omega
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hpos
      exact ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, f₀ \ {w},
        List.mem_map_of_mem (List.mem_filter.mpr ⟨hf₀, decide_eq_true hwf₀⟩), hu₀⟩⟩
    have hUnpack_lkV : ∀ {u}, u ∈ lkV → ∃ f ∈ D₂, w ∈ f ∧ u ∈ f ∧ u ≠ w := by
      intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨c, hc, huc⟩
      rcases List.mem_map.mp hc with ⟨f, hf_filt, rfl⟩
      rcases List.mem_filter.mp hf_filt with ⟨hf, hwf_dec⟩
      rcases Finset.mem_sdiff.mp huc with ⟨huf, hunw⟩
      exact ⟨f, hf, of_decide_eq_true hwf_dec, huf, Finset.mem_singleton.not.mp hunw⟩

    
    have hw_part := hw_verts
    rw [hVerts_eq, hVC_decomp, Finset.mem_union, Finset.mem_insert, Finset.mem_union] at hw_part
    rcases hw_part with (rfl | hw_lt) | (hw_sp | hw_int)
    · 
      let ρ : Fin E → Fin N := fun q => if e < q then w_of q else inGuard q
      have hρ_gt : ∀ {q : Fin E}, e < q → ρ q = w_of q := fun h => by simp [ρ, h]
      have hρ_not_gt : ∀ {q : Fin E}, ¬ e < q → ρ q = inGuard q := fun h => by simp [ρ, h]
      have hρ_ne : ∀ {q}, q ∈ N_Sig → ρ q ≠ inGuard e := by
        intro q hq
        dsimp only [ρ]
        split_ifs with hlt
        · exact (hGuard_ne_VC e (hSpoke_VC hq)).symm
        · exact hInjG.ne (Finset.mem_filter.mp hq).2.1
      have hBridge : ∀ {tp}, tp ∈ S_e → ∀ {a}, a ∈ s_of tp → ∀ {b}, b ∈ s_of tp →
          Relation.ReflTransGen (fun x y => ∃ c ∈ lkE, x ∈ c ∧ y ∈ c) (ρ a) (ρ b) := by
        intro tp htp a ha b hb
        rcases hSlot_trich htp with
          ⟨he, h1, h2, hs_eq⟩ | ⟨he, h1, h2, hs_eq⟩ | ⟨he, h12, h2, hs_eq⟩
        · have ha_gt : e < a := by
            rw [hs_eq, Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl
            · exact h1
            · exact lt_trans h1 h2
          have hb_gt : e < b := by
            rw [hs_eq, Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl
            · exact h1
            · exact lt_trans h1 h2
          rw [hρ_gt ha_gt, hρ_gt hb_gt]
          exact hSector_lk htp he (hV_ends tp htp a ha) (hV_ends tp htp b hb)
        · have hf₂ : ({inGuard tp.1.1, inGuard e, w_of tp.1.2.2} : Finset (Fin N)) ∈ D₂ :=
            (hD₂_mem _).mpr (Or.inr (Or.inl ⟨tp, htp, he, rfl⟩))
          have hρ_in : ∀ {z}, z ∈ s_of tp →
              ρ z ∈ ({inGuard tp.1.1, inGuard e, w_of tp.1.2.2} : Finset (Fin N)) := by
            intro z hz
            rw [hs_eq, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · rw [hρ_not_gt (not_lt_of_gt h1)]; simp
            · rw [hρ_gt h2]; simp
          exact hPath1_lk hf₂ (by simp) (hρ_in ha) (hρ_ne (hMem_NSig htp ha))
            (hρ_in hb) (hρ_ne (hMem_NSig htp hb))
        · have hf₃ᵦ : ({inGuard tp.1.1, inGuard tp.1.2.1, inGuard e} : Finset (Fin N)) ∈ D₂ :=
            (hD₂_mem _).mpr (Or.inr (Or.inr ⟨tp, htp, he, Or.inr rfl⟩))
          have hρ_in : ∀ {z}, z ∈ s_of tp →
              ρ z ∈ ({inGuard tp.1.1, inGuard tp.1.2.1, inGuard e} : Finset (Fin N)) := by
            intro z hz
            rw [hs_eq, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · rw [hρ_not_gt (not_lt_of_gt (lt_trans h12 h2))]; simp
            · rw [hρ_not_gt (not_lt_of_gt h2)]; simp
          exact hPath1_lk hf₃ᵦ (by simp) (hρ_in ha) (hρ_ne (hMem_NSig htp ha))
            (hρ_in hb) (hρ_ne (hMem_NSig htp hb))
      have hRimStep : ∀ {q₁ q₂ : Fin E},
          Relation.ReflTransGen (fun a b => ∃ tp ∈ S_e, a ∈ s_of tp ∧ b ∈ s_of tp) q₁ q₂ →
          Relation.ReflTransGen (fun x y => ∃ c ∈ lkE, x ∈ c ∧ y ∈ c) (ρ q₁) (ρ q₂) := by
        intro q₁ q₂ hChain
        induction hChain with
        | refl => exact .refl
        | tail _ hstep ih =>
            rcases hstep with ⟨tp, htp, hb, hc⟩
            exact ih.trans (hBridge htp hb hc)
      have hRimConn : ∀ {q₁}, q₁ ∈ N_Sig → ∀ {q₂}, q₂ ∈ N_Sig →
          Relation.ReflTransGen (fun x y => ∃ c ∈ lkE, x ∈ c ∧ y ∈ c) (ρ q₁) (ρ q₂) := by
        intro q₁ hq₁ q₂ hq₂
        exact hRimStep (hNSig_conn q₁ hq₁ q₂ hq₂)
      obtain ⟨tp₀, htp₀⟩ := hSe_ne
      let q₀ : Fin E := if tp₀.1.1 = e then tp₀.1.2.1 else tp₀.1.1
      have hq₀_NSig : q₀ ∈ N_Sig := by
        dsimp only [q₀]
        split_ifs with he₀
        · obtain ⟨h12, _⟩ := hSe_ord tp₀ htp₀; rw [he₀] at h12
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt h12, tp₀, htp₀, by simp⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀, tp₀, htp₀, by simp⟩
      refine hStarHub lkV lkE (ρ q₀) hlkV_ne fun u hu => ?_
      obtain ⟨f, hf, hwf, huf, hunw⟩ := hUnpack_lkV hu
      rcases (hD₂_mem f).mp hf with
        ⟨tp, htp, s, hs, rfl⟩ |
        ⟨tp, htp, he, rfl⟩ |
        ⟨tp, htp, he, rfl | rfl⟩
      · have hs_VC : s ⊆ V_C := Set.Subset.trans (hEdge_sub_Vof hs) (hV_sub_VC htp)
        rw [Finset.mem_insert] at hwf huf
        have he_tp : tp.1.1 = e := by
          rcases hwf with h | h
          · exact (hInjG h).symm
          · exact absurd (hs_VC h) (hDisj_GV e)
        have hus : u ∈ s := by
          rcases huf with rfl | h
          · exact absurd (congrArg inGuard he_tp) hunw
          · exact h
        obtain ⟨h12, _⟩ := hSe_ord tp htp; rw [he_tp] at h12
        have hq_s : tp.1.2.1 ∈ s_of tp :=
          Finset.mem_sdiff.mpr ⟨show tp.1.2.1 ∈ F_of tp by simp [F_of],
            Finset.mem_singleton.not.mpr (ne_of_gt h12)⟩
        have hStep1 := hSector_lk htp he_tp (hEdge_sub_Vof hs hus) (hV_ends tp htp tp.1.2.1 hq_s)
        rw [← hρ_gt h12] at hStep1
        exact hStep1.trans (hRimConn (hMem_NSig htp hq_s) hq₀_NSig)
      · obtain ⟨h12, h23⟩ := hSe_ord tp htp; rw [he] at h12 h23
        simp only [Finset.mem_insert, Finset.mem_singleton] at huf
        rcases huf with rfl | rfl | rfl
        · have h1_NSig : tp.1.1 ∈ N_Sig :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt h12, tp, htp, by simp⟩
          rw [← hρ_not_gt (not_lt_of_gt h12)]
          exact hRimConn h1_NSig hq₀_NSig
        · exact absurd rfl hunw
        · have h3_NSig : tp.1.2.2 ∈ N_Sig :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt h23, tp, htp, by simp⟩
          rw [← hρ_gt h23]
          exact hRimConn h3_NSig hq₀_NSig
      · obtain ⟨h12, h23⟩ := hSe_ord tp htp; rw [he] at h23
        have hw_VC : w_of tp.1.2.1 ∈ V_C :=
          hSpoke_VC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt h23, tp, htp, by simp⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
        rcases hwf with h | h | h
        · exact absurd (hInjG h).symm (ne_of_lt (lt_trans h12 h23))
        · exact absurd (hInjG h).symm (ne_of_lt h23)
        · exact absurd h (hGuard_ne_VC e hw_VC)
      · obtain ⟨h12, h23⟩ := hSe_ord tp htp; rw [he] at h23
        have h1e : tp.1.1 < e := lt_trans h12 h23
        simp only [Finset.mem_insert, Finset.mem_singleton] at huf
        rcases huf with rfl | rfl | rfl
        · have h1_NSig : tp.1.1 ∈ N_Sig :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt h1e, tp, htp, by simp⟩
          rw [← hρ_not_gt (not_lt_of_gt h1e)]
          exact hRimConn h1_NSig hq₀_NSig
        · have h2_NSig : tp.1.2.1 ∈ N_Sig :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt h23, tp, htp, by simp⟩
          rw [← hρ_not_gt (not_lt_of_gt h23)]
          exact hRimConn h2_NSig hq₀_NSig
        · exact absurd rfl hunw

    · 
      rcases Finset.mem_image.mp hw_lt with ⟨q, hq_lt, rfl⟩
      have hq_lt_e : q < e := (Finset.mem_filter.mp hq_lt).2
      have hge_ne_gq : inGuard e ≠ inGuard q := hInjG.ne (ne_of_gt hq_lt_e)
      refine hStarHub lkV lkE (inGuard e) hlkV_ne fun u hu => ?_
      obtain ⟨f, hf, hwf, huf, hunw⟩ := hUnpack_lkV hu
      rcases (hD₂_mem f).mp hf with
        ⟨tp, htp, s, hs, rfl⟩ |
        ⟨tp, htp, he, rfl⟩ |
        ⟨tp, htp, he, rfl | rfl⟩
      · have hs_VC : s ⊆ V_C := Set.Subset.trans (hEdge_sub_Vof hs) (hV_sub_VC htp)
        rw [Finset.mem_insert] at hwf huf
        have h1q : tp.1.1 = q := by
          rcases hwf with h | h
          · exact (hInjG h).symm
          · exact absurd (hs_VC h) (hDisj_GV q)
        have hus : u ∈ s := by
          rcases huf with rfl | h
          · exact absurd (congrArg inGuard h1q) hunw
          · exact h
        rcases hSlot_trich htp with
          ⟨he, _, _, _⟩ | ⟨he, _, h2, hs_eq⟩ | ⟨he, h12, h2, hs_eq⟩
        · exfalso; rw [← h1q, he] at hq_lt_e; exact lt_irrefl e hq_lt_e
        · have hp_s : tp.1.2.2 ∈ s_of tp := by rw [hs_eq]; simp
          have hp_NSig : tp.1.2.2 ∈ N_Sig := hMem_NSig htp hp_s
          have hStep1 := hSector_lk htp h1q (hEdge_sub_Vof hs hus) (hV_ends tp htp tp.1.2.2 hp_s)
          have hf₂ : ({inGuard tp.1.1, inGuard e, w_of tp.1.2.2} : Finset (Fin N)) ∈ D₂ :=
            (hD₂_mem _).mpr (Or.inr (Or.inl ⟨tp, htp, he, rfl⟩))
          exact hStep1.trans (hPath1_lk hf₂ (by rw [h1q]; simp) (by simp)
            (hGuard_ne_VC q (hSpoke_VC hp_NSig)).symm (by simp) hge_ne_gq)
        · have hp_s : tp.1.2.1 ∈ s_of tp := by rw [hs_eq]; simp
          have hp_NSig : tp.1.2.1 ∈ N_Sig := hMem_NSig htp hp_s
          have hgp_ne : inGuard tp.1.2.1 ≠ inGuard q := hInjG.ne (ne_of_gt (h1q ▸ h12))
          have hStep1 := hSector_lk htp h1q (hEdge_sub_Vof hs hus) (hV_ends tp htp tp.1.2.1 hp_s)
          have hf₃ₐ : ({inGuard tp.1.1, inGuard tp.1.2.1, w_of tp.1.2.1} : Finset (Fin N)) ∈ D₂ :=
            (hD₂_mem _).mpr (Or.inr (Or.inr ⟨tp, htp, he, Or.inl rfl⟩))
          have hf₃ᵦ : ({inGuard tp.1.1, inGuard tp.1.2.1, inGuard e} : Finset (Fin N)) ∈ D₂ :=
            (hD₂_mem _).mpr (Or.inr (Or.inr ⟨tp, htp, he, Or.inr rfl⟩))
          exact (hStep1.trans (hPath1_lk hf₃ₐ (by rw [h1q]; simp) (by simp)
            (hGuard_ne_VC q (hSpoke_VC hp_NSig)).symm (by simp) hgp_ne)).trans
            (hPath1_lk hf₃ᵦ (by rw [h1q]; simp) (by simp) hgp_ne (by simp) hge_ne_gq)
      · exact hPath1_lk hf hwf huf hunw (by simp) hge_ne_gq
      · obtain ⟨h12, h23⟩ := hSe_ord tp htp; rw [he] at h23
        have hw_VC : w_of tp.1.2.1 ∈ V_C :=
          hSpoke_VC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt h23, tp, htp, by simp⟩)
        have hf₃ᵦ : ({inGuard tp.1.1, inGuard tp.1.2.1, inGuard e} : Finset (Fin N)) ∈ D₂ :=
          (hD₂_mem _).mpr (Or.inr (Or.inr ⟨tp, htp, he, Or.inr rfl⟩))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
        rcases hwf with h1 | h2 | h3
        · have hq1 : q = tp.1.1 := hInjG h1
          have hgp_ne : inGuard tp.1.2.1 ≠ inGuard q := hInjG.ne (ne_of_gt (hq1 ▸ h12))
          exact (hPath1_lk hf (by rw [hq1]; simp) huf hunw (by simp) hgp_ne).trans
            (hPath1_lk hf₃ᵦ (by rw [hq1]; simp) (by simp) hgp_ne (by simp) hge_ne_gq)
        · have hq2 : q = tp.1.2.1 := hInjG h2
          have hgp_ne : inGuard tp.1.1 ≠ inGuard q := hInjG.ne (ne_of_lt (hq2 ▸ h12))
          exact (hPath1_lk hf (by rw [hq2]; simp) huf hunw (by simp) hgp_ne).trans
            (hPath1_lk hf₃ᵦ (by rw [hq2]; simp) (by simp) hgp_ne (by simp) hge_ne_gq)
        · exact absurd h3 (hGuard_ne_VC q hw_VC)
      · exact hPath1_lk hf hwf huf hunw (by simp) hge_ne_gq

    · 
      rcases Finset.mem_image.mp hw_sp with ⟨q, hq_NSig, rfl⟩
      have hw_VC : w_of q ∈ V_C := hSpoke_VC hq_NSig
      refine hStarHub lkV lkE (inGuard (min e q)) hlkV_ne fun u hu => ?_
      obtain ⟨f, hf, hwf, huf, hunw⟩ := hUnpack_lkV hu
      rcases (hD₂_mem f).mp hf with
        ⟨tp, htp, s, hs, rfl⟩ |
        ⟨tp, htp, he, rfl⟩ |
        ⟨tp, htp, he, rfl | rfl⟩
      · rw [Finset.mem_insert] at hwf
        have hws : w_of q ∈ s := by
          rcases hwf with h | h
          · exact absurd (h.symm ▸ hw_VC) (hDisj_GV tp.1.1)
          · exact h
        have hq_s : q ∈ s_of tp := (hSpoke_iso htp hq_NSig).mp (hEdge_sub_Vof hs hws)
        have hStep1 := hPath1_lk hf (Finset.mem_insert_of_mem hws) huf hunw
          (Finset.mem_insert_self _ _) (hGuard_ne_VC tp.1.1 hw_VC)
        rcases hSlot_trich htp with
          ⟨he, h1, h2, hs_eq⟩ | ⟨he, h1, h2, hs_eq⟩ | ⟨he, h12, h2, hs_eq⟩
        · rw [hs_eq, Finset.mem_insert, Finset.mem_singleton] at hq_s
          have he_lt_q : e < q := by
            rcases hq_s with rfl | rfl
            · exact h1
            · exact lt_trans h1 h2
          rw [min_eq_left (le_of_lt he_lt_q), ← he]
          exact hStep1
        · rw [hs_eq, Finset.mem_insert, Finset.mem_singleton] at hq_s
          rcases hq_s with rfl | rfl
          · rw [min_eq_right (le_of_lt h1)]
            exact hStep1
          · rw [min_eq_left (le_of_lt h2)]
            have hf₂ : ({inGuard tp.1.1, inGuard e, w_of tp.1.2.2} : Finset (Fin N)) ∈ D₂ :=
              (hD₂_mem _).mpr (Or.inr (Or.inl ⟨tp, htp, he, rfl⟩))
            exact hStep1.trans (hPath1_lk hf₂ (by simp) (by simp)
              (hGuard_ne_VC tp.1.1 hw_VC) (by simp) (hGuard_ne_VC e hw_VC))
        · rw [hs_eq, Finset.mem_insert, Finset.mem_singleton] at hq_s
          rcases hq_s with rfl | rfl
          · rw [min_eq_right (le_of_lt (lt_trans h12 h2))]
            exact hStep1
          · rw [min_eq_right (le_of_lt h2)]
            have hf₃ₐ : ({inGuard tp.1.1, inGuard tp.1.2.1, w_of tp.1.2.1} : Finset (Fin N)) ∈ D₂ :=
              (hD₂_mem _).mpr (Or.inr (Or.inr ⟨tp, htp, he, Or.inl rfl⟩))
            exact hStep1.trans (hPath1_lk hf₃ₐ (by simp) (by simp)
              (hGuard_ne_VC tp.1.1 hw_VC) (by simp) (hGuard_ne_VC tp.1.2.1 hw_VC))
      · obtain ⟨_, h23⟩ := hSe_ord tp htp; rw [he] at h23
        have hp_NSig : tp.1.2.2 ∈ N_Sig :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt h23, tp, htp, by simp⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
        have hq_eq : q = tp.1.2.2 := by
          rcases hwf with h | h | h
          · exact absurd h.symm (hGuard_ne_VC tp.1.1 hw_VC)
          · exact absurd h.symm (hGuard_ne_VC e hw_VC)
          · exact hw_inj q hq_NSig _ hp_NSig h
        subst hq_eq
        rw [min_eq_left (le_of_lt h23)]
        exact hPath1_lk hf (by simp) huf hunw (by simp) (hGuard_ne_VC e hw_VC)
      · obtain ⟨_, h23⟩ := hSe_ord tp htp; rw [he] at h23
        have hp_NSig : tp.1.2.1 ∈ N_Sig :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt h23, tp, htp, by simp⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
        have hq_eq : q = tp.1.2.1 := by
          rcases hwf with h | h | h
          · exact absurd h.symm (hGuard_ne_VC tp.1.1 hw_VC)
          · exact absurd h.symm (hGuard_ne_VC tp.1.2.1 hw_VC)
          · exact hw_inj q hq_NSig _ hp_NSig h
        subst hq_eq
        rw [min_eq_right (le_of_lt h23)]
        exact hPath1_lk hf (by simp) huf hunw (by simp) (hGuard_ne_VC tp.1.2.1 hw_VC)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
        rcases hwf with h | h | h
        · exact absurd h.symm (hGuard_ne_VC _ hw_VC)
        · exact absurd h.symm (hGuard_ne_VC _ hw_VC)
        · exact absurd h.symm (hGuard_ne_VC _ hw_VC)

    · 
      rcases Finset.mem_biUnion.mp hw_int with ⟨tp₀, htp₀, hw_vint₀⟩
      rcases Finset.mem_sdiff.mp hw_vint₀ with ⟨hw_V₀, hw_not_s₀⟩
      have hw_VC : w ∈ V_C := hV_sub_VC htp₀ hw_V₀
      have hw_not_sp : w ∉ N_Sig.image w_of :=
        Finset.disjoint_right.mp hDisj_spoke_Vint hw_int
      refine hStarHub lkV lkE (inGuard tp₀.1.1) hlkV_ne fun u hu => ?_
      obtain ⟨f, hf, hwf, huf, hunw⟩ := hUnpack_lkV hu
      rcases (hD₂_mem f).mp hf with
        ⟨tp, htp, s, hs, rfl⟩ |
        ⟨tp, htp, he, rfl⟩ |
        ⟨tp, htp, he, rfl | rfl⟩
      · rw [Finset.mem_insert] at hwf
        have hws : w ∈ s := by
          rcases hwf with rfl | h
          · exact absurd hw_VC (hDisj_GV tp.1.1)
          · exact h
        have htp_eq : tp = tp₀ := by
          by_contra hne
          have hinter : w ∈ V_of tp₀ ∩ V_of tp :=
            Finset.mem_inter.mpr ⟨hw_V₀, hEdge_sub_Vof hs hws⟩
          rw [hV_inter tp₀ htp₀ tp htp (Ne.symm hne)] at hinter
          rcases Finset.mem_image.mp hinter with ⟨q, hq_inter, rfl⟩
          exact hw_not_s₀ (Finset.mem_image_of_mem _ (Finset.mem_inter.mp hq_inter).1)
        subst htp_eq
        exact hPath1_lk hf (Finset.mem_insert_of_mem hws) huf hunw
          (Finset.mem_insert_self _ _) (hGuard_ne_VC tp.1.1 hw_VC)
      · obtain ⟨_, h23⟩ := hSe_ord tp htp; rw [he] at h23
        have hp_NSig : tp.1.2.2 ∈ N_Sig :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt h23, tp, htp, by simp⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
        rcases hwf with rfl | rfl | rfl
        · exact absurd hw_VC (hDisj_GV _)
        · exact absurd hw_VC (hDisj_GV _)
        · exact absurd (Finset.mem_image_of_mem _ hp_NSig) hw_not_sp
      · obtain ⟨_, h23⟩ := hSe_ord tp htp; rw [he] at h23
        have hp_NSig : tp.1.2.1 ∈ N_Sig :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt h23, tp, htp, by simp⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
        rcases hwf with rfl | rfl | rfl
        · exact absurd hw_VC (hDisj_GV _)
        · exact absurd hw_VC (hDisj_GV _)
        · exact absurd (Finset.mem_image_of_mem _ hp_NSig) hw_not_sp
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
        rcases hwf with rfl | rfl | rfl <;> exact absurd hw_VC (hDisj_GV _)

  
  refine ⟨hGlobalConn, hLinksConn, ?_⟩
  rw [hVerts_card, hVC_card, hEdges_card, hFaces_len]
  omega


theorem pecs_collar_box_bdry_vert_half_link_euler_one : ∀ {N_tot E : ℕ}
      (K_f N_raw N_pos : ZHCombMan3) (u_f : Fin K_f.n → ℝ) (c_b : ℝ)
      (π_raw : (Fin N_raw.n → ℝ) →ₗ[ℝ] (Fin K_f.n → ℝ))
      (π_pos : (Fin N_pos.n → ℝ) →ₗ[ℝ] (Fin N_raw.n → ℝ))
      (cutList : List (Fin K_f.n × Fin K_f.n))
      (hLen : cutList.length = E)
      (secTris : List ((Fin E × Fin E × Fin E) × Bool))
      (inGuard : Fin E → Fin N_tot)
      (inNpos : Fin N_pos.n → Fin N_tot)
      (isInner : Bool)
      (B_comp : Set (Fin N_raw.n → ℝ)),
      IsFC1CombMan3 N_raw →
      IsFC1CombMan3 N_pos →
      Set.InjOn π_pos N_pos.carrier →
      PFGSPosBdrySubdivSpec N_raw N_pos π_pos →
      PFGSFCollarData K_f N_raw N_pos u_f c_b π_raw π_pos
        cutList hLen secTris inGuard inNpos isInner B_comp →
      let T_G := @pfgsCollarTets N_tot E K_f N_raw N_pos u_f c_b π_raw π_pos
        cutList hLen secTris inGuard inNpos isInner
      ∀ u : Fin N_pos.n,
        (∃ f_N : Finset (Fin N_pos.n), N_pos.isBdryFace f_N ∧ u ∈ f_N) →
        π_pos (Pi.single u 1) ∈ B_comp →
        PFGSFHalfLinkDisk N_tot
          ((T_G.filter (fun t => decide (inNpos u ∈ zhTetFinset t))).map
            (fun t => zhTetFinset t \ {inNpos u})) :=
by
  intro N_tot E K_f N_raw N_pos u_f c_b π_raw π_pos cutList hLen secTris
    inGuard inNpos isInner B_comp hFC1_raw hFC1_pos hInj_pos hSubdiv hCol
  dsimp only
  intro u hu_bdry hu_Bcomp
  have hInjG : Function.Injective inGuard := hCol.1
  let T_G := @pfgsCollarTets N_tot E K_f N_raw N_pos u_f c_b π_raw π_pos
    cutList hLen secTris inGuard inNpos isInner
  let D₂ := (T_G.filter (fun t => decide (inNpos u ∈ zhTetFinset t))).map
    (fun t => zhTetFinset t \ {inNpos u})
  let lk_N := (N_pos.tets.filter (fun t => decide (u ∈ zhTetFinset t))).map
    (fun t => zhTetFinset t \ {u})
  let C_ι : Finset (Finset (Fin N_tot)) :=
    (surf2BdryEdges N_pos.n lk_N).image (Finset.image inNpos)
  let V_C : Finset (Fin N_tot) :=
    Finset.univ.filter (fun v : Fin N_tot => ∃ s ∈ C_ι, v ∈ s)
  rcases pecs_cbvh_collar_link_nodup_and_strata_extract
      K_f N_raw N_pos u_f c_b π_raw π_pos cutList hLen secTris inGuard inNpos isInner B_comp
      hFC1_raw hFC1_pos hInj_pos hSubdiv hCol u hu_bdry hu_Bcomp with
    ⟨hNodup, hC_ne, hC_card2, hC_conn, hC_reg2, hDisj_GV, hPos3 | hPos2 | hPos1⟩
  · obtain ⟨e₀, hD₂_mem⟩ := hPos3
    exact pecs_cbvh_two_reg_cycle_arc_and_cone_disk.2 D₂ C_ι (inGuard e₀)
      hNodup hC_ne hC_card2 hC_conn hC_reg2 (hDisj_GV e₀) hD₂_mem
  · obtain ⟨hVC_card, hArc⟩ :=
      pecs_cbvh_two_reg_cycle_arc_and_cone_disk.1 C_ι hC_ne hC_card2 hC_conn hC_reg2
    obtain ⟨a, m₁, m₂, w_m, w_p, E₁, E₂,
      hE₁_sub, hE₂_sub, hDisj12, hUnion12, hwm_ne_wp, hInter12,
      hDeg₁, hDeg₂, hm_ne, hD₂_mem⟩ := hPos2
    let V₁ : Finset (Fin N_tot) := Finset.univ.filter (fun v : Fin N_tot => ∃ s ∈ E₁, v ∈ s)
    let V₂ : Finset (Fin N_tot) := Finset.univ.filter (fun v : Fin N_tot => ∃ s ∈ E₂, v ∈ s)
    have hwm_inter : w_m ∈ V₁ ∩ V₂ := by
      rw [hInter12]; simp
    have hwp_inter : w_p ∈ V₁ ∩ V₂ := by
      rw [hInter12]; simp
    have hwm_V₁ : w_m ∈ V₁ := (Finset.mem_inter.mp hwm_inter).1
    have hwm_V₂ : w_m ∈ V₂ := (Finset.mem_inter.mp hwm_inter).2
    have hwp_V₁ : w_p ∈ V₁ := (Finset.mem_inter.mp hwp_inter).1
    have hwp_V₂ : w_p ∈ V₂ := (Finset.mem_inter.mp hwp_inter).2
    have hE₁_ne : E₁.Nonempty := by
      obtain ⟨s, hs, _⟩ := (Finset.mem_filter.mp hwm_V₁).2
      exact ⟨s, hs⟩
    have hE₂_ne : E₂.Nonempty := by
      obtain ⟨s, hs, _⟩ := (Finset.mem_filter.mp hwm_V₂).2
      exact ⟨s, hs⟩
    have hE₁_card2 : ∀ s ∈ E₁, s.card = 2 := fun s hs => hC_card2 s (hE₁_sub hs)
    have hE₂_card2 : ∀ s ∈ E₂, s.card = 2 := fun s hs => hC_card2 s (hE₂_sub hs)
    obtain ⟨hConn₁, hCard₁⟩ := hArc E₁ w_m w_p hE₁_sub hwm_V₁ hwp_V₁ hwm_ne_wp hDeg₁
    obtain ⟨hConn₂, hCard₂⟩ := hArc E₂ w_m w_p hE₂_sub hwm_V₂ hwp_V₂ hwm_ne_wp hDeg₂
    have hU : E₁ ∪ E₂ = C_ι := hUnion12
    have hV_union : V₁ ∪ V₂ = V_C := by
      ext v
      simp only [V₁, V₂, V_C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨s, hs, hv⟩ | ⟨s, hs, hv⟩)
        · exact ⟨s, hE₁_sub hs, hv⟩
        · exact ⟨s, hE₂_sub hs, hv⟩
      · rintro ⟨s, hs, hv⟩
        rw [← hU] at hs
        rcases Finset.mem_union.mp hs with hs₁ | hs₂
        · exact Or.inl ⟨s, hs₁, hv⟩
        · exact Or.inr ⟨s, hs₂, hv⟩
    have hga_not : inGuard a ∉ V₁ ∪ V₂ := by rw [hV_union]; exact hDisj_GV a
    have hgm₁_not : inGuard m₁ ∉ V₁ ∪ V₂ := by rw [hV_union]; exact hDisj_GV m₁
    have hgm₂_not : inGuard m₂ ∉ V₁ ∪ V₂ := by rw [hV_union]; exact hDisj_GV m₂
    exact pecs_cbvh_two_sector_fan_half_link_disk D₂ E₁ E₂
      (inGuard a) (inGuard m₁) (inGuard m₂) w_m w_p
      hNodup hE₁_ne hE₂_ne hDisj12 hE₁_card2 hE₂_card2 hwm_ne_wp hInter12
      hConn₁ hConn₂ hCard₁ hCard₂ hDeg₁ hDeg₂
      hga_not hgm₁_not hgm₂_not hm_ne hD₂_mem
  · obtain ⟨hVC_card, hArc⟩ :=
      pecs_cbvh_two_reg_cycle_arc_and_cone_disk.1 C_ι hC_ne hC_card2 hC_conn hC_reg2
    obtain ⟨e, S_e, E_of, w_of,
      hSe_ne, hSe_ord, hSe_has_e, hSe_inj, hNSig_conn, hNSig_deg2,
      hw_inj, hC_eq_biU, hE_sub, hE_disj, hEnds_deg, hV_inter, hD₂_mem⟩ := hPos1
    let N_Sig : Finset (Fin E) := Finset.univ.filter (fun q : Fin E =>
      q ≠ e ∧ ∃ tp ∈ S_e, q ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)))
    let V_of := fun tp => Finset.univ.filter (fun v : Fin N_tot => ∃ s ∈ E_of tp, v ∈ s)
    have hMem_NSig : ∀ tp ∈ S_e, ∀ q ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)) \ {e},
        q ∈ N_Sig := by
      intro tp htp q hq
      rcases Finset.mem_sdiff.mp hq with ⟨hq_tp, hq_ne⟩
      rw [Finset.mem_singleton] at hq_ne
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq_ne, tp, htp, hq_tp⟩
    have hE_ne : ∀ tp ∈ S_e, (E_of tp).Nonempty := by
      intro tp htp
      obtain ⟨q₁, _, _, _, hw₁, _, _⟩ := hEnds_deg tp htp
      obtain ⟨s, hs, _⟩ := (Finset.mem_filter.mp hw₁).2
      exact ⟨s, hs⟩
    have hE_card2 : ∀ tp ∈ S_e, ∀ s ∈ E_of tp, s.card = 2 :=
      fun tp htp s hs => hC_card2 s (hE_sub tp htp hs)
    have hV_ends : ∀ tp ∈ S_e,
        ∀ q ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)) \ {e}, w_of q ∈ V_of tp := by
      intro tp htp q hq
      obtain ⟨q₁, q₂, _, hs_eq, hw₁, hw₂, _⟩ := hEnds_deg tp htp
      rw [hs_eq, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact hw₁
      · exact hw₂
    have hArc_tp : ∀ tp ∈ S_e,
        (∀ x ∈ V_of tp, ∀ y ∈ V_of tp,
          Relation.ReflTransGen (fun a b => ∃ s ∈ E_of tp, a ∈ s ∧ b ∈ s) x y) ∧
        (V_of tp).card = (E_of tp).card + 1 := by
      intro tp htp
      obtain ⟨q₁, q₂, hq_ne, hs_eq, hw₁, hw₂, hDeg_tp⟩ := hEnds_deg tp htp
      have hq₁_s : q₁ ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)) \ {e} := by
        rw [hs_eq]; simp
      have hq₂_s : q₂ ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)) \ {e} := by
        rw [hs_eq]; simp
      have hw_ne : w_of q₁ ≠ w_of q₂ := fun heq =>
        hq_ne (hw_inj q₁ (hMem_NSig tp htp q₁ hq₁_s) q₂ (hMem_NSig tp htp q₂ hq₂_s) heq)
      exact hArc (E_of tp) (w_of q₁) (w_of q₂) (hE_sub tp htp) hw₁ hw₂ hw_ne hDeg_tp
    have hE_conn : ∀ tp ∈ S_e, ∀ x ∈ V_of tp, ∀ y ∈ V_of tp,
        Relation.ReflTransGen (fun a b => ∃ s ∈ E_of tp, a ∈ s ∧ b ∈ s) x y :=
      fun tp htp => (hArc_tp tp htp).1
    have hV_card : ∀ tp ∈ S_e, (V_of tp).card = (E_of tp).card + 1 :=
      fun tp htp => (hArc_tp tp htp).2
    have hDisj_GV' : ∀ a : Fin E,
        inGuard a ∉ Finset.univ.filter (fun v : Fin N_tot => ∃ s ∈ S_e.biUnion E_of, v ∈ s) := by
      intro a
      rw [← hC_eq_biU]
      exact hDisj_GV a
    have hVC_card' :
        (Finset.univ.filter (fun v : Fin N_tot => ∃ s ∈ S_e.biUnion E_of, v ∈ s)).card =
          (S_e.biUnion E_of).card := by
      rw [← hC_eq_biU]
      exact hVC_card
    exact pecs_cbvh_wheel_sector_half_link_disk D₂ e inGuard S_e E_of w_of
      hNodup hInjG hSe_ne hSe_ord hSe_has_e hSe_inj hNSig_conn hNSig_deg2
      hDisj_GV' hw_inj hE_ne hE_card2 hE_disj hV_ends hV_inter hE_conn hV_card
      hVC_card' hD₂_mem

