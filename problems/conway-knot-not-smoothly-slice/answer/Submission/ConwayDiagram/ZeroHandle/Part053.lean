import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part052

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem pecs_collar_nodup_footprint_and_pure_faces : ∀ {N_tot E : ℕ}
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
    (((pfgsOrientedBdryFaces N_pos).map pbtcTriFinset).Nodup ∧
     ∀ S : Finset (Fin N_pos.n), N_pos.isBdryFace S →
       ∃! f : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n,
         f ∈ pfgsOrientedBdryFaces N_pos ∧ pbtcTriFinset f = S) →
    (∀ r₁ r₂ : Fin N_raw.n, r₁ ≠ r₂ →
      pfgsEdgeChain N_raw N_pos π_pos r₁ r₂ =
        (pfgsEdgeChain N_raw N_pos π_pos r₂ r₁).reverse) →
    let T_G := @pfgsCollarTets N_tot E K_f N_raw N_pos u_f c_b π_raw π_pos
      cutList hLen secTris inGuard inNpos isInner
    (T_G.map zhTetFinset).Nodup ∧
    (∀ t ∈ T_G,
      (zhTetFinset t).card = 4 ∧
      (zhTetFinset t : Set (Fin N_tot)) ⊆ Set.range inGuard ∪ Set.range inNpos ∧
      (∃ x ∈ zhTetFinset t, x ∈ Set.range inGuard) ∧
      (∃ y ∈ zhTetFinset t, y ∈ Set.range inNpos)) ∧
    (∀ t ∈ T_G, ∀ u : Fin N_pos.n, inNpos u ∈ zhTetFinset t →
      (∃ f_N : Finset (Fin N_pos.n), N_pos.isBdryFace f_N ∧ u ∈ f_N) ∧
      π_pos (Pi.single u 1) ∈ B_comp) ∧
    (∀ f : Finset (Fin N_tot), f.card = 3 → (f : Set (Fin N_tot)) ⊆ Set.range inGuard →
      (((∃ tp ∈ secTris,
          f = ({inGuard tp.1.1, inGuard tp.1.2.1, inGuard tp.1.2.2} : Finset (Fin N_tot))) →
        (T_G.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1) ∧
       ((¬ ∃ tp ∈ secTris,
          f = ({inGuard tp.1.1, inGuard tp.1.2.1, inGuard tp.1.2.2} : Finset (Fin N_tot))) →
        (T_G.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 0))) ∧
    (∀ tp ∈ secTris, ∀ t ∈ T_G,
      ({inGuard tp.1.1, inGuard tp.1.2.1, inGuard tp.1.2.2} : Finset (Fin N_tot)) ⊆
        zhTetFinset t →
      let effPar := if isInner then tp.2 else !tp.2
      if effPar then
        zhTetHasOrientedFace t (inGuard tp.1.1) (inGuard tp.1.2.2) (inGuard tp.1.2.1) = true
      else
        zhTetHasOrientedFace t (inGuard tp.1.1) (inGuard tp.1.2.1) (inGuard tp.1.2.2) = true) ∧
    (∀ f_N : Finset (Fin N_pos.n), f_N.card = 3 →
      (((N_pos.isBdryFace f_N ∧ π_pos '' zhSimplexCarrier N_pos.n f_N ⊆ B_comp) →
        (T_G.filter (fun t => decide (f_N.image inNpos ⊆ zhTetFinset t))).length = 1 ∧
        ∀ t_N ∈ N_pos.tets, f_N ⊆ zhTetFinset t_N →
          ∀ t_G ∈ T_G, f_N.image inNpos ⊆ zhTetFinset t_G →
            ∀ a b c : Fin N_tot,
              ¬ (zhTetHasOrientedFace (pbtcMapTet inNpos t_N) a b c = true ∧
                 zhTetHasOrientedFace t_G a b c = true)) ∧
       ((¬ (N_pos.isBdryFace f_N ∧ π_pos '' zhSimplexCarrier N_pos.n f_N ⊆ B_comp)) →
        (T_G.filter (fun t => decide (f_N.image inNpos ⊆ zhTetFinset t))).length = 0))) :=
by
  intro N_tot E K_f N_raw N_pos u_f c_b π_raw π_pos cutList hLen secTris
    inGuard inNpos isInner B_comp _hFC1_raw hFC1_pos hInj_pos hSubdiv hCol
    hBdryNodup _hChainRev
  intro T_G
  rcases hCol with ⟨hInjG, hInjN, hDisjGN, hOrd, hSecNodupMap, _hCovE, _hEdge2,
    _hDirDisj, _hLk, hBcomp_sub, hBcomp_dichot, r_of, hInj_rof, hAnch_raw,
    hSec_raw, hBcomp_sec⟩
  have hSub1 := hSubdiv.1
  have hSub2 := hSubdiv.2.1
  have hSub3 := hSubdiv.2.2.1

  
  have hMapNodupInj : ∀ {α β : Type} {L : List α} {f : α → β},
      (L.map f).Nodup → L.Nodup ∧ ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y := by
    intro α β L f hnd
    refine ⟨List.Nodup.of_map f hnd, ?_⟩
    induction L with
    | nil => intro x hx; cases hx
    | cons hd tl ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      intro x hx y hy hxy
      rcases List.mem_cons.mp hx with rfl | hxtl <;>
        rcases List.mem_cons.mp hy with rfl | hytl
      · rfl
      · exact False.elim (hnd.1 (hxy ▸ List.mem_map_of_mem hytl))
      · exact False.elim (hnd.1 (hxy.symm ▸ List.mem_map_of_mem hxtl))
      · exact ih hnd.2 x hxtl y hytl hxy

  have hNodupFilterSingleton : ∀ {α : Type} {L : List α} (p : α → Bool) (x₀ : α),
      L.Nodup → x₀ ∈ L → p x₀ = true → (∀ x ∈ L, p x = true → x = x₀) →
      L.filter p = [x₀] := by
    intro α L p x₀ hnd hx₀ hpx₀ huniq
    induction L with
    | nil => cases hx₀
    | cons hd tl ih =>
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hx₀ with hEq0 | hxtl
      · subst x₀
        rw [List.filter_cons_of_pos hpx₀]
        suffices hnil : tl.filter p = [] by rw [hnil]
        rw [List.filter_eq_nil_iff]
        intro y hytl hpy
        have hyx : y = hd := huniq y (List.mem_cons_of_mem hd hytl) hpy
        exact hnd.1 (hyx ▸ hytl)
      · have hphd : ¬ p hd = true := by
          intro hphd
          have hhdx : hd = x₀ := huniq hd List.mem_cons_self hphd
          exact hnd.1 (hhdx ▸ hxtl)
        rw [List.filter_cons_of_neg hphd]
        exact ih hnd.2 hxtl (fun x hx hpx => huniq x (List.mem_cons_of_mem hd hx) hpx)

  have hFlatMapFilterSingleton : ∀ {α β : Type} {L : List α} (g : α → List β)
      (q : β → Bool) (x₀ : α) (y₀ : β),
      L.Nodup → x₀ ∈ L → (g x₀).filter q = [y₀] →
      (∀ x ∈ L, x ≠ x₀ → (g x).filter q = []) →
      (L.flatMap g).filter q = [y₀] := by
    intro α β L g q x₀ y₀ hnd hx₀ hgx₀ hother
    induction L with
    | nil => cases hx₀
    | cons hd tl ih =>
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons, List.filter_append]
      rcases List.mem_cons.mp hx₀ with hEq0 | hxtl
      · subst x₀
        rw [hgx₀]
        have htl_nil : (tl.flatMap g).filter q = [] := by
          rw [List.filter_eq_nil_iff]
          intro b hb hqb
          rcases List.mem_flatMap.mp hb with ⟨x, hxtl', hbx⟩
          have hxne : x ≠ hd := fun heq => hnd.1 (heq ▸ hxtl')
          have hmem : b ∈ (g x).filter q := List.mem_filter.mpr ⟨hbx, hqb⟩
          rw [hother x (List.mem_cons_of_mem hd hxtl') hxne] at hmem
          cases hmem
        rw [htl_nil]
        rfl
      · have hne : hd ≠ x₀ := fun heq => hnd.1 (heq ▸ hxtl)
        rw [hother hd List.mem_cons_self hne, List.nil_append]
        exact ih hnd.2 hxtl (fun x hx hne' => hother x (List.mem_cons_of_mem hd hx) hne')

  have hLenLe1Eq : ∀ {α : Type} {L : List α} {x y : α},
      L.length ≤ 1 → x ∈ L → y ∈ L → x = y := by
    intro α L x y hle hx hy
    cases L with
    | nil => cases hx
    | cons w tl =>
      cases tl with
      | nil =>
        rw [List.mem_singleton] at hx hy
        exact hx.trans hy.symm
      | cons _ _ =>
        simp at hle

  let triSetE : ((Fin E × Fin E × Fin E) × Bool) → Finset (Fin E) :=
    fun tp => {tp.1.1, tp.1.2.1, tp.1.2.2}
  obtain ⟨hSecNodup, hTriSetInj⟩ := hMapNodupInj hSecNodupMap
  obtain ⟨hBdryFacesNodup, _hBdryTriInj⟩ := hMapNodupInj hBdryNodup.1

  
  let u_of : Fin N_raw.n → Fin N_pos.n := fun r => Classical.choose (hSub1 r)
  have hu_of_spec : ∀ r : Fin N_raw.n,
      π_pos (Pi.single (u_of r) 1) = Pi.single r 1 ∧
      ∀ y : Fin N_pos.n, π_pos (Pi.single y 1) = Pi.single r 1 → y = u_of r :=
    fun r => Classical.choose_spec (hSub1 r)
  have hAnch_pos : ∀ r : Fin N_raw.n,
      pfgsAnchorVert π_pos (Pi.single r (1 : ℝ)) = some (u_of r) := by
    intro r
    unfold pfgsAnchorVert
    have hmem : u_of r ∈ List.finRange N_pos.n := List.mem_finRange (u_of r)
    have hdec : @decide (π_pos (Pi.single (u_of r) 1) = Pi.single r (1 : ℝ))
        (Classical.propDecidable _) = true :=
      @decide_eq_true _ (Classical.propDecidable _) (hu_of_spec r).1
    cases hfind : (List.finRange N_pos.n).find?
        (fun x => @decide (π_pos (Pi.single x 1) = Pi.single r (1 : ℝ))
          (Classical.propDecidable _)) with
    | none =>
      have hfalse := List.find?_eq_none.mp hfind (u_of r) hmem
      exact False.elim (hfalse hdec)
    | some w =>
      have hw := List.find?_some hfind
      have hw_eq : π_pos (Pi.single w 1) = Pi.single r (1 : ℝ) :=
        @of_decide_eq_true _ (Classical.propDecidable _) hw
      exact congrArg some ((hu_of_spec r).2 w hw_eq)

  let F_r_of : ((Fin E × Fin E × Fin E) × Bool) → Finset (Fin N_raw.n) :=
    fun tp => {r_of tp.1.1, r_of tp.1.2.1, r_of tp.1.2.2}
  let effPar_of : ((Fin E × Fin E × Fin E) × Bool) → Bool :=
    fun tp => if isInner then tp.2 else !tp.2
  let tet31_pt : ((Fin E × Fin E × Fin E) × Bool) →
      (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) :=
    fun tp => kstOrientFix
      (inGuard tp.1.1, inGuard tp.1.2.1, inGuard tp.1.2.2, inNpos (u_of (r_of tp.1.2.2)))
      (effPar_of tp)
  let tet31 : ((Fin E × Fin E × Fin E) × Bool) →
      List (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) :=
    fun tp => [tet31_pt tp]
  let ev_of : ((Fin E × Fin E × Fin E) × Bool) → List (Fin N_pos.n) :=
    fun tp => pfgsEdgeChain N_raw N_pos π_pos (r_of tp.1.2.1) (r_of tp.1.2.2)
  let tets22 : ((Fin E × Fin E × Fin E) × Bool) →
      List (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) :=
    fun tp => (List.range ((ev_of tp).length - 1)).filterMap (fun k =>
      if hk : k + 1 < (ev_of tp).length then
        some (kstOrientFix (inGuard tp.1.1, inGuard tp.1.2.1,
          inNpos ((ev_of tp)[k + 1]'hk),
          inNpos ((ev_of tp)[k]'(Nat.lt_of_succ_lt hk))) (effPar_of tp))
      else none)
  let subTris : ((Fin E × Fin E × Fin E) × Bool) →
      List (Fin N_pos.n × Fin N_pos.n × Fin N_pos.n) :=
    fun tp => (pfgsOrientedBdryFaces N_pos).filter (fun f =>
      @decide (π_pos (Pi.single f.1 1) ∈ zhSimplexCarrier N_raw.n (F_r_of tp) ∧
               π_pos (Pi.single f.2.1 1) ∈ zhSimplexCarrier N_raw.n (F_r_of tp) ∧
               π_pos (Pi.single f.2.2 1) ∈ zhSimplexCarrier N_raw.n (F_r_of tp))
        (Classical.propDecidable _))
  let phi13 : ((Fin E × Fin E × Fin E) × Bool) →
      (Fin N_pos.n × Fin N_pos.n × Fin N_pos.n) →
      (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) :=
    fun tp f => (inGuard tp.1.1, inNpos f.1, inNpos f.2.2, inNpos f.2.1)
  let tets13 : ((Fin E × Fin E × Fin E) × Bool) →
      List (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) :=
    fun tp => (subTris tp).map (phi13 tp)
  let secBlock : ((Fin E × Fin E × Fin E) × Bool) →
      List (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) :=
    fun tp => tet31 tp ++ tets22 tp ++ tets13 tp

  have hTG_eq : T_G = secTris.flatMap secBlock := by
    show @pfgsCollarTets N_tot E K_f N_raw N_pos u_f c_b π_raw π_pos
      cutList hLen secTris inGuard inNpos isInner = secTris.flatMap secBlock
    unfold pfgsCollarTets
    dsimp only
    congr 1
    funext ⟨⟨e₀, e₁, e₂⟩, posPar⟩
    dsimp only
    rw [(hAnch_raw e₀).1, (hAnch_raw e₁).1, (hAnch_raw e₂).1]
    dsimp only
    rw [hAnch_pos (r_of e₂)]

  
  have hOrientFinset : ∀ {n₀ : ℕ} (tet : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀) (b : Bool),
      zhTetFinset (kstOrientFix tet b) = zhTetFinset tet := by
    rintro n₀ ⟨x₀, x₁, x₂, x₃⟩ b
    cases b <;> (ext z; simp [kstOrientFix, zhTetFinset]; try tauto)

  have hSingleInSimplex : ∀ {n₀ : ℕ} {S : Finset (Fin n₀)} {x : Fin n₀},
      x ∈ S ↔ (Pi.single x (1 : ℝ) : Fin n₀ → ℝ) ∈ zhSimplexCarrier n₀ S := by
    intro n₀ S x
    constructor
    · intro hx
      refine ⟨?_, ?_, ?_⟩
      · intro i
        by_cases hix : i = x
        · subst hix; simp
        · simp [Pi.single_eq_of_ne hix]
      · rw [Finset.sum_eq_single x]
        · simp
        · intro b _ hbx; simp [Pi.single_eq_of_ne hbx]
        · intro hnx; exact False.elim (hnx (Finset.mem_univ x))
      · intro i hiS
        have hix : i ≠ x := fun h => hiS (h ▸ hx)
        simp [Pi.single_eq_of_ne hix]
    · intro hmem
      by_contra hxS
      have h0 : (Pi.single x (1 : ℝ) : Fin n₀ → ℝ) x = 0 := hmem.2.2 x hxS
      simp at h0

  have hSimplexMono : ∀ {n₀ : ℕ} {S₁ S₂ : Finset (Fin n₀)},
      S₁ ⊆ S₂ → zhSimplexCarrier n₀ S₁ ⊆ zhSimplexCarrier n₀ S₂ := by
    intro n₀ S₁ S₂ hsub w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun h1 => hi (hsub h1))⟩

  have hSimplexLinear : ∀ (S : Finset (Fin N_pos.n)) (F : Finset (Fin N_raw.n)),
      π_pos '' zhSimplexCarrier N_pos.n S ⊆ zhSimplexCarrier N_raw.n F ↔
        ∀ x ∈ S, π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n F := by
    intro S F
    constructor
    · intro hsub x hx
      exact hsub ⟨Pi.single x 1, hSingleInSimplex.mp hx, rfl⟩
    · rintro hverts _ ⟨w, hw, rfl⟩
      have hw_decomp : w = ∑ x ∈ S, w x • Pi.single x (1 : ℝ) := by
        ext i
        rw [Finset.sum_apply]
        by_cases hiS : i ∈ S
        · rw [Finset.sum_eq_single i]
          · simp
          · intro x _ hxi; simp [Pi.single_eq_of_ne (Ne.symm hxi)]
          · intro hni; exact False.elim (hni hiS)
        · rw [hw.2.2 i hiS, Finset.sum_eq_zero]
          intro x hxS
          have hix : i ≠ x := fun h => hiS (h ▸ hxS)
          simp [Pi.single_eq_of_ne hix]
      have hmap : π_pos w = ∑ x ∈ S, w x • π_pos (Pi.single x (1 : ℝ)) := by
        conv_lhs => rw [hw_decomp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        exact π_pos.map_smul (w x) (Pi.single x 1)
      have hw_sum_S : ∑ x ∈ S, w x = 1 := by
        rw [← hw.2.1]
        exact Finset.sum_subset (Finset.subset_univ S) (fun i _ hiS => hw.2.2 i hiS)
      rw [hmap]
      refine ⟨?_, ?_, ?_⟩
      · intro j
        rw [Finset.sum_apply]
        exact Finset.sum_nonneg fun x hxS =>
          mul_nonneg (hw.1 x) ((hverts x hxS).1 j)
      · simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        have h1 : ∀ x ∈ S, ∑ j : Fin N_raw.n, w x * π_pos (Pi.single x 1) j = w x := by
          intro x hxS
          rw [← Finset.mul_sum, (hverts x hxS).2.1, mul_one]
        rw [Finset.sum_congr rfl h1, hw_sum_S]
      · intro j hjF
        rw [Finset.sum_apply]
        refine Finset.sum_eq_zero fun x hxS => ?_
        simp [(hverts x hxS).2.2 j hjF]

  have hEdgeChainSpec : ∀ (r₁ r₂ : Fin N_raw.n),
      (pfgsEdgeChain N_raw N_pos π_pos r₁ r₂).Nodup ∧
      ∀ u ∈ pfgsEdgeChain N_raw N_pos π_pos r₁ r₂,
        (∃ f_N : Finset (Fin N_pos.n), N_pos.isBdryFace f_N ∧ u ∈ f_N) ∧
        π_pos (Pi.single u 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂} := by
    intro r₁ r₂
    unfold pfgsEdgeChain
    set l_filt := (List.finRange N_pos.n).filter (fun x =>
      @decide ((∃ f : Finset (Fin N_pos.n), N_pos.isBdryFace f ∧ x ∈ f) ∧
        π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂})
        (Classical.propDecidable _))
    set le_fn := fun x y : Fin N_pos.n =>
      @decide ((π_pos (Pi.single x 1)) r₂ ≤ (π_pos (Pi.single y 1)) r₂)
        (Classical.propDecidable _)
    have hperm := List.mergeSort_perm l_filt le_fn
    refine ⟨(hperm.nodup_iff).mpr ((List.nodup_finRange N_pos.n).filter _), ?_⟩
    intro u hu
    have hu_filt : u ∈ l_filt := (hperm.mem_iff).mp hu
    have hdec := (List.mem_filter.mp hu_filt).2
    exact @of_decide_eq_true _ (Classical.propDecidable _) hdec

  have hBdryFaceMem : ∀ {f : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n},
      f ∈ pfgsOrientedBdryFaces N_pos →
      N_pos.isBdryFace (pbtcTriFinset f) ∧
      ∃ t_N ∈ N_pos.tets, f ∈ pfgsTetOrientedFaces t_N := by
    intro f hf
    unfold pfgsOrientedBdryFaces at hf
    rcases List.mem_filter.mp hf with ⟨hf_flat, hdec⟩
    have hbdry : N_pos.isBdryFace (pbtcTriFinset f) :=
      @of_decide_eq_true _ (Classical.propDecidable _) hdec
    rcases List.mem_flatMap.mp hf_flat with ⟨t_N, ht_N, hf_ori⟩
    exact ⟨hbdry, t_N, ht_N, hf_ori⟩

  have hSubTrisSpec : ∀ {tp : (Fin E × Fin E × Fin E) × Bool}
      {f : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n},
      f ∈ subTris tp ↔
        f ∈ pfgsOrientedBdryFaces N_pos ∧
        ∀ u ∈ pbtcTriFinset f,
          π_pos (Pi.single u 1) ∈ zhSimplexCarrier N_raw.n (F_r_of tp) := by
    intro tp f
    dsimp only [subTris]
    rw [List.mem_filter]
    constructor
    · rintro ⟨hf_mem, hdec⟩
      obtain ⟨h1, h2, h3⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hdec
      refine ⟨hf_mem, fun u hu => ?_⟩
      simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    · rintro ⟨hf_mem, hall⟩
      refine ⟨hf_mem, @decide_eq_true _ (Classical.propDecidable _) ⟨?_, ?_, ?_⟩⟩
      · exact hall f.1 (by simp [pbtcTriFinset])
      · exact hall f.2.1 (by simp [pbtcTriFinset])
      · exact hall f.2.2 (by simp [pbtcTriFinset])

  have hPhi13Finset : ∀ (tp : (Fin E × Fin E × Fin E) × Bool)
      (f : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n),
      zhTetFinset (phi13 tp f) =
        insert (inGuard tp.1.1) ((pbtcTriFinset f).image inNpos) := by
    intro tp f
    ext z
    simp [phi13, zhTetFinset, pbtcTriFinset]
    tauto

  have hFrImage : ∀ tp : (Fin E × Fin E × Fin E) × Bool,
      F_r_of tp = (triSetE tp).image r_of := by
    intro tp
    ext r
    simp [F_r_of, triSetE]

  have hCard4_of_ne : ∀ {n₀ : ℕ} {a b c d : Fin n₀},
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ({a, b, c, d} : Finset (Fin n₀)).card = 4 := by
    intro n₀ a b c d hab hac had hbc hbd hcd
    have ha : a ∉ ({b, c, d} : Finset (Fin n₀)) := by simp [hab, hac, had]
    have hb : b ∉ ({c, d} : Finset (Fin n₀)) := by simp [hbc, hbd]
    have hc : c ∉ ({d} : Finset (Fin n₀)) := by simp [hcd]
    rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb,
      Finset.card_insert_of_notMem hc, Finset.card_singleton]

  
  
  
  have hC2 : ∀ t ∈ T_G,
      (zhTetFinset t).card = 4 ∧
      (zhTetFinset t : Set (Fin N_tot)) ⊆ Set.range inGuard ∪ Set.range inNpos ∧
      (∃ x ∈ zhTetFinset t, x ∈ Set.range inGuard) ∧
      (∃ y ∈ zhTetFinset t, y ∈ Set.range inNpos) := by
    intro t ht
    rw [hTG_eq, List.mem_flatMap] at ht
    rcases ht with ⟨tp, htp, ht_sec⟩
    obtain ⟨he01, he12⟩ := hOrd tp htp
    have he02 : tp.1.1 ≠ tp.1.2.2 := ne_of_lt (lt_trans he01 he12)
    dsimp only [secBlock] at ht_sec
    rcases List.mem_append.mp ht_sec with ht3122 | ht13
    · rcases List.mem_append.mp ht3122 with ht31 | ht22
      · 
        rw [List.mem_singleton] at ht31
        subst ht31
        dsimp only [tet31_pt]
        rw [hOrientFinset]
        dsimp only [zhTetFinset]
        refine ⟨hCard4_of_ne
            (hInjG.ne (ne_of_lt he01)) (hInjG.ne he02) (hDisjGN _ _)
            (hInjG.ne (ne_of_lt he12)) (hDisjGN _ _) (hDisjGN _ _),
          ?_, ⟨inGuard tp.1.1, by simp, ⟨tp.1.1, rfl⟩⟩,
          ⟨inNpos (u_of (r_of tp.1.2.2)), by simp, ⟨_, rfl⟩⟩⟩
        intro z hz
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨tp.1.1, rfl⟩
        · exact Or.inl ⟨tp.1.2.1, rfl⟩
        · exact Or.inl ⟨tp.1.2.2, rfl⟩
        · exact Or.inr ⟨_, rfl⟩
      · 
        dsimp only [tets22] at ht22
        rcases List.mem_filterMap.mp ht22 with ⟨k, _, hk_opt⟩
        split_ifs at hk_opt with hk
        injection hk_opt with ht_eq
        subst ht_eq
        rw [hOrientFinset]
        dsimp only [zhTetFinset]
        have hev_nd := (hEdgeChainSpec (r_of tp.1.2.1) (r_of tp.1.2.2)).1
        have hne_ev : (ev_of tp)[k + 1]'hk ≠ (ev_of tp)[k]'(Nat.lt_of_succ_lt hk) := by
          intro heq
          have hidx := (hev_nd.getElem_inj_iff).mp heq
          omega
        refine ⟨hCard4_of_ne
            (hInjG.ne (ne_of_lt he01)) (hDisjGN _ _) (hDisjGN _ _)
            (hDisjGN _ _) (hDisjGN _ _) (hInjN.ne hne_ev),
          ?_, ⟨inGuard tp.1.1, by simp, ⟨tp.1.1, rfl⟩⟩,
          ⟨inNpos ((ev_of tp)[k]'(Nat.lt_of_succ_lt hk)), by simp, ⟨_, rfl⟩⟩⟩
        intro z hz
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨tp.1.1, rfl⟩
        · exact Or.inl ⟨tp.1.2.1, rfl⟩
        · exact Or.inr ⟨_, rfl⟩
        · exact Or.inr ⟨_, rfl⟩
    · 
      dsimp only [tets13] at ht13
      rcases List.mem_map.mp ht13 with ⟨f, hf_sub, rfl⟩
      rw [hPhi13Finset]
      have hf_bdry : N_pos.isBdryFace (pbtcTriFinset f) :=
        (hBdryFaceMem (hSubTrisSpec.mp hf_sub).1).1
      have hg_not_mem : inGuard tp.1.1 ∉ (pbtcTriFinset f).image inNpos := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩
        exact hDisjGN tp.1.1 u hu.symm
      refine ⟨?_, ?_, ⟨inGuard tp.1.1, by simp, ⟨tp.1.1, rfl⟩⟩,
        ⟨inNpos f.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (by simp [pbtcTriFinset])),
          ⟨f.1, rfl⟩⟩⟩
      · rw [Finset.card_insert_of_notMem hg_not_mem,
          Finset.card_image_of_injective _ hInjN, hf_bdry.1]
      · intro z hz
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hz
        rcases hz with rfl | ⟨u, _, rfl⟩
        · exact Or.inl ⟨tp.1.1, rfl⟩
        · exact Or.inr ⟨u, rfl⟩

  have hC3 : ∀ t ∈ T_G, ∀ u : Fin N_pos.n, inNpos u ∈ zhTetFinset t →
      (∃ f_N : Finset (Fin N_pos.n), N_pos.isBdryFace f_N ∧ u ∈ f_N) ∧
      π_pos (Pi.single u 1) ∈ B_comp := by
    intro t ht u hu_mem
    rw [hTG_eq, List.mem_flatMap] at ht
    rcases ht with ⟨tp, htp, ht_sec⟩
    have hFr_B : zhSimplexCarrier N_raw.n (F_r_of tp) ⊆ B_comp := (hSec_raw tp htp).2.1
    dsimp only [secBlock] at ht_sec
    rcases List.mem_append.mp ht_sec with ht3122 | ht13
    · rcases List.mem_append.mp ht3122 with ht31 | ht22
      · 
        rw [List.mem_singleton] at ht31
        subst ht31
        dsimp only [tet31_pt] at hu_mem
        rw [hOrientFinset] at hu_mem
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu_mem
        rcases hu_mem with h | h | h | h
        · exact False.elim (hDisjGN _ _ h.symm)
        · exact False.elim (hDisjGN _ _ h.symm)
        · exact False.elim (hDisjGN _ _ h.symm)
        · have hu_eq : u = u_of (r_of tp.1.2.2) := hInjN h
          subst hu_eq
          have hB : π_pos (Pi.single (u_of (r_of tp.1.2.2)) 1) ∈ B_comp := by
            rw [(hu_of_spec (r_of tp.1.2.2)).1]
            exact (hAnch_raw tp.1.2.2).2.2
          have hbdry_pos : Pi.single (u_of (r_of tp.1.2.2)) (1 : ℝ) ∈ N_pos.bdryCarrier :=
            (hSub2 _).mpr (hBcomp_sub hB)
          rcases hbdry_pos with ⟨f_N, hf_bdry, hf_carr⟩
          exact ⟨⟨f_N, hf_bdry, hSingleInSimplex.mpr hf_carr⟩, hB⟩
      · 
        dsimp only [tets22] at ht22
        rcases List.mem_filterMap.mp ht22 with ⟨k, _, hk_opt⟩
        split_ifs at hk_opt with hk
        injection hk_opt with ht_eq
        subst ht_eq
        rw [hOrientFinset] at hu_mem
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu_mem
        have hu_ev : u ∈ ev_of tp := by
          rcases hu_mem with h | h | h | h
          · exact False.elim (hDisjGN _ _ h.symm)
          · exact False.elim (hDisjGN _ _ h.symm)
          · rw [hInjN h]; exact List.getElem_mem hk
          · rw [hInjN h]; exact List.getElem_mem (Nat.lt_of_succ_lt hk)
        obtain ⟨hbdry_ex, hcarr12⟩ := (hEdgeChainSpec (r_of tp.1.2.1) (r_of tp.1.2.2)).2 u hu_ev
        have hsub12 : ({r_of tp.1.2.1, r_of tp.1.2.2} : Finset (Fin N_raw.n)) ⊆ F_r_of tp := by
          intro x hx; simp [F_r_of] at hx ⊢; tauto
        exact ⟨hbdry_ex, hFr_B (hSimplexMono hsub12 hcarr12)⟩
    · 
      dsimp only [tets13] at ht13
      rcases List.mem_map.mp ht13 with ⟨f, hf_sub, rfl⟩
      rw [hPhi13Finset] at hu_mem
      simp only [Finset.mem_insert, Finset.mem_image] at hu_mem
      rcases hu_mem with h | ⟨u', hu'_tri, hu'_eq⟩
      · exact False.elim (hDisjGN _ _ h.symm)
      · have hu_eq : u = u' := hInjN hu'_eq.symm
        subst hu_eq
        obtain ⟨hf_mem, hf_carr⟩ := hSubTrisSpec.mp hf_sub
        exact ⟨⟨pbtcTriFinset f, (hBdryFaceMem hf_mem).1, hu'_tri⟩,
          hFr_B (hf_carr u hu'_tri)⟩

  
  
  
  let gSet : Finset (Fin N_tot) → Finset (Fin E) :=
    fun S => Finset.univ.filter (fun e => inGuard e ∈ S)
  let nSet : Finset (Fin N_tot) → Finset (Fin N_pos.n) :=
    fun S => Finset.univ.filter (fun u => inNpos u ∈ S)

  have hProj31 : ∀ (tp : (Fin E × Fin E × Fin E) × Bool) {S : Finset (Fin N_tot)},
      S ∈ (tet31 tp).map zhTetFinset →
      gSet S = triSetE tp ∧ nSet S = {u_of (r_of tp.1.2.2)} := by
    intro tp S hS
    rw [List.mem_map] at hS
    rcases hS with ⟨t, ht, rfl⟩
    rw [List.mem_singleton] at ht
    subst ht
    dsimp only [tet31_pt]
    rw [hOrientFinset]
    constructor
    · ext e
      simp only [gSet, triSetE, zhTetFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, hInjG.eq_iff]
      constructor
      · rintro (h | h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact False.elim (hDisjGN _ _ h)
      · rintro (rfl | rfl | rfl) <;> tauto
    · ext u
      simp only [nSet, zhTetFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, hInjN.eq_iff]
      constructor
      · rintro (h | h | h | h)
        · exact False.elim (hDisjGN _ _ h.symm)
        · exact False.elim (hDisjGN _ _ h.symm)
        · exact False.elim (hDisjGN _ _ h.symm)
        · exact h
      · rintro rfl; tauto

  have hProj22 : ∀ (tp : (Fin E × Fin E × Fin E) × Bool) {S : Finset (Fin N_tot)},
      S ∈ (tets22 tp).map zhTetFinset →
      gSet S = {tp.1.1, tp.1.2.1} ∧
      ∃ (k : ℕ) (hk : k + 1 < (ev_of tp).length),
        nSet S = {(ev_of tp)[k + 1]'hk, (ev_of tp)[k]'(Nat.lt_of_succ_lt hk)} := by
    intro tp S hS
    rw [List.mem_map] at hS
    rcases hS with ⟨t, ht, rfl⟩
    dsimp only [tets22] at ht
    rcases List.mem_filterMap.mp ht with ⟨k, _, hk_opt⟩
    split_ifs at hk_opt with hk
    injection hk_opt with ht_eq
    subst ht_eq
    rw [hOrientFinset]
    refine ⟨?_, k, hk, ?_⟩
    · ext e
      simp only [gSet, zhTetFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, hInjG.eq_iff]
      constructor
      · rintro (h | h | h | h)
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (hDisjGN _ _ h)
        · exact False.elim (hDisjGN _ _ h)
      · rintro (rfl | rfl) <;> tauto
    · ext u
      simp only [nSet, zhTetFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, hInjN.eq_iff]
      constructor
      · rintro (h | h | h | h)
        · exact False.elim (hDisjGN _ _ h.symm)
        · exact False.elim (hDisjGN _ _ h.symm)
        · exact Or.inl h
        · exact Or.inr h
      · rintro (rfl | rfl) <;> tauto

  have hProj13 : ∀ (tp : (Fin E × Fin E × Fin E) × Bool) {S : Finset (Fin N_tot)},
      S ∈ (tets13 tp).map zhTetFinset →
      gSet S = {tp.1.1} ∧
      ∃ f ∈ subTris tp, nSet S = pbtcTriFinset f := by
    intro tp S hS
    rw [List.mem_map] at hS
    rcases hS with ⟨t, ht, rfl⟩
    dsimp only [tets13] at ht
    rcases List.mem_map.mp ht with ⟨f, hf_sub, rfl⟩
    rw [hPhi13Finset]
    refine ⟨?_, f, hf_sub, ?_⟩
    · ext e
      simp only [gSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_image, Finset.mem_singleton, hInjG.eq_iff]
      constructor
      · rintro (h | ⟨u, _, h⟩)
        · exact h
        · exact False.elim (hDisjGN _ _ h.symm)
      · rintro rfl; exact Or.inl rfl
    · ext u
      simp only [nSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_image, hInjN.eq_iff]
      constructor
      · rintro (h | ⟨u', hu', rfl⟩)
        · exact False.elim (hDisjGN _ _ h.symm)
        · exact hu'
      · intro hu; exact Or.inr ⟨u, hu, rfl⟩

  have hCardG_sec : ∀ {tp : (Fin E × Fin E × Fin E) × Bool}, tp ∈ secTris →
      (triSetE tp).card = 3 ∧ ({tp.1.1, tp.1.2.1} : Finset (Fin E)).card = 2 := by
    intro tp htp
    obtain ⟨h01, h12⟩ := hOrd tp htp
    have h02 : tp.1.1 ≠ tp.1.2.2 := ne_of_lt (lt_trans h01 h12)
    have hpair : ({tp.1.1, tp.1.2.1} : Finset (Fin E)).card = 2 :=
      Finset.card_pair (ne_of_lt h01)
    refine ⟨?_, hpair⟩
    dsimp only [triSetE]
    have hnot : tp.1.1 ∉ ({tp.1.2.1, tp.1.2.2} : Finset (Fin E)) := by
      simp [ne_of_lt h01, h02]
    rw [Finset.card_insert_of_notMem hnot, Finset.card_pair (ne_of_lt h12)]

  have hBdryVertInCarrier : ∀ {z : Fin N_pos.n} {f_z : Finset (Fin N_pos.n)},
      N_pos.isBdryFace f_z → z ∈ f_z → Pi.single z (1 : ℝ) ∈ N_pos.carrier := by
    intro z f_z hf_z hz
    have hlen1 := hf_z.2
    cases hF : N_pos.tets.filter (fun t => decide (f_z ⊆ zhTetFinset t)) with
    | nil => rw [hF] at hlen1; simp at hlen1
    | cons t_z _ =>
      have ht_mem : t_z ∈ N_pos.tets.filter (fun t => decide (f_z ⊆ zhTetFinset t)) := by
        rw [hF]; exact List.mem_cons_self
      rcases List.mem_filter.mp ht_mem with ⟨ht_N, hdec⟩
      have hsub : f_z ⊆ zhTetFinset t_z := of_decide_eq_true hdec
      exact ⟨t_z, ht_N, hSingleInSimplex.mp (hsub hz)⟩

  have hC1 : (T_G.map zhTetFinset).Nodup := by
    rw [hTG_eq, List.map_flatMap]
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · 
      intro tp htp
      obtain ⟨hcard3, hcard2⟩ := hCardG_sec htp
      dsimp only [secBlock]
      rw [List.map_append, List.map_append]
      have hnd31 : ((tet31 tp).map zhTetFinset).Nodup := by
        dsimp only [tet31, List.map]
        exact List.nodup_singleton _
      have hnd22 : ((tets22 tp).map zhTetFinset).Nodup := by
        dsimp only [tets22]
        rw [List.map_filterMap]
        refine List.Nodup.filterMap ?_ List.nodup_range
        intro k₁ k₂ S hS₁ hS₂
        simp only [Option.mem_def, Option.map_eq_some_iff] at hS₁ hS₂
        rcases hS₁ with ⟨t₁, hk₁_opt, rfl⟩
        rcases hS₂ with ⟨t₂, hk₂_opt, hEqS⟩
        split_ifs at hk₁_opt with hk₁
        split_ifs at hk₂_opt with hk₂
        injection hk₁_opt with ht₁_eq
        injection hk₂_opt with ht₂_eq
        subst ht₁_eq ht₂_eq
        have hnEq : nSet (zhTetFinset _) = nSet (zhTetFinset _) := congrArg nSet hEqS
        rw [hOrientFinset, hOrientFinset] at hnEq
        have hnVal : ∀ (k : ℕ) (hk : k + 1 < (ev_of tp).length),
            nSet (zhTetFinset (inGuard tp.1.1, inGuard tp.1.2.1,
              inNpos ((ev_of tp)[k + 1]'hk),
              inNpos ((ev_of tp)[k]'(Nat.lt_of_succ_lt hk)))) =
              {(ev_of tp)[k + 1]'hk, (ev_of tp)[k]'(Nat.lt_of_succ_lt hk)} := by
          intro k hk
          ext u
          simp only [nSet, zhTetFinset, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, hInjN.eq_iff]
          constructor
          · rintro (h | h | h | h)
            · exact False.elim (hDisjGN _ _ h.symm)
            · exact False.elim (hDisjGN _ _ h.symm)
            · exact Or.inl h
            · exact Or.inr h
          · rintro (rfl | rfl) <;> tauto
        rw [hnVal k₂ hk₂, hnVal k₁ hk₁] at hnEq
        have hev_nd : (ev_of tp).Nodup := (hEdgeChainSpec (r_of tp.1.2.1) (r_of tp.1.2.2)).1
        have hm0 : (ev_of tp)[k₁]'(Nat.lt_of_succ_lt hk₁) ∈
            ({(ev_of tp)[k₂ + 1]'hk₂, (ev_of tp)[k₂]'(Nat.lt_of_succ_lt hk₂)} : Finset _) := by
          rw [hnEq]; simp
        have hm1 : (ev_of tp)[k₁ + 1]'hk₁ ∈
            ({(ev_of tp)[k₂ + 1]'hk₂, (ev_of tp)[k₂]'(Nat.lt_of_succ_lt hk₂)} : Finset _) := by
          rw [hnEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton, hev_nd.getElem_inj_iff] at hm0 hm1
        omega
      have hnd13 : ((tets13 tp).map zhTetFinset).Nodup := by
        have hmap_nSet : (((tets13 tp).map zhTetFinset).map nSet) =
            (subTris tp).map pbtcTriFinset := by
          dsimp only [tets13]
          rw [List.map_map, List.map_map]
          refine List.map_congr_left fun f _ => ?_
          dsimp only [Function.comp]
          rw [hPhi13Finset]
          ext u
          simp only [nSet, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_image, hInjN.eq_iff]
          constructor
          · rintro (h | ⟨u', hu', rfl⟩)
            · exact False.elim (hDisjGN _ _ h.symm)
            · exact hu'
          · intro hu; exact Or.inr ⟨u, hu, rfl⟩
        have hsub : ((subTris tp).map pbtcTriFinset).Sublist
            ((pfgsOrientedBdryFaces N_pos).map pbtcTriFinset) :=
          List.Sublist.map pbtcTriFinset List.filter_sublist
        have hnd_sub : ((subTris tp).map pbtcTriFinset).Nodup :=
          hBdryNodup.1.sublist hsub
        rw [← hmap_nSet] at hnd_sub
        exact List.Nodup.of_map nSet hnd_sub
      have hdisj_31_22 : List.Disjoint ((tet31 tp).map zhTetFinset)
          ((tets22 tp).map zhTetFinset) := by
        intro S hS31 hS22
        have hg31 := (hProj31 tp hS31).1
        have hg22 := (hProj22 tp hS22).1
        have hc : (gSet S).card = 3 ∧ (gSet S).card = 2 := by
          refine ⟨?_, ?_⟩
          · rw [hg31]; exact hcard3
          · rw [hg22]; exact hcard2
        omega
      have hnd_31_22 : (((tet31 tp).map zhTetFinset) ++
          ((tets22 tp).map zhTetFinset)).Nodup :=
        hnd31.append hnd22 hdisj_31_22
      refine hnd_31_22.append hnd13 ?_
      intro S hS3122 hS13
      have hg13 : (gSet S).card = 1 := by
        rw [(hProj13 tp hS13).1, Finset.card_singleton]
      rcases List.mem_append.mp hS3122 with hS31 | hS22
      · have hg31 : (gSet S).card = 3 := by rw [(hProj31 tp hS31).1]; exact hcard3
        omega
      · have hg22 : (gSet S).card = 2 := by rw [(hProj22 tp hS22).1]; exact hcard2
        omega
    · 
      have hMemAppend3 : ∀ {α : Type} {a : α} {l₁ l₂ l₃ : List α},
          a ∈ l₁ ++ l₂ ++ l₃ → a ∈ l₁ ∨ a ∈ l₂ ∨ a ∈ l₃ := by
        intro α a l₁ l₂ l₃ h
        rcases List.mem_append.mp h with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      let tp₁ := secTris[i]'hi
      let tp₂ := secTris[j]'hj
      have htp₁ : tp₁ ∈ secTris := List.getElem_mem hi
      have htp₂ : tp₂ ∈ secTris := List.getElem_mem hj
      have htp_ne : tp₁ ≠ tp₂ := by
        intro heq
        have hidx := (hSecNodup.getElem_inj_iff).mp heq
        omega
      have htri_ne : triSetE tp₁ ≠ triSetE tp₂ :=
        fun hEq => htp_ne (hTriSetInj tp₁ htp₁ tp₂ htp₂ hEq)
      obtain ⟨hc3_1, hc2_1⟩ := hCardG_sec htp₁
      obtain ⟨hc3_2, hc2_2⟩ := hCardG_sec htp₂
      intro S hS₁ hS₂
      dsimp only [Function.onFun, secBlock] at hS₁ hS₂
      rw [List.map_append, List.map_append] at hS₁ hS₂
      rcases hMemAppend3 hS₁ with hS₁_31 | hS₁_22 | hS₁_13
      · 
        have hg₁ := (hProj31 tp₁ hS₁_31).1
        have hcardS : (gSet S).card = 3 := by rw [hg₁]; exact hc3_1
        rcases hMemAppend3 hS₂ with hS₂_31 | hS₂_22 | hS₂_13
        · have hg₂ := (hProj31 tp₂ hS₂_31).1
          exact htri_ne (hg₁.symm.trans hg₂)
        · have : (gSet S).card = 2 := by rw [(hProj22 tp₂ hS₂_22).1]; exact hc2_2
          omega
        · have : (gSet S).card = 1 := by rw [(hProj13 tp₂ hS₂_13).1, Finset.card_singleton]
          omega
      · 
        obtain ⟨hg₁, k₁, hk₁, hn₁⟩ := hProj22 tp₁ hS₁_22
        have hcardS : (gSet S).card = 2 := by rw [hg₁]; exact hc2_1
        rcases hMemAppend3 hS₂ with hS₂_31 | hS₂_22 | hS₂_13
        · have : (gSet S).card = 3 := by rw [(hProj31 tp₂ hS₂_31).1]; exact hc3_2
          omega
        · obtain ⟨hg₂, k₂, hk₂, hn₂⟩ := hProj22 tp₂ hS₂_22
          have hpair_eq : ({tp₁.1.1, tp₁.1.2.1} : Finset (Fin E)) = {tp₂.1.1, tp₂.1.2.1} :=
            hg₁.symm.trans hg₂
          obtain ⟨hord1_01, _⟩ := hOrd tp₁ htp₁
          obtain ⟨hord2_01, _⟩ := hOrd tp₂ htp₂
          have hm1 : tp₁.1.1 ∈ ({tp₂.1.1, tp₂.1.2.1} : Finset (Fin E)) := by
            rw [← hpair_eq]; simp
          have hm2 : tp₂.1.1 ∈ ({tp₁.1.1, tp₁.1.2.1} : Finset (Fin E)) := by
            rw [hpair_eq]; simp
          have hm3 : tp₁.1.2.1 ∈ ({tp₂.1.1, tp₂.1.2.1} : Finset (Fin E)) := by
            rw [← hpair_eq]; simp
          have hm4 : tp₂.1.2.1 ∈ ({tp₁.1.1, tp₁.1.2.1} : Finset (Fin E)) := by
            rw [hpair_eq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3 hm4
          have he0_eq : tp₁.1.1 = tp₂.1.1 := by
            rcases hm1 with h | h
            · exact h
            · rcases hm2 with h' | h'
              · exact h'.symm
              · exact False.elim (lt_asymm (h ▸ hord2_01) (h' ▸ hord1_01))
          have he1_eq : tp₁.1.2.1 = tp₂.1.2.1 := by
            rcases hm3 with h | h
            · exfalso; rw [← he0_eq] at h; exact ne_of_gt hord1_01 h
            · exact h
          let r₁ := r_of tp₁.1.2.1
          have hr₁_eq : r_of tp₂.1.2.1 = r₁ := by rw [← he1_eq]
          let r₂₁ := r_of tp₁.1.2.2
          let r₂₂ := r_of tp₂.1.2.2
          let x := (ev_of tp₁)[k₁ + 1]'hk₁
          let y := (ev_of tp₁)[k₁]'(Nat.lt_of_succ_lt hk₁)
          have hev₁_nd : (ev_of tp₁).Nodup := (hEdgeChainSpec (r_of tp₁.1.2.1) (r_of tp₁.1.2.2)).1
          have hxy_ne : x ≠ y := by
            intro heq
            have hidx := (hev₁_nd.getElem_inj_iff).mp heq
            omega
          have hx_ev₁ : x ∈ ev_of tp₁ := List.getElem_mem hk₁
          have hy_ev₁ : y ∈ ev_of tp₁ := List.getElem_mem (Nat.lt_of_succ_lt hk₁)
          have hn_eq : ({x, y} : Finset (Fin N_pos.n)) =
              {(ev_of tp₂)[k₂ + 1]'hk₂, (ev_of tp₂)[k₂]'(Nat.lt_of_succ_lt hk₂)} :=
            hn₁.symm.trans hn₂
          have hx_ev₂ : x ∈ ev_of tp₂ := by
            have hx_in : x ∈ ({(ev_of tp₂)[k₂ + 1]'hk₂,
                (ev_of tp₂)[k₂]'(Nat.lt_of_succ_lt hk₂)} : Finset _) := by
              rw [← hn_eq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
            rcases hx_in with hx_eq | hx_eq
            · rw [hx_eq]; exact List.getElem_mem hk₂
            · rw [hx_eq]; exact List.getElem_mem (Nat.lt_of_succ_lt hk₂)
          have hy_ev₂ : y ∈ ev_of tp₂ := by
            have hy_in : y ∈ ({(ev_of tp₂)[k₂ + 1]'hk₂,
                (ev_of tp₂)[k₂]'(Nat.lt_of_succ_lt hk₂)} : Finset _) := by
              rw [← hn_eq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
            rcases hy_in with hy_eq | hy_eq
            · rw [hy_eq]; exact List.getElem_mem hk₂
            · rw [hy_eq]; exact List.getElem_mem (Nat.lt_of_succ_lt hk₂)
          obtain ⟨⟨fx, hfx_bdry, hxfx⟩, hwx₁⟩ :=
            (hEdgeChainSpec (r_of tp₁.1.2.1) (r_of tp₁.1.2.2)).2 x hx_ev₁
          obtain ⟨⟨fy, hfy_bdry, hyfy⟩, hwy₁⟩ :=
            (hEdgeChainSpec (r_of tp₁.1.2.1) (r_of tp₁.1.2.2)).2 y hy_ev₁
          have hwx₂ := ((hEdgeChainSpec (r_of tp₂.1.2.1) (r_of tp₂.1.2.2)).2 x hx_ev₂).2
          have hwy₂ := ((hEdgeChainSpec (r_of tp₂.1.2.1) (r_of tp₂.1.2.2)).2 y hy_ev₂).2
          rw [hr₁_eq] at hwx₂ hwy₂
          have hx_carr : Pi.single x (1 : ℝ) ∈ N_pos.carrier :=
            hBdryVertInCarrier hfx_bdry hxfx
          have hy_carr : Pi.single y (1 : ℝ) ∈ N_pos.carrier :=
            hBdryVertInCarrier hfy_bdry hyfy
          have hpi_ne : π_pos (Pi.single x 1) ≠ π_pos (Pi.single y 1) := by
            intro hpi_eq
            have hsing_eq := hInj_pos hx_carr hy_carr hpi_eq
            have hval := congrFun hsing_eq x
            simp [Pi.single_eq_of_ne hxy_ne] at hval
          have hr₂_eq : r₂₁ = r₂₂ := by
            by_contra hr₂_ne
            have hForceSingle : ∀ {w : Fin N_raw.n → ℝ},
                w ∈ zhSimplexCarrier N_raw.n {r₁, r₂₁} →
                w ∈ zhSimplexCarrier N_raw.n {r₁, r₂₂} →
                w = Pi.single r₁ (1 : ℝ) := by
              intro w hw₁ hw₂
              have hzero : ∀ m : Fin N_raw.n, m ≠ r₁ → w m = 0 := by
                intro m hm
                by_cases hmr : m = r₂₁
                · subst m
                  exact hw₂.2.2 r₂₁ (by
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨hm, hr₂_ne⟩)
                · exact hw₁.2.2 m (by
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨hm, hmr⟩)
              have hwr₁ : w r₁ = 1 := by
                have hsum := hw₁.2.1
                rw [Finset.sum_eq_single r₁ (fun m _ hm => hzero m hm)
                  (fun hnr => False.elim (hnr (Finset.mem_univ r₁)))] at hsum
                exact hsum
              ext m
              by_cases hm : m = r₁
              · subst hm; simp [hwr₁]
              · simp [hzero m hm, Pi.single_eq_of_ne hm]
            exact hpi_ne ((hForceSingle hwx₁ hwx₂).trans (hForceSingle hwy₁ hwy₂).symm)
          have he2_eq : tp₁.1.2.2 = tp₂.1.2.2 := hInj_rof hr₂_eq
          apply htri_ne
          dsimp only [triSetE]
          rw [he0_eq, he1_eq, he2_eq]
        · have : (gSet S).card = 1 := by rw [(hProj13 tp₂ hS₂_13).1, Finset.card_singleton]
          omega
      · 
        obtain ⟨hg₁, f₁, hf₁_sub, hn₁⟩ := hProj13 tp₁ hS₁_13
        have hcardS : (gSet S).card = 1 := by rw [hg₁, Finset.card_singleton]
        rcases hMemAppend3 hS₂ with hS₂_31 | hS₂_22 | hS₂_13
        · have : (gSet S).card = 3 := by rw [(hProj31 tp₂ hS₂_31).1]; exact hc3_2
          omega
        · have : (gSet S).card = 2 := by rw [(hProj22 tp₂ hS₂_22).1]; exact hc2_2
          omega
        · obtain ⟨_, f₂, hf₂_sub, hn₂⟩ := hProj13 tp₂ hS₂_13
          have htri_f : pbtcTriFinset f₁ = pbtcTriFinset f₂ := hn₁.symm.trans hn₂
          obtain ⟨hf₁_mem, hf₁_carr⟩ := hSubTrisSpec.mp hf₁_sub
          obtain ⟨_, hf₂_carr⟩ := hSubTrisSpec.mp hf₂_sub
          have hsub₁ : π_pos '' zhSimplexCarrier N_pos.n (pbtcTriFinset f₁) ⊆
              zhSimplexCarrier N_raw.n (F_r_of tp₁) :=
            (hSimplexLinear _ _).mpr hf₁_carr
          have hsub₂ : π_pos '' zhSimplexCarrier N_pos.n (pbtcTriFinset f₁) ⊆
              zhSimplexCarrier N_raw.n (F_r_of tp₂) :=
            (hSimplexLinear _ _).mpr (fun u hu => hf₂_carr u (htri_f ▸ hu))
          obtain ⟨F₀, _, hF₀_uniq⟩ := hSub3 f₁ hf₁_mem
          have hEq1 : F_r_of tp₁ = F₀ :=
            hF₀_uniq (F_r_of tp₁) ⟨(hSec_raw tp₁ htp₁).1, hsub₁⟩
          have hEq2 : F_r_of tp₂ = F₀ :=
            hF₀_uniq (F_r_of tp₂) ⟨(hSec_raw tp₂ htp₂).1, hsub₂⟩
          have hFr_eq : F_r_of tp₁ = F_r_of tp₂ := hEq1.trans hEq2.symm
          rw [hFrImage tp₁, hFrImage tp₂] at hFr_eq
          exact htri_ne (Finset.image_injective hInj_rof hFr_eq)

  
  
  
  let G_of : ((Fin E × Fin E × Fin E) × Bool) → Finset (Fin N_tot) :=
    fun tp => {inGuard tp.1.1, inGuard tp.1.2.1, inGuard tp.1.2.2}

  have hG_image : ∀ tp : (Fin E × Fin E × Fin E) × Bool,
      G_of tp = (triSetE tp).image inGuard := by
    intro tp; ext z; simp [G_of, triSetE]

  have hFilterGuardSec : ∀ {f : Finset (Fin N_tot)},
      f.card = 3 → (f : Set (Fin N_tot)) ⊆ Set.range inGuard →
      ∀ tp : (Fin E × Fin E × Fin E) × Bool,
        (secBlock tp).filter (fun t => decide (f ⊆ zhTetFinset t)) =
          if f = G_of tp then [tet31_pt tp] else [] := by
    intro f hf_card hf_guard tp
    dsimp only [secBlock]
    rw [List.filter_append, List.filter_append]
    have h22_nil : (tets22 tp).filter (fun t => decide (f ⊆ zhTetFinset t)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro t ht hdec
      have hf_sub : f ⊆ zhTetFinset t := of_decide_eq_true hdec
      dsimp only [tets22] at ht
      rcases List.mem_filterMap.mp ht with ⟨k, _, hk_opt⟩
      split_ifs at hk_opt with hk
      injection hk_opt with ht_eq
      subst ht_eq
      rw [hOrientFinset] at hf_sub
      have hf_sub2 : f ⊆ {inGuard tp.1.1, inGuard tp.1.2.1} := by
        intro z hz
        rcases hf_guard hz with ⟨e, rfl⟩
        have hmem := hf_sub hz
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h | h
        · simp [h]
        · simp [h]
        · exact False.elim (hDisjGN _ _ h)
        · exact False.elim (hDisjGN _ _ h)
      have hle2 : f.card ≤ 2 :=
        le_trans (Finset.card_le_card hf_sub2)
          (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp)))
      omega
    have h13_nil : (tets13 tp).filter (fun t => decide (f ⊆ zhTetFinset t)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro t ht hdec
      have hf_sub : f ⊆ zhTetFinset t := of_decide_eq_true hdec
      dsimp only [tets13] at ht
      rcases List.mem_map.mp ht with ⟨f_tri, _, rfl⟩
      rw [hPhi13Finset] at hf_sub
      have hf_sub1 : f ⊆ {inGuard tp.1.1} := by
        intro z hz
        rcases hf_guard hz with ⟨e, rfl⟩
        have hmem := hf_sub hz
        simp only [Finset.mem_insert, Finset.mem_image] at hmem
        rcases hmem with h | ⟨u, _, h⟩
        · exact Finset.mem_singleton.mpr h
        · exact False.elim (hDisjGN _ _ h.symm)
      have hle1 : f.card ≤ 1 :=
        le_trans (Finset.card_le_card hf_sub1) (by simp)
      omega
    rw [h22_nil, h13_nil, List.append_nil, List.append_nil]
    dsimp only [tet31]
    have hiff : (f ⊆ zhTetFinset (tet31_pt tp)) ↔ (f = G_of tp) := by
      dsimp only [tet31_pt]
      rw [hOrientFinset]
      constructor
      · intro hsub
        have hsubG : f ⊆ G_of tp := by
          intro z hz
          rcases hf_guard hz with ⟨e, rfl⟩
          have hmem := hsub hz
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h | h | h
          · simp [G_of, h]
          · simp [G_of, h]
          · simp [G_of, h]
          · exact False.elim (hDisjGN _ _ h)
        have hG_le3 : (G_of tp).card ≤ 3 :=
          le_trans (Finset.card_insert_le _ _)
            (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
        exact Finset.eq_of_subset_of_card_le hsubG (by omega)
      · rintro rfl z hz
        simp only [G_of, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        tauto
    split_ifs with hEq
    · have hdec : decide (f ⊆ zhTetFinset (tet31_pt tp)) = true :=
        decide_eq_true (hiff.mpr hEq)
      simp [hdec]
    · have hndec : ¬ decide (f ⊆ zhTetFinset (tet31_pt tp)) = true := by
        rw [decide_eq_true_iff]; exact mt hiff.mp hEq
      simp [hndec]

  have hC6 : ∀ f : Finset (Fin N_tot), f.card = 3 → (f : Set (Fin N_tot)) ⊆ Set.range inGuard →
      (((∃ tp ∈ secTris,
          f = ({inGuard tp.1.1, inGuard tp.1.2.1, inGuard tp.1.2.2} : Finset (Fin N_tot))) →
        (T_G.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1) ∧
       ((¬ ∃ tp ∈ secTris,
          f = ({inGuard tp.1.1, inGuard tp.1.2.1, inGuard tp.1.2.2} : Finset (Fin N_tot))) →
        (T_G.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 0)) := by
    intro f hf_card hf_guard
    constructor
    · rintro ⟨tp₀, htp₀, hf_eq⟩
      rw [hTG_eq]
      have hSing : (secTris.flatMap secBlock).filter (fun t => decide (f ⊆ zhTetFinset t)) =
          [tet31_pt tp₀] := by
        refine hFlatMapFilterSingleton secBlock _ tp₀ (tet31_pt tp₀) hSecNodup htp₀ ?_ ?_
        · rw [hFilterGuardSec hf_card hf_guard tp₀]; simp [hf_eq, G_of]
        · intro tp htp hne
          rw [hFilterGuardSec hf_card hf_guard tp]
          split_ifs with hEq'
          · exfalso
            have hG_eq : G_of tp₀ = G_of tp := hf_eq.symm.trans hEq'
            rw [hG_image tp₀, hG_image tp] at hG_eq
            exact hne (hTriSetInj tp htp tp₀ htp₀ (Finset.image_injective hInjG hG_eq.symm))
          · rfl
      rw [hSing]
      rfl
    · intro hno
      rw [hTG_eq]
      have hNil : (secTris.flatMap secBlock).filter (fun t => decide (f ⊆ zhTetFinset t)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro t ht hdec
        rcases List.mem_flatMap.mp ht with ⟨tp, htp, ht_sec⟩
        have hmem : t ∈ (secBlock tp).filter (fun t => decide (f ⊆ zhTetFinset t)) :=
          List.mem_filter.mpr ⟨ht_sec, hdec⟩
        have hneq : f ≠ G_of tp := fun hEq => hno ⟨tp, htp, hEq⟩
        rw [hFilterGuardSec hf_card hf_guard tp] at hmem
        simp [hneq] at hmem
      rw [hNil]
      rfl

  have hC7 : ∀ tp ∈ secTris, ∀ t ∈ T_G,
      ({inGuard tp.1.1, inGuard tp.1.2.1, inGuard tp.1.2.2} : Finset (Fin N_tot)) ⊆
        zhTetFinset t →
      let effPar := if isInner then tp.2 else !tp.2
      if effPar then
        zhTetHasOrientedFace t (inGuard tp.1.1) (inGuard tp.1.2.2) (inGuard tp.1.2.1) = true
      else
        zhTetHasOrientedFace t (inGuard tp.1.1) (inGuard tp.1.2.1) (inGuard tp.1.2.2) = true := by
    intro tp htp t ht hsub
    have hG_card : (G_of tp).card = 3 := by
      rw [hG_image tp, Finset.card_image_of_injective _ hInjG]
      exact (hCardG_sec htp).1
    have hG_guard : (G_of tp : Set (Fin N_tot)) ⊆ Set.range inGuard := by
      intro z hz
      rw [hG_image tp] at hz
      rcases Finset.mem_image.mp hz with ⟨e, _, rfl⟩
      exact ⟨e, rfl⟩
    have hSing : T_G.filter (fun t' => decide (G_of tp ⊆ zhTetFinset t')) = [tet31_pt tp] := by
      rw [hTG_eq]
      refine hFlatMapFilterSingleton secBlock _ tp (tet31_pt tp) hSecNodup htp ?_ ?_
      · rw [hFilterGuardSec hG_card hG_guard tp]; simp
      · intro tp' htp' hne
        rw [hFilterGuardSec hG_card hG_guard tp']
        split_ifs with hEq
        · exfalso
          rw [hG_image tp, hG_image tp'] at hEq
          exact hne (hTriSetInj tp' htp' tp htp (Finset.image_injective hInjG hEq.symm))
        · rfl
    have ht_in : t ∈ T_G.filter (fun t' => decide (G_of tp ⊆ zhTetFinset t')) :=
      List.mem_filter.mpr ⟨ht, decide_eq_true hsub⟩
    rw [hSing, List.mem_singleton] at ht_in
    subst ht_in
    dsimp only [tet31_pt, effPar_of]
    cases hPar : (if isInner then tp.2 else !tp.2) <;>
      simp [kstOrientFix, zhTetHasOrientedFace, zhEvenCycle3]

  
  
  
  have hCard4_distinct : ∀ {n₀ : ℕ} (t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀),
      (zhTetFinset t).card = 4 →
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    rintro n₀ ⟨a, b, c, d⟩ h4
    dsimp only [zhTetFinset] at h4 ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq
    · have hsub : ({a, c, d} : Finset (Fin n₀)) = {a, a, c, d} := by ext x; simp
      rw [← hsub] at h4
      have hle : ({a, c, d} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, d} : Finset (Fin n₀)) = {a, b, a, d} := by ext x; simp; tauto
      rw [← hsub] at h4
      have hle : ({a, b, d} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, c} : Finset (Fin n₀)) = {a, b, c, a} := by ext x; simp; tauto
      rw [← hsub] at h4
      have hle : ({a, b, c} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, d} : Finset (Fin n₀)) = {a, b, b, d} := by ext x; simp
      rw [← hsub] at h4
      have hle : ({a, b, d} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, c} : Finset (Fin n₀)) = {a, b, c, b} := by ext x; simp; tauto
      rw [← hsub] at h4
      have hle : ({a, b, c} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, c} : Finset (Fin n₀)) = {a, b, c, c} := by ext x; simp
      rw [← hsub] at h4
      have hle : ({a, b, c} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega

  have hEven3_inj : ∀ (p q r x y z : Fin N_pos.n),
      zhEvenCycle3 (inNpos p) (inNpos q) (inNpos r) (inNpos x) (inNpos y) (inNpos z) =
        zhEvenCycle3 p q r x y z := by
    intro p q r x y z
    unfold zhEvenCycle3
    simp only [hInjN.eq_iff]

  have hEven3_trans : ∀ {n₀ : ℕ} {p q r x y z a b c : Fin n₀},
      zhEvenCycle3 p q r x y z = true →
      zhEvenCycle3 x y z a b c = true →
      zhEvenCycle3 p q r a b c = true := by
    intro n₀ p q r x y z a b c h1 h2
    unfold zhEvenCycle3 at h1 h2 ⊢
    rw [decide_eq_true_iff] at h1 h2 ⊢
    rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> tauto

  have hOriFace_shift : ∀ {n₀ : ℕ} (t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀)
      {x y z a b c : Fin n₀},
      zhEvenCycle3 x y z a b c = true →
      zhTetHasOrientedFace t a b c = true →
      zhTetHasOrientedFace t x y z = true := by
    intro n₀ t x y z a b c hcyc hOri
    have hsymm : zhEvenCycle3 a b c x y z = true := by
      unfold zhEvenCycle3 at hcyc ⊢
      rw [decide_eq_true_iff] at hcyc ⊢
      rcases hcyc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> tauto
    unfold zhTetHasOrientedFace at hOri ⊢
    simp only [Bool.or_eq_true] at hOri ⊢
    rcases hOri with ((h1 | h2) | h3) | h4
    · exact Or.inl (Or.inl (Or.inl (hEven3_trans h1 hsymm)))
    · exact Or.inl (Or.inl (Or.inr (hEven3_trans h2 hsymm)))
    · exact Or.inl (Or.inr (hEven3_trans h3 hsymm))
    · exact Or.inr (hEven3_trans h4 hsymm)

  have hFilterNposSec : ∀ {f_N : Finset (Fin N_pos.n)}, f_N.card = 3 →
      ∀ tp : (Fin E × Fin E × Fin E) × Bool,
        (secBlock tp).filter (fun t => decide (f_N.image inNpos ⊆ zhTetFinset t)) =
          ((subTris tp).filter (fun f => decide (pbtcTriFinset f = f_N))).map (phi13 tp) := by
    intro f_N hfN_card tp
    have himg_card : (f_N.image inNpos).card = 3 := by
      rw [Finset.card_image_of_injective _ hInjN, hfN_card]
    dsimp only [secBlock]
    rw [List.filter_append, List.filter_append]
    have h31_nil : (tet31 tp).filter (fun t => decide (f_N.image inNpos ⊆ zhTetFinset t)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro t ht hdec
      rw [List.mem_singleton] at ht; subst ht
      have hsub : f_N.image inNpos ⊆ zhTetFinset (tet31_pt tp) := of_decide_eq_true hdec
      dsimp only [tet31_pt] at hsub
      rw [hOrientFinset] at hsub
      have hsub1 : f_N.image inNpos ⊆ {inNpos (u_of (r_of tp.1.2.2))} := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨u, _, rfl⟩
        have hm := hsub hz
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h
        · exact False.elim (hDisjGN _ _ h.symm)
        · exact False.elim (hDisjGN _ _ h.symm)
        · exact False.elim (hDisjGN _ _ h.symm)
        · exact Finset.mem_singleton.mpr h
      have hle1 : (f_N.image inNpos).card ≤ 1 :=
        le_trans (Finset.card_le_card hsub1) (by simp)
      omega
    have h22_nil : (tets22 tp).filter (fun t => decide (f_N.image inNpos ⊆ zhTetFinset t)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro t ht hdec
      have hsub : f_N.image inNpos ⊆ zhTetFinset t := of_decide_eq_true hdec
      dsimp only [tets22] at ht
      rcases List.mem_filterMap.mp ht with ⟨k, _, hk_opt⟩
      split_ifs at hk_opt with hk
      injection hk_opt with ht_eq
      subst ht_eq
      rw [hOrientFinset] at hsub
      have hsub2 : f_N.image inNpos ⊆
          {inNpos ((ev_of tp)[k + 1]'hk), inNpos ((ev_of tp)[k]'(Nat.lt_of_succ_lt hk))} := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨u, _, rfl⟩
        have hm := hsub hz
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h
        · exact False.elim (hDisjGN _ _ h.symm)
        · exact False.elim (hDisjGN _ _ h.symm)
        · simp [h]
        · simp [h]
      have hle2 : (f_N.image inNpos).card ≤ 2 :=
        le_trans (Finset.card_le_card hsub2)
          (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp)))
      omega
    rw [h31_nil, h22_nil, List.nil_append, List.nil_append]
    dsimp only [tets13]
    rw [List.filter_map]
    congr 1
    refine List.filter_congr fun f _ => ?_
    dsimp only [Function.comp]
    rw [hPhi13Finset]
    have hiff : (f_N.image inNpos ⊆ insert (inGuard tp.1.1) ((pbtcTriFinset f).image inNpos)) ↔
        pbtcTriFinset f = f_N := by
      constructor
      · intro hsub
        have hsub_f : f_N ⊆ pbtcTriFinset f := by
          intro u hu
          have hm := hsub (Finset.mem_image_of_mem inNpos hu)
          simp only [Finset.mem_insert, Finset.mem_image] at hm
          rcases hm with h | ⟨u', hu', hu_eq⟩
          · exact False.elim (hDisjGN _ _ h.symm)
          · exact (hInjN hu_eq) ▸ hu'
        have hcard_le3 : (pbtcTriFinset f).card ≤ 3 :=
          le_trans (Finset.card_insert_le _ _)
            (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
        exact (Finset.eq_of_subset_of_card_le hsub_f (by omega)).symm
      · rintro rfl z hz
        exact Finset.mem_insert_of_mem hz
    simp only [hiff]

  have hC8 : ∀ f_N : Finset (Fin N_pos.n), f_N.card = 3 →
      (((N_pos.isBdryFace f_N ∧ π_pos '' zhSimplexCarrier N_pos.n f_N ⊆ B_comp) →
        (T_G.filter (fun t => decide (f_N.image inNpos ⊆ zhTetFinset t))).length = 1 ∧
        ∀ t_N ∈ N_pos.tets, f_N ⊆ zhTetFinset t_N →
          ∀ t_G ∈ T_G, f_N.image inNpos ⊆ zhTetFinset t_G →
            ∀ a b c : Fin N_tot,
              ¬ (zhTetHasOrientedFace (pbtcMapTet inNpos t_N) a b c = true ∧
                 zhTetHasOrientedFace t_G a b c = true)) ∧
       ((¬ (N_pos.isBdryFace f_N ∧ π_pos '' zhSimplexCarrier N_pos.n f_N ⊆ B_comp)) →
        (T_G.filter (fun t => decide (f_N.image inNpos ⊆ zhTetFinset t))).length = 0)) := by
    intro f_N hfN_card
    constructor
    · rintro ⟨h_bdry, h_B⟩
      obtain ⟨f', ⟨hf'_mem, hf'_set⟩, hf'_uniq⟩ := hBdryNodup.2 f_N h_bdry
      obtain ⟨F_r, ⟨hFr_bdry, hFr_sub'⟩, hFr_uniq⟩ := hSub3 f' hf'_mem
      have hFr_sub : π_pos '' zhSimplexCarrier N_pos.n f_N ⊆ zhSimplexCarrier N_raw.n F_r := by
        simpa only [← hf'_set, pbtcTriFinset] using hFr_sub'
      have hf'1_mem : f'.1 ∈ f_N := by
        rw [← hf'_set]; simp [pbtcTriFinset]
      have hw0_pos : Pi.single f'.1 (1 : ℝ) ∈ zhSimplexCarrier N_pos.n f_N :=
        hSingleInSimplex.mp hf'1_mem
      have hpi_Fr : π_pos (Pi.single f'.1 1) ∈ zhSimplexCarrier N_raw.n F_r :=
        hFr_sub ⟨Pi.single f'.1 1, hw0_pos, rfl⟩
      have hpi_B : π_pos (Pi.single f'.1 1) ∈ B_comp :=
        h_B ⟨Pi.single f'.1 1, hw0_pos, rfl⟩
      have hFr_B : zhSimplexCarrier N_raw.n F_r ⊆ B_comp := by
        rcases hBcomp_dichot F_r hFr_bdry with hsub | hdisj
        · exact hsub
        · exact False.elim (Set.disjoint_left.mp hdisj hpi_Fr hpi_B)
      obtain ⟨tp₀, htp₀, hFr_tp₀⟩ := hBcomp_sec F_r hFr_bdry hFr_B
      have hf'_sub_tp₀ : f' ∈ subTris tp₀ := by
        rw [hSubTrisSpec]
        refine ⟨hf'_mem, ?_⟩
        dsimp only [F_r_of]
        rw [hf'_set, ← hFr_tp₀]
        exact (hSimplexLinear f_N F_r).mp hFr_sub
      have hSubTp₀_nd : (subTris tp₀).Nodup := hBdryFacesNodup.filter _
      have hSubTp₀_filt : (subTris tp₀).filter (fun f => decide (pbtcTriFinset f = f_N)) = [f'] := by
        refine hNodupFilterSingleton _ f' hSubTp₀_nd hf'_sub_tp₀ (decide_eq_true hf'_set) ?_
        intro g hg hdec
        exact hf'_uniq g ⟨(hSubTrisSpec.mp hg).1, of_decide_eq_true hdec⟩
      have hTG_filt : T_G.filter (fun t => decide (f_N.image inNpos ⊆ zhTetFinset t)) =
          [phi13 tp₀ f'] := by
        rw [hTG_eq]
        refine hFlatMapFilterSingleton secBlock _ tp₀ (phi13 tp₀ f') hSecNodup htp₀ ?_ ?_
        · rw [hFilterNposSec hfN_card tp₀, hSubTp₀_filt, List.map_singleton]
        · intro tp htp hne
          rw [hFilterNposSec hfN_card tp]
          suffices hnil : (subTris tp).filter (fun f => decide (pbtcTriFinset f = f_N)) = [] by
            rw [hnil, List.map_nil]
          rw [List.filter_eq_nil_iff]
          intro g hg hdec
          obtain ⟨hg_mem, hg_carr⟩ := hSubTrisSpec.mp hg
          have hg_eq : g = f' := hf'_uniq g ⟨hg_mem, of_decide_eq_true hdec⟩
          subst hg_eq
          have hsub_tp : π_pos '' zhSimplexCarrier N_pos.n {g.1, g.2.1, g.2.2} ⊆
              zhSimplexCarrier N_raw.n (F_r_of tp) :=
            (hSimplexLinear (pbtcTriFinset g) (F_r_of tp)).mpr hg_carr
          have hFr_eq : F_r_of tp = F_r :=
            hFr_uniq (F_r_of tp) ⟨(hSec_raw tp htp).1, hsub_tp⟩
          have hFr_both : F_r_of tp = F_r_of tp₀ := hFr_eq.trans hFr_tp₀
          rw [hFrImage tp, hFrImage tp₀] at hFr_both
          exact hne (hTriSetInj tp htp tp₀ htp₀ (Finset.image_injective hInj_rof hFr_both))
      refine ⟨by rw [hTG_filt]; rfl, ?_⟩
      
      intro t_N ht_N hfN_tN t_G ht_G hfN_tG a b c ⟨hON, hOG⟩
      have htG_in : t_G ∈ T_G.filter (fun t => decide (f_N.image inNpos ⊆ zhTetFinset t)) :=
        List.mem_filter.mpr ⟨ht_G, decide_eq_true hfN_tG⟩
      rw [hTG_filt, List.mem_singleton] at htG_in
      subst htG_in
      
      obtain ⟨_, t_N', ht_N', hf'_ori'⟩ := hBdryFaceMem hf'_mem
      have hf'_sub_tN' : f_N ⊆ zhTetFinset t_N' := by
        rw [← hf'_set]
        simp only [pfgsTetOrientedFaces, List.mem_cons, List.not_mem_nil, or_false] at hf'_ori'
        rcases hf'_ori' with rfl | rfl | rfl | rfl <;>
          (intro u hu; simp [pbtcTriFinset, zhTetFinset] at hu ⊢; tauto)
      have htN_eq : t_N' = t_N := by
        apply hLenLe1Eq (le_of_eq h_bdry.2)
        · exact List.mem_filter.mpr ⟨ht_N', decide_eq_true hf'_sub_tN'⟩
        · exact List.mem_filter.mpr ⟨ht_N, decide_eq_true hfN_tN⟩
      subst t_N'
      
      have habc_range : ∃ a₀ b₀ c₀ : Fin N_pos.n,
          a = inNpos a₀ ∧ b = inNpos b₀ ∧ c = inNpos c₀ := by
        have hEvenRange : ∀ (p q r : Fin N_pos.n),
            zhEvenCycle3 (inNpos p) (inNpos q) (inNpos r) a b c = true →
            ∃ a₀ b₀ c₀ : Fin N_pos.n, a = inNpos a₀ ∧ b = inNpos b₀ ∧ c = inNpos c₀ := by
          intro p q r hev
          unfold zhEvenCycle3 at hev
          rw [decide_eq_true_iff] at hev
          rcases hev with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact ⟨p, q, r, rfl, rfl, rfl⟩
          · exact ⟨q, r, p, rfl, rfl, rfl⟩
          · exact ⟨r, p, q, rfl, rfl, rfl⟩
        dsimp only [pbtcMapTet] at hON
        unfold zhTetHasOrientedFace at hON
        simp only [Bool.or_eq_true] at hON
        rcases hON with ((h1 | h2) | h3) | h4
        · exact hEvenRange _ _ _ h1
        · exact hEvenRange _ _ _ h2
        · exact hEvenRange _ _ _ h3
        · exact hEvenRange _ _ _ h4
      rcases habc_range with ⟨a₀, b₀, c₀, rfl, rfl, rfl⟩
      have hON_pos : zhTetHasOrientedFace t_N a₀ b₀ c₀ = true := by
        dsimp only [pbtcMapTet] at hON
        unfold zhTetHasOrientedFace at hON ⊢
        rwa [hEven3_inj, hEven3_inj, hEven3_inj, hEven3_inj] at hON
      have hNoGuard : ∀ (x y : Fin N_tot),
          zhEvenCycle3 (inGuard tp₀.1.1) x y (inNpos a₀) (inNpos b₀) (inNpos c₀) = false := by
        intro x y
        unfold zhEvenCycle3
        rw [decide_eq_false_iff_not]
        rintro (⟨h, _, _⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩)
        · exact hDisjGN _ _ h.symm
        · exact hDisjGN _ _ h.symm
        · exact hDisjGN _ _ h.symm
      dsimp only [phi13] at hOG
      unfold zhTetHasOrientedFace at hOG
      rw [hNoGuard, hNoGuard, hNoGuard] at hOG
      simp only [Bool.or_false, hEven3_inj] at hOG
      have hClash : zhTetHasOrientedFace t_N f'.1 f'.2.2 f'.2.1 = true :=
        hOriFace_shift t_N hOG hON_pos
      
      rcases t_N with ⟨v₀, v₁, v₂, v₃⟩
      obtain ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩ :=
        hCard4_distinct (v₀, v₁, v₂, v₃) (hFC1_pos.2.2.1 (v₀, v₁, v₂, v₃) ht_N)
      simp only [pfgsTetOrientedFaces, List.mem_cons, List.not_mem_nil, or_false] at hf'_ori'
      rcases hf'_ori' with rfl | rfl | rfl | rfl <;>
        (unfold zhTetHasOrientedFace zhEvenCycle3 at hClash;
         simp only [Bool.or_eq_true, decide_eq_true_iff] at hClash;
         rcases hClash with ((h | h) | h) | h <;>
         rcases h with ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩ <;>
         first
         | exact hne01 hA | exact hne01 hA.symm | exact hne01 hB | exact hne01 hB.symm | exact hne01 hC | exact hne01 hC.symm
         | exact hne02 hA | exact hne02 hA.symm | exact hne02 hB | exact hne02 hB.symm | exact hne02 hC | exact hne02 hC.symm
         | exact hne03 hA | exact hne03 hA.symm | exact hne03 hB | exact hne03 hB.symm | exact hne03 hC | exact hne03 hC.symm
         | exact hne12 hA | exact hne12 hA.symm | exact hne12 hB | exact hne12 hB.symm | exact hne12 hC | exact hne12 hC.symm
         | exact hne13 hA | exact hne13 hA.symm | exact hne13 hB | exact hne13 hB.symm | exact hne13 hC | exact hne13 hC.symm
         | exact hne23 hA | exact hne23 hA.symm | exact hne23 hB | exact hne23 hB.symm | exact hne23 hC | exact hne23 hC.symm)
    · 
      intro hnot
      rw [hTG_eq]
      have hNil : (secTris.flatMap secBlock).filter
          (fun t => decide (f_N.image inNpos ⊆ zhTetFinset t)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro t ht hdec
        rcases List.mem_flatMap.mp ht with ⟨tp, htp, ht_sec⟩
        have hmem : t ∈ (secBlock tp).filter (fun t => decide (f_N.image inNpos ⊆ zhTetFinset t)) :=
          List.mem_filter.mpr ⟨ht_sec, hdec⟩
        rw [hFilterNposSec hfN_card tp, List.mem_map] at hmem
        rcases hmem with ⟨f, hf_filt, _⟩
        rcases List.mem_filter.mp hf_filt with ⟨hf_sub, hf_eq_dec⟩
        have hf_eq : pbtcTriFinset f = f_N := of_decide_eq_true hf_eq_dec
        obtain ⟨hf_mem, hf_carr⟩ := hSubTrisSpec.mp hf_sub
        have h_bdry : N_pos.isBdryFace f_N := hf_eq ▸ (hBdryFaceMem hf_mem).1
        have h_sub_Fr : π_pos '' zhSimplexCarrier N_pos.n f_N ⊆ zhSimplexCarrier N_raw.n (F_r_of tp) := by
          rw [← hf_eq]
          exact (hSimplexLinear (pbtcTriFinset f) (F_r_of tp)).mpr hf_carr
        exact hnot ⟨h_bdry, h_sub_Fr.trans (hSec_raw tp htp).2.1⟩
      rw [hNil]
      rfl

  exact ⟨hC1, hC2, hC3, hC6, hC7, hC8⟩


theorem pecs_collar_mixed21_faces_mult_and_orient : ∀ {N_tot E : ℕ}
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
    (∀ r₁ r₂ : Fin N_raw.n, r₁ ≠ r₂ →
      pfgsEdgeChain N_raw N_pos π_pos r₁ r₂ =
        (pfgsEdgeChain N_raw N_pos π_pos r₂ r₁).reverse) →
    let T_G := @pfgsCollarTets N_tot E K_f N_raw N_pos u_f c_b π_raw π_pos
      cutList hLen secTris inGuard inNpos isInner
    ∀ (f : Finset (Fin N_tot)) (e_a e_b : Fin E) (w : Fin N_pos.n),
      e_a < e_b →
      f = ({inGuard e_a, inGuard e_b, inNpos w} : Finset (Fin N_tot)) →
      (∃ t₀ ∈ T_G, f ⊆ zhTetFinset t₀) →
      (T_G.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 ∧
      (∀ t₁ ∈ T_G, ∀ t₂ ∈ T_G, t₁ ≠ t₂ →
        f ⊆ zhTetFinset t₁ → f ⊆ zhTetFinset t₂ →
        ∀ x y z : Fin N_tot,
          ¬ (zhTetHasOrientedFace t₁ x y z = true ∧
             zhTetHasOrientedFace t₂ x y z = true)) :=
by
  intro N_tot E
  
  
  
  have hCard4_distinct : ∀ {n₀ : ℕ} (t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀),
      (zhTetFinset t).card = 4 →
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    rintro n₀ ⟨a, b, c, d⟩ h4
    dsimp only [zhTetFinset] at h4 ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq
    · have hsub : ({a, c, d} : Finset (Fin n₀)) = {a, a, c, d} := by ext x; simp
      rw [← hsub] at h4
      have hle : ({a, c, d} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, d} : Finset (Fin n₀)) = {a, b, a, d} := by ext x; simp; tauto
      rw [← hsub] at h4
      have hle : ({a, b, d} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, c} : Finset (Fin n₀)) = {a, b, c, a} := by ext x; simp; tauto
      rw [← hsub] at h4
      have hle : ({a, b, c} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, d} : Finset (Fin n₀)) = {a, b, b, d} := by ext x; simp
      rw [← hsub] at h4
      have hle : ({a, b, d} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, c} : Finset (Fin n₀)) = {a, b, c, b} := by ext x; simp; tauto
      rw [← hsub] at h4
      have hle : ({a, b, c} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, c} : Finset (Fin n₀)) = {a, b, c, c} := by ext x; simp
      rw [← hsub] at h4
      have hle : ({a, b, c} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
  have hDistinct_card3 : ∀ {n₀ : ℕ} {x y z : Fin n₀},
      x ≠ y → x ≠ z → y ≠ z → ({x, y, z} : Finset (Fin n₀)).card = 3 := by
    intro n₀ x y z hxy hxz hyz
    have hx : x ∉ ({y, z} : Finset (Fin n₀)) := by simp [hxy, hxz]
    have hy : y ∉ ({z} : Finset (Fin n₀)) := by simp [hyz]
    rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hy, Finset.card_singleton]
  have hEven3_set : ∀ {n₀ : ℕ} {p q r u v w : Fin n₀},
      zhEvenCycle3 p q r u v w = true →
      ({u, v, w} : Finset (Fin n₀)) = {p, q, r} := by
    intro n₀ p q r u v w h
    unfold zhEvenCycle3 at h
    rw [decide_eq_true_iff] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (ext m; simp; try tauto)
  have hOri_sub_and_card3 : ∀ {n₀ : ℕ} {t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀} {a b c : Fin n₀},
      (zhTetFinset t).card = 4 →
      zhTetHasOrientedFace t a b c = true →
      ({a, b, c} : Finset (Fin n₀)).card = 3 ∧ ({a, b, c} : Finset (Fin n₀)) ⊆ zhTetFinset t := by
    rintro n₀ ⟨v₀, v₁, v₂, v₃⟩ a b c h4 hOri
    obtain ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩ := hCard4_distinct (v₀, v₁, v₂, v₃) h4
    unfold zhTetHasOrientedFace at hOri
    simp only [Bool.or_eq_true] at hOri
    rcases hOri with ((h1 | h2) | h3) | h4'
    · rw [hEven3_set h1]
      exact ⟨hDistinct_card3 hne12 hne13 hne23, by intro u hu; simp [zhTetFinset] at hu ⊢; tauto⟩
    · rw [hEven3_set h2]
      exact ⟨hDistinct_card3 hne03 hne02 hne23.symm, by intro u hu; simp [zhTetFinset] at hu ⊢; tauto⟩
    · rw [hEven3_set h3]
      exact ⟨hDistinct_card3 hne01 hne03 hne13, by intro u hu; simp [zhTetFinset] at hu ⊢; tauto⟩
    · rw [hEven3_set h4']
      exact ⟨hDistinct_card3 hne02 hne01 hne12.symm, by intro u hu; simp [zhTetFinset] at hu ⊢; tauto⟩
  have hOri_same_face_even : ∀ {n₀ : ℕ} {t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀}
      {x y z a b c : Fin n₀},
      (zhTetFinset t).card = 4 →
      zhTetHasOrientedFace t x y z = true →
      zhTetHasOrientedFace t a b c = true →
      ({a, b, c} : Finset (Fin n₀)) = {x, y, z} →
      zhEvenCycle3 x y z a b c = true := by
    rintro n₀ ⟨v₀, v₁, v₂, v₃⟩ x y z a b c h4 hOx hOa hSetEq
    obtain ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩ := hCard4_distinct (v₀, v₁, v₂, v₃) h4
    have hEven_trans : ∀ {p q r : Fin n₀},
        zhEvenCycle3 p q r x y z = true →
        zhEvenCycle3 p q r a b c = true →
        zhEvenCycle3 x y z a b c = true := by
      intro p q r h1 h2
      unfold zhEvenCycle3 at h1 h2 ⊢
      rw [decide_eq_true_iff] at h1 h2 ⊢
      rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> tauto
    unfold zhTetHasOrientedFace at hOx hOa
    simp only [Bool.or_eq_true] at hOx hOa
    rcases hOx with ((hx1 | hx2) | hx3) | hx4 <;>
      rcases hOa with ((ha1 | ha2) | ha3) | ha4
    · exact hEven_trans hx1 ha1
    · exfalso
      have hm : v₀ ∈ ({v₁, v₂, v₃} : Finset (Fin n₀)) := by
        rw [← hEven3_set hx1, ← hSetEq, hEven3_set ha2]; simp
      simp [hne01, hne02, hne03] at hm
    · exfalso
      have hm : v₀ ∈ ({v₁, v₂, v₃} : Finset (Fin n₀)) := by
        rw [← hEven3_set hx1, ← hSetEq, hEven3_set ha3]; simp
      simp [hne01, hne02, hne03] at hm
    · exfalso
      have hm : v₀ ∈ ({v₁, v₂, v₃} : Finset (Fin n₀)) := by
        rw [← hEven3_set hx1, ← hSetEq, hEven3_set ha4]; simp
      simp [hne01, hne02, hne03] at hm
    · exfalso
      have hm : v₀ ∈ ({v₁, v₂, v₃} : Finset (Fin n₀)) := by
        rw [← hEven3_set ha1, hSetEq, hEven3_set hx2]; simp
      simp [hne01, hne02, hne03] at hm
    · exact hEven_trans hx2 ha2
    · exfalso
      have hm : v₁ ∈ ({v₀, v₃, v₂} : Finset (Fin n₀)) := by
        rw [← hEven3_set hx2, ← hSetEq, hEven3_set ha3]; simp
      simp [hne01.symm, hne13, hne12] at hm
    · exfalso
      have hm : v₁ ∈ ({v₀, v₃, v₂} : Finset (Fin n₀)) := by
        rw [← hEven3_set hx2, ← hSetEq, hEven3_set ha4]; simp
      simp [hne01.symm, hne13, hne12] at hm
    · exfalso
      have hm : v₀ ∈ ({v₁, v₂, v₃} : Finset (Fin n₀)) := by
        rw [← hEven3_set ha1, hSetEq, hEven3_set hx3]; simp
      simp [hne01, hne02, hne03] at hm
    · exfalso
      have hm : v₁ ∈ ({v₀, v₃, v₂} : Finset (Fin n₀)) := by
        rw [← hEven3_set ha2, hSetEq, hEven3_set hx3]; simp
      simp [hne01.symm, hne13, hne12] at hm
    · exact hEven_trans hx3 ha3
    · exfalso
      have hm : v₂ ∈ ({v₀, v₁, v₃} : Finset (Fin n₀)) := by
        rw [← hEven3_set hx3, ← hSetEq, hEven3_set ha4]; simp
      simp [hne02.symm, hne12.symm, hne23] at hm
    · exfalso
      have hm : v₀ ∈ ({v₁, v₂, v₃} : Finset (Fin n₀)) := by
        rw [← hEven3_set ha1, hSetEq, hEven3_set hx4]; simp
      simp [hne01, hne02, hne03] at hm
    · exfalso
      have hm : v₁ ∈ ({v₀, v₃, v₂} : Finset (Fin n₀)) := by
        rw [← hEven3_set ha2, hSetEq, hEven3_set hx4]; simp
      simp [hne01.symm, hne13, hne12] at hm
    · exfalso
      have hm : v₂ ∈ ({v₀, v₁, v₃} : Finset (Fin n₀)) := by
        rw [← hEven3_set ha3, hSetEq, hEven3_set hx4]; simp
      simp [hne02.symm, hne12.symm, hne23] at hm
    · exact hEven_trans hx4 ha4
  have hOri_opp_no_clash : ∀ {n₀ : ℕ} {t₁ t₂ : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀}
      {x y z a b c : Fin n₀},
      x ≠ y → x ≠ z → y ≠ z →
      (zhTetFinset t₁).card = 4 →
      (zhTetFinset t₂).card = 4 →
      zhTetHasOrientedFace t₁ x y z = true →
      zhTetHasOrientedFace t₂ x z y = true →
      ({a, b, c} : Finset (Fin n₀)) = {x, y, z} →
      ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true) := by
    intro n₀ t₁ t₂ x y z a b c hxy hxz hyz h4₁ h4₂ hO₁x hO₂x hSetEq ⟨hO₁a, hO₂a⟩
    have he₁ := hOri_same_face_even h4₁ hO₁x hO₁a hSetEq
    have hSetEq' : ({a, b, c} : Finset (Fin n₀)) = {x, z, y} := by
      rw [hSetEq]; ext u; simp; tauto
    have he₂ := hOri_same_face_even h4₂ hO₂x hO₂a hSetEq'
    unfold zhEvenCycle3 at he₁ he₂
    rw [decide_eq_true_iff] at he₁ he₂
    rcases he₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases he₂ with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · exact hyz h2
    · exact hxz h1
    · exact hxy h1
    · exact hxy h1.symm
    · exact hyz h1
    · exact hxz h2.symm
    · exact hxz h1.symm
    · exact hxy h2
    · exact hyz h1.symm
  have hPairEngine : ∀ (L : List (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot))
      (a b c d₁ d₂ : Fin N_tot)
      (t_A t_B : Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot),
      let f : Finset (Fin N_tot) := {a, b, c}
      a ≠ b → a ≠ c → b ≠ c →
      d₁ ∉ f → d₂ ∉ f → d₁ ≠ d₂ →
      zhTetFinset t_A = insert d₁ f →
      zhTetFinset t_B = insert d₂ f →
      List.Perm (L.filter (fun t => decide (f ⊆ zhTetFinset t))) [t_A, t_B] →
      ((zhTetHasOrientedFace t_A a b c = true ∧ zhTetHasOrientedFace t_B a c b = true) ∨
       (zhTetHasOrientedFace t_A a c b = true ∧ zhTetHasOrientedFace t_B a b c = true)) →
      (L.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 ∧
      (∀ t₁ ∈ L, ∀ t₂ ∈ L, t₁ ≠ t₂ →
        f ⊆ zhTetFinset t₁ → f ⊆ zhTetFinset t₂ →
        ∀ x y z : Fin N_tot,
          ¬ (zhTetHasOrientedFace t₁ x y z = true ∧
             zhTetHasOrientedFace t₂ x y z = true)) := by
    intro L a b c d₁ d₂ t_A t_B f hab hac hbc hd₁ hd₂ hd₁₂ ht_A ht_B hPerm hOpp
    refine ⟨by simpa using hPerm.length_eq, ?_⟩
    intro t₁ ht₁ t₂ ht₂ hne hf₁ hf₂ x y z ⟨hOx₁, hOx₂⟩
    have hm₁ : t₁ ∈ [t_A, t_B] := hPerm.mem_iff.mp (List.mem_filter.mpr ⟨ht₁, decide_eq_true hf₁⟩)
    have hm₂ : t₂ ∈ [t_A, t_B] := hPerm.mem_iff.mp (List.mem_filter.mpr ⟨ht₂, decide_eq_true hf₂⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm₁ hm₂
    have hAB_ori : zhTetHasOrientedFace t_A x y z = true ∧ zhTetHasOrientedFace t_B x y z = true := by
      rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl
      · exact absurd rfl hne
      · exact ⟨hOx₁, hOx₂⟩
      · exact ⟨hOx₂, hOx₁⟩
      · exact absurd rfl hne
    have hf_card : f.card = 3 := hDistinct_card3 hab hac hbc
    have h4_A : (zhTetFinset t_A).card = 4 := by
      rw [ht_A, Finset.card_insert_of_notMem hd₁, hf_card]
    have h4_B : (zhTetFinset t_B).card = 4 := by
      rw [ht_B, Finset.card_insert_of_notMem hd₂, hf_card]
    obtain ⟨hxyz_card, hxyz_subA⟩ := hOri_sub_and_card3 h4_A hAB_ori.1
    obtain ⟨_, hxyz_subB⟩ := hOri_sub_and_card3 h4_B hAB_ori.2
    have hxyz_sub_f : ({x, y, z} : Finset (Fin N_tot)) ⊆ f := by
      intro u hu
      have huA := hxyz_subA hu
      have huB := hxyz_subB hu
      rw [ht_A, Finset.mem_insert] at huA
      rw [ht_B, Finset.mem_insert] at huB
      rcases huA with rfl | huf
      · rcases huB with hEq | huf
        · exact absurd hEq hd₁₂
        · exact absurd huf hd₁
      · exact huf
    have hxyz_eq_f : ({x, y, z} : Finset (Fin N_tot)) = f :=
      Finset.eq_of_subset_of_card_le hxyz_sub_f (by rw [hf_card, hxyz_card])
    rcases hOpp with ⟨hOA, hOB⟩ | ⟨hOA, hOB⟩
    · exact hOri_opp_no_clash hab hac hbc h4_A h4_B hOA hOB hxyz_eq_f hAB_ori
    · exact hOri_opp_no_clash hab hac hbc h4_B h4_A hOB hOA hxyz_eq_f ⟨hAB_ori.2, hAB_ori.1⟩

  have hOrientFix_finset : ∀ (tet : Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) (b : Bool),
      zhTetFinset (kstOrientFix tet b) = zhTetFinset tet := by
    intro tet b; cases b <;> (ext x; simp [kstOrientFix, zhTetFinset]; try tauto)
  have hOri_slot1 : ∀ (v₀ v₁ v₂ v₃ : Fin N_tot) (b : Bool),
      if b then zhTetHasOrientedFace (kstOrientFix (v₀, v₁, v₂, v₃) b) v₁ v₂ v₃ = true
      else zhTetHasOrientedFace (kstOrientFix (v₀, v₁, v₂, v₃) b) v₁ v₃ v₂ = true := by
    intro v₀ v₁ v₂ v₃ b; cases b <;> simp [kstOrientFix, zhTetHasOrientedFace, zhEvenCycle3]
  have hOri_slot2 : ∀ (v₀ v₁ v₂ v₃ : Fin N_tot) (b : Bool),
      if b then zhTetHasOrientedFace (kstOrientFix (v₀, v₁, v₂, v₃) b) v₀ v₃ v₂ = true
      else zhTetHasOrientedFace (kstOrientFix (v₀, v₁, v₂, v₃) b) v₀ v₂ v₃ = true := by
    intro v₀ v₁ v₂ v₃ b; cases b <;> simp [kstOrientFix, zhTetHasOrientedFace, zhEvenCycle3]
  have hOri_slot3 : ∀ (v₀ v₁ v₂ v₃ : Fin N_tot) (b : Bool),
      if b then zhTetHasOrientedFace (kstOrientFix (v₀, v₁, v₂, v₃) b) v₀ v₁ v₃ = true
      else zhTetHasOrientedFace (kstOrientFix (v₀, v₁, v₂, v₃) b) v₀ v₃ v₁ = true := by
    intro v₀ v₁ v₂ v₃ b; cases b <;> simp [kstOrientFix, zhTetHasOrientedFace, zhEvenCycle3]
  have hOri_slot4 : ∀ (v₀ v₁ v₂ v₃ : Fin N_tot) (b : Bool),
      if b then zhTetHasOrientedFace (kstOrientFix (v₀, v₁, v₂, v₃) b) v₀ v₂ v₁ = true
      else zhTetHasOrientedFace (kstOrientFix (v₀, v₁, v₂, v₃) b) v₀ v₁ v₂ = true := by
    intro v₀ v₁ v₂ v₃ b; cases b <;> simp [kstOrientFix, zhTetHasOrientedFace, zhEvenCycle3]
  have hTetFinset_ins0 : ∀ (a b c d : Fin N_tot),
      zhTetFinset (d, a, b, c) = insert d ({a, b, c} : Finset (Fin N_tot)) := by
    intro a b c d; rfl
  have hTetFinset_ins1 : ∀ (a b c d : Fin N_tot),
      zhTetFinset (a, d, b, c) = insert d ({a, b, c} : Finset (Fin N_tot)) := by
    intro a b c d; ext x; simp [zhTetFinset]; tauto
  have hTetFinset_ins2 : ∀ (a b c d : Fin N_tot),
      zhTetFinset (a, b, d, c) = insert d ({a, b, c} : Finset (Fin N_tot)) := by
    intro a b c d; ext x; simp [zhTetFinset]; tauto
  have hTetFinset_ins3 : ∀ (a b c d : Fin N_tot),
      zhTetFinset (a, b, c, d) = insert d ({a, b, c} : Finset (Fin N_tot)) := by
    intro a b c d; ext x; simp [zhTetFinset]; tauto
  have hTriSet_cab : ∀ {n₀ : ℕ} (a b c : Fin n₀),
      ({c, a, b} : Finset (Fin n₀)) = {a, b, c} := by
    intro n₀ a b c; ext x; simp; tauto
  have hTriSet_acb : ∀ {n₀ : ℕ} (a b c : Fin n₀),
      ({a, c, b} : Finset (Fin n₀)) = {a, b, c} := by
    intro n₀ a b c; ext x; simp; tauto
  have hDirFlip : ∀ (u v q x y : Fin E),
      pbtcTriHasDirEdge (u, q, v) x y = pbtcTriHasDirEdge (u, v, q) y x := by
    intro u v q x y
    simp only [pbtcTriHasDirEdge, decide_eq_decide]
    tauto

  have hGetEq : ∀ {α : Type} (l : List α) {i j : ℕ} (hi : i < l.length) (hj : j < l.length),
      i = j → l[i]'hi = l[j]'hj := by
    intro α l i j hi hj hij; subst hij; rfl
  have hRevGet : ∀ {α : Type} (l r : List α) (h : l = r.reverse) {i j : ℕ}
      (hi : i < l.length) (hj : j < r.length),
      j = r.length - 1 - i → l[i]'hi = r[j]'hj := by
    intro α l r h i j hi hj hij
    subst h
    rw [List.getElem_reverse hi]
    exact hGetEq r _ hj hij.symm
  have hFlatMap_filter_congr : ∀ {α β : Type} (g₁ g₂ : α → List β) (p : β → Bool) (M : List α),
      (∀ x ∈ M, (g₁ x).filter p = (g₂ x).filter p) →
      (M.flatMap g₁).filter p = (M.flatMap g₂).filter p := by
    intro α β g₁ g₂ p M
    induction M with
    | nil => intro _; rfl
    | cons hd tl ih =>
      intro h
      simp only [List.flatMap_cons, List.filter_append]
      rw [h hd (by simp), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
  have hInjOn_nodup_map : ∀ {α β : Type} (g : α → β) (M : List α),
      (M.map g).Nodup → M.Nodup ∧ (∀ x ∈ M, ∀ y ∈ M, g x = g y → x = y) := by
    intro α β g M
    induction M with
    | nil => simp
    | cons hd tl ih =>
      intro hnd
      rw [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨tl_nd, hInj_tl⟩ := ih hnd.2
      refine ⟨List.nodup_cons.mpr ⟨fun hmem => hnd.1 (List.mem_map_of_mem hmem), tl_nd⟩, ?_⟩
      intro x hx y hy hEq
      rcases List.mem_cons.mp hx with rfl | hxtl <;> rcases List.mem_cons.mp hy with rfl | hytl
      · rfl
      · exact absurd (hEq ▸ List.mem_map_of_mem hytl) hnd.1
      · exact absurd (hEq.symm ▸ List.mem_map_of_mem hxtl) hnd.1
      · exact hInj_tl x hxtl y hytl hEq
  have hFlatMap_filter_eq_of_filter : ∀ {α β : Type} (B : α → List β) (p : β → Bool)
      (q : α → Bool) (M : List α),
      (∀ x ∈ M, q x = false → (B x).filter p = []) →
      (M.flatMap B).filter p = ((M.filter q).flatMap B).filter p := by
    intro α β B p q M
    induction M with
    | nil => intro _; rfl
    | cons hd tl ih =>
      intro h
      simp only [List.flatMap_cons, List.filter_append]
      cases hq : q hd
      · simp only [List.filter_cons, hq, Bool.false_eq_true, ↓reduceIte,
          h hd (by simp) hq, List.nil_append]
        exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      · simp only [List.filter_cons, hq, ↓reduceIte, List.flatMap_cons, List.filter_append]
        rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

  
  
  
  intro K_f N_raw N_pos u_f c_b π_raw π_pos cutList hLen secTris inGuard inNpos isInner B_comp

  have hMonoChainLt : ∀ (ev : List (Fin N_pos.n)) (g : Fin N_pos.n → ℝ),
      (∀ k : ℕ, ∀ hk : k + 1 < ev.length,
        g (ev[k]'(Nat.lt_of_succ_lt hk)) < g (ev[k + 1]'hk)) →
      ∀ {k m : ℕ} (hkm : k < m) (hm : m < ev.length),
        g (ev[k]'(Nat.lt_trans hkm hm)) < g (ev[m]'hm) := by
    intro ev g hstep k m
    induction m with
    | zero => intro hkm; omega
    | succ m ih =>
      intro hkm hm
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hkm) with rfl | hklt
      · exact hstep k hm
      · exact lt_trans (ih hklt (Nat.lt_of_succ_lt hm)) (hstep m hm)

  have hPairWitnessBothRegimes : ∀ (r_of : Fin E → Fin N_raw.n)
      (u_of : Fin N_raw.n → Fin N_pos.n)
      (edgeChain : Fin N_raw.n → Fin N_raw.n → List (Fin N_pos.n)),
      let triSet := fun tp : (Fin E × Fin E × Fin E) × Bool =>
        ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E))
      let secBlock21 := fun tp : (Fin E × Fin E × Fin E) × Bool =>
        let effPar := if isInner then tp.2 else !tp.2
        let g₀ := inGuard tp.1.1
        let g₁ := inGuard tp.1.2.1
        let g₂ := inGuard tp.1.2.2
        let ev := edgeChain (r_of tp.1.2.1) (r_of tp.1.2.2)
        [kstOrientFix (g₀, g₁, g₂, inNpos (u_of (r_of tp.1.2.2))) effPar] ++
        (List.finRange (ev.length - 1)).map (fun j =>
          kstOrientFix (g₀, g₁,
            inNpos (ev[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)),
            inNpos (ev[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))) effPar)
      let L_21 := secTris.flatMap secBlock21
      Function.Injective inGuard →
      Function.Injective inNpos →
      (∀ (e : Fin E) (u : Fin N_pos.n), inGuard e ≠ inNpos u) →
      (∀ tp ∈ secTris, tp.1.1 < tp.1.2.1 ∧ tp.1.2.1 < tp.1.2.2) →
      (secTris.map triSet).Nodup →
      (∀ s₂ ∈ surf2Edges E (secTris.map triSet),
        (secTris.filter (fun tp => decide (s₂ ⊆ triSet tp))).length = 2) →
      (∀ tp₁ ∈ secTris, ∀ tp₂ ∈ secTris, tp₁ ≠ tp₂ → ∀ x y : Fin E,
        ¬ (pbtcTriHasDirEdge (if tp₁.2 then (tp₁.1.1, tp₁.1.2.2, tp₁.1.2.1) else tp₁.1) x y = true ∧
           pbtcTriHasDirEdge (if tp₂.2 then (tp₂.1.1, tp₂.1.2.2, tp₂.1.2.1) else tp₂.1) x y = true)) →
      Function.Injective r_of →
      Function.Injective u_of →
      (∀ r : Fin N_raw.n, π_pos (Pi.single (u_of r) 1) = Pi.single r 1) →
      (∀ tp ∈ secTris,
        let r₁ := r_of tp.1.2.1
        let r₂ := r_of tp.1.2.2
        let ev := edgeChain r₁ r₂
        2 ≤ ev.length ∧
        ev.Nodup ∧
        (∀ h0 : 0 < ev.length, ev[0]'h0 = u_of r₁) ∧
        (∀ hm : ev.length - 1 < ev.length, ev[ev.length - 1]'hm = u_of r₂) ∧
        (∀ k : ℕ, ∀ hk : k + 1 < ev.length,
          (π_pos (Pi.single (ev[k]'(Nat.lt_of_succ_lt hk)) 1)) r₂ <
            (π_pos (Pi.single (ev[k + 1]'hk) 1)) r₂) ∧
        (∀ u ∈ ev, π_pos (Pi.single u 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂})) →
      ∀ (f : Finset (Fin N_tot)) (e_a e_b : Fin E) (w : Fin N_pos.n),
        e_a < e_b →
        f = ({inGuard e_a, inGuard e_b, inNpos w} : Finset (Fin N_tot)) →
        (∃ t₀ ∈ L_21, f ⊆ zhTetFinset t₀) →
        ∃ (t_A t_B : Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) (d₁ d₂ : Fin N_tot),
          d₁ ∉ f ∧ d₂ ∉ f ∧ d₁ ≠ d₂ ∧
          zhTetFinset t_A = insert d₁ f ∧
          zhTetFinset t_B = insert d₂ f ∧
          List.Perm (L_21.filter (fun t => decide (f ⊆ zhTetFinset t))) [t_A, t_B] ∧
          ((zhTetHasOrientedFace t_A (inGuard e_a) (inGuard e_b) (inNpos w) = true ∧
            zhTetHasOrientedFace t_B (inGuard e_a) (inNpos w) (inGuard e_b) = true) ∨
           (zhTetHasOrientedFace t_A (inGuard e_a) (inNpos w) (inGuard e_b) = true ∧
            zhTetHasOrientedFace t_B (inGuard e_a) (inGuard e_b) (inNpos w) = true)) := by
    intro r_of u_of edgeChain triSet secBlock21 L_21
      hInjG hInjN hDisjGN hSecOrd hSecNodupMap hSecEdgeMult2 hSecNoDirClash
      hInj_r hInj_u hu_of_eq hEvProps f e_a e_b w hlt hf_eq ⟨t₀, ht₀_L21, hf_t₀⟩
    obtain ⟨hSecNodup, hSecInjTri⟩ := hInjOn_nodup_map triSet secTris hSecNodupMap
    obtain ⟨tp₀, htp₀_mem, ht₀_blk₀⟩ := List.mem_flatMap.mp ht₀_L21

    by_cases hw_lat : w = u_of (r_of e_b)
    · 
      have hHit_sub_tri : ∀ (tp : (Fin E × Fin E × Fin E) × Bool)
          (t : Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot),
          t ∈ secBlock21 tp → f ⊆ zhTetFinset t → ({e_a, e_b} : Finset (Fin E)) ⊆ triSet tp := by
        intro tp t ht hsub
        have ha : inGuard e_a ∈ zhTetFinset t := hsub (by rw [hf_eq]; simp)
        have hb : inGuard e_b ∈ zhTetFinset t := hsub (by rw [hf_eq]; simp)
        dsimp only [secBlock21] at ht
        rw [List.mem_append] at ht
        rcases ht with ht31 | ht22
        · rw [List.mem_singleton] at ht31
          rw [ht31, hOrientFix_finset] at ha hb
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton,
            hDisjGN e_a, hDisjGN e_b, or_false, hInjG.eq_iff] at ha hb
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [triSet, Finset.mem_insert, Finset.mem_singleton]
          rcases hx with rfl | rfl <;> assumption
        · rcases List.mem_map.mp ht22 with ⟨j, _, rfl⟩
          rw [hOrientFix_finset] at ha hb
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton,
            hDisjGN e_a, hDisjGN e_b, or_false, hInjG.eq_iff] at ha hb
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [triSet, Finset.mem_insert, Finset.mem_singleton]
          rcases hx with rfl | rfl
          · rcases ha with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
          · rcases hb with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)

      have hs₂_mem : ({e_a, e_b} : Finset (Fin E)) ∈ surf2Edges E (secTris.map triSet) := by
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Finset.card_pair (ne_of_lt hlt),
          triSet tp₀, List.mem_map_of_mem htp₀_mem, hHit_sub_tri tp₀ t₀ ht₀_blk₀ hf_t₀⟩
      have hSecLen2 := hSecEdgeMult2 ({e_a, e_b} : Finset (Fin E)) hs₂_mem
      let qSec : ((Fin E × Fin E × Fin E) × Bool) → Bool :=
        fun tp => decide (({e_a, e_b} : Finset (Fin E)) ⊆ triSet tp)
      have hFiltSec_nd : (secTris.filter qSec).Nodup := hSecNodup.filter qSec
      have hex_two_sec : ∃ tp₁ tp₂, tp₁ ≠ tp₂ ∧ secTris.filter qSec = [tp₁, tp₂] := by
        cases hFS : secTris.filter qSec with
        | nil => rw [hFS] at hSecLen2; simp at hSecLen2
        | cons tp₁ tl =>
          cases tl with
          | nil => rw [hFS] at hSecLen2; simp at hSecLen2
          | cons tp₂ tl2 =>
            cases tl2 with
            | nil =>
              rw [hFS, List.nodup_cons, List.mem_singleton] at hFiltSec_nd
              exact ⟨tp₁, tp₂, hFiltSec_nd.1, rfl⟩
            | cons _ _ => rw [hFS] at hSecLen2; simp at hSecLen2
      obtain ⟨tp₁, tp₂, htp₁₂, hFS_eq⟩ := hex_two_sec
      have htp₁_mem : tp₁ ∈ secTris :=
        (List.mem_filter.mp (by rw [hFS_eq]; simp : tp₁ ∈ secTris.filter qSec)).1
      have htp₁_sub : ({e_a, e_b} : Finset (Fin E)) ⊆ triSet tp₁ :=
        of_decide_eq_true (List.mem_filter.mp (by rw [hFS_eq]; simp : tp₁ ∈ secTris.filter qSec)).2
      have htp₂_mem : tp₂ ∈ secTris :=
        (List.mem_filter.mp (by rw [hFS_eq]; simp : tp₂ ∈ secTris.filter qSec)).1
      have htp₂_sub : ({e_a, e_b} : Finset (Fin E)) ⊆ triSet tp₂ :=
        of_decide_eq_true (List.mem_filter.mp (by rw [hFS_eq]; simp : tp₂ ∈ secTris.filter qSec)).2

      have hL21_filt_split :
          L_21.filter (fun t => decide (f ⊆ zhTetFinset t)) =
            (secBlock21 tp₁).filter (fun t => decide (f ⊆ zhTetFinset t)) ++
            (secBlock21 tp₂).filter (fun t => decide (f ⊆ zhTetFinset t)) := by
        dsimp only [L_21]
        rw [hFlatMap_filter_eq_of_filter secBlock21 _ qSec secTris]
        · rw [hFS_eq]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
        · intro tp _ hq_false
          rw [List.filter_eq_nil_iff]
          intro t ht hdec
          have hsub := hHit_sub_tri tp t ht (of_decide_eq_true hdec)
          have hq_true : qSec tp = true := decide_eq_true hsub
          rw [hq_true] at hq_false; exact Bool.noConfusion hq_false

      have hPerSector : ∀ tp ∈ secTris, ({e_a, e_b} : Finset (Fin E)) ⊆ triSet tp →
          let effPar := if isInner then tp.2 else !tp.2
          let T_eff := if effPar then (tp.1.1, tp.1.2.2, tp.1.2.1) else tp.1
          ∃ (t_hit : Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot)
            (d : Fin N_tot) (e_rem : Fin E),
            triSet tp = {e_a, e_b, e_rem} ∧
            e_rem ∉ ({e_a, e_b} : Finset (Fin E)) ∧
            d ∉ f ∧
            zhTetFinset t_hit = insert d f ∧
            List.Perm ((secBlock21 tp).filter (fun t => decide (f ⊆ zhTetFinset t))) [t_hit] ∧
            (d = inGuard e_rem ∨
              (e_b < e_rem ∧ ∃ u₁ : Fin N_pos.n, d = inNpos u₁ ∧
                0 < (π_pos (Pi.single u₁ 1)) (r_of e_rem) ∧
                π_pos (Pi.single u₁ 1) ∈ zhSimplexCarrier N_raw.n {r_of e_b, r_of e_rem})) ∧
            ((pbtcTriHasDirEdge T_eff e_a e_b = true ∧
              zhTetHasOrientedFace t_hit (inGuard e_a) (inNpos w) (inGuard e_b) = true) ∨
             (pbtcTriHasDirEdge T_eff e_b e_a = true ∧
              zhTetHasOrientedFace t_hit (inGuard e_a) (inGuard e_b) (inNpos w) = true)) := by
        rintro ⟨⟨e₀, e₁, e₂⟩, posPar⟩ htp hsub_ab
        dsimp only
        obtain ⟨he01, he12⟩ := hSecOrd ((e₀, e₁, e₂), posPar) htp
        have hea_mem : e_a ∈ ({e₀, e₁, e₂} : Finset (Fin E)) := hsub_ab (by simp)
        have heb_mem : e_b ∈ ({e₀, e₁, e₂} : Finset (Fin E)) := hsub_ab (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hea_mem heb_mem
        have h3pos : (e_a = e₁ ∧ e_b = e₂) ∨ (e_a = e₀ ∧ e_b = e₂) ∨ (e_a = e₀ ∧ e_b = e₁) := by
          rcases hea_mem with rfl | rfl | rfl <;> rcases heb_mem with rfl | rfl | rfl
          · exact absurd rfl (ne_of_lt hlt)
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exfalso; exact lt_asymm hlt he01
          · exact absurd rfl (ne_of_lt hlt)
          · exact Or.inl ⟨rfl, rfl⟩
          · exfalso; exact lt_asymm hlt (lt_trans he01 he12)
          · exfalso; exact lt_asymm hlt he12
          · exact absurd rfl (ne_of_lt hlt)
        obtain ⟨effPar, heffPar⟩ : ∃ b : Bool, (if isInner then posPar else !posPar) = b := ⟨_, rfl⟩
        rcases h3pos with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · 
          let d := inGuard e₀
          let t_hit := kstOrientFix (d, inGuard e_a, inGuard e_b, inNpos w) effPar
          have he0_ne_a : e₀ ≠ e_a := ne_of_lt he01
          have he0_ne_b : e₀ ≠ e_b := ne_of_lt (lt_trans he01 hlt)
          have hd_not_f : d ∉ f := by
            rw [hf_eq]; simp [d, hInjG.eq_iff, he0_ne_a, he0_ne_b, hDisjGN]
          have ht_fin : zhTetFinset t_hit = insert d f := by
            rw [hOrientFix_finset, hf_eq]; exact hTetFinset_ins0 _ _ _ _
          have hsec_filt : (secBlock21 ((e₀, e_a, e_b), posPar)).filter
              (fun t => decide (f ⊆ zhTetFinset t)) = [t_hit] := by
            dsimp only [secBlock21]
            rw [heffPar, ← hw_lat, List.filter_append]
            have hhead : [t_hit].filter (fun t => decide (f ⊆ zhTetFinset t)) = [t_hit] := by
              have hsub_hit : f ⊆ zhTetFinset t_hit := by rw [ht_fin]; exact Finset.subset_insert _ _
              simp [decide_eq_true hsub_hit]
            have htail : (((List.finRange ((edgeChain (r_of e_a) (r_of e_b)).length - 1)).map
                (fun j => kstOrientFix (inGuard e₀, inGuard e_a,
                  inNpos ((edgeChain (r_of e_a) (r_of e_b))[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)),
                  inNpos ((edgeChain (r_of e_a) (r_of e_b))[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))) effPar)).filter
                (fun t => decide (f ⊆ zhTetFinset t))) = [] := by
              rw [List.filter_eq_nil_iff]
              intro t ht hdec
              rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
              have hb : inGuard e_b ∈ zhTetFinset _ := (of_decide_eq_true hdec) (by rw [hf_eq]; simp)
              rw [hOrientFix_finset] at hb
              simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton,
                hDisjGN e_b, or_false, hInjG.eq_iff] at hb
              rcases hb with hb0 | hba
              · exact he0_ne_b hb0.symm
              · exact (ne_of_lt hlt) hba.symm
            change [t_hit].filter _ ++ _ = [t_hit]
            rw [hhead, htail, List.append_nil]
          refine ⟨t_hit, d, e₀, hTriSet_cab e_a e_b e₀, by simp [he0_ne_a, he0_ne_b],
            hd_not_f, ht_fin, by rw [hsec_filt], Or.inl rfl, ?_⟩
          dsimp only [t_hit]
          rw [heffPar]
          have hS1 := hOri_slot1 d (inGuard e_a) (inGuard e_b) (inNpos w) effPar
          cases effPar
          · simp only [Bool.false_eq_true, ↓reduceIte] at hS1 ⊢
            exact Or.inl ⟨by simp [pbtcTriHasDirEdge], hS1⟩
          · simp only [↓reduceIte] at hS1 ⊢
            exact Or.inr ⟨by simp [pbtcTriHasDirEdge], hS1⟩
        · 
          let d := inGuard e₁
          let t_hit := kstOrientFix (inGuard e_a, d, inGuard e_b, inNpos w) effPar
          have he1_ne_a : e₁ ≠ e_a := (ne_of_lt he01).symm
          have he1_ne_b : e₁ ≠ e_b := ne_of_lt he12
          have hd_not_f : d ∉ f := by
            rw [hf_eq]; simp [d, hInjG.eq_iff, he1_ne_a, he1_ne_b, hDisjGN]
          have ht_fin : zhTetFinset t_hit = insert d f := by
            rw [hOrientFix_finset, hf_eq]; exact hTetFinset_ins1 _ _ _ _
          have hsec_filt : (secBlock21 ((e_a, e₁, e_b), posPar)).filter
              (fun t => decide (f ⊆ zhTetFinset t)) = [t_hit] := by
            dsimp only [secBlock21]
            rw [heffPar, ← hw_lat, List.filter_append]
            have hhead : [t_hit].filter (fun t => decide (f ⊆ zhTetFinset t)) = [t_hit] := by
              have hsub_hit : f ⊆ zhTetFinset t_hit := by rw [ht_fin]; exact Finset.subset_insert _ _
              simp [decide_eq_true hsub_hit]
            have htail : (((List.finRange ((edgeChain (r_of e₁) (r_of e_b)).length - 1)).map
                (fun j => kstOrientFix (inGuard e_a, inGuard e₁,
                  inNpos ((edgeChain (r_of e₁) (r_of e_b))[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)),
                  inNpos ((edgeChain (r_of e₁) (r_of e_b))[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))) effPar)).filter
                (fun t => decide (f ⊆ zhTetFinset t))) = [] := by
              rw [List.filter_eq_nil_iff]
              intro t ht hdec
              rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
              have hb : inGuard e_b ∈ zhTetFinset _ := (of_decide_eq_true hdec) (by rw [hf_eq]; simp)
              rw [hOrientFix_finset] at hb
              simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton,
                hDisjGN e_b, or_false, hInjG.eq_iff] at hb
              rcases hb with hba | hb1
              · exact (ne_of_lt hlt) hba.symm
              · exact he1_ne_b hb1.symm
            change [t_hit].filter _ ++ _ = [t_hit]
            rw [hhead, htail, List.append_nil]
          refine ⟨t_hit, d, e₁, hTriSet_acb e_a e_b e₁, by simp [he1_ne_a, he1_ne_b],
            hd_not_f, ht_fin, by rw [hsec_filt], Or.inl rfl, ?_⟩
          dsimp only [t_hit]
          rw [heffPar]
          have hS2 := hOri_slot2 (inGuard e_a) d (inGuard e_b) (inNpos w) effPar
          cases effPar
          · simp only [Bool.false_eq_true, ↓reduceIte] at hS2 ⊢
            exact Or.inr ⟨by simp [pbtcTriHasDirEdge], hS2⟩
          · simp only [↓reduceIte] at hS2 ⊢
            exact Or.inl ⟨by simp [pbtcTriHasDirEdge], hS2⟩
        · 
          have hEv_here := hEvProps ((e_a, e_b, e₂), posPar) htp
          dsimp only at hEv_here
          obtain ⟨hev_len2, hev_nd, hev_0, _, hev_mono, hev_carr⟩ := hEv_here
          let ev := edgeChain (r_of e_b) (r_of e₂)
          have h0 : 0 < ev.length := Nat.lt_of_lt_of_le (by decide : 0 < 2) hev_len2
          have h1 : 1 < ev.length := Nat.lt_of_lt_of_le (by decide : 1 < 2) hev_len2
          have hev0_w : ev[0]'h0 = w := (hev_0 h0).trans hw_lat.symm
          let u₁ : Fin N_pos.n := ev[1]'h1
          let d : Fin N_tot := inNpos u₁
          have hu₁_ne_w : u₁ ≠ w := by
            intro heq
            have hinj := (hev_nd.getElem_inj_iff (hi := h1) (hj := h0)).mp (heq.trans hev0_w.symm)
            omega
          have he2_ne_a : e₂ ≠ e_a := (ne_of_lt (lt_trans hlt he12)).symm
          have he2_ne_b : e₂ ≠ e_b := (ne_of_lt he12).symm
          have hd_not_f : d ∉ f := by
            rw [hf_eq]
            simp only [d, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨(hDisjGN e_a u₁).symm, (hDisjGN e_b u₁).symm, fun h => hu₁_ne_w (hInjN h)⟩
          let j₀ : Fin (ev.length - 1) := ⟨0, by omega⟩
          let tet22 := fun j : Fin (ev.length - 1) =>
            kstOrientFix (inGuard e_a, inGuard e_b,
              inNpos (ev[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)),
              inNpos (ev[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))) effPar
          let t_hit := tet22 j₀
          have ht_hit_eq : t_hit = kstOrientFix (inGuard e_a, inGuard e_b, d, inNpos w) effPar := by
            dsimp only [t_hit, tet22, j₀, d, u₁]
            rw [hev0_w]
          have ht_fin : zhTetFinset t_hit = insert d f := by
            rw [ht_hit_eq, hOrientFix_finset, hf_eq]; exact hTetFinset_ins2 _ _ _ _
          have hhead_nil :
              [kstOrientFix (inGuard e_a, inGuard e_b, inGuard e₂, inNpos (u_of (r_of e₂))) effPar].filter
                (fun t => decide (f ⊆ zhTetFinset t)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro t ht hdec
            rw [List.mem_singleton] at ht
            have hw_mem : inNpos w ∈ zhTetFinset t := (of_decide_eq_true hdec) (by rw [hf_eq]; simp)
            rw [ht, hOrientFix_finset] at hw_mem
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton,
              (hDisjGN e_a w).symm, (hDisjGN e_b w).symm, (hDisjGN e₂ w).symm,
              false_or, hInjN.eq_iff] at hw_mem
            exact he2_ne_b (hInj_r (hInj_u (hw_mem.symm.trans hw_lat)))
          have hPerm_j : List.Perm
              ((List.finRange (ev.length - 1)).filter
                (fun j => decide (f ⊆ zhTetFinset (tet22 j)))) [j₀] := by
            rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (List.nodup_singleton _)]
            intro j
            simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_singleton,
              decide_eq_true_iff]
            constructor
            · intro hsub
              have hw_j : inNpos w ∈ zhTetFinset (tet22 j) := hsub (by rw [hf_eq]; simp)
              dsimp only [tet22] at hw_j
              rw [hOrientFix_finset] at hw_j
              simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton,
                (hDisjGN e_a w).symm, (hDisjGN e_b w).symm, false_or, hInjN.eq_iff] at hw_j
              rcases hw_j with hj1 | hj0'
              · have hinj := (hev_nd.getElem_inj_iff
                  (hi := Nat.add_lt_of_lt_sub j.isLt) (hj := h0)).mp (hj1.symm.trans hev0_w.symm)
                omega
              · have hinj := (hev_nd.getElem_inj_iff
                  (hi := Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)) (hj := h0)).mp
                  (hj0'.symm.trans hev0_w.symm)
                exact Fin.ext hinj
            · rintro rfl
              change f ⊆ zhTetFinset t_hit
              rw [ht_fin]; exact Finset.subset_insert _ _
          have hPerm_sec : List.Perm
              ((secBlock21 ((e_a, e_b, e₂), posPar)).filter (fun t => decide (f ⊆ zhTetFinset t)))
              [t_hit] := by
            dsimp only [secBlock21]
            rw [heffPar, List.filter_append, hhead_nil, List.nil_append]
            change List.Perm (((List.finRange (ev.length - 1)).map tet22).filter
              (fun t => decide (f ⊆ zhTetFinset t))) [tet22 j₀]
            rw [List.filter_map]
            exact hPerm_j.map tet22
          have hPos_u₁ : 0 < (π_pos (Pi.single u₁ 1)) (r_of e₂) := by
            have hstep0 := hev_mono 0 h1
            have h0_val : (π_pos (Pi.single (ev[0]'h0) 1)) (r_of e₂) = 0 := by
              rw [hev_0 h0, hu_of_eq (r_of e_b)]
              exact Pi.single_eq_of_ne (fun hr => he2_ne_b (hInj_r hr)) 1
            rw [h0_val] at hstep0
            exact hstep0
          have hCarr_u₁ : π_pos (Pi.single u₁ 1) ∈ zhSimplexCarrier N_raw.n {r_of e_b, r_of e₂} :=
            hev_carr u₁ (List.getElem_mem h1)
          refine ⟨t_hit, d, e₂, rfl, by simp [he2_ne_a, he2_ne_b],
            hd_not_f, ht_fin, hPerm_sec, Or.inr ⟨he12, u₁, rfl, hPos_u₁, hCarr_u₁⟩, ?_⟩
          rw [ht_hit_eq, heffPar]
          have hS3 := hOri_slot3 (inGuard e_a) (inGuard e_b) d (inNpos w) effPar
          cases effPar
          · simp only [Bool.false_eq_true, ↓reduceIte] at hS3 ⊢
            exact Or.inl ⟨by simp [pbtcTriHasDirEdge], hS3⟩
          · simp only [↓reduceIte] at hS3 ⊢
            exact Or.inr ⟨by simp [pbtcTriHasDirEdge], hS3⟩

      obtain ⟨t_A, d₁, e_rem₁, htri₁, _, hd₁_nf, htA_fin, hPerm₁, hTag₁, hOri₁⟩ :=
        hPerSector tp₁ htp₁_mem htp₁_sub
      obtain ⟨t_B, d₂, e_rem₂, htri₂, _, hd₂_nf, htB_fin, hPerm₂, hTag₂, hOri₂⟩ :=
        hPerSector tp₂ htp₂_mem htp₂_sub

      have herem_ne : e_rem₁ ≠ e_rem₂ := by
        intro heq
        apply htp₁₂
        apply hSecInjTri tp₁ htp₁_mem tp₂ htp₂_mem
        rw [htri₁, htri₂, heq]
      have hd₁₂ : d₁ ≠ d₂ := by
        intro hEq
        rcases hTag₁ with rfl | ⟨hlt_rem₁, u₁₁, rfl, hpos₁, _⟩ <;>
          rcases hTag₂ with hEq2 | ⟨_, u₁₂, hEq2, _, hcarr₂⟩
        · exact herem_ne (hInjG (hEq.trans hEq2))
        · exact hDisjGN e_rem₁ u₁₂ (hEq.trans hEq2)
        · exact hDisjGN e_rem₂ u₁₁ (hEq2.symm.trans hEq.symm)
        · have hu_eq : u₁₁ = u₁₂ := hInjN (hEq.trans hEq2)
          subst hu_eq
          by_cases hmem : r_of e_rem₁ ∈ ({r_of e_b, r_of e_rem₂} : Finset (Fin N_raw.n))
          · simp only [Finset.mem_insert, Finset.mem_singleton, hInj_r.eq_iff] at hmem
            rcases hmem with rfl | hrem
            · exact (ne_of_lt hlt_rem₁) rfl
            · exact herem_ne hrem
          · have hzero := hcarr₂.2.2 (r_of e_rem₁) hmem
            linarith

      have hNoEffClash : ∀ x y : Fin E,
          ¬ (pbtcTriHasDirEdge
               (if (if isInner then tp₁.2 else !tp₁.2) then (tp₁.1.1, tp₁.1.2.2, tp₁.1.2.1) else tp₁.1)
               x y = true ∧
             pbtcTriHasDirEdge
               (if (if isInner then tp₂.2 else !tp₂.2) then (tp₂.1.1, tp₂.1.2.2, tp₂.1.2.1) else tp₂.1)
               x y = true) := by
        intro x y
        cases isInner
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hconv : ∀ (tp : (Fin E × Fin E × Fin E) × Bool),
              pbtcTriHasDirEdge (if !tp.2 then (tp.1.1, tp.1.2.2, tp.1.2.1) else tp.1) x y =
                pbtcTriHasDirEdge (if tp.2 then (tp.1.1, tp.1.2.2, tp.1.2.1) else tp.1) y x := by
            rintro ⟨⟨a₀, a₁, a₂⟩, b⟩
            cases b <;> simp [hDirFlip]
          rw [hconv tp₁, hconv tp₂]
          exact hSecNoDirClash tp₁ htp₁_mem tp₂ htp₂_mem htp₁₂ y x
        · simp only [↓reduceIte]
          exact hSecNoDirClash tp₁ htp₁_mem tp₂ htp₂_mem htp₁₂ x y

      have hPerm_both : List.Perm (L_21.filter (fun t => decide (f ⊆ zhTetFinset t))) [t_A, t_B] := by
        rw [hL21_filt_split]
        exact hPerm₁.append hPerm₂

      refine ⟨t_A, t_B, d₁, d₂, hd₁_nf, hd₂_nf, hd₁₂, htA_fin, htB_fin, hPerm_both, ?_⟩
      rcases hOri₁ with ⟨hE₁, hF₁⟩ | ⟨hE₁, hF₁⟩ <;> rcases hOri₂ with ⟨hE₂, hF₂⟩ | ⟨hE₂, hF₂⟩
      · exact absurd ⟨hE₁, hE₂⟩ (hNoEffClash e_a e_b)
      · exact Or.inr ⟨hF₁, hF₂⟩
      · exact Or.inl ⟨hF₁, hF₂⟩
      · exact absurd ⟨hE₁, hE₂⟩ (hNoEffClash e_b e_a)

    · 
      have hHit_pin : ∀ tp ∈ secTris, ∀ t ∈ secBlock21 tp, f ⊆ zhTetFinset t →
          tp.1.1 = e_a ∧ tp.1.2.1 = e_b ∧
          w ∈ edgeChain (r_of tp.1.2.1) (r_of tp.1.2.2) ∧
          0 < (π_pos (Pi.single w 1)) (r_of tp.1.2.2) := by
        rintro ⟨⟨e₀, e₁, e₂⟩, posPar⟩ htp t ht hsub
        dsimp only
        obtain ⟨he01, he12⟩ := hSecOrd ((e₀, e₁, e₂), posPar) htp
        have hEv_here := hEvProps ((e₀, e₁, e₂), posPar) htp
        dsimp only at hEv_here
        obtain ⟨hev_len2, _, hev_0, hev_last, hev_mono, _⟩ := hEv_here
        let ev := edgeChain (r_of e₁) (r_of e₂)
        have ha : inGuard e_a ∈ zhTetFinset t := hsub (by rw [hf_eq]; simp)
        have hb : inGuard e_b ∈ zhTetFinset t := hsub (by rw [hf_eq]; simp)
        have hw_in : inNpos w ∈ zhTetFinset t := hsub (by rw [hf_eq]; simp)
        dsimp only [secBlock21] at ht
        rw [List.mem_append] at ht
        rcases ht with ht31 | ht22
        · rw [List.mem_singleton] at ht31
          rw [ht31, hOrientFix_finset] at ha hb hw_in
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton,
            hDisjGN e_a, hDisjGN e_b, or_false, hInjG.eq_iff] at ha hb
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton,
            (hDisjGN e₀ w).symm, (hDisjGN e₁ w).symm, (hDisjGN e₂ w).symm,
            false_or, hInjN.eq_iff] at hw_in
          have heb_ne_e2 : e_b ≠ e₂ := fun heq => hw_lat (hw_in.trans (heq ▸ rfl))
          have heab : e₀ = e_a ∧ e₁ = e_b := by
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
            · exact absurd rfl (ne_of_lt hlt)
            · exact ⟨rfl, rfl⟩
            · exact absurd rfl heb_ne_e2
            · exfalso; exact lt_asymm hlt he01
            · exact absurd rfl (ne_of_lt hlt)
            · exact absurd rfl heb_ne_e2
            · exfalso; exact lt_asymm hlt (lt_trans he01 he12)
            · exfalso; exact lt_asymm hlt he12
            · exact absurd rfl (ne_of_lt hlt)
          have hm : ev.length - 1 < ev.length :=
            Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hev_len2) Nat.zero_lt_one
          have hw_ev : w ∈ ev := by
            have hlast := hev_last hm
            rw [← hw_in] at hlast
            exact hlast ▸ List.getElem_mem hm
          have hw_pos : 0 < (π_pos (Pi.single w 1)) (r_of e₂) := by
            rw [hw_in, hu_of_eq (r_of e₂), Pi.single_eq_same]
            norm_num
          exact ⟨heab.1, heab.2, hw_ev, hw_pos⟩
        · rcases List.mem_map.mp ht22 with ⟨j, _, rfl⟩
          rw [hOrientFix_finset] at ha hb hw_in
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton,
            hDisjGN e_a, hDisjGN e_b, or_false, hInjG.eq_iff] at ha hb
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton,
            (hDisjGN e₀ w).symm, (hDisjGN e₁ w).symm, false_or, hInjN.eq_iff] at hw_in
          have heab : e₀ = e_a ∧ e₁ = e_b := by
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact absurd rfl (ne_of_lt hlt)
            · exact ⟨rfl, rfl⟩
            · exfalso; exact lt_asymm hlt he01
            · exact absurd rfl (ne_of_lt hlt)
          obtain ⟨m, hm_lt, hwm⟩ : ∃ m : ℕ, ∃ hm : m < ev.length, ev[m]'hm = w := by
            rcases hw_in with hj1 | hj0
            · exact ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt, hj1.symm⟩
            · exact ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _), hj0.symm⟩
          have h0 : 0 < ev.length := Nat.lt_of_lt_of_le (by decide : 0 < 2) hev_len2
          have hm_pos : 0 < m := by
            rcases Nat.eq_zero_or_pos m with rfl | hpos
            · exfalso
              have hw_eq0 : w = u_of (r_of e_b) := by
                rw [← hwm, hev_0 h0, heab.2]
              exact hw_lat hw_eq0
            · exact hpos
          have hw_pos : 0 < (π_pos (Pi.single w 1)) (r_of e₂) := by
            have hlt_m := hMonoChainLt ev (fun u => (π_pos (Pi.single u 1)) (r_of e₂)) hev_mono hm_pos hm_lt
            have h0_zero : (π_pos (Pi.single (ev[0]'h0) 1)) (r_of e₂) = 0 := by
              rw [hev_0 h0, hu_of_eq (r_of e₁)]
              exact Pi.single_eq_of_ne (fun hr => (ne_of_lt he12) (hInj_r hr.symm)) 1
            rw [h0_zero, hwm] at hlt_m
            exact hlt_m
          exact ⟨heab.1, heab.2, hwm ▸ List.getElem_mem hm_lt, hw_pos⟩

      obtain ⟨he0_0, he1_0, hw_ev0, hw_pos0⟩ := hHit_pin tp₀ htp₀_mem t₀ ht₀_blk₀ hf_t₀
      have hUnique_tp : ∀ tp ∈ secTris, ∀ t ∈ secBlock21 tp, f ⊆ zhTetFinset t → tp = tp₀ := by
        intro tp htp t ht hsub
        obtain ⟨he0, he1, hw_ev, _⟩ := hHit_pin tp htp t ht hsub
        have hcarr := (hEvProps tp htp).2.2.2.2.2 w hw_ev
        have hr2_mem : r_of tp₀.1.2.2 ∈ ({r_of tp.1.2.1, r_of tp.1.2.2} : Finset (Fin N_raw.n)) := by
          by_contra hnot
          have hzero := hcarr.2.2 (r_of tp₀.1.2.2) hnot
          linarith
        simp only [Finset.mem_insert, Finset.mem_singleton, hInj_r.eq_iff] at hr2_mem
        have he2_eq : tp₀.1.2.2 = tp.1.2.2 := by
          rcases hr2_mem with h_eb | h_e2
          · exfalso
            have hord0 := (hSecOrd tp₀ htp₀_mem).2
            rw [he1_0, ← he1] at hord0
            exact (ne_of_lt hord0) h_eb.symm
          · exact h_e2
        apply hSecInjTri tp htp tp₀ htp₀_mem
        dsimp only [triSet]
        rw [he0, he1, he0_0, he1_0, he2_eq]

      have hL21_eq_tp0 :
          L_21.filter (fun t => decide (f ⊆ zhTetFinset t)) =
            (secBlock21 tp₀).filter (fun t => decide (f ⊆ zhTetFinset t)) := by
        dsimp only [L_21]
        rw [hFlatMap_filter_eq_of_filter secBlock21 _ (fun tp => decide (tp = tp₀)) secTris]
        · have hfilt_single : secTris.filter (fun tp => decide (tp = tp₀)) = [tp₀] := by
            have hperm : List.Perm (secTris.filter (fun tp => decide (tp = tp₀))) [tp₀] := by
              rw [List.perm_ext_iff_of_nodup (hSecNodup.filter _) (List.nodup_singleton _)]
              intro tp
              simp only [List.mem_filter, List.mem_singleton, decide_eq_true_iff]
              exact ⟨fun h => h.2, fun h => ⟨h ▸ htp₀_mem, h⟩⟩
            exact List.perm_singleton.mp hperm
          rw [hfilt_single]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        · intro tp htp hq_false
          rw [List.filter_eq_nil_iff]
          intro t ht hdec
          have htp_eq := hUnique_tp tp htp t ht (of_decide_eq_true hdec)
          rw [decide_eq_true htp_eq] at hq_false
          exact Bool.noConfusion hq_false

      rcases tp₀ with ⟨⟨e₀, e₁, e₂⟩, posPar₀⟩
      dsimp only at he0_0 he1_0 hw_ev0
      subst e₀; subst e₁
      obtain ⟨_, he12⟩ := hSecOrd ((e_a, e_b, e₂), posPar₀) htp₀_mem
      have hEv0_here := hEvProps ((e_a, e_b, e₂), posPar₀) htp₀_mem
      dsimp only at hEv0_here
      obtain ⟨hev_len2, hev_nd, hev_0, hev_last, _, _⟩ := hEv0_here
      set ev := edgeChain (r_of e_b) (r_of e₂)
      obtain ⟨effPar₀, heffPar₀⟩ : ∃ b : Bool, (if isInner then posPar₀ else !posPar₀) = b := ⟨_, rfl⟩
      obtain ⟨k₀, hk₀_lt, hk₀_eq⟩ := List.mem_iff_getElem.mp hw_ev0
      have h0 : 0 < ev.length := by omega
      have hk₀_pos : 1 ≤ k₀ := by
        rcases Nat.eq_zero_or_pos k₀ with rfl | hpos
        · exfalso
          exact hw_lat (hk₀_eq.symm.trans (hev_0 h0))
        · exact hpos

      let tet22 := fun j : Fin (ev.length - 1) =>
        kstOrientFix (inGuard e_a, inGuard e_b,
          inNpos (ev[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)),
          inNpos (ev[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))) effPar₀
      have htet22_iff : ∀ j : Fin (ev.length - 1),
          f ⊆ zhTetFinset (tet22 j) ↔ (j.val + 1 = k₀ ∨ j.val = k₀) := by
        intro j
        constructor
        · intro hsub
          have hw_j : inNpos w ∈ zhTetFinset (tet22 j) := hsub (by rw [hf_eq]; simp)
          dsimp only [tet22] at hw_j
          rw [hOrientFix_finset] at hw_j
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton,
            (hDisjGN e_a w).symm, (hDisjGN e_b w).symm, false_or, hInjN.eq_iff] at hw_j
          rcases hw_j with hj1 | hj0
          · exact Or.inl ((hev_nd.getElem_inj_iff
              (hi := Nat.add_lt_of_lt_sub j.isLt) (hj := hk₀_lt)).mp (hj1.symm.trans hk₀_eq.symm))
          · exact Or.inr ((hev_nd.getElem_inj_iff
              (hi := Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)) (hj := hk₀_lt)).mp
              (hj0.symm.trans hk₀_eq.symm))
        · intro hor x hx
          dsimp only [tet22]
          rw [hOrientFix_finset]
          rw [hf_eq] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
          rcases hx with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · rcases hor with hj1 | hj0
            · right; right; left
              rw [← hk₀_eq]
              exact congrArg inNpos (hGetEq ev hk₀_lt _ hj1.symm)
            · right; right; right
              rw [← hk₀_eq]
              exact congrArg inNpos (hGetEq ev hk₀_lt _ hj0.symm)

      by_cases hk_int : k₀ < ev.length - 1
      · 
        have hhead_nil :
            [kstOrientFix (inGuard e_a, inGuard e_b, inGuard e₂, inNpos (u_of (r_of e₂))) effPar₀].filter
              (fun t => decide (f ⊆ zhTetFinset t)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro t ht hdec
          rw [List.mem_singleton] at ht
          have hw_mem : inNpos w ∈ zhTetFinset t := (of_decide_eq_true hdec) (by rw [hf_eq]; simp)
          rw [ht, hOrientFix_finset] at hw_mem
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton,
            (hDisjGN e_a w).symm, (hDisjGN e_b w).symm, (hDisjGN e₂ w).symm,
            false_or, hInjN.eq_iff] at hw_mem
          have hm : ev.length - 1 < ev.length :=
            Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hev_len2) Nat.zero_lt_one
          have heq_idx := (hev_nd.getElem_inj_iff (hi := hk₀_lt) (hj := hm)).mp
            (hk₀_eq.trans (hw_mem.trans (hev_last hm).symm))
          omega
        let j₁ : Fin (ev.length - 1) := ⟨k₀ - 1, by omega⟩
        let j₂ : Fin (ev.length - 1) := ⟨k₀, hk_int⟩
        have hj₁₂ : j₁ ≠ j₂ := by intro h; have := congrArg Fin.val h; dsimp [j₁, j₂] at this; omega
        have hPerm_j : List.Perm
            ((List.finRange (ev.length - 1)).filter
              (fun j => decide (f ⊆ zhTetFinset (tet22 j)))) [j₁, j₂] := by
          have hnd2 : ([j₁, j₂] : List (Fin (ev.length - 1))).Nodup := by simp [hj₁₂]
          rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) hnd2]
          intro j
          simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_cons,
            List.not_mem_nil, or_false, decide_eq_true_iff, htet22_iff]
          constructor
          · rintro (hj1 | hj0)
            · exact Or.inl (Fin.ext (by dsimp [j₁]; omega))
            · exact Or.inr (Fin.ext hj0)
          · rintro (rfl | rfl)
            · exact Or.inl (by dsimp [j₁]; omega)
            · exact Or.inr rfl
        let t_A := tet22 j₁
        let t_B := tet22 j₂
        have hk_prev : k₀ - 1 < ev.length := by omega
        have hk_next : k₀ + 1 < ev.length := by omega
        let d₁ := inNpos (ev[k₀ - 1]'hk_prev)
        let d₂ := inNpos (ev[k₀ + 1]'hk_next)
        have ht_A_eq : t_A = kstOrientFix (inGuard e_a, inGuard e_b, inNpos w, d₁) effPar₀ := by
          dsimp only [t_A, tet22, d₁]
          have h_idx1 : ev[j₁.val + 1]'(Nat.add_lt_of_lt_sub j₁.isLt) = w := by
            rw [← hk₀_eq]; exact hGetEq ev _ hk₀_lt (by dsimp [j₁]; omega)
          have h_idx0 : ev[j₁.val]'(Nat.lt_of_lt_of_le j₁.isLt (Nat.sub_le _ _)) = ev[k₀ - 1]'hk_prev :=
            hGetEq ev _ hk_prev rfl
          rw [h_idx1, h_idx0]
        have ht_B_eq : t_B = kstOrientFix (inGuard e_a, inGuard e_b, d₂, inNpos w) effPar₀ := by
          dsimp only [t_B, tet22, d₂]
          have h_idx1 : ev[j₂.val + 1]'(Nat.add_lt_of_lt_sub j₂.isLt) = ev[k₀ + 1]'hk_next :=
            hGetEq ev _ hk_next rfl
          have h_idx0 : ev[j₂.val]'(Nat.lt_of_lt_of_le j₂.isLt (Nat.sub_le _ _)) = w := hk₀_eq
          rw [h_idx1, h_idx0]
        have hd₁_nf : d₁ ∉ f := by
          rw [hf_eq]
          simp only [d₁, Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨(hDisjGN e_a _).symm, (hDisjGN e_b _).symm, fun h => ?_⟩
          have hinj := (hev_nd.getElem_inj_iff (hi := hk_prev) (hj := hk₀_lt)).mp
            ((hInjN h).trans hk₀_eq.symm)
          omega
        have hd₂_nf : d₂ ∉ f := by
          rw [hf_eq]
          simp only [d₂, Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨(hDisjGN e_a _).symm, (hDisjGN e_b _).symm, fun h => ?_⟩
          have hinj := (hev_nd.getElem_inj_iff (hi := hk_next) (hj := hk₀_lt)).mp
            ((hInjN h).trans hk₀_eq.symm)
          omega
        have hd₁₂ : d₁ ≠ d₂ := by
          intro h
          have hinj := (hev_nd.getElem_inj_iff (hi := hk_prev) (hj := hk_next)).mp (hInjN h)
          omega
        have htA_fin : zhTetFinset t_A = insert d₁ f := by
          rw [ht_A_eq, hOrientFix_finset, hf_eq]; exact hTetFinset_ins3 _ _ _ _
        have htB_fin : zhTetFinset t_B = insert d₂ f := by
          rw [ht_B_eq, hOrientFix_finset, hf_eq]; exact hTetFinset_ins2 _ _ _ _
        have hPerm21 : List.Perm (L_21.filter (fun t => decide (f ⊆ zhTetFinset t))) [t_A, t_B] := by
          rw [hL21_eq_tp0]
          dsimp only [secBlock21]
          rw [heffPar₀, List.filter_append, hhead_nil, List.nil_append]
          change List.Perm (((List.finRange (ev.length - 1)).map tet22).filter
            (fun t => decide (f ⊆ zhTetFinset t))) [tet22 j₁, tet22 j₂]
          rw [List.filter_map]
          exact hPerm_j.map tet22
        refine ⟨t_A, t_B, d₁, d₂, hd₁_nf, hd₂_nf, hd₁₂, htA_fin, htB_fin, hPerm21, ?_⟩
        rw [ht_A_eq, ht_B_eq]
        have hSA := hOri_slot4 (inGuard e_a) (inGuard e_b) (inNpos w) d₁ effPar₀
        have hSB := hOri_slot3 (inGuard e_a) (inGuard e_b) d₂ (inNpos w) effPar₀
        cases effPar₀
        · simp only [Bool.false_eq_true, ↓reduceIte] at hSA hSB
          exact Or.inl ⟨hSA, hSB⟩
        · simp only [↓reduceIte] at hSA hSB
          exact Or.inr ⟨hSA, hSB⟩
      · 
        have hk₀_last : k₀ = ev.length - 1 := by omega
        have hm : ev.length - 1 < ev.length := by omega
        have hw_e2 : w = u_of (r_of e₂) := by
          rw [← hk₀_eq]
          exact (hGetEq ev hk₀_lt hm hk₀_last).trans (hev_last hm)
        let d₁ := inGuard e₂
        let t_A := kstOrientFix (inGuard e_a, inGuard e_b, d₁, inNpos (u_of (r_of e₂))) effPar₀
        have ht_A_eq : t_A = kstOrientFix (inGuard e_a, inGuard e_b, d₁, inNpos w) effPar₀ := by
          dsimp only [t_A]; rw [← hw_e2]
        have he2_ne_a : e₂ ≠ e_a := (ne_of_lt (lt_trans hlt he12)).symm
        have he2_ne_b : e₂ ≠ e_b := (ne_of_lt he12).symm
        have hd₁_nf : d₁ ∉ f := by
          rw [hf_eq]; simp [d₁, hInjG.eq_iff, he2_ne_a, he2_ne_b, hDisjGN]
        have htA_fin : zhTetFinset t_A = insert d₁ f := by
          rw [ht_A_eq, hOrientFix_finset, hf_eq]; exact hTetFinset_ins2 _ _ _ _
        have hhead_eq : [t_A].filter (fun t => decide (f ⊆ zhTetFinset t)) = [t_A] := by
          have hsub_A : f ⊆ zhTetFinset t_A := by rw [htA_fin]; exact Finset.subset_insert _ _
          simp [decide_eq_true hsub_A]
        let j_star : Fin (ev.length - 1) := ⟨ev.length - 2, by omega⟩
        have hPerm_j : List.Perm
            ((List.finRange (ev.length - 1)).filter
              (fun j => decide (f ⊆ zhTetFinset (tet22 j)))) [j_star] := by
          rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (List.nodup_singleton _)]
          intro j
          simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_singleton,
            decide_eq_true_iff, htet22_iff]
          constructor
          · intro hor
            have hj_lt := j.isLt
            rcases hor with hj1 | hj0
            · exact Fin.ext (by dsimp [j_star]; omega)
            · omega
          · rintro rfl
            exact Or.inl (by dsimp [j_star]; omega)
        let t_B := tet22 j_star
        have hm2 : ev.length - 2 < ev.length := by omega
        let d₂ := inNpos (ev[ev.length - 2]'hm2)
        have ht_B_eq : t_B = kstOrientFix (inGuard e_a, inGuard e_b, inNpos w, d₂) effPar₀ := by
          dsimp only [t_B, tet22, d₂]
          have h_idx1 : ev[j_star.val + 1]'(Nat.add_lt_of_lt_sub j_star.isLt) = w := by
            rw [← hk₀_eq]; exact hGetEq ev _ hk₀_lt (by dsimp [j_star]; omega)
          have h_idx0 : ev[j_star.val]'(Nat.lt_of_lt_of_le j_star.isLt (Nat.sub_le _ _)) =
              ev[ev.length - 2]'hm2 := hGetEq ev _ hm2 rfl
          rw [h_idx1, h_idx0]
        have hd₂_nf : d₂ ∉ f := by
          rw [hf_eq]
          simp only [d₂, Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨(hDisjGN e_a _).symm, (hDisjGN e_b _).symm, fun h => ?_⟩
          have hinj := (hev_nd.getElem_inj_iff (hi := hm2) (hj := hk₀_lt)).mp
            ((hInjN h).trans hk₀_eq.symm)
          omega
        have hd₁₂ : d₁ ≠ d₂ := hDisjGN e₂ _
        have htB_fin : zhTetFinset t_B = insert d₂ f := by
          rw [ht_B_eq, hOrientFix_finset, hf_eq]; exact hTetFinset_ins3 _ _ _ _
        have hPerm21 : List.Perm (L_21.filter (fun t => decide (f ⊆ zhTetFinset t))) [t_A, t_B] := by
          rw [hL21_eq_tp0]
          dsimp only [secBlock21]
          rw [heffPar₀, List.filter_append]
          change List.Perm ([t_A].filter _ ++
            (((List.finRange (ev.length - 1)).map tet22).filter _)) [t_A, tet22 j_star]
          rw [hhead_eq, List.filter_map]
          exact (List.Perm.refl [t_A]).append (hPerm_j.map tet22)
        refine ⟨t_A, t_B, d₁, d₂, hd₁_nf, hd₂_nf, hd₁₂, htA_fin, htB_fin, hPerm21, ?_⟩
        rw [ht_A_eq, ht_B_eq]
        have hSA := hOri_slot3 (inGuard e_a) (inGuard e_b) d₁ (inNpos w) effPar₀
        have hSB := hOri_slot4 (inGuard e_a) (inGuard e_b) (inNpos w) d₂ effPar₀
        cases effPar₀
        · simp only [Bool.false_eq_true, ↓reduceIte] at hSA hSB
          exact Or.inr ⟨hSA, hSB⟩
        · simp only [↓reduceIte] at hSA hSB
          exact Or.inl ⟨hSA, hSB⟩

  
  
  
  intro _hFC1_raw _hFC1_pos _hInj_pos hSubdiv hCol hChainRev T_G
  obtain ⟨r_of, hInj_r, hAnchor_r, hSec_raw, _⟩ := hCol.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨u_of, hu_of_spec⟩ := Classical.axiomOfChoice hSubdiv.1
  have hu_of_eq : ∀ r : Fin N_raw.n, π_pos (Pi.single (u_of r) 1) = Pi.single r 1 :=
    fun r => (hu_of_spec r).1
  have hu_of_uniq : ∀ (r : Fin N_raw.n) (u : Fin N_pos.n),
      π_pos (Pi.single u 1) = Pi.single r 1 → u = u_of r :=
    fun r u hu => (hu_of_spec r).2 u hu
  have hInj_u : Function.Injective u_of := by
    intro r₁ r₂ hEq
    by_contra hne
    have hsingle : (Pi.single r₁ (1 : ℝ) : Fin N_raw.n → ℝ) = Pi.single r₂ 1 := by
      rw [← hu_of_eq r₁, hEq, hu_of_eq r₂]
    have hval := congrFun hsingle r₁
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval
  have hAnchor_u : ∀ r : Fin N_raw.n,
      pfgsAnchorVert π_pos (Pi.single r (1 : ℝ)) = some (u_of r) := by
    intro r
    unfold pfgsAnchorVert
    let p : Fin N_pos.n → Bool :=
      fun x => @decide (π_pos (Pi.single x 1) = Pi.single r 1) (Classical.propDecidable _)
    have hp_u : p (u_of r) = true :=
      @decide_eq_true _ (Classical.propDecidable _) (hu_of_eq r)
    have hisSome : ((List.finRange N_pos.n).find? p).isSome = true :=
      List.find?_isSome.mpr ⟨u_of r, List.mem_finRange (u_of r), hp_u⟩
    cases hF : (List.finRange N_pos.n).find? p with
    | none => rw [hF] at hisSome; simp at hisSome
    | some x =>
      have hpx : p x = true := List.find?_some hF
      have hx_eq : π_pos (Pi.single x 1) = Pi.single r 1 :=
        @of_decide_eq_true _ (Classical.propDecidable _) hpx
      rw [hu_of_uniq r x hx_eq]

  have hChain_carr : ∀ (p q : Fin N_raw.n) (u : Fin N_pos.n),
      u ∈ pfgsEdgeChain N_raw N_pos π_pos p q →
      π_pos (Pi.single u 1) ∈ zhSimplexCarrier N_raw.n {p, q} := by
    intro p q u hu
    unfold pfgsEdgeChain at hu
    rw [List.mem_mergeSort, List.mem_filter] at hu
    exact (@of_decide_eq_true _ (Classical.propDecidable _) hu.2).2
  have hCarr2_sum : ∀ {p q : Fin N_raw.n} (hpq : p ≠ q) {z : Fin N_raw.n → ℝ},
      z ∈ zhSimplexCarrier N_raw.n {p, q} → z p = 1 - z q := by
    intro p q hpq z hz
    have hsub : ∑ i ∈ ({p, q} : Finset (Fin N_raw.n)), z i = ∑ i : Fin N_raw.n, z i :=
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hz.2.2 i hi)
    rw [Finset.sum_pair hpq, hz.2.1] at hsub
    linarith

  have hEvProps : ∀ tp ∈ secTris,
      let r₁ := r_of tp.1.2.1
      let r₂ := r_of tp.1.2.2
      let ev := pfgsEdgeChain N_raw N_pos π_pos r₁ r₂
      2 ≤ ev.length ∧
      ev.Nodup ∧
      (∀ h0 : 0 < ev.length, ev[0]'h0 = u_of r₁) ∧
      (∀ hm : ev.length - 1 < ev.length, ev[ev.length - 1]'hm = u_of r₂) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < ev.length,
        (π_pos (Pi.single (ev[k]'(Nat.lt_of_succ_lt hk)) 1)) r₂ <
          (π_pos (Pi.single (ev[k + 1]'hk) 1)) r₂) ∧
      (∀ u ∈ ev, π_pos (Pi.single u 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂}) := by
    intro tp htp
    dsimp only
    let r₀ := r_of tp.1.1
    let r₁ := r_of tp.1.2.1
    let r₂ := r_of tp.1.2.2
    have hord := hCol.2.2.2.1 tp htp
    have hr12 : r₁ ≠ r₂ := fun heq => ne_of_lt hord.2 (hInj_r heq)
    obtain ⟨hBdry, _, t_r, ht_r, hOri_r⟩ := hSec_raw tp htp
    cases heff : (if isInner then tp.2 else !tp.2)
    · simp only [heff, Bool.false_eq_true, ↓reduceIte] at hOri_r
      obtain ⟨h2, hnd, h0_eq, hm_eq, hmono, _⟩ := hSubdiv.2.2.2.2 r₀ r₁ r₂ t_r hBdry ht_r hOri_r
      exact ⟨h2, hnd, fun h0 => hu_of_uniq r₁ _ (h0_eq h0),
        fun hm => hu_of_uniq r₂ _ (hm_eq hm), hmono, fun u hu => hChain_carr r₁ r₂ u hu⟩
    · simp only [heff, ↓reduceIte] at hOri_r
      have hBdry' : N_raw.isBdryFace ({r₀, r₂, r₁} : Finset (Fin N_raw.n)) := by
        rwa [hTriSet_acb r₀ r₁ r₂]
      set ev := pfgsEdgeChain N_raw N_pos π_pos r₁ r₂
      set ev_rev := pfgsEdgeChain N_raw N_pos π_pos r₂ r₁
      obtain ⟨h2_rev, hnd_rev, h0_rev, hm_rev, hmono_rev, _⟩ :=
        hSubdiv.2.2.2.2 r₀ r₂ r₁ t_r hBdry' ht_r hOri_r
      have h2_rev' : 2 ≤ ev_rev.length := h2_rev
      have hev_rev : ev = ev_rev.reverse := hChainRev r₁ r₂ hr12
      have hlen_eq : ev.length = ev_rev.length := by rw [hev_rev, List.length_reverse]
      refine ⟨by omega, ?_, ?_, ?_, ?_, fun u hu => hChain_carr r₁ r₂ u hu⟩
      · rw [hev_rev, List.nodup_reverse]; exact hnd_rev
      · intro h0
        have hm' : ev_rev.length - 1 < ev_rev.length := by omega
        rw [hRevGet ev ev_rev hev_rev h0 hm' (by omega)]
        exact hu_of_uniq r₁ _ (hm_rev hm')
      · intro hm
        have h0' : 0 < ev_rev.length := by omega
        rw [hRevGet ev ev_rev hev_rev hm h0' (by omega)]
        exact hu_of_uniq r₂ _ (h0_rev h0')
      · intro k hk
        let j : ℕ := ev_rev.length - 2 - k
        have hj1 : j + 1 < ev_rev.length := by omega
        have hj0 : j < ev_rev.length := Nat.lt_of_succ_lt hj1
        have hk0 : k < ev.length := Nat.lt_of_succ_lt hk
        have hget_k1 : ev[k + 1]'hk = ev_rev[j]'hj0 :=
          hRevGet ev ev_rev hev_rev hk hj0 (by omega)
        have hget_k : ev[k]'hk0 = ev_rev[j + 1]'hj1 :=
          hRevGet ev ev_rev hev_rev hk0 hj1 (by omega)
        have hlt_r1 := hmono_rev j hj1
        rw [← hget_k1, ← hget_k] at hlt_r1
        have hc_k : π_pos (Pi.single (ev[k]'hk0) 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂} :=
          hChain_carr r₁ r₂ _ (List.getElem_mem hk0)
        have hc_k1 : π_pos (Pi.single (ev[k + 1]'hk) 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂} :=
          hChain_carr r₁ r₂ _ (List.getElem_mem hk)
        rw [hCarr2_sum hr12 hc_k1, hCarr2_sum hr12 hc_k] at hlt_r1
        linarith

  have hTets22_eq : ∀ (g₀ g₁ : Fin N_tot) (effPar : Bool) (ev : List (Fin N_pos.n)),
      (List.range (ev.length - 1)).filterMap (fun k =>
        if hk : k + 1 < ev.length then
          some (kstOrientFix (g₀, g₁, inNpos (ev[k + 1]'hk),
            inNpos (ev[k]'(Nat.lt_of_succ_lt hk))) effPar)
        else none) =
      (List.finRange (ev.length - 1)).map (fun j =>
        kstOrientFix (g₀, g₁,
          inNpos (ev[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)),
          inNpos (ev[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))) effPar) := by
    intro g₀ g₁ effPar ev
    rw [← List.map_coe_finRange_eq_range, List.filterMap_map]
    have hfn : ((fun k : ℕ =>
        if hk : k + 1 < ev.length then
          some (kstOrientFix (g₀, g₁, inNpos (ev[k + 1]'hk),
            inNpos (ev[k]'(Nat.lt_of_succ_lt hk))) effPar)
        else none) ∘ fun x : Fin (ev.length - 1) => (x : ℕ)) =
      (some ∘ fun j : Fin (ev.length - 1) =>
        kstOrientFix (g₀, g₁,
          inNpos (ev[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)),
          inNpos (ev[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))) effPar) := by
      funext j
      dsimp only [Function.comp_apply]
      rw [dif_pos (Nat.add_lt_of_lt_sub j.isLt)]
    rw [hfn, ← List.filterMap_map, List.filterMap_some]

  let secBlock21 := fun tp : (Fin E × Fin E × Fin E) × Bool =>
    let effPar := if isInner then tp.2 else !tp.2
    let g₀ := inGuard tp.1.1
    let g₁ := inGuard tp.1.2.1
    let g₂ := inGuard tp.1.2.2
    let ev := pfgsEdgeChain N_raw N_pos π_pos (r_of tp.1.2.1) (r_of tp.1.2.2)
    [kstOrientFix (g₀, g₁, g₂, inNpos (u_of (r_of tp.1.2.2))) effPar] ++
    (List.finRange (ev.length - 1)).map (fun j =>
      kstOrientFix (g₀, g₁,
        inNpos (ev[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)),
        inNpos (ev[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))) effPar)
  let L_21 := secTris.flatMap secBlock21

  intro f e_a e_b w hlt hf_eq ⟨t₀, ht₀_TG, hf_t₀⟩
  have hFiltEq : T_G.filter (fun t => decide (f ⊆ zhTetFinset t)) =
      L_21.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
    dsimp only [T_G, pfgsCollarTets, L_21]
    refine hFlatMap_filter_congr _ _ _ secTris ?_
    rintro ⟨⟨e₀, e₁, e₂⟩, posPar⟩ _
    dsimp only [secBlock21]
    rw [(hAnchor_r e₀).1, (hAnchor_r e₁).1, (hAnchor_r e₂).1]
    dsimp only
    rw [hAnchor_u (r_of e₂)]
    dsimp only
    rw [hTets22_eq, List.filter_append]
    have hNil13 :
        (((pfgsOrientedBdryFaces N_pos).filter (fun f' =>
          @decide (π_pos (Pi.single f'.1 1) ∈ zhSimplexCarrier N_raw.n {r_of e₀, r_of e₁, r_of e₂} ∧
                   π_pos (Pi.single f'.2.1 1) ∈ zhSimplexCarrier N_raw.n {r_of e₀, r_of e₁, r_of e₂} ∧
                   π_pos (Pi.single f'.2.2 1) ∈ zhSimplexCarrier N_raw.n {r_of e₀, r_of e₁, r_of e₂})
            (Classical.propDecidable _))).map
          (fun f' => (inGuard e₀, inNpos f'.1, inNpos f'.2.2, inNpos f'.2.1))).filter
          (fun t => decide (f ⊆ zhTetFinset t)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro t ht hdec
      rcases List.mem_map.mp ht with ⟨f', _, rfl⟩
      have hsub := of_decide_eq_true hdec
      have ha : inGuard e_a ∈ zhTetFinset (inGuard e₀, inNpos f'.1, inNpos f'.2.2, inNpos f'.2.1) :=
        hsub (by rw [hf_eq]; simp)
      have hb : inGuard e_b ∈ zhTetFinset (inGuard e₀, inNpos f'.1, inNpos f'.2.2, inNpos f'.2.1) :=
        hsub (by rw [hf_eq]; simp)
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton,
        hCol.2.2.1 e_a, hCol.2.2.1 e_b, or_false] at ha hb
      exact ne_of_lt hlt ((hCol.1 ha).trans (hCol.1 hb).symm)
    rw [hNil13, List.append_nil]

  have ht₀_L21 : ∃ t₀ ∈ L_21, f ⊆ zhTetFinset t₀ := by
    have hm : t₀ ∈ L_21.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
      rw [← hFiltEq]
      exact List.mem_filter.mpr ⟨ht₀_TG, decide_eq_true hf_t₀⟩
    exact ⟨t₀, (List.mem_filter.mp hm).1, hf_t₀⟩

  obtain ⟨t_A, t_B, d₁, d₂, hd₁, hd₂, hd₁₂, ht_A, ht_B, hPerm21, hOpp⟩ :=
    hPairWitnessBothRegimes r_of u_of (pfgsEdgeChain N_raw N_pos π_pos)
      hCol.1 hCol.2.1 hCol.2.2.1 hCol.2.2.2.1 hCol.2.2.2.2.1
      hCol.2.2.2.2.2.2.1 hCol.2.2.2.2.2.2.2.1
      hInj_r hInj_u hu_of_eq hEvProps f e_a e_b w hlt hf_eq ht₀_L21
  have hPermTG : List.Perm (T_G.filter (fun t => decide (f ⊆ zhTetFinset t))) [t_A, t_B] := by
    rw [hFiltEq]; exact hPerm21
  have hga_ne_gb : inGuard e_a ≠ inGuard e_b := fun h => ne_of_lt hlt (hCol.1 h)
  subst hf_eq
  exact hPairEngine T_G (inGuard e_a) (inGuard e_b) (inNpos w) d₁ d₂ t_A t_B
    hga_ne_gb (hCol.2.2.1 e_a w) (hCol.2.2.1 e_b w) hd₁ hd₂ hd₁₂ ht_A ht_B hPermTG hOpp


theorem pecs_collar_mixed12_faces_mult_and_orient : ∀ {N_tot E : ℕ}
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
    ((pfgsOrientedBdryFaces N_pos).map pbtcTriFinset).Nodup →
    (∀ x y : Fin N_pos.n, x ≠ y →
      (∃ f_N : Finset (Fin N_pos.n), N_pos.isBdryFace f_N ∧ x ∈ f_N ∧ y ∈ f_N) →
      (∃! f₁ : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n,
        f₁ ∈ pfgsOrientedBdryFaces N_pos ∧ pbtcTriHasDirEdge f₁ x y = true) ∧
      (∃! f₂ : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n,
        f₂ ∈ pfgsOrientedBdryFaces N_pos ∧ pbtcTriHasDirEdge f₂ y x = true)) →
    (∀ r₁ r₂ : Fin N_raw.n, r₁ ≠ r₂ →
      pfgsEdgeChain N_raw N_pos π_pos r₁ r₂ =
        (pfgsEdgeChain N_raw N_pos π_pos r₂ r₁).reverse) →
    let T_G := @pfgsCollarTets N_tot E K_f N_raw N_pos u_f c_b π_raw π_pos
      cutList hLen secTris inGuard inNpos isInner
    ∀ (f : Finset (Fin N_tot)) (e_a : Fin E) (x y : Fin N_pos.n),
      x ≠ y →
      f = ({inGuard e_a, inNpos x, inNpos y} : Finset (Fin N_tot)) →
      (∃ t₀ ∈ T_G, f ⊆ zhTetFinset t₀) →
      (T_G.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 ∧
      (∀ t₁ ∈ T_G, ∀ t₂ ∈ T_G, t₁ ≠ t₂ →
        f ⊆ zhTetFinset t₁ → f ⊆ zhTetFinset t₂ →
        ∀ a b c : Fin N_tot,
          ¬ (zhTetHasOrientedFace t₁ a b c = true ∧
             zhTetHasOrientedFace t₂ a b c = true)) :=
by
  
  
  
  have hFilterLen1 : ∀ {α₀ : Type} {L : List α₀} {P : α₀ → Bool} {a : α₀},
      L.Nodup → a ∈ L → P a = true → (∀ z ∈ L, P z = true → z = a) →
      L.filter P = [a] := by
    intro α₀ L P a hNd ha hPa hOnly
    induction L with
    | nil => cases ha
    | cons hd tl ih =>
      rcases List.nodup_cons.mp hNd with ⟨hhd_not, htl_nd⟩
      by_cases hEq : hd = a
      · subst hEq
        rw [List.filter_cons_of_pos hPa]
        congr 1
        rw [List.filter_eq_nil_iff]
        intro z hz hPz
        have hza : z = hd := hOnly z (List.mem_cons_of_mem _ hz) hPz
        exact hhd_not (hza ▸ hz)
      · have ha_tl : a ∈ tl := by
          rcases List.mem_cons.mp ha with rfl | hmem
          · exact absurd rfl hEq
          · exact hmem
        have hPhd : ¬ P hd = true := fun hP => hEq (hOnly hd List.mem_cons_self hP)
        rw [List.filter_cons_of_neg hPhd]
        exact ih htl_nd ha_tl (fun z hz hPz => hOnly z (List.mem_cons_of_mem _ hz) hPz)

  have hFilterPair : ∀ {α₀ : Type} {L : List α₀} {P : α₀ → Bool} {a b : α₀},
      L.Nodup → a ∈ L → b ∈ L → a ≠ b → P a = true → P b = true →
      (∀ z ∈ L, P z = true → z = a ∨ z = b) →
      L.filter P = [a, b] ∨ L.filter P = [b, a] := by
    intro α₀ L P a b hNd ha hb hab hPa hPb hOnly
    induction L with
    | nil => cases ha
    | cons hd tl ih =>
      rcases List.nodup_cons.mp hNd with ⟨hhd_not, htl_nd⟩
      by_cases hEqa : hd = a
      · subst hEqa
        left
        rw [List.filter_cons_of_pos hPa]
        congr 1
        have hb_tl : b ∈ tl := by
          rcases List.mem_cons.mp hb with rfl | hmem
          · exact absurd rfl hab
          · exact hmem
        refine hFilterLen1 htl_nd hb_tl hPb (fun z hz hPz => ?_)
        rcases hOnly z (List.mem_cons_of_mem _ hz) hPz with rfl | rfl
        · exact absurd hz hhd_not
        · rfl
      · by_cases hEqb : hd = b
        · subst hEqb
          right
          rw [List.filter_cons_of_pos hPb]
          congr 1
          have ha_tl : a ∈ tl := by
            rcases List.mem_cons.mp ha with rfl | hmem
            · exact absurd rfl hab.symm
            · exact hmem
          refine hFilterLen1 htl_nd ha_tl hPa (fun z hz hPz => ?_)
          rcases hOnly z (List.mem_cons_of_mem _ hz) hPz with rfl | rfl
          · rfl
          · exact absurd hz hhd_not
        · have ha_tl : a ∈ tl := by
            rcases List.mem_cons.mp ha with rfl | hmem
            · exact absurd rfl hEqa
            · exact hmem
          have hb_tl : b ∈ tl := by
            rcases List.mem_cons.mp hb with rfl | hmem
            · exact absurd rfl hEqb
            · exact hmem
          have hPhd : ¬ P hd = true := by
            intro hP
            rcases hOnly hd List.mem_cons_self hP with rfl | rfl
            · exact hEqa rfl
            · exact hEqb rfl
          rw [List.filter_cons_of_neg hPhd]
          exact ih htl_nd ha_tl hb_tl (fun z hz hPz => hOnly z (List.mem_cons_of_mem _ hz) hPz)

  have hFlatMapFilter : ∀ {α₀ β₀ : Type} (S : List α₀) (Q : α₀ → Bool) (F : α₀ → List β₀),
      (∀ s ∈ S, Q s = false → F s = []) →
      S.flatMap F = (S.filter Q).flatMap F := by
    intro α₀ β₀ S Q F hZero
    induction S with
    | nil => rfl
    | cons hd tl ih =>
      cases hQ : Q hd
      · have hPhd : ¬ Q hd = true := by rw [hQ]; decide
        rw [List.flatMap_cons, List.filter_cons_of_neg hPhd,
          hZero hd List.mem_cons_self hQ, List.nil_append]
        exact ih (fun s hs => hZero s (List.mem_cons_of_mem _ hs))
      · rw [List.flatMap_cons, List.filter_cons_of_pos hQ, List.flatMap_cons]
        congr 1
        exact ih (fun s hs => hZero s (List.mem_cons_of_mem _ hs))

  have hFlatMapSingle : ∀ {α₀ β₀ : Type} [DecidableEq α₀]
      (S : List α₀) (s₀ : α₀) (F : α₀ → List β₀),
      S.Nodup → s₀ ∈ S → (∀ s ∈ S, s ≠ s₀ → F s = []) →
      S.flatMap F = F s₀ := by
    intro α₀ β₀ _ S s₀ F hNd hs₀ hZero
    rw [hFlatMapFilter S (fun s => decide (s = s₀)) F
      (fun s hs hdec => hZero s hs (of_decide_eq_false hdec))]
    rw [hFilterLen1 hNd hs₀ (decide_eq_true rfl)
      (fun s _ hdec => of_decide_eq_true hdec)]
    simp

  have hCard3_le2_false : ∀ {n₀ : ℕ} {a b : Fin n₀} {S : Finset (Fin n₀)},
      S.card = 3 → S ⊆ {a, b} → False := by
    intro n₀ a b S h3 hsub
    have hle : S.card ≤ 2 :=
      le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
    omega

  have hCard3_distinct : ∀ {n₀ : ℕ} {a b c : Fin n₀},
      ({a, b, c} : Finset (Fin n₀)).card = 3 →
      a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    intro n₀ a b c h3
    refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq
    · exact hCard3_le2_false h3 (by intro z hz; simp at hz ⊢; exact hz)
    · exact hCard3_le2_false (a := a) (b := b) h3 (by intro z hz; simp at hz ⊢; tauto)
    · exact hCard3_le2_false (a := a) (b := b) h3 (by intro z hz; simp at hz ⊢; exact hz)

  have hDistinct_card3 : ∀ {n₀ : ℕ} {a b c : Fin n₀},
      a ≠ b → a ≠ c → b ≠ c → ({a, b, c} : Finset (Fin n₀)).card = 3 := by
    intro n₀ a b c hab hac hbc
    have ha : a ∉ ({b, c} : Finset (Fin n₀)) := by simp [hab, hac]
    have hb : b ∉ ({c} : Finset (Fin n₀)) := by simp [hbc]
    rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb, Finset.card_singleton]

  have hCard4_distinct : ∀ {n₀ : ℕ} (t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀),
      (zhTetFinset t).card = 4 →
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    rintro n₀ ⟨v₀, v₁, v₂, v₃⟩ h4
    have hle3 : ∀ (p q r : Fin n₀), ({p, q, r} : Finset (Fin n₀)).card ≤ 3 := fun p q r =>
      le_trans (Finset.card_insert_le _ _)
        (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
    dsimp only [zhTetFinset] at h4 ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq
    · have hEq : ({v₀, v₀, v₂, v₃} : Finset (Fin n₀)) = {v₀, v₂, v₃} := by ext z; simp
      rw [hEq] at h4; have := hle3 v₀ v₂ v₃; omega
    · have hEq : ({v₀, v₁, v₀, v₃} : Finset (Fin n₀)) = {v₀, v₁, v₃} := by ext z; simp; tauto
      rw [hEq] at h4; have := hle3 v₀ v₁ v₃; omega
    · have hEq : ({v₀, v₁, v₂, v₀} : Finset (Fin n₀)) = {v₀, v₁, v₂} := by ext z; simp; tauto
      rw [hEq] at h4; have := hle3 v₀ v₁ v₂; omega
    · have hEq : ({v₀, v₁, v₁, v₃} : Finset (Fin n₀)) = {v₀, v₁, v₃} := by ext z; simp
      rw [hEq] at h4; have := hle3 v₀ v₁ v₃; omega
    · have hEq : ({v₀, v₁, v₂, v₁} : Finset (Fin n₀)) = {v₀, v₁, v₂} := by ext z; simp; tauto
      rw [hEq] at h4; have := hle3 v₀ v₁ v₂; omega
    · have hEq : ({v₀, v₁, v₂, v₂} : Finset (Fin n₀)) = {v₀, v₁, v₂} := by ext z; simp
      rw [hEq] at h4; have := hle3 v₀ v₁ v₂; omega

  have hTriSub_iff_dir : ∀ {n₀ : ℕ} (f' : Fin n₀ × Fin n₀ × Fin n₀) {u v : Fin n₀},
      u ≠ v →
      (({u, v} : Finset (Fin n₀)) ⊆ pbtcTriFinset f' ↔
        (pbtcTriHasDirEdge f' u v = true ∨ pbtcTriHasDirEdge f' v u = true)) := by
    rintro n₀ ⟨a, b, c⟩ u v huv
    simp only [pbtcTriHasDirEdge, decide_eq_true_eq]
    constructor
    · intro hsub
      have hu : u = a ∨ u = b ∨ u = c := by
        simpa [pbtcTriFinset] using hsub (Finset.mem_insert_self u {v})
      have hv : v = a ∨ v = b ∨ v = c := by
        simpa [pbtcTriFinset] using hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> tauto
    · intro hdir z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases hz with rfl | rfl <;> rcases hdir with h1 | h2 <;> tauto

  have hTriNoBothDir : ∀ {n₀ : ℕ} (f' : Fin n₀ × Fin n₀ × Fin n₀) {u v : Fin n₀},
      (pbtcTriFinset f').card = 3 →
      ¬ (pbtcTriHasDirEdge f' u v = true ∧ pbtcTriHasDirEdge f' v u = true) := by
    rintro n₀ ⟨a, b, c⟩ u v h3 ⟨h1, h2⟩
    obtain ⟨hab, hac, hbc⟩ := hCard3_distinct h3
    simp only [pbtcTriHasDirEdge, decide_eq_true_eq] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> tauto

  have hTriThirdVert : ∀ {n₀ : ℕ} (f' : Fin n₀ × Fin n₀ × Fin n₀) {u v : Fin n₀},
      u ≠ v →
      ({u, v} : Finset (Fin n₀)) ⊆ pbtcTriFinset f' →
      (pbtcTriFinset f').card = 3 →
      ∃ z : Fin n₀, z ∉ ({u, v} : Finset (Fin n₀)) ∧ pbtcTriFinset f' = insert z {u, v} := by
    rintro n₀ ⟨a, b, c⟩ u v huv hsub h3
    have hex : ∃ z ∈ pbtcTriFinset (a, b, c), z ∉ ({u, v} : Finset (Fin n₀)) := by
      by_contra hAll
      exact hCard3_le2_false h3 (fun z hz => by_contra fun hnot => hAll ⟨z, hz, hnot⟩)
    obtain ⟨z, hz_in, hz_not⟩ := hex
    refine ⟨z, hz_not, (Finset.eq_of_subset_of_card_le (Finset.insert_subset hz_in hsub) ?_).symm⟩
    rw [h3, Finset.card_insert_of_notMem hz_not, Finset.card_pair huv]

  have hEven3_set : ∀ {n₀ : ℕ} {p q r a b c : Fin n₀},
      zhEvenCycle3 p q r a b c = true →
      ({a, b, c} : Finset (Fin n₀)) = {p, q, r} := by
    intro n₀ p q r a b c h
    unfold zhEvenCycle3 at h
    rw [decide_eq_true_iff] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (ext m; simp; try tauto)

  have hEven3_symm_trans : ∀ {n₀ : ℕ} {p q r a₁ b₁ c₁ a₂ b₂ c₂ : Fin n₀},
      zhEvenCycle3 p q r a₁ b₁ c₁ = true →
      zhEvenCycle3 p q r a₂ b₂ c₂ = true →
      zhEvenCycle3 a₁ b₁ c₁ a₂ b₂ c₂ = true := by
    intro n₀ p q r a₁ b₁ c₁ a₂ b₂ c₂ h1 h2
    unfold zhEvenCycle3 at h1 h2 ⊢
    rw [decide_eq_true_iff] at h1 h2 ⊢
    rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> tauto

  have hTetOri_rot : ∀ {n₀ : ℕ} (t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀) (a b c : Fin n₀),
      zhTetHasOrientedFace t b c a = zhTetHasOrientedFace t a b c := by
    intro n₀ t a b c
    have hsub : ∀ (x₀ y₀ z₀ : Fin n₀),
        zhEvenCycle3 x₀ y₀ z₀ b c a = zhEvenCycle3 x₀ y₀ z₀ a b c := by
      intro x₀ y₀ z₀
      apply Bool.eq_iff_iff.mpr
      simp only [zhEvenCycle3, decide_eq_true_eq]
      tauto
    simp only [zhTetHasOrientedFace, hsub]

  have hOrientFix_finset : ∀ {n₀ : ℕ} (tet : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀) (b : Bool),
      zhTetFinset (kstOrientFix tet b) = zhTetFinset tet := by
    rintro n₀ ⟨v₀, v₁, v₂, v₃⟩ b
    cases b <;> (ext z; simp [kstOrientFix, zhTetFinset]; try tauto)

  have hOrientFix_false : ∀ {n₀ : ℕ} (tet : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀) (a b c : Fin n₀),
      zhTetHasOrientedFace (kstOrientFix tet false) a b c = zhTetHasOrientedFace tet a c b := by
    rintro n₀ ⟨v₀, v₁, v₂, v₃⟩ a b c
    have hsw : ∀ (x₀ y₀ z₀ : Fin n₀),
        zhEvenCycle3 x₀ z₀ y₀ a b c = zhEvenCycle3 x₀ y₀ z₀ a c b := by
      intro x₀ y₀ z₀
      apply Bool.eq_iff_iff.mpr
      simp only [zhEvenCycle3, decide_eq_true_eq]
      tauto
    simp only [kstOrientFix, Bool.false_eq_true, ↓reduceIte, zhTetHasOrientedFace]
    rw [hsw v₁ v₂ v₃, hsw v₀ v₃ v₂, hsw v₀ v₂ v₁, hsw v₀ v₁ v₃]
    cases zhEvenCycle3 v₁ v₂ v₃ a c b <;>
      cases zhEvenCycle3 v₀ v₃ v₂ a c b <;>
      cases zhEvenCycle3 v₀ v₁ v₃ a c b <;>
      cases zhEvenCycle3 v₀ v₂ v₁ a c b <;> rfl

  have hTetSameSet_even : ∀ {n₀ : ℕ} {t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀}
      {p₁ p₂ p₃ q₁ q₂ q₃ : Fin n₀},
      (zhTetFinset t).card = 4 →
      zhTetHasOrientedFace t p₁ p₂ p₃ = true →
      zhTetHasOrientedFace t q₁ q₂ q₃ = true →
      ({p₁, p₂, p₃} : Finset (Fin n₀)) = {q₁, q₂, q₃} →
      zhEvenCycle3 p₁ p₂ p₃ q₁ q₂ q₃ = true := by
    rintro n₀ ⟨v₀, v₁, v₂, v₃⟩ p₁ p₂ p₃ q₁ q₂ q₃ h4 hp hq hSetEq
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hCard4_distinct (v₀, v₁, v₂, v₃) h4
    unfold zhTetHasOrientedFace at hp hq
    simp only [Bool.or_eq_true] at hp hq
    have hSlotDisj : ∀ {s₁ s₂ : Finset (Fin n₀)} {w : Fin n₀},
        w ∈ s₁ → w ∉ s₂ → s₁ ≠ s₂ := by
      intro s₁ s₂ w hw₁ hw₂ hEq; exact hw₂ (hEq ▸ hw₁)
    rcases hp with ((hp0 | hp1) | hp2) | hp3 <;>
      rcases hq with ((hq0 | hq1) | hq2) | hq3
    · exact hEven3_symm_trans hp0 hq0
    · exfalso
      have hEq : ({v₁, v₂, v₃} : Finset (Fin n₀)) = {v₀, v₃, v₂} := by
        rw [← hEven3_set hp0, hSetEq, hEven3_set hq1]
      exact hSlotDisj (w := v₀) (by simp) (by simp [h01, h02, h03]) hEq.symm
    · exfalso
      have hEq : ({v₁, v₂, v₃} : Finset (Fin n₀)) = {v₀, v₁, v₃} := by
        rw [← hEven3_set hp0, hSetEq, hEven3_set hq2]
      exact hSlotDisj (w := v₀) (by simp) (by simp [h01, h02, h03]) hEq.symm
    · exfalso
      have hEq : ({v₁, v₂, v₃} : Finset (Fin n₀)) = {v₀, v₂, v₁} := by
        rw [← hEven3_set hp0, hSetEq, hEven3_set hq3]
      exact hSlotDisj (w := v₀) (by simp) (by simp [h01, h02, h03]) hEq.symm
    · exfalso
      have hEq : ({v₀, v₃, v₂} : Finset (Fin n₀)) = {v₁, v₂, v₃} := by
        rw [← hEven3_set hp1, hSetEq, hEven3_set hq0]
      exact hSlotDisj (w := v₀) (by simp) (by simp [h01, h02, h03]) hEq
    · exact hEven3_symm_trans hp1 hq1
    · exfalso
      have hEq : ({v₀, v₃, v₂} : Finset (Fin n₀)) = {v₀, v₁, v₃} := by
        rw [← hEven3_set hp1, hSetEq, hEven3_set hq2]
      exact hSlotDisj (w := v₁) (by simp) (by simp [h01.symm, h13, h12]) hEq.symm
    · exfalso
      have hEq : ({v₀, v₃, v₂} : Finset (Fin n₀)) = {v₀, v₂, v₁} := by
        rw [← hEven3_set hp1, hSetEq, hEven3_set hq3]
      exact hSlotDisj (w := v₁) (by simp) (by simp [h01.symm, h13, h12]) hEq.symm
    · exfalso
      have hEq : ({v₀, v₁, v₃} : Finset (Fin n₀)) = {v₁, v₂, v₃} := by
        rw [← hEven3_set hp2, hSetEq, hEven3_set hq0]
      exact hSlotDisj (w := v₀) (by simp) (by simp [h01, h02, h03]) hEq
    · exfalso
      have hEq : ({v₀, v₁, v₃} : Finset (Fin n₀)) = {v₀, v₃, v₂} := by
        rw [← hEven3_set hp2, hSetEq, hEven3_set hq1]
      exact hSlotDisj (w := v₁) (by simp) (by simp [h01.symm, h13, h12]) hEq
    · exact hEven3_symm_trans hp2 hq2
    · exfalso
      have hEq : ({v₀, v₁, v₃} : Finset (Fin n₀)) = {v₀, v₂, v₁} := by
        rw [← hEven3_set hp2, hSetEq, hEven3_set hq3]
      exact hSlotDisj (w := v₃) (by simp) (by simp [h03.symm, h23.symm, h13.symm]) hEq
    · exfalso
      have hEq : ({v₀, v₂, v₁} : Finset (Fin n₀)) = {v₁, v₂, v₃} := by
        rw [← hEven3_set hp3, hSetEq, hEven3_set hq0]
      exact hSlotDisj (w := v₀) (by simp) (by simp [h01, h02, h03]) hEq
    · exfalso
      have hEq : ({v₀, v₂, v₁} : Finset (Fin n₀)) = {v₀, v₃, v₂} := by
        rw [← hEven3_set hp3, hSetEq, hEven3_set hq1]
      exact hSlotDisj (w := v₁) (by simp) (by simp [h01.symm, h13, h12]) hEq
    · exfalso
      have hEq : ({v₀, v₂, v₁} : Finset (Fin n₀)) = {v₀, v₁, v₃} := by
        rw [← hEven3_set hp3, hSetEq, hEven3_set hq2]
      exact hSlotDisj (w := v₃) (by simp) (by simp [h03.symm, h23.symm, h13.symm]) hEq.symm
    · exact hEven3_symm_trans hp3 hq3

  have hOri_sub_and_card3 : ∀ {n₀ : ℕ} {t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀} {a b c : Fin n₀},
      (zhTetFinset t).card = 4 →
      zhTetHasOrientedFace t a b c = true →
      ({a, b, c} : Finset (Fin n₀)).card = 3 ∧ ({a, b, c} : Finset (Fin n₀)) ⊆ zhTetFinset t := by
    rintro n₀ ⟨v₀, v₁, v₂, v₃⟩ a b c h4 hOri
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hCard4_distinct (v₀, v₁, v₂, v₃) h4
    unfold zhTetHasOrientedFace at hOri
    simp only [Bool.or_eq_true] at hOri
    rcases hOri with ((h0 | h1) | h2) | h3
    · rw [hEven3_set h0]
      exact ⟨hDistinct_card3 h12 h13 h23, by intro z hz; simp [zhTetFinset] at hz ⊢; tauto⟩
    · rw [hEven3_set h1]
      exact ⟨hDistinct_card3 h03 h02 h23.symm, by intro z hz; simp [zhTetFinset] at hz ⊢; tauto⟩
    · rw [hEven3_set h2]
      exact ⟨hDistinct_card3 h01 h03 h13, by intro z hz; simp [zhTetFinset] at hz ⊢; tauto⟩
    · rw [hEven3_set h3]
      exact ⟨hDistinct_card3 h02 h01 h12.symm, by intro z hz; simp [zhTetFinset] at hz ⊢; tauto⟩

  have hSet3_swap23 : ∀ {α₀ : Type} [DecidableEq α₀] (a b c : α₀),
      ({a, c, b} : Finset α₀) = {a, b, c} := by
    intro α₀ _ a b c; ext z; simp; tauto

  have hSet3_rot : ∀ {α₀ : Type} [DecidableEq α₀] (a b c : α₀),
      ({c, a, b} : Finset α₀) = {a, b, c} := by
    intro α₀ _ a b c; ext z; simp; tauto

  have hTet22_set_eq : ∀ {α₀ : Type} [DecidableEq α₀] (a b c d : α₀),
      ({a, b, c, d} : Finset α₀) = insert a {b, d, c} ∧
      ({a, b, c, d} : Finset α₀) = insert b {a, d, c} := by
    intro α₀ _ a b c d
    constructor <;> (ext z; simp; tauto)

  have hG13_finset_gen : ∀ {n₁ n₂ : ℕ} (g₀ : Fin n₂) (ι : Fin n₁ → Fin n₂)
      (f' : Fin n₁ × Fin n₁ × Fin n₁) (z u₀ u₁ : Fin n₁),
      pbtcTriFinset f' = insert z {u₀, u₁} →
      zhTetFinset (g₀, ι f'.1, ι f'.2.2, ι f'.2.1) =
        insert (ι z) {g₀, ι u₀, ι u₁} := by
    rintro n₁ n₂ g₀ ι ⟨a, b, c⟩ z u₀ u₁ hz_eq
    have hImg := congrArg (Finset.image ι) hz_eq
    simp only [pbtcTriFinset, Finset.image_insert, Finset.image_singleton] at hImg
    ext w
    have hw := Finset.ext_iff.mp hImg w
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    tauto

  have hTriDirFlip : ∀ {n₀ : ℕ} (a b c u v : Fin n₀) (par : Bool),
      pbtcTriHasDirEdge (if !par then (a, c, b) else (a, b, c)) u v =
      pbtcTriHasDirEdge (if par then (a, c, b) else (a, b, c)) v u := by
    intro n₀ a b c u v par
    cases par <;> (
      apply Bool.eq_iff_iff.mpr
      simp only [↓reduceIte, Bool.false_eq_true, pbtcTriHasDirEdge, decide_eq_true_eq]
      tauto)

  have hEven3_no_opp : ∀ {n₀ : ℕ} {u v w a b c : Fin n₀},
      u ≠ v → u ≠ w → v ≠ w →
      ¬ (zhEvenCycle3 u v w a b c = true ∧ zhEvenCycle3 u w v a b c = true) := by
    intro n₀ u v w a b c huv huw hvw ⟨he1, he2⟩
    unfold zhEvenCycle3 at he1 he2
    rw [decide_eq_true_iff] at he1 he2
    rcases he1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases he2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> tauto

  
  intro N_tot E K_f N_raw N_pos u_f c_b π_raw π_pos cutList hLen secTris
    inGuard inNpos isInner B_comp hFC1_raw hFC1_pos hInj_pos hSubdiv hCol
    hBdryNodup hBdryPair hChainRev
  dsimp only
  generalize hTG_def : @pfgsCollarTets N_tot E K_f N_raw N_pos u_f c_b π_raw π_pos
    cutList hLen secTris inGuard inNpos isInner = T_G
  intro f e_a x y hxy hf_eq hex_t₀
  obtain ⟨hInjG, hInjN, hDisjGN, hSecLt, hSecNodupSet, hCol_u1, hSecEdge2, hSecNoClash,
    hCol_u2, hCol_u3, hCol_u4, r_of, hr_inj, hr_anch, hr_sec, hCol_u5⟩ := hCol
  obtain ⟨hSub_u1, hSub_u2, hSub3, hSub_u4, hSub5⟩ := hSubdiv
  clear hFC1_raw hFC1_pos hCol_u1 hCol_u2 hCol_u3 hCol_u4 hCol_u5 hSub_u1 hSub_u2 hSub_u4
  have hSecNodup : secTris.Nodup := List.Nodup.of_map _ hSecNodupSet
  have hSecSetInj : ∀ tp₁ ∈ secTris, ∀ tp₂ ∈ secTris,
      ({tp₁.1.1, tp₁.1.2.1, tp₁.1.2.2} : Finset (Fin E)) =
        {tp₂.1.1, tp₂.1.2.1, tp₂.1.2.2} → tp₁ = tp₂ :=
    fun tp₁ h₁ tp₂ h₂ hEq =>
      (List.nodup_map_iff_inj_on hSecNodup).mp hSecNodupSet tp₁ h₁ tp₂ h₂ hEq
  have hBdryListNodup : (pfgsOrientedBdryFaces N_pos).Nodup :=
    List.Nodup.of_map _ hBdryNodup
  have hBdrySetInj : ∀ f₁ ∈ pfgsOrientedBdryFaces N_pos, ∀ f₂ ∈ pfgsOrientedBdryFaces N_pos,
      pbtcTriFinset f₁ = pbtcTriFinset f₂ → f₁ = f₂ :=
    fun f₁ h₁ f₂ h₂ hEq =>
      (List.nodup_map_iff_inj_on hBdryListNodup).mp hBdryNodup f₁ h₁ f₂ h₂ hEq

  have hG13_orient : ∀ (e₀ : Fin E) (f' : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n)
      {u v : Fin N_pos.n},
      pbtcTriHasDirEdge f' u v = true →
      zhTetHasOrientedFace (inGuard e₀, inNpos f'.1, inNpos f'.2.2, inNpos f'.2.1)
        (inGuard e₀) (inNpos u) (inNpos v) = true := by
    rintro e₀ ⟨a, b, c⟩ u v hdir
    simp only [pbtcTriHasDirEdge, decide_eq_true_eq] at hdir
    rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [zhTetHasOrientedFace, zhEvenCycle3]

  
  let T_filt := T_G.filter (fun t => decide (f ⊆ zhTetFinset t))
  have hFinish : ∀ (u₀ u₁ : Fin N_pos.n)
      (t_A t_B : Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot)
      (d_A d_B : Fin N_tot),
      u₀ ≠ u₁ →
      f = ({inGuard e_a, inNpos u₀, inNpos u₁} : Finset (Fin N_tot)) →
      (T_filt = [t_A, t_B] ∨ T_filt = [t_B, t_A]) →
      zhTetFinset t_A = insert d_A f →
      zhTetFinset t_B = insert d_B f →
      d_A ∉ f →
      d_B ∉ f →
      d_A ≠ d_B →
      ((zhTetHasOrientedFace t_A (inGuard e_a) (inNpos u₀) (inNpos u₁) = true ∧
        zhTetHasOrientedFace t_B (inGuard e_a) (inNpos u₁) (inNpos u₀) = true) ∨
       (zhTetHasOrientedFace t_A (inGuard e_a) (inNpos u₁) (inNpos u₀) = true ∧
        zhTetHasOrientedFace t_B (inGuard e_a) (inNpos u₀) (inNpos u₁) = true)) →
      T_filt.length = 2 ∧
      (∀ t₁ ∈ T_G, ∀ t₂ ∈ T_G, t₁ ≠ t₂ →
        f ⊆ zhTetFinset t₁ → f ⊆ zhTetFinset t₂ →
        ∀ a b c : Fin N_tot,
          ¬ (zhTetHasOrientedFace t₁ a b c = true ∧
             zhTetHasOrientedFace t₂ a b c = true)) := by
    intro u₀ u₁ t_A t_B d_A d_B hu_ne hf_u hPairEq htA_set htB_set hdA_not hdB_not hd_ne hOpp
    have hlen2 : T_filt.length = 2 := by
      rcases hPairEq with hEq | hEq <;> rw [hEq] <;> rfl
    refine ⟨hlen2, ?_⟩
    intro t₁ ht₁ t₂ ht₂ hne₁₂ hf₁ hf₂ a b c ⟨hOri₁, hOri₂⟩
    have hm₁ : t₁ ∈ T_filt := List.mem_filter.mpr ⟨ht₁, decide_eq_true hf₁⟩
    have hm₂ : t₂ ∈ T_filt := List.mem_filter.mpr ⟨ht₂, decide_eq_true hf₂⟩
    have ht₁_ab : t₁ = t_A ∨ t₁ = t_B := by
      rcases hPairEq with hEq | hEq
      · rw [hEq] at hm₁
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm₁
        exact hm₁
      · rw [hEq] at hm₁
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm₁
        exact hm₁.symm
    have ht₂_ab : t₂ = t_A ∨ t₂ = t_B := by
      rcases hPairEq with hEq | hEq
      · rw [hEq] at hm₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm₂
        exact hm₂
      · rw [hEq] at hm₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm₂
        exact hm₂.symm
    have hBothAB : zhTetHasOrientedFace t_A a b c = true ∧
        zhTetHasOrientedFace t_B a b c = true := by
      rcases ht₁_ab with rfl | rfl <;> rcases ht₂_ab with rfl | rfl
      · exact absurd rfl hne₁₂
      · exact ⟨hOri₁, hOri₂⟩
      · exact ⟨hOri₂, hOri₁⟩
      · exact absurd rfl hne₁₂
    have hgu₀ : inGuard e_a ≠ inNpos u₀ := hDisjGN e_a u₀
    have hgu₁ : inGuard e_a ≠ inNpos u₁ := hDisjGN e_a u₁
    have hnu : inNpos u₀ ≠ inNpos u₁ := hInjN.ne hu_ne
    have hf_card3 : f.card = 3 := by
      rw [hf_u]
      exact hDistinct_card3 hgu₀ hgu₁ hnu
    have hCardA : (zhTetFinset t_A).card = 4 := by
      rw [htA_set, Finset.card_insert_of_notMem hdA_not, hf_card3]
    have hCardB : (zhTetFinset t_B).card = 4 := by
      rw [htB_set, Finset.card_insert_of_notMem hdB_not, hf_card3]
    obtain ⟨habc_card3, habc_subA⟩ := hOri_sub_and_card3 hCardA hBothAB.1
    obtain ⟨_, habc_subB⟩ := hOri_sub_and_card3 hCardB hBothAB.2
    have habc_sub_f : ({a, b, c} : Finset (Fin N_tot)) ⊆ f := by
      intro z hz
      have hzA := habc_subA hz
      have hzB := habc_subB hz
      rw [htA_set, Finset.mem_insert] at hzA
      rw [htB_set, Finset.mem_insert] at hzB
      rcases hzA with rfl | hzf
      · rcases hzB with hEq | hzf
        · exact absurd hEq hd_ne
        · exact hzf
      · exact hzf
    have habc_eq_f : ({a, b, c} : Finset (Fin N_tot)) = f :=
      Finset.eq_of_subset_of_card_le habc_sub_f (by rw [hf_card3, habc_card3])
    have hf_swap : ({inGuard e_a, inNpos u₁, inNpos u₀} : Finset (Fin N_tot)) = f := by
      rw [hf_u, hSet3_swap23]
    rcases hOpp with ⟨hOA, hOB⟩ | ⟨hOA, hOB⟩
    · exact hEven3_no_opp hgu₀ hgu₁ hnu
        ⟨hTetSameSet_even hCardA hOA hBothAB.1 (hf_u.symm.trans habc_eq_f.symm),
         hTetSameSet_even hCardB hOB hBothAB.2 (hf_swap.trans habc_eq_f.symm)⟩
    · exact hEven3_no_opp hgu₀ hgu₁ hnu
        ⟨hTetSameSet_even hCardB hOB hBothAB.2 (hf_u.symm.trans habc_eq_f.symm),
         hTetSameSet_even hCardA hOA hBothAB.1 (hf_swap.trans habc_eq_f.symm)⟩

  
  
  
  have hSingle_in_simplex : ∀ {n₀ : ℕ} {S : Finset (Fin n₀)} {u : Fin n₀},
      u ∈ S → Pi.single u (1 : ℝ) ∈ zhSimplexCarrier n₀ S := by
    intro n₀ S u hu
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = u
      · subst hi; simp
      · simp [Pi.single_eq_of_ne hi]
    · rw [Finset.sum_eq_single u]
      · simp
      · intro b _ hbu; simp [Pi.single_eq_of_ne hbu]
      · intro hnot; exact absurd (Finset.mem_univ u) hnot
    · intro i hiS
      have hne : i ≠ u := fun h => hiS (h ▸ hu)
      simp [Pi.single_eq_of_ne hne]

  have hSingle_bdry_in_carr : ∀ {z : Fin N_pos.n},
      (∃ f_N : Finset (Fin N_pos.n), N_pos.isBdryFace f_N ∧ z ∈ f_N) →
      Pi.single z (1 : ℝ) ∈ N_pos.carrier := by
    rintro z ⟨f_N, ⟨_, hlen1⟩, hz_fN⟩
    have hne_nil : N_pos.tets.filter (fun t => decide (f_N ⊆ zhTetFinset t)) ≠ [] := by
      intro hnil; rw [hnil] at hlen1; simp at hlen1
    obtain ⟨t_N, ht_N_mem⟩ := List.exists_mem_of_ne_nil _ hne_nil
    rcases List.mem_filter.mp ht_N_mem with ⟨ht_N, hf_sub_dec⟩
    have hf_sub : f_N ⊆ zhTetFinset t_N := of_decide_eq_true hf_sub_dec
    exact ⟨t_N, ht_N, hSingle_in_simplex (hf_sub hz_fN)⟩

  have hMemEdgeChain : ∀ {r₁ r₂ : Fin N_raw.n} {z : Fin N_pos.n},
      z ∈ pfgsEdgeChain N_raw N_pos π_pos r₁ r₂ →
      (∃ f_N : Finset (Fin N_pos.n), N_pos.isBdryFace f_N ∧ z ∈ f_N) ∧
      π_pos (Pi.single z 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂} := by
    intro r₁ r₂ z hz
    unfold pfgsEdgeChain at hz
    rw [(List.mergeSort_perm _ _).mem_iff, List.mem_filter] at hz
    exact @of_decide_eq_true _ (Classical.propDecidable _) hz.2

  have hSimplexMono : ∀ {n₀ : ℕ} {S₁ S₂ : Finset (Fin n₀)},
      S₁ ⊆ S₂ → zhSimplexCarrier n₀ S₁ ⊆ zhSimplexCarrier n₀ S₂ := by
    intro n₀ S₁ S₂ hsub w ⟨hw0, hw1, hwsupp⟩
    exact ⟨hw0, hw1, fun i hi2 => hwsupp i (fun hi1 => hi2 (hsub hi1))⟩

  have hSimplexImgSub : ∀ {S : Finset (Fin N_pos.n)} {F_r : Finset (Fin N_raw.n)},
      (∀ u ∈ S, π_pos (Pi.single u 1) ∈ zhSimplexCarrier N_raw.n F_r) →
      π_pos '' zhSimplexCarrier N_pos.n S ⊆ zhSimplexCarrier N_raw.n F_r := by
    rintro S F_r hVerts y ⟨w, ⟨hw0, hw1, hwsupp⟩, rfl⟩
    have hw_decomp : w = ∑ u ∈ S, w u • Pi.single u (1 : ℝ) := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j ∈ S
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hbj; simp [Pi.single_eq_of_ne (Ne.symm hbj)]
        · intro hnot; exact absurd hj hnot
      · rw [hwsupp j hj, Finset.sum_eq_zero]
        intro b hb
        have hjb : j ≠ b := fun h => hj (h ▸ hb)
        simp [Pi.single_eq_of_ne hjb]
    have hsum_S : ∑ u ∈ S, w u = 1 := by
      rw [← hw1]
      exact Finset.sum_subset (Finset.subset_univ S) (fun u _ huS => hwsupp u huS)
    have hπw : π_pos w = ∑ u ∈ S, w u • π_pos (Pi.single u 1) := by
      conv_lhs => rw [hw_decomp]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun u _ => map_smul π_pos (w u) _)
    rw [hπw]
    refine ⟨?_, ?_, ?_⟩
    · intro r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg (fun u hu => mul_nonneg (hw0 u) ((hVerts u hu).1 r))
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      have h1 : ∀ u ∈ S, ∑ r : Fin N_raw.n, w u * (π_pos (Pi.single u 1)) r = w u := by
        intro u hu
        rw [← Finset.mul_sum, (hVerts u hu).2.1, mul_one]
      rw [Finset.sum_congr rfl h1, hsum_S]
    · intro r hrF
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_eq_zero (fun u hu => by rw [(hVerts u hu).2.2 r hrF, mul_zero])

  
  
  
  let subTrisOf (F_r : Finset (Fin N_raw.n)) :
      List (Fin N_pos.n × Fin N_pos.n × Fin N_pos.n) :=
    (pfgsOrientedBdryFaces N_pos).filter (fun f' =>
      @decide (π_pos (Pi.single f'.1 1) ∈ zhSimplexCarrier N_raw.n F_r ∧
               π_pos (Pi.single f'.2.1 1) ∈ zhSimplexCarrier N_raw.n F_r ∧
               π_pos (Pi.single f'.2.2 1) ∈ zhSimplexCarrier N_raw.n F_r)
        (Classical.propDecidable _))

  have hSubTrisNodup : ∀ F_r : Finset (Fin N_raw.n), (subTrisOf F_r).Nodup :=
    fun _ => hBdryListNodup.filter _

  have hBdryFaceCard3 : ∀ {f' : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n},
      f' ∈ pfgsOrientedBdryFaces N_pos → (pbtcTriFinset f').card = 3 := by
    intro f' hf'
    unfold pfgsOrientedBdryFaces at hf'
    exact (@of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hf').2).1

  have hEdgeLawPos : ∀ (F_r : Finset (Fin N_raw.n)) (r_rem r_p r_q : Fin N_raw.n)
      (t_r : Fin N_raw.n × Fin N_raw.n × Fin N_raw.n × Fin N_raw.n),
      F_r = ({r_rem, r_p, r_q} : Finset (Fin N_raw.n)) →
      N_raw.isBdryFace F_r →
      t_r ∈ N_raw.tets →
      zhTetHasOrientedFace t_r r_rem r_p r_q = true →
      let ev := pfgsEdgeChain N_raw N_pos π_pos r_p r_q
      let subTris := subTrisOf F_r
      2 ≤ ev.length ∧
      ev.Nodup ∧
      (∀ k : ℕ, ∀ hk : k + 1 < ev.length,
        let x₀ := ev[k]'(Nat.lt_of_succ_lt hk)
        let x₁ := ev[k + 1]'hk
        ∃ f'_hit ∈ subTris,
          subTris.filter (fun f' =>
            decide (({x₀, x₁} : Finset (Fin N_pos.n)) ⊆ pbtcTriFinset f')) = [f'_hit] ∧
          pbtcTriHasDirEdge f'_hit x₀ x₁ = true) ∧
      (∀ f' ∈ subTris, ∀ u v : Fin N_pos.n,
        u ≠ v →
        ({u, v} : Finset (Fin N_pos.n)) ⊆ pbtcTriFinset f' →
        π_pos (Pi.single u 1) ∈ zhSimplexCarrier N_raw.n {r_p, r_q} →
        π_pos (Pi.single v 1) ∈ zhSimplexCarrier N_raw.n {r_p, r_q} →
        ∃ k : ℕ, ∃ hk : k + 1 < ev.length,
          ({u, v} : Finset (Fin N_pos.n)) =
            {ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk}) := by
    intro F_r r_rem r_p r_q t_r hFr_eq hFr_bdry ht_r hOri_r
    have hFr_bdry' : N_raw.isBdryFace {r_rem, r_p, r_q} := hFr_eq ▸ hFr_bdry
    obtain ⟨hev_len2, hev_nd, _, _, _, _, hSub5_ex, hSub5_conv⟩ :=
      hSub5 r_rem r_p r_q t_r hFr_bdry' ht_r hOri_r
    have hSubTris_eq : subTrisOf F_r =
        (pfgsOrientedBdryFaces N_pos).filter (fun f =>
          @decide (∀ z ∈ [f.1, f.2.1, f.2.2],
            π_pos (Pi.single z 1) ∈ zhSimplexCarrier N_raw.n {r_rem, r_p, r_q})
            (Classical.propDecidable _)) := by
      dsimp only [subTrisOf]
      rw [hFr_eq]
      refine List.filter_congr (fun f' _ => ?_)
      apply Bool.eq_iff_iff.mpr
      simp only [@decide_eq_true_iff _ (Classical.propDecidable _), List.mem_cons,
        List.not_mem_nil, or_false]
      constructor
      · rintro ⟨h1, h2, h3⟩ z (rfl | rfl | rfl) <;> assumption
      · intro h; exact ⟨h _ (Or.inl rfl), h _ (Or.inr (Or.inl rfl)), h _ (Or.inr (Or.inr rfl))⟩
    refine ⟨hev_len2, hev_nd, ?_, ?_⟩
    · intro k hk
      let ev := pfgsEdgeChain N_raw N_pos π_pos r_p r_q
      let x₀ := ev[k]'(Nat.lt_of_succ_lt hk)
      let x₁ := ev[k + 1]'hk
      have hx01_ne : x₀ ≠ x₁ := by
        intro hEq
        have hk_eq : k = k + 1 :=
          (hev_nd.getElem_inj_iff (i := k) (j := k + 1)
            (hi := Nat.lt_of_succ_lt hk) (hj := hk)).mp hEq
        omega
      obtain ⟨f'_hit, ⟨hf'_mem5, hf'_dir⟩, hf'_uniq⟩ := hSub5_ex k hk
      have hf'_mem : f'_hit ∈ subTrisOf F_r := hSubTris_eq ▸ hf'_mem5
      have hf'_sub : ({x₀, x₁} : Finset (Fin N_pos.n)) ⊆ pbtcTriFinset f'_hit :=
        (hTriSub_iff_dir f'_hit hx01_ne).mpr (Or.inl hf'_dir)
      have hNoRev : ∀ f' ∈ subTrisOf F_r, ¬ pbtcTriHasDirEdge f' x₁ x₀ = true := by
        intro f' hf' hRev
        have hx₀_mem : x₀ ∈ ev := List.getElem_mem _
        have hx₁_mem : x₁ ∈ ev := List.getElem_mem _
        obtain ⟨j, hj, hj_x₁, hj_x₀⟩ :=
          hSub5_conv f' (hSubTris_eq ▸ hf') x₁ x₀ hRev
            (hMemEdgeChain hx₁_mem).2 (hMemEdgeChain hx₀_mem).2
        have hj1 : k + 1 = j :=
          (hev_nd.getElem_inj_iff (hi := hk) (hj := Nat.lt_of_succ_lt hj)).mp hj_x₁
        have hj2 : k = j + 1 :=
          (hev_nd.getElem_inj_iff (hi := Nat.lt_of_succ_lt hk) (hj := hj)).mp hj_x₀
        omega
      refine ⟨f'_hit, hf'_mem, ?_, hf'_dir⟩
      refine hFilterLen1 (hSubTrisNodup F_r) hf'_mem (decide_eq_true hf'_sub) ?_
      intro f' hf' hdec
      have hsub' : ({x₀, x₁} : Finset (Fin N_pos.n)) ⊆ pbtcTriFinset f' :=
        of_decide_eq_true hdec
      rcases (hTriSub_iff_dir f' hx01_ne).mp hsub' with hFwd | hBwd
      · exact hf'_uniq f' ⟨hSubTris_eq ▸ hf', hFwd⟩
      · exact absurd hBwd (hNoRev f' hf')
    · intro f' hf' u v huv hsub hu_carr hv_carr
      rcases (hTriSub_iff_dir f' huv).mp hsub with huv_dir | hvu_dir
      · obtain ⟨k, hk, rfl, rfl⟩ :=
          hSub5_conv f' (hSubTris_eq ▸ hf') u v huv_dir hu_carr hv_carr
        exact ⟨k, hk, rfl⟩
      · obtain ⟨k, hk, rfl, rfl⟩ :=
          hSub5_conv f' (hSubTris_eq ▸ hf') v u hvu_dir hv_carr hu_carr
        exact ⟨k, hk, Finset.pair_comm _ _⟩

  have hGetOfEqRev : ∀ {l₁ l₂ : List (Fin N_pos.n)} (h : l₁ = l₂.reverse)
      (i : ℕ) (hi : i < l₁.length),
      l₁[i]'hi = l₂[l₂.length - 1 - i]'(by
        have := congrArg List.length h; rw [List.length_reverse] at this; omega) := by
    rintro _ l₂ rfl i hi
    simp only [List.getElem_reverse]

  have hGetCongr : ∀ (l : List (Fin N_pos.n)) {i₁ i₂ : ℕ}
      (h₁ : i₁ < l.length) (h₂ : i₂ < l.length),
      i₁ = i₂ → l[i₁]'h₁ = l[i₂]'h₂ := by
    rintro l _ _ h₁ _ rfl; rfl

  have hPairGetCongr : ∀ {l₁ l₂ : List (Fin N_pos.n)} (h : l₁ = l₂)
      (k : ℕ) (hk₁ : k + 1 < l₁.length) (hk₂ : k + 1 < l₂.length),
      ({l₁[k]'(Nat.lt_of_succ_lt hk₁), l₁[k + 1]'hk₁} : Finset (Fin N_pos.n)) =
        {l₂[k]'(Nat.lt_of_succ_lt hk₂), l₂[k + 1]'hk₂} := by
    rintro _ l₂ rfl k _ _; rfl

  have hEdgeLaw : ∀ (F_r : Finset (Fin N_raw.n)) (r_rem r_p r_q : Fin N_raw.n)
      (t_r : Fin N_raw.n × Fin N_raw.n × Fin N_raw.n × Fin N_raw.n)
      (dirPos : Bool),
      F_r = ({r_rem, r_p, r_q} : Finset (Fin N_raw.n)) →
      N_raw.isBdryFace F_r →
      t_r ∈ N_raw.tets →
      (if dirPos then zhTetHasOrientedFace t_r r_rem r_p r_q = true
       else zhTetHasOrientedFace t_r r_rem r_q r_p = true) →
      let ev := pfgsEdgeChain N_raw N_pos π_pos r_p r_q
      let subTris := subTrisOf F_r
      2 ≤ ev.length ∧
      ev.Nodup ∧
      (∀ k : ℕ, ∀ hk : k + 1 < ev.length,
        let x₀ := ev[k]'(Nat.lt_of_succ_lt hk)
        let x₁ := ev[k + 1]'hk
        ∃ f'_hit ∈ subTris,
          subTris.filter (fun f' =>
            decide (({x₀, x₁} : Finset (Fin N_pos.n)) ⊆ pbtcTriFinset f')) = [f'_hit] ∧
          (if dirPos then pbtcTriHasDirEdge f'_hit x₀ x₁ = true
           else pbtcTriHasDirEdge f'_hit x₁ x₀ = true)) ∧
      (∀ f' ∈ subTris, ∀ u v : Fin N_pos.n,
        u ≠ v →
        ({u, v} : Finset (Fin N_pos.n)) ⊆ pbtcTriFinset f' →
        π_pos (Pi.single u 1) ∈ zhSimplexCarrier N_raw.n {r_p, r_q} →
        π_pos (Pi.single v 1) ∈ zhSimplexCarrier N_raw.n {r_p, r_q} →
        ∃ k : ℕ, ∃ hk : k + 1 < ev.length,
          ({u, v} : Finset (Fin N_pos.n)) =
            {ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk}) := by
    intro F_r r_rem r_p r_q t_r dirPos hFr_eq hFr_bdry ht_r hOri_if
    cases dirPos
    · simp only [Bool.false_eq_true, ↓reduceIte] at hOri_if ⊢
      have hFr_swap : F_r = ({r_rem, r_q, r_p} : Finset (Fin N_raw.n)) := by
        rw [hFr_eq, hSet3_swap23]
      have hr_pq : r_p ≠ r_q := (hCard3_distinct (hFr_eq ▸ hFr_bdry.1)).2.2
      obtain ⟨hRev_len2, hRev_nd, hRev_hit, hRev_conv⟩ :=
        hEdgeLawPos F_r r_rem r_q r_p t_r hFr_swap hFr_bdry ht_r hOri_if
      set ev := pfgsEdgeChain N_raw N_pos π_pos r_p r_q
      set ev_rev := pfgsEdgeChain N_raw N_pos π_pos r_q r_p
      have hev_eq : ev = ev_rev.reverse := hChainRev r_p r_q hr_pq
      have hlen_eq : ev.length = ev_rev.length := by rw [hev_eq, List.length_reverse]
      have hev_nd : ev.Nodup := by rw [hev_eq]; exact List.nodup_reverse.mpr hRev_nd
      refine ⟨hlen_eq ▸ hRev_len2, hev_nd, ?_, ?_⟩
      · intro k hk
        let j : ℕ := ev_rev.length - 2 - k
        have hj : j + 1 < ev_rev.length := by omega
        have hx₀_eq : ev[k]'(Nat.lt_of_succ_lt hk) = ev_rev[j + 1]'hj :=
          (hGetOfEqRev hev_eq k (Nat.lt_of_succ_lt hk)).trans
            (hGetCongr ev_rev _ hj (by omega))
        have hx₁_eq : ev[k + 1]'hk = ev_rev[j]'(Nat.lt_of_succ_lt hj) :=
          (hGetOfEqRev hev_eq (k + 1) hk).trans
            (hGetCongr ev_rev _ (Nat.lt_of_succ_lt hj) (by omega))
        obtain ⟨f'_hit, hf'_mem, hf'_filt, hf'_dir⟩ := hRev_hit j hj
        have hPairSwap : ({ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk} : Finset (Fin N_pos.n)) =
            {ev_rev[j]'(Nat.lt_of_succ_lt hj), ev_rev[j + 1]'hj} := by
          rw [hx₀_eq, hx₁_eq, Finset.pair_comm]
        refine ⟨f'_hit, hf'_mem, ?_, ?_⟩
        · rwa [hPairSwap]
        · rwa [hx₁_eq, hx₀_eq]
      · intro f' hf' u v huv hsub hu_carr hv_carr
        have hpair_pq : ({r_p, r_q} : Finset (Fin N_raw.n)) = {r_q, r_p} := Finset.pair_comm _ _
        obtain ⟨j₀, hj₀, huv_eq⟩ :=
          hRev_conv f' hf' u v huv hsub (hpair_pq ▸ hu_carr) (hpair_pq ▸ hv_carr)
        let k₀ : ℕ := ev_rev.length - 2 - j₀
        have hk₀ : k₀ + 1 < ev.length := by omega
        have hk₀_0 : ev[k₀]'(Nat.lt_of_succ_lt hk₀) = ev_rev[j₀ + 1]'hj₀ :=
          (hGetOfEqRev hev_eq k₀ (Nat.lt_of_succ_lt hk₀)).trans
            (hGetCongr ev_rev _ hj₀ (by omega))
        have hk₀_1 : ev[k₀ + 1]'hk₀ = ev_rev[j₀]'(Nat.lt_of_succ_lt hj₀) :=
          (hGetOfEqRev hev_eq (k₀ + 1) hk₀).trans
            (hGetCongr ev_rev _ (Nat.lt_of_succ_lt hj₀) (by omega))
        refine ⟨k₀, hk₀, ?_⟩
        rw [hk₀_0, hk₀_1, Finset.pair_comm (ev_rev[j₀ + 1]'hj₀), huv_eq]
    · simp only [↓reduceIte] at hOri_if ⊢
      exact hEdgeLawPos F_r r_rem r_p r_q t_r hFr_eq hFr_bdry ht_r hOri_if
  clear hEdgeLawPos hSub5 hChainRev
  
  
  
  let F_sec (tp : (Fin E × Fin E × Fin E) × Bool) : Finset (Fin N_raw.n) :=
    {r_of tp.1.1, r_of tp.1.2.1, r_of tp.1.2.2}
  let g13 (e₀ : Fin E) (f' : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n) :
      Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot :=
    (inGuard e₀, inNpos f'.1, inNpos f'.2.2, inNpos f'.2.1)
  let tets13Of (tp : (Fin E × Fin E × Fin E) × Bool) :
      List (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) :=
    (subTrisOf (F_sec tp)).map (g13 tp.1.1)
  let effParOf (tp : (Fin E × Fin E × Fin E) × Bool) : Bool :=
    if isInner then tp.2 else !tp.2
  let tets22Of (tp : (Fin E × Fin E × Fin E) × Bool) :
      List (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) :=
    let ev := pfgsEdgeChain N_raw N_pos π_pos (r_of tp.1.2.1) (r_of tp.1.2.2)
    (List.finRange (ev.length - 1)).map (fun j : Fin (ev.length - 1) =>
      have hj : j.val + 1 < ev.length := Nat.add_lt_of_lt_sub j.isLt
      kstOrientFix (inGuard tp.1.1, inGuard tp.1.2.1,
        inNpos (ev[j.val + 1]'hj),
        inNpos (ev[j.val]'(Nat.lt_of_succ_lt hj))) (effParOf tp))

  have hRangeFilterMap : ∀ {α₀ : Type} (m : ℕ) (G : (k : ℕ) → k + 1 < m → α₀),
      (List.range (m - 1)).filterMap (fun k =>
        if hk : k + 1 < m then some (G k hk) else none) =
      (List.finRange (m - 1)).map (fun j => G j.val (Nat.add_lt_of_lt_sub j.isLt)) := by
    intro α₀ m G
    rw [← List.map_coe_finRange_eq_range, List.filterMap_map]
    have hfn : ((fun k => if hk : k + 1 < m then some (G k hk) else none) ∘ Fin.val) =
        (Option.some ∘ fun j : Fin (m - 1) => G j.val (Nat.add_lt_of_lt_sub j.isLt)) := by
      funext j
      simp [Nat.add_lt_of_lt_sub j.isLt]
    rw [hfn, ← List.filterMap_map, List.filterMap_some]

  have hTG_filt : T_filt = secTris.flatMap (fun tp =>
      (tets22Of tp).filter (fun t => decide (f ⊆ zhTetFinset t)) ++
      (tets13Of tp).filter (fun t => decide (f ⊆ zhTetFinset t))) := by
    dsimp only [T_filt]
    rw [← hTG_def]
    dsimp only [pfgsCollarTets]
    rw [List.filter_flatMap]
    refine List.flatMap_congr (fun ⟨⟨e₀, e₁, e₂⟩, posPar⟩ _ => ?_)
    rw [(hr_anch e₀).1, (hr_anch e₁).1, (hr_anch e₂).1]
    dsimp only
    rw [List.filter_append, List.filter_append]
    cases pfgsAnchorVert π_pos (Pi.single (r_of e₂) (1 : ℝ)) with
    | none =>
      dsimp only
      rw [List.filter_nil, List.nil_append, hRangeFilterMap]
    | some u₂ =>
      dsimp only
      have htet31_nil :
          [kstOrientFix (inGuard e₀, inGuard e₁, inGuard e₂, inNpos u₂)
            (if isInner then posPar else !posPar)].filter
            (fun t => decide (f ⊆ zhTetFinset t)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro t ht hdec
        rw [List.mem_singleton] at ht
        subst ht
        have hf_sub : f ⊆ zhTetFinset
            (kstOrientFix (inGuard e₀, inGuard e₁, inGuard e₂, inNpos u₂)
              (if isInner then posPar else !posPar)) := of_decide_eq_true hdec
        rw [hOrientFix_finset] at hf_sub
        have hx_in : inNpos x ∈ ({inGuard e₀, inGuard e₁, inGuard e₂, inNpos u₂} : Finset _) :=
          hf_sub (by rw [hf_eq]; simp)
        have hy_in : inNpos y ∈ ({inGuard e₀, inGuard e₁, inGuard e₂, inNpos u₂} : Finset _) :=
          hf_sub (by rw [hf_eq]; simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in hy_in
        have hxu : x = u₂ := by
          rcases hx_in with h | h | h | h
          · exact absurd h.symm (hDisjGN _ _)
          · exact absurd h.symm (hDisjGN _ _)
          · exact absurd h.symm (hDisjGN _ _)
          · exact hInjN h
        have hyu : y = u₂ := by
          rcases hy_in with h | h | h | h
          · exact absurd h.symm (hDisjGN _ _)
          · exact absurd h.symm (hDisjGN _ _)
          · exact absurd h.symm (hDisjGN _ _)
          · exact hInjN h
        exact hxy (hxu.trans hyu.symm)
      rw [htet31_nil, List.nil_append, hRangeFilterMap]
  clear hTG_def hr_anch

  
  obtain ⟨t₀, ht₀_TG, hf_t₀⟩ := hex_t₀
  have ht₀_filt : t₀ ∈ T_filt := List.mem_filter.mpr ⟨ht₀_TG, decide_eq_true hf_t₀⟩
  rw [hTG_filt, List.mem_flatMap] at ht₀_filt
  obtain ⟨tp₀, htp₀_mem, ht₀_sec⟩ := ht₀_filt
  rw [List.mem_append, List.mem_filter, List.mem_filter] at ht₀_sec

  let w_x : Fin N_raw.n → ℝ := π_pos (Pi.single x 1)
  let w_y : Fin N_raw.n → ℝ := π_pos (Pi.single y 1)
  let S_raw : Finset (Fin N_raw.n) :=
    Finset.univ.filter (fun r : Fin N_raw.n => 0 < w_x r ∨ 0 < w_y r)

  have hSub_of_carr : ∀ {F_r : Finset (Fin N_raw.n)},
      w_x ∈ zhSimplexCarrier N_raw.n F_r →
      w_y ∈ zhSimplexCarrier N_raw.n F_r →
      S_raw ⊆ F_r := by
    intro F_r hwx hwy r hrS
    rcases (Finset.mem_filter.mp hrS).2 with hpos_x | hpos_y
    · by_contra hr_not
      have h0 := hwx.2.2 r hr_not
      linarith
    · by_contra hr_not
      have h0 := hwy.2.2 r hr_not
      linarith

  have hHit22_props : ∀ {tp' : (Fin E × Fin E × Fin E) × Bool}
      {t' : Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot},
      t' ∈ tets22Of tp' →
      f ⊆ zhTetFinset t' →
      let ev' := pfgsEdgeChain N_raw N_pos π_pos (r_of tp'.1.2.1) (r_of tp'.1.2.2)
      (e_a = tp'.1.1 ∨ e_a = tp'.1.2.1) ∧
      (∃ k : ℕ, ∃ hk : k + 1 < ev'.length,
        t' = kstOrientFix (inGuard tp'.1.1, inGuard tp'.1.2.1,
          inNpos (ev'[k + 1]'hk), inNpos (ev'[k]'(Nat.lt_of_succ_lt hk))) (effParOf tp') ∧
        ({x, y} : Finset (Fin N_pos.n)) = {ev'[k]'(Nat.lt_of_succ_lt hk), ev'[k + 1]'hk}) ∧
      (∃ f_Nx : Finset (Fin N_pos.n), N_pos.isBdryFace f_Nx ∧ x ∈ f_Nx) ∧
      (∃ f_Ny : Finset (Fin N_pos.n), N_pos.isBdryFace f_Ny ∧ y ∈ f_Ny) ∧
      w_x ∈ zhSimplexCarrier N_raw.n {r_of tp'.1.2.1, r_of tp'.1.2.2} ∧
      w_y ∈ zhSimplexCarrier N_raw.n {r_of tp'.1.2.1, r_of tp'.1.2.2} := by
    intro tp' t' ht' hf_t'
    rcases List.mem_map.mp ht' with ⟨j, _, rfl⟩
    let ev' := pfgsEdgeChain N_raw N_pos π_pos (r_of tp'.1.2.1) (r_of tp'.1.2.2)
    have hj : j.val + 1 < ev'.length := Nat.add_lt_of_lt_sub j.isLt
    rw [hOrientFix_finset] at hf_t'
    have hg_in : inGuard e_a ∈
        ({inGuard tp'.1.1, inGuard tp'.1.2.1,
          inNpos (ev'[j.val + 1]'hj), inNpos (ev'[j.val]'(Nat.lt_of_succ_lt hj))} : Finset _) :=
      hf_t' (by rw [hf_eq]; simp)
    have hx_in : inNpos x ∈
        ({inGuard tp'.1.1, inGuard tp'.1.2.1,
          inNpos (ev'[j.val + 1]'hj), inNpos (ev'[j.val]'(Nat.lt_of_succ_lt hj))} : Finset _) :=
      hf_t' (by rw [hf_eq]; simp)
    have hy_in : inNpos y ∈
        ({inGuard tp'.1.1, inGuard tp'.1.2.1,
          inNpos (ev'[j.val + 1]'hj), inNpos (ev'[j.val]'(Nat.lt_of_succ_lt hj))} : Finset _) :=
      hf_t' (by rw [hf_eq]; simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg_in hx_in hy_in
    have hea_or : e_a = tp'.1.1 ∨ e_a = tp'.1.2.1 := by
      rcases hg_in with h | h | h | h
      · exact Or.inl (hInjG h)
      · exact Or.inr (hInjG h)
      · exact absurd h (hDisjGN _ _)
      · exact absurd h (hDisjGN _ _)
    have hx_pair : x ∈ ({ev'[j.val]'(Nat.lt_of_succ_lt hj), ev'[j.val + 1]'hj} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hx_in with h | h | h | h
      · exact absurd h.symm (hDisjGN _ _)
      · exact absurd h.symm (hDisjGN _ _)
      · exact Or.inr (hInjN h)
      · exact Or.inl (hInjN h)
    have hy_pair : y ∈ ({ev'[j.val]'(Nat.lt_of_succ_lt hj), ev'[j.val + 1]'hj} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hy_in with h | h | h | h
      · exact absurd h.symm (hDisjGN _ _)
      · exact absurd h.symm (hDisjGN _ _)
      · exact Or.inr (hInjN h)
      · exact Or.inl (hInjN h)
    have hxy_sub : ({x, y} : Finset _) ⊆ {ev'[j.val]'(Nat.lt_of_succ_lt hj), ev'[j.val + 1]'hj} := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hxy_eq : ({x, y} : Finset _) = {ev'[j.val]'(Nat.lt_of_succ_lt hj), ev'[j.val + 1]'hj} :=
      Finset.eq_of_subset_of_card_le hxy_sub
        (le_trans Finset.card_le_two (by rw [Finset.card_pair hxy]))
    have hx_ev : x ∈ ev' := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_pair
      rcases hx_pair with rfl | rfl <;> exact List.getElem_mem _
    have hy_ev : y ∈ ev' := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy_pair
      rcases hy_pair with rfl | rfl <;> exact List.getElem_mem _
    obtain ⟨hbx, hwx⟩ := hMemEdgeChain hx_ev
    obtain ⟨hby, hwy⟩ := hMemEdgeChain hy_ev
    exact ⟨hea_or, ⟨j.val, hj, rfl, hxy_eq⟩, hbx, hby, hwx, hwy⟩

  have hHit13_props : ∀ {tp' : (Fin E × Fin E × Fin E) × Bool}
      {t' : Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot},
      t' ∈ tets13Of tp' →
      f ⊆ zhTetFinset t' →
      e_a = tp'.1.1 ∧
      ∃ f' ∈ subTrisOf (F_sec tp'),
        t' = g13 tp'.1.1 f' ∧
        ({x, y} : Finset (Fin N_pos.n)) ⊆ pbtcTriFinset f' ∧
        N_pos.isBdryFace (pbtcTriFinset f') ∧
        w_x ∈ zhSimplexCarrier N_raw.n (F_sec tp') ∧
        w_y ∈ zhSimplexCarrier N_raw.n (F_sec tp') := by
    intro tp' t' ht' hf_t'
    rcases List.mem_map.mp ht' with ⟨f', hf'_subTris, rfl⟩
    have hg_in : inGuard e_a ∈ zhTetFinset (g13 tp'.1.1 f') := hf_t' (by rw [hf_eq]; simp)
    have hx_in : inNpos x ∈ zhTetFinset (g13 tp'.1.1 f') := hf_t' (by rw [hf_eq]; simp)
    have hy_in : inNpos y ∈ zhTetFinset (g13 tp'.1.1 f') := hf_t' (by rw [hf_eq]; simp)
    simp only [g13, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hg_in hx_in hy_in
    have hea_eq : e_a = tp'.1.1 := by
      rcases hg_in with h | h | h | h
      · exact hInjG h
      · exact absurd h (hDisjGN _ _)
      · exact absurd h (hDisjGN _ _)
      · exact absurd h (hDisjGN _ _)
    have hx_tri : x ∈ pbtcTriFinset f' := by
      simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases hx_in with h | h | h | h
      · exact absurd h.symm (hDisjGN _ _)
      · exact Or.inl (hInjN h)
      · exact Or.inr (Or.inr (hInjN h))
      · exact Or.inr (Or.inl (hInjN h))
    have hy_tri : y ∈ pbtcTriFinset f' := by
      simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases hy_in with h | h | h | h
      · exact absurd h.symm (hDisjGN _ _)
      · exact Or.inl (hInjN h)
      · exact Or.inr (Or.inr (hInjN h))
      · exact Or.inr (Or.inl (hInjN h))
    have hxy_sub : ({x, y} : Finset (Fin N_pos.n)) ⊆ pbtcTriFinset f' := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    rcases List.mem_filter.mp hf'_subTris with ⟨hf'_bdry_list, hf'_carr_dec⟩
    obtain ⟨hc1, hc2, hc3⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hf'_carr_dec
    have hf'_bdry : N_pos.isBdryFace (pbtcTriFinset f') := by
      unfold pfgsOrientedBdryFaces at hf'_bdry_list
      exact @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hf'_bdry_list).2
    have hVertCarr : ∀ z ∈ pbtcTriFinset f',
        π_pos (Pi.single z 1) ∈ zhSimplexCarrier N_raw.n (F_sec tp') := by
      intro z hz
      simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    exact ⟨hea_eq, f', hf'_subTris, rfl, hxy_sub, hf'_bdry, hVertCarr x hx_tri, hVertCarr y hy_tri⟩

  have hInit_carr :
      (∃ f_Nx : Finset (Fin N_pos.n), N_pos.isBdryFace f_Nx ∧ x ∈ f_Nx) ∧
      (∃ f_Ny : Finset (Fin N_pos.n), N_pos.isBdryFace f_Ny ∧ y ∈ f_Ny) ∧
      w_x ∈ zhSimplexCarrier N_raw.n (F_sec tp₀) ∧
      w_y ∈ zhSimplexCarrier N_raw.n (F_sec tp₀) := by
    have hSub23 : ({r_of tp₀.1.2.1, r_of tp₀.1.2.2} : Finset (Fin N_raw.n)) ⊆ F_sec tp₀ :=
      Finset.subset_insert (r_of tp₀.1.1) _
    rcases ht₀_sec with ⟨ht₀_22, _⟩ | ⟨ht₀_13, _⟩
    · obtain ⟨_, _, hbx, hby, hwx, hwy⟩ := hHit22_props ht₀_22 hf_t₀
      exact ⟨hbx, hby, hSimplexMono hSub23 hwx, hSimplexMono hSub23 hwy⟩
    · obtain ⟨_, f', _, _, hxy_sub, hf'_bdry, hwx, hwy⟩ := hHit13_props ht₀_13 hf_t₀
      exact ⟨⟨pbtcTriFinset f', hf'_bdry, hxy_sub (by simp)⟩,
             ⟨pbtcTriFinset f', hf'_bdry, hxy_sub (by simp)⟩, hwx, hwy⟩

  obtain ⟨hbx₀, hby₀, hwx_F₀, hwy_F₀⟩ := hInit_carr
  have hwx_ne_wy : w_x ≠ w_y := by
    intro hEq
    have hSingEq : (Pi.single x (1 : ℝ) : Fin N_pos.n → ℝ) = Pi.single y (1 : ℝ) :=
      hInj_pos (hSingle_bdry_in_carr hbx₀) (hSingle_bdry_in_carr hby₀) hEq
    have hval := congrFun hSingEq x
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hxy] at hval

  have hSraw_sub_F₀ : S_raw ⊆ F_sec tp₀ := hSub_of_carr hwx_F₀ hwy_F₀
  have hF₀_card3 : (F_sec tp₀).card = 3 := (hr_sec tp₀ htp₀_mem).1.1

  have hSraw_dichotomy : S_raw.card = 3 ∨ S_raw.card = 2 := by
    have hle3 : S_raw.card ≤ 3 := hF₀_card3 ▸ Finset.card_le_card hSraw_sub_F₀
    have hne0 : S_raw.card ≠ 0 := by
      intro h0
      rw [Finset.card_eq_zero] at h0
      have hwx_zero : ∀ r : Fin N_raw.n, w_x r = 0 := by
        intro r
        have hnot : r ∉ S_raw := by rw [h0]; simp
        simp only [S_raw, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hnot
        exact le_antisymm hnot.1 (hwx_F₀.1 r)
      have hsum1 := hwx_F₀.2.1
      simp only [hwx_zero, Finset.sum_const_zero] at hsum1
      norm_num at hsum1
    have hne1 : S_raw.card ≠ 1 := by
      intro h1
      obtain ⟨r_star, hr_star⟩ := Finset.card_eq_one.mp h1
      have hPin : ∀ w : Fin N_raw.n → ℝ,
          w ∈ zhSimplexCarrier N_raw.n (F_sec tp₀) →
          (∀ r : Fin N_raw.n, 0 < w r → r ∈ S_raw) →
          w = Pi.single r_star (1 : ℝ) := by
        intro w hw hsupp
        have hout : ∀ r : Fin N_raw.n, r ≠ r_star → w r = 0 := by
          intro r hne
          by_contra hnz
          have hpos : 0 < w r := lt_of_le_of_ne (hw.1 r) (Ne.symm hnz)
          have hmem := hsupp r hpos
          rw [hr_star, Finset.mem_singleton] at hmem
          exact hne hmem
        have hval1 : w r_star = 1 := by
          rw [← hw.2.1, Finset.sum_eq_single r_star (fun r _ hr => hout r hr)
            (fun hnot => absurd (Finset.mem_univ r_star) hnot)]
        ext r
        by_cases hr : r = r_star
        · subst hr; simp [hval1]
        · rw [hout r hr, Pi.single_eq_of_ne hr]
      have hx_pin : w_x = Pi.single r_star 1 :=
        hPin w_x hwx_F₀ (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ r, Or.inl hr⟩)
      have hy_pin : w_y = Pi.single r_star 1 :=
        hPin w_y hwy_F₀ (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ r, Or.inr hr⟩)
      exact hwx_ne_wy (hx_pin.trans hy_pin.symm)
    omega

  
  
  
  rcases hSraw_dichotomy with hCard3 | hCard2
  · have hNo22 : ∀ tp' : (Fin E × Fin E × Fin E) × Bool,
        (tets22Of tp').filter (fun t => decide (f ⊆ zhTetFinset t)) = [] := by
      intro tp'
      rw [List.filter_eq_nil_iff]
      intro t' ht' hdec
      obtain ⟨_, _, _, _, hwx', hwy'⟩ := hHit22_props ht' (of_decide_eq_true hdec)
      exact hCard3_le2_false hCard3 (hSub_of_carr hwx' hwy')
    have hSraw_eq_F₀ : S_raw = F_sec tp₀ :=
      Finset.eq_of_subset_of_card_le hSraw_sub_F₀ (by rw [hF₀_card3, hCard3])
    have ht₀_13 : t₀ ∈ tets13Of tp₀ := by
      rcases ht₀_sec with ⟨ht₀_22, hdec⟩ | ⟨ht₀_13, _⟩
      · have hm : t₀ ∈ (tets22Of tp₀).filter (fun t => decide (f ⊆ zhTetFinset t)) :=
          List.mem_filter.mpr ⟨ht₀_22, hdec⟩
        rw [hNo22 tp₀] at hm; cases hm
      · exact ht₀_13
    obtain ⟨hea_tp₀, f'₀, _, _, hxy_f'₀, hf'₀_bdry, _, _⟩ := hHit13_props ht₀_13 hf_t₀
    have hNoOtherSec : ∀ tp' ∈ secTris, tp' ≠ tp₀ →
        (tets22Of tp').filter (fun t => decide (f ⊆ zhTetFinset t)) ++
        (tets13Of tp').filter (fun t => decide (f ⊆ zhTetFinset t)) = [] := by
      intro tp' htp' hne_tp
      rw [hNo22 tp', List.nil_append, List.filter_eq_nil_iff]
      intro t' ht' hdec
      obtain ⟨_, _, _, _, _, _, hwx', hwy'⟩ := hHit13_props ht' (of_decide_eq_true hdec)
      have hF'_card3 : (F_sec tp').card = 3 := (hr_sec tp' htp').1.1
      have hF'_eq : S_raw = F_sec tp' :=
        Finset.eq_of_subset_of_card_le (hSub_of_carr hwx' hwy') (by rw [hF'_card3, hCard3])
      have hImgEq : ({tp'.1.1, tp'.1.2.1, tp'.1.2.2} : Finset (Fin E)).image r_of =
          ({tp₀.1.1, tp₀.1.2.1, tp₀.1.2.2} : Finset (Fin E)).image r_of := by
        simpa [F_sec] using hF'_eq.symm.trans hSraw_eq_F₀
      exact hne_tp (hSecSetInj tp' htp' tp₀ htp₀_mem (Finset.image_injective hr_inj hImgEq))
    have hTG_filt_tp₀ : T_filt = (tets13Of tp₀).filter (fun t => decide (f ⊆ zhTetFinset t)) := by
      rw [hTG_filt, hFlatMapSingle secTris tp₀ _ hSecNodup htp₀_mem hNoOtherSec,
        hNo22 tp₀, List.nil_append]
    obtain ⟨⟨f₁, ⟨hf₁_bdry, hf₁_dir⟩, hf₁_uniq⟩, ⟨f₂, ⟨hf₂_bdry, hf₂_dir⟩, hf₂_uniq⟩⟩ :=
      hBdryPair x y hxy ⟨pbtcTriFinset f'₀, hf'₀_bdry, hxy_f'₀ (by simp), hxy_f'₀ (by simp)⟩
    have hf₁_card3 : (pbtcTriFinset f₁).card = 3 := hBdryFaceCard3 hf₁_bdry
    have hf₂_card3 : (pbtcTriFinset f₂).card = 3 := hBdryFaceCard3 hf₂_bdry
    have hf₁_ne_f₂ : f₁ ≠ f₂ := by
      intro hEq
      rw [← hEq] at hf₂_dir
      exact hTriNoBothDir f₁ hf₁_card3 ⟨hf₁_dir, hf₂_dir⟩
    have hf₁_sub_xy : ({x, y} : Finset (Fin N_pos.n)) ⊆ pbtcTriFinset f₁ :=
      (hTriSub_iff_dir f₁ hxy).mpr (Or.inl hf₁_dir)
    have hf₂_sub_xy : ({x, y} : Finset (Fin N_pos.n)) ⊆ pbtcTriFinset f₂ :=
      (hTriSub_iff_dir f₂ hxy).mpr (Or.inr hf₂_dir)
    
    have hMidPin : ∀ f' ∈ pfgsOrientedBdryFaces N_pos,
        ({x, y} : Finset (Fin N_pos.n)) ⊆ pbtcTriFinset f' →
        f' ∈ subTrisOf (F_sec tp₀) := by
      intro f' hf'_bdry_mem hxy_sub'
      let m_xy : Fin N_pos.n → ℝ := (1 / 2 : ℝ) • Pi.single x 1 + (1 / 2 : ℝ) • Pi.single y 1
      have hm_in_carr : m_xy ∈ zhSimplexCarrier N_pos.n {f'.1, f'.2.1, f'.2.2} := by
        refine ⟨?_, ?_, ?_⟩
        · intro i
          simp only [m_xy, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hx0 : 0 ≤ (Pi.single x (1 : ℝ) : Fin N_pos.n → ℝ) i := (hSingle_in_simplex (Finset.mem_univ x)).1 i
          have hy0 : 0 ≤ (Pi.single y (1 : ℝ) : Fin N_pos.n → ℝ) i := (hSingle_in_simplex (Finset.mem_univ y)).1 i
          linarith
        · simp only [m_xy, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum]
          rw [(hSingle_in_simplex (Finset.mem_univ x)).2.1,
              (hSingle_in_simplex (Finset.mem_univ y)).2.1]
          norm_num
        · intro i hi_not
          have hix : i ≠ x := fun h => hi_not (h ▸ hxy_sub' (by simp))
          have hiy : i ≠ y := fun h => hi_not (h ▸ hxy_sub' (by simp))
          simp [m_xy, Pi.single_eq_of_ne hix, Pi.single_eq_of_ne hiy]
      obtain ⟨F_r, ⟨hFr_bdry, hFr_img⟩, _⟩ := hSub3 f' hf'_bdry_mem
      have hπm : π_pos m_xy ∈ zhSimplexCarrier N_raw.n F_r :=
        hFr_img ⟨m_xy, hm_in_carr, rfl⟩
      have hπm_eq : π_pos m_xy = (1 / 2 : ℝ) • w_x + (1 / 2 : ℝ) • w_y := by
        simp only [m_xy, map_add, map_smul, w_x, w_y]
      have hSraw_sub_Fr : S_raw ⊆ F_r := by
        intro r hrS
        have hpos_m : 0 < (π_pos m_xy) r := by
          rw [hπm_eq]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hx0 := hwx_F₀.1 r
          have hy0 := hwy_F₀.1 r
          rcases (Finset.mem_filter.mp hrS).2 with hx_pos | hy_pos <;> linarith
        by_contra hr_not
        have h0 := hπm.2.2 r hr_not
        linarith
      have hFr_eq_F₀ : F_r = F_sec tp₀ :=
        (Finset.eq_of_subset_of_card_le hSraw_sub_Fr (by rw [hFr_bdry.1, hCard3])).symm.trans
          hSraw_eq_F₀
      rw [hFr_eq_F₀] at hFr_img
      exact List.mem_filter.mpr ⟨hf'_bdry_mem,
        @decide_eq_true _ (Classical.propDecidable _)
          ⟨hFr_img ⟨_, hSingle_in_simplex (by simp), rfl⟩,
           hFr_img ⟨_, hSingle_in_simplex (by simp), rfl⟩,
           hFr_img ⟨_, hSingle_in_simplex (by simp), rfl⟩⟩⟩
    have hf₁_in_sub : f₁ ∈ subTrisOf (F_sec tp₀) := hMidPin f₁ hf₁_bdry hf₁_sub_xy
    have hf₂_in_sub : f₂ ∈ subTrisOf (F_sec tp₀) := hMidPin f₂ hf₂_bdry hf₂_sub_xy
    have hG13_sub_iff : ∀ f' : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n,
        decide (f ⊆ zhTetFinset (g13 tp₀.1.1 f')) =
        decide (({x, y} : Finset (Fin N_pos.n)) ⊆ pbtcTriFinset f') := by
      intro f'
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · intro hsub z hz
        have hz_in : inNpos z ∈ zhTetFinset (g13 tp₀.1.1 f') := by
          apply hsub
          rw [hf_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl <;> simp
        simp only [g13, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz_in
        simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton]
        rcases hz_in with h | h | h | h
        · exact absurd h.symm (hDisjGN _ _)
        · exact Or.inl (hInjN h)
        · exact Or.inr (Or.inr (hInjN h))
        · exact Or.inr (Or.inl (hInjN h))
      · intro hsub w hw
        rw [hf_eq, hea_tp₀] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        simp only [g13, zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
        rcases hw with rfl | rfl | rfl
        · exact Or.inl rfl
        · have hx_in := hsub (by simp : x ∈ ({x, y} : Finset _))
          simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx_in
          rcases hx_in with rfl | rfl | rfl <;> simp
        · have hy_in := hsub (by simp : y ∈ ({x, y} : Finset _))
          simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hy_in
          rcases hy_in with rfl | rfl | rfl <;> simp
    have hSubFiltPair :
        (subTrisOf (F_sec tp₀)).filter
            (fun f' => decide (({x, y} : Finset (Fin N_pos.n)) ⊆ pbtcTriFinset f')) = [f₁, f₂] ∨
        (subTrisOf (F_sec tp₀)).filter
            (fun f' => decide (({x, y} : Finset (Fin N_pos.n)) ⊆ pbtcTriFinset f')) = [f₂, f₁] := by
      refine hFilterPair (hSubTrisNodup (F_sec tp₀)) hf₁_in_sub hf₂_in_sub hf₁_ne_f₂
        (decide_eq_true hf₁_sub_xy) (decide_eq_true hf₂_sub_xy) ?_
      intro f' hf'_sub hdec
      have hf'_bdry_mem : f' ∈ pfgsOrientedBdryFaces N_pos := (List.mem_filter.mp hf'_sub).1
      rcases (hTriSub_iff_dir f' hxy).mp (of_decide_eq_true hdec) with hdir1 | hdir2
      · exact Or.inl (hf₁_uniq f' ⟨hf'_bdry_mem, hdir1⟩)
      · exact Or.inr (hf₂_uniq f' ⟨hf'_bdry_mem, hdir2⟩)
    have hTG_pair : T_filt = [g13 e_a f₁, g13 e_a f₂] ∨ T_filt = [g13 e_a f₂, g13 e_a f₁] := by
      rw [hTG_filt_tp₀]
      dsimp only [tets13Of]
      rw [List.filter_map]
      have hfn : ((fun t => decide (f ⊆ zhTetFinset t)) ∘ g13 tp₀.1.1) =
          (fun f' => decide (({x, y} : Finset (Fin N_pos.n)) ⊆ pbtcTriFinset f')) := by
        funext f'; exact hG13_sub_iff f'
      rw [hfn, ← hea_tp₀]
      rcases hSubFiltPair with hEq | hEq <;> [left; right] <;> rw [hEq] <;> rfl
    obtain ⟨z₁, hz₁_not, hz₁_set⟩ := hTriThirdVert f₁ hxy hf₁_sub_xy hf₁_card3
    obtain ⟨z₂, hz₂_not, hz₂_set⟩ := hTriThirdVert f₂ hxy hf₂_sub_xy hf₂_card3
    have hz₁_ne_z₂ : z₁ ≠ z₂ := by
      intro hEq
      have hSetEq : pbtcTriFinset f₁ = pbtcTriFinset f₂ := by rw [hz₁_set, hz₂_set, hEq]
      exact hf₁_ne_f₂ (hBdrySetInj f₁ hf₁_bdry f₂ hf₂_bdry hSetEq)
    have hG13_finset : ∀ (f' : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n) (z : Fin N_pos.n),
        pbtcTriFinset f' = insert z {x, y} →
        zhTetFinset (g13 e_a f') = insert (inNpos z) f := by
      intro f' z hz_eq
      rw [hf_eq]
      exact hG13_finset_gen (inGuard e_a) inNpos f' z x y hz_eq
    have hd₁_not : inNpos z₁ ∉ f := by
      rw [hf_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz₁_not
      exact ⟨(hDisjGN _ _).symm, hInjN.ne hz₁_not.1, hInjN.ne hz₁_not.2⟩
    have hd₂_not : inNpos z₂ ∉ f := by
      rw [hf_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz₂_not
      exact ⟨(hDisjGN _ _).symm, hInjN.ne hz₂_not.1, hInjN.ne hz₂_not.2⟩
    exact hFinish x y (g13 e_a f₁) (g13 e_a f₂) (inNpos z₁) (inNpos z₂)
      hxy hf_eq hTG_pair
      (hG13_finset f₁ z₁ hz₁_set) (hG13_finset f₂ z₂ hz₂_set)
      hd₁_not hd₂_not (hInjN.ne hz₁_ne_z₂)
      (Or.inl ⟨hG13_orient e_a f₁ hf₁_dir, hG13_orient e_a f₂ hf₂_dir⟩)
  
  
  
  · let triSetE (tp : (Fin E × Fin E × Fin E) × Bool) : Finset (Fin E) :=
      {tp.1.1, tp.1.2.1, tp.1.2.2}
    let S_E : Finset (Fin E) := (triSetE tp₀).filter (fun e => r_of e ∈ S_raw)
    have hSE_img : S_E.image r_of = S_raw := by
      ext r
      simp only [S_E, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨e, ⟨_, hrS⟩, rfl⟩; exact hrS
      · intro hrS
        have hr_F₀ := hSraw_sub_F₀ hrS
        simp only [F_sec, Finset.mem_insert, Finset.mem_singleton] at hr_F₀
        rcases hr_F₀ with rfl | rfl | rfl
        · exact ⟨tp₀.1.1, ⟨by simp [triSetE], hrS⟩, rfl⟩
        · exact ⟨tp₀.1.2.1, ⟨by simp [triSetE], hrS⟩, rfl⟩
        · exact ⟨tp₀.1.2.2, ⟨by simp [triSetE], hrS⟩, rfl⟩
    have hSE_card2 : S_E.card = 2 := by
      have hc := Finset.card_image_of_injective S_E hr_inj
      rw [hSE_img, hCard2] at hc
      exact hc.symm
    obtain ⟨p_raw, q_raw, hpq_raw_ne, hSE_pair⟩ := Finset.card_eq_two.mp hSE_card2
    obtain ⟨p, q, hpq_lt, hSE_eq⟩ :
        ∃ p q : Fin E, p < q ∧ S_E = {p, q} := by
      rcases lt_or_gt_of_ne hpq_raw_ne with hlt | hgt
      · exact ⟨p_raw, q_raw, hlt, hSE_pair⟩
      · exact ⟨q_raw, p_raw, hgt, hSE_pair.trans (Finset.pair_comm _ _)⟩
    have hpq_ne : p ≠ q := ne_of_lt hpq_lt
    have hpq_sub_tp₀ : ({p, q} : Finset (Fin E)) ⊆ triSetE tp₀ := by
      rw [← hSE_eq]
      exact Finset.filter_subset _ _
    have hSraw_pq : S_raw = {r_of p, r_of q} := by
      rw [← hSE_img, hSE_eq]
      ext r; simp
    have hwx_pq : w_x ∈ zhSimplexCarrier N_raw.n {r_of p, r_of q} := by
      refine ⟨hwx_F₀.1, hwx_F₀.2.1, fun r hr_not => ?_⟩
      by_contra hnz
      have hpos : 0 < w_x r := lt_of_le_of_ne (hwx_F₀.1 r) (Ne.symm hnz)
      have hrS : r ∈ S_raw := Finset.mem_filter.mpr ⟨Finset.mem_univ r, Or.inl hpos⟩
      rw [hSraw_pq] at hrS
      exact hr_not hrS
    have hwy_pq : w_y ∈ zhSimplexCarrier N_raw.n {r_of p, r_of q} := by
      refine ⟨hwy_F₀.1, hwy_F₀.2.1, fun r hr_not => ?_⟩
      by_contra hnz
      have hpos : 0 < w_y r := lt_of_le_of_ne (hwy_F₀.1 r) (Ne.symm hnz)
      have hrS : r ∈ S_raw := Finset.mem_filter.mpr ⟨Finset.mem_univ r, Or.inr hpos⟩
      rw [hSraw_pq] at hrS
      exact hr_not hrS

    let T_eff (tp : (Fin E × Fin E × Fin E) × Bool) : Fin E × Fin E × Fin E :=
      if effParOf tp then (tp.1.1, tp.1.2.2, tp.1.2.1) else tp.1
    let ev_pq := pfgsEdgeChain N_raw N_pos π_pos (r_of p) (r_of q)

    
    have hSecEdgeInst : ∀ tp' ∈ secTris,
        ({p, q} : Finset (Fin E)) ⊆ triSetE tp' →
        (pbtcTriHasDirEdge (T_eff tp') p q = true ∨
         pbtcTriHasDirEdge (T_eff tp') q p = true) ∧
        ¬ (pbtcTriHasDirEdge (T_eff tp') p q = true ∧
           pbtcTriHasDirEdge (T_eff tp') q p = true) ∧
        2 ≤ ev_pq.length ∧
        ev_pq.Nodup ∧
        (∀ k : ℕ, ∀ hk : k + 1 < ev_pq.length,
          let u₀ := ev_pq[k]'(Nat.lt_of_succ_lt hk)
          let u₁ := ev_pq[k + 1]'hk
          ∃ f'_hit ∈ subTrisOf (F_sec tp'),
            (subTrisOf (F_sec tp')).filter (fun f' =>
              decide (({u₀, u₁} : Finset (Fin N_pos.n)) ⊆ pbtcTriFinset f')) = [f'_hit] ∧
            (if pbtcTriHasDirEdge (T_eff tp') p q then
               pbtcTriHasDirEdge f'_hit u₀ u₁ = true
             else
               pbtcTriHasDirEdge f'_hit u₁ u₀ = true)) ∧
        (∀ f' ∈ subTrisOf (F_sec tp'), ∀ u v : Fin N_pos.n,
          u ≠ v →
          ({u, v} : Finset (Fin N_pos.n)) ⊆ pbtcTriFinset f' →
          π_pos (Pi.single u 1) ∈ zhSimplexCarrier N_raw.n {r_of p, r_of q} →
          π_pos (Pi.single v 1) ∈ zhSimplexCarrier N_raw.n {r_of p, r_of q} →
          ∃ k : ℕ, ∃ hk : k + 1 < ev_pq.length,
            ({u, v} : Finset (Fin N_pos.n)) =
              {ev_pq[k]'(Nat.lt_of_succ_lt hk), ev_pq[k + 1]'hk}) := by
      intro tp' htp' hpq_sub'
      obtain ⟨hlt01, hlt12⟩ := hSecLt tp' htp'
      have hTeff_set : pbtcTriFinset (T_eff tp') = triSetE tp' := by
        dsimp only [T_eff]
        cases effParOf tp' <;>
          simp only [↓reduceIte, Bool.false_eq_true, pbtcTriFinset, triSetE, hSet3_swap23]
      have hTeff_card3 : (pbtcTriFinset (T_eff tp')).card = 3 := by
        rw [hTeff_set]
        exact hDistinct_card3 (ne_of_lt hlt01) (ne_of_lt (lt_trans hlt01 hlt12)) (ne_of_lt hlt12)
      have hDirOr : pbtcTriHasDirEdge (T_eff tp') p q = true ∨
          pbtcTriHasDirEdge (T_eff tp') q p = true :=
        (hTriSub_iff_dir (T_eff tp') hpq_ne).mp (hTeff_set.symm ▸ hpq_sub')
      have hNoBoth : ¬ (pbtcTriHasDirEdge (T_eff tp') p q = true ∧
          pbtcTriHasDirEdge (T_eff tp') q p = true) :=
        hTriNoBothDir (T_eff tp') hTeff_card3
      obtain ⟨hBdry_tp', _, t'_r, ht'_r, hOri_tp'⟩ := hr_sec tp' htp'
      have hOri_Teff : zhTetHasOrientedFace t'_r
          (r_of (T_eff tp').1) (r_of (T_eff tp').2.1) (r_of (T_eff tp').2.2) = true := by
        by_cases hEff : (if isInner then tp'.2 else !tp'.2) = true
        · simp only [T_eff, effParOf, hEff, ↓reduceIte] at hOri_tp' ⊢; exact hOri_tp'
        · have hEff_f : (if isInner then tp'.2 else !tp'.2) = false := Bool.eq_false_iff.mpr hEff
          simp only [T_eff, effParOf, hEff_f, Bool.false_eq_true, ↓reduceIte] at hOri_tp' ⊢
          exact hOri_tp'
      have hFromDir : ∀ {u v : Fin E},
          pbtcTriHasDirEdge (T_eff tp') u v = true →
          ∃ e_rem : Fin E,
            F_sec tp' = {r_of e_rem, r_of u, r_of v} ∧
            zhTetHasOrientedFace t'_r (r_of e_rem) (r_of u) (r_of v) = true := by
        intro u v hdir
        have hF_eq_T : F_sec tp' =
            {r_of (T_eff tp').1, r_of (T_eff tp').2.1, r_of (T_eff tp').2.2} := by
          have h1 : F_sec tp' = (triSetE tp').image r_of := by ext r; simp [F_sec, triSetE]
          rw [h1, ← hTeff_set]
          ext r; simp [pbtcTriFinset]
        simp only [pbtcTriHasDirEdge, decide_eq_true_eq] at hdir
        rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨(T_eff tp').2.2, ?_, ?_⟩
          · rw [hF_eq_T, ← hSet3_rot]
          · rw [← hTetOri_rot, ← hTetOri_rot] at hOri_Teff; exact hOri_Teff
        · refine ⟨(T_eff tp').1, ?_, hOri_Teff⟩
          rw [hF_eq_T]
        · refine ⟨(T_eff tp').2.1, ?_, ?_⟩
          · rw [hF_eq_T, hSet3_rot]
          · rw [← hTetOri_rot] at hOri_Teff; exact hOri_Teff
      let dirPos := pbtcTriHasDirEdge (T_eff tp') p q
      have hex_rem : ∃ e_rem : Fin E,
          F_sec tp' = {r_of e_rem, r_of p, r_of q} ∧
          (if dirPos then zhTetHasOrientedFace t'_r (r_of e_rem) (r_of p) (r_of q) = true
           else zhTetHasOrientedFace t'_r (r_of e_rem) (r_of q) (r_of p) = true) := by
        by_cases hd : dirPos = true
        · obtain ⟨e_rem, hF, hO⟩ := hFromDir hd
          exact ⟨e_rem, hF, by simp [hd, hO]⟩
        · have hd_false : dirPos = false := Bool.eq_false_iff.mpr hd
          have hqp : pbtcTriHasDirEdge (T_eff tp') q p = true := by
            rcases hDirOr with h1 | h2
            · exact absurd h1 hd
            · exact h2
          obtain ⟨e_rem, hF, hO⟩ := hFromDir hqp
          refine ⟨e_rem, ?_, by simp [hd_false, hO]⟩
          rw [hF, hSet3_swap23]
      obtain ⟨e_rem, hF_rem, hO_rem⟩ := hex_rem
      obtain ⟨hlen2, hnd, hhit, hconv⟩ :=
        hEdgeLaw (F_sec tp') (r_of e_rem) (r_of p) (r_of q) t'_r dirPos
          hF_rem hBdry_tp' ht'_r hO_rem
      exact ⟨hDirOr, hNoBoth, hlen2, hnd, hhit, hconv⟩

    
    obtain ⟨_, _, hev_len2, hev_nd, _, hConv_tp₀⟩ := hSecEdgeInst tp₀ htp₀_mem hpq_sub_tp₀
    obtain ⟨k₀, hk₀, hxy_k₀, hea_dichot⟩ :
        ∃ k₀ : ℕ, ∃ hk₀ : k₀ + 1 < ev_pq.length,
          ({x, y} : Finset (Fin N_pos.n)) =
            {ev_pq[k₀]'(Nat.lt_of_succ_lt hk₀), ev_pq[k₀ + 1]'hk₀} ∧
          (e_a = p ∨ e_a < p) := by
      obtain ⟨hlt01_0, hlt12_0⟩ := hSecLt tp₀ htp₀_mem
      rcases ht₀_sec with ⟨ht₀_22, _⟩ | ⟨ht₀_13, _⟩
      · obtain ⟨hea_01, ⟨k, hk, _, hxy_k⟩, _, _, hwx_12, hwy_12⟩ := hHit22_props ht₀_22 hf_t₀
        have hpq_sub_12 : ({p, q} : Finset (Fin E)) ⊆ {tp₀.1.2.1, tp₀.1.2.2} := by
          have hS_sub := hSub_of_carr hwx_12 hwy_12
          rw [hSraw_pq] at hS_sub
          have hImg : ({p, q} : Finset (Fin E)).image r_of ⊆
              ({tp₀.1.2.1, tp₀.1.2.2} : Finset (Fin E)).image r_of := by
            simpa using hS_sub
          exact (Finset.image_subset_image_iff hr_inj).mp hImg
        have hpq_eq_12 : ({p, q} : Finset (Fin E)) = {tp₀.1.2.1, tp₀.1.2.2} :=
          Finset.eq_of_subset_of_card_le hpq_sub_12
            (by rw [Finset.card_pair hpq_ne, Finset.card_pair (ne_of_lt hlt12_0)])
        have hp1_q2 : p = tp₀.1.2.1 ∧ q = tp₀.1.2.2 := by
          have hp_in : p ∈ ({tp₀.1.2.1, tp₀.1.2.2} : Finset (Fin E)) := by rw [← hpq_eq_12]; simp
          have hq_in : q ∈ ({tp₀.1.2.1, tp₀.1.2.2} : Finset (Fin E)) := by rw [← hpq_eq_12]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in hq_in
          rcases hp_in with rfl | rfl <;> rcases hq_in with rfl | rfl
          · exact absurd rfl hpq_ne
          · exact ⟨rfl, rfl⟩
          · exact absurd (lt_trans hpq_lt hlt12_0) (lt_irrefl _)
          · exact absurd rfl hpq_ne
        have hev_same : pfgsEdgeChain N_raw N_pos π_pos (r_of tp₀.1.2.1) (r_of tp₀.1.2.2) = ev_pq := by
          rw [← hp1_q2.1, ← hp1_q2.2]
        have hk' : k + 1 < ev_pq.length := hev_same ▸ hk
        refine ⟨k, hk', hxy_k.trans (hPairGetCongr hev_same k hk hk'), ?_⟩
        rcases hea_01 with rfl | rfl
        · exact Or.inr (hp1_q2.1 ▸ hlt01_0)
        · exact Or.inl hp1_q2.1.symm
      · obtain ⟨hea_0, f'₀, hf'₀_sub, _, hxy_sub, _, _, _⟩ := hHit13_props ht₀_13 hf_t₀
        obtain ⟨k₀, hk₀, hxy_k₀⟩ := hConv_tp₀ f'₀ hf'₀_sub x y hxy hxy_sub hwx_pq hwy_pq
        have hea_le : e_a = p ∨ e_a < p := by
          rw [hea_0]
          have hp_in := hpq_sub_tp₀ (by simp : p ∈ ({p, q} : Finset (Fin E)))
          simp only [triSetE, Finset.mem_insert, Finset.mem_singleton] at hp_in
          rcases hp_in with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr hlt01_0
          · exact Or.inr (lt_trans hlt01_0 hlt12_0)
        exact ⟨k₀, hk₀, hxy_k₀, hea_le⟩

    let x₀ : Fin N_pos.n := ev_pq[k₀]'(Nat.lt_of_succ_lt hk₀)
    let x₁ : Fin N_pos.n := ev_pq[k₀ + 1]'hk₀
    have hx01_ne : x₀ ≠ x₁ := by
      intro hEq
      have := (hev_nd.getElem_inj_iff (hi := Nat.lt_of_succ_lt hk₀) (hj := hk₀)).mp hEq
      omega
    have hf_x01 : f = ({inGuard e_a, inNpos x₀, inNpos x₁} : Finset (Fin N_tot)) := by
      have hImg : ({x, y} : Finset (Fin N_pos.n)).image inNpos =
          ({x₀, x₁} : Finset (Fin N_pos.n)).image inNpos := congrArg (Finset.image inNpos) hxy_k₀
      simp only [Finset.image_insert, Finset.image_singleton] at hImg
      exact hf_eq.trans (congrArg (insert (inGuard e_a)) hImg)

    
    have hPairIdxUniq : ∀ (k : ℕ) (hk : k + 1 < ev_pq.length),
        ({ev_pq[k]'(Nat.lt_of_succ_lt hk), ev_pq[k + 1]'hk} : Finset (Fin N_pos.n)) =
          {x₀, x₁} → k = k₀ := by
      intro k hk hEq
      have hmem_k : ev_pq[k]'(Nat.lt_of_succ_lt hk) ∈ ({x₀, x₁} : Finset _) := by
        rw [← hEq]; simp
      have hmem_k1 : ev_pq[k + 1]'hk ∈ ({x₀, x₁} : Finset _) := by
        rw [← hEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_k hmem_k1
      have hk_or : k = k₀ ∨ k = k₀ + 1 := by
        rcases hmem_k with h | h
        · exact Or.inl ((hev_nd.getElem_inj_iff (hi := Nat.lt_of_succ_lt hk)
            (hj := Nat.lt_of_succ_lt hk₀)).mp h)
        · exact Or.inr ((hev_nd.getElem_inj_iff (hi := Nat.lt_of_succ_lt hk) (hj := hk₀)).mp h)
      have hk1_or : k + 1 = k₀ ∨ k + 1 = k₀ + 1 := by
        rcases hmem_k1 with h | h
        · exact Or.inl ((hev_nd.getElem_inj_iff (hi := hk) (hj := Nat.lt_of_succ_lt hk₀)).mp h)
        · exact Or.inr ((hev_nd.getElem_inj_iff (hi := hk) (hj := hk₀)).mp h)
      omega

    
    have hOffSecNil : ∀ tp' ∈ secTris,
        ¬ (({p, q} : Finset (Fin E)) ⊆ triSetE tp') →
        (tets22Of tp').filter (fun t => decide (f ⊆ zhTetFinset t)) ++
        (tets13Of tp').filter (fun t => decide (f ⊆ zhTetFinset t)) = [] := by
      intro tp' _ hnot_sub
      have hSub23 : ({r_of tp'.1.2.1, r_of tp'.1.2.2} : Finset (Fin N_raw.n)) ⊆ F_sec tp' :=
        Finset.subset_insert (r_of tp'.1.1) _
      have hpull : S_raw ⊆ F_sec tp' → ({p, q} : Finset (Fin E)) ⊆ triSetE tp' := by
        intro hS
        rw [hSraw_pq] at hS
        have hImg : ({p, q} : Finset (Fin E)).image r_of ⊆ (triSetE tp').image r_of := by
          intro r hr
          simp only [Finset.mem_image] at hr ⊢
          rcases hr with ⟨e, he, rfl⟩
          have hr_F : r_of e ∈ F_sec tp' := by
            rw [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl <;> exact hS (by simp)
          simp only [F_sec, Finset.mem_insert, Finset.mem_singleton] at hr_F
          rcases hr_F with h | h | h
          · exact ⟨tp'.1.1, by simp [triSetE], h.symm⟩
          · exact ⟨tp'.1.2.1, by simp [triSetE], h.symm⟩
          · exact ⟨tp'.1.2.2, by simp [triSetE], h.symm⟩
        exact (Finset.image_subset_image_iff hr_inj).mp hImg
      rw [List.append_eq_nil_iff]
      constructor <;> rw [List.filter_eq_nil_iff] <;> intro t' ht' hdec
      · obtain ⟨_, _, _, _, hwx', hwy'⟩ := hHit22_props ht' (of_decide_eq_true hdec)
        exact hnot_sub (hpull (Finset.Subset.trans (hSub_of_carr hwx' hwy') hSub23))
      · obtain ⟨_, _, _, _, _, _, hwx', hwy'⟩ := hHit13_props ht' (of_decide_eq_true hdec)
        exact hnot_sub (hpull (hSub_of_carr hwx' hwy'))

    
    have hTets22_eval : ∀ tp' ∈ secTris,
        p = tp'.1.2.1 → q = tp'.1.2.2 →
        (e_a = tp'.1.1 ∨ e_a = p) →
        (tets22Of tp').filter (fun t => decide (f ⊆ zhTetFinset t)) =
          [kstOrientFix (inGuard tp'.1.1, inGuard p, inNpos x₁, inNpos x₀) (effParOf tp')] := by
      intro tp' _ hp1 hq2 hea_or
      dsimp only [tets22Of]
      rw [List.filter_map, Function.comp_def]
      have hk₀_sub : k₀ < ev_pq.length - 1 := by omega
      have hlen_eq : (pfgsEdgeChain N_raw N_pos π_pos (r_of tp'.1.2.1) (r_of tp'.1.2.2)).length - 1 =
          ev_pq.length - 1 := by rw [← hp1, ← hq2]
      let j₀ : Fin ((pfgsEdgeChain N_raw N_pos π_pos (r_of tp'.1.2.1) (r_of tp'.1.2.2)).length - 1) :=
        ⟨k₀, hlen_eq.symm ▸ hk₀_sub⟩
      have hHit_j₀ :
          decide (f ⊆ zhTetFinset
            (kstOrientFix (inGuard tp'.1.1, inGuard tp'.1.2.1,
              inNpos ((pfgsEdgeChain N_raw N_pos π_pos (r_of tp'.1.2.1) (r_of tp'.1.2.2))[j₀.val + 1]'(Nat.add_lt_of_lt_sub j₀.isLt)),
              inNpos ((pfgsEdgeChain N_raw N_pos π_pos (r_of tp'.1.2.1) (r_of tp'.1.2.2))[j₀.val]'(Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub j₀.isLt))))
              (effParOf tp'))) = true := by
        rw [decide_eq_true_eq, hOrientFix_finset, hf_x01]
        subst hp1; subst hq2
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
        rcases hz with rfl | rfl | rfl
        · rcases hea_or with rfl | rfl <;> simp
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inl rfl))
      have hFiltJ : (List.finRange ((pfgsEdgeChain N_raw N_pos π_pos (r_of tp'.1.2.1) (r_of tp'.1.2.2)).length - 1)).filter
          (fun j : Fin ((pfgsEdgeChain N_raw N_pos π_pos (r_of tp'.1.2.1) (r_of tp'.1.2.2)).length - 1) => decide (f ⊆ zhTetFinset
            (kstOrientFix (inGuard tp'.1.1, inGuard tp'.1.2.1,
              inNpos ((pfgsEdgeChain N_raw N_pos π_pos (r_of tp'.1.2.1) (r_of tp'.1.2.2))[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)),
              inNpos ((pfgsEdgeChain N_raw N_pos π_pos (r_of tp'.1.2.1) (r_of tp'.1.2.2))[j.val]'(Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub j.isLt))))
              (effParOf tp')))) = [j₀] := by
        refine hFilterLen1 (List.nodup_finRange _) (List.mem_finRange j₀) hHit_j₀ ?_
        intro j _ hdec
        have hf_sub := of_decide_eq_true hdec
        rw [hOrientFix_finset] at hf_sub
        have hx₀_in := hf_sub (by rw [hf_x01]; simp : inNpos x₀ ∈ f)
        have hx₁_in := hf_sub (by rw [hf_x01]; simp : inNpos x₁ ∈ f)
        subst hp1; subst hq2
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx₀_in hx₁_in
        have hj_lt : j.val + 1 < ev_pq.length := Nat.add_lt_of_lt_sub j.isLt
        have hx₀_p : x₀ ∈ ({ev_pq[j.val]'(Nat.lt_of_succ_lt hj_lt), ev_pq[j.val + 1]'hj_lt} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hx₀_in with h | h | h | h
          · exact absurd h.symm (hDisjGN _ _)
          · exact absurd h.symm (hDisjGN _ _)
          · exact Or.inr (hInjN h)
          · exact Or.inl (hInjN h)
        have hx₁_p : x₁ ∈ ({ev_pq[j.val]'(Nat.lt_of_succ_lt hj_lt), ev_pq[j.val + 1]'hj_lt} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hx₁_in with h | h | h | h
          · exact absurd h.symm (hDisjGN _ _)
          · exact absurd h.symm (hDisjGN _ _)
          · exact Or.inr (hInjN h)
          · exact Or.inl (hInjN h)
        have hsub_pair : ({x₀, x₁} : Finset _) ⊆
            {ev_pq[j.val]'(Nat.lt_of_succ_lt hj_lt), ev_pq[j.val + 1]'hj_lt} := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hEq_pair : ({ev_pq[j.val]'(Nat.lt_of_succ_lt hj_lt), ev_pq[j.val + 1]'hj_lt} : Finset _) =
            {x₀, x₁} :=
          (Finset.eq_of_subset_of_card_le hsub_pair
            (le_trans Finset.card_le_two (by rw [Finset.card_pair hx01_ne]))).symm
        exact Fin.ext (hPairIdxUniq j.val hj_lt hEq_pair)
      rw [hFiltJ, List.map_singleton]
      subst hp1; subst hq2
      rfl

    have hTets13_eval : ∀ tp' ∈ secTris,
        ({p, q} : Finset (Fin E)) ⊆ triSetE tp' →
        ((e_a ≠ tp'.1.1 →
          (tets13Of tp').filter (fun t => decide (f ⊆ zhTetFinset t)) = []) ∧
         (e_a = tp'.1.1 →
          ∃ f'_hit ∈ subTrisOf (F_sec tp'),
            (tets13Of tp').filter (fun t => decide (f ⊆ zhTetFinset t)) = [g13 e_a f'_hit] ∧
            ({x₀, x₁} : Finset (Fin N_pos.n)) ⊆ pbtcTriFinset f'_hit ∧
            (if pbtcTriHasDirEdge (T_eff tp') p q then
               pbtcTriHasDirEdge f'_hit x₀ x₁ = true
             else
               pbtcTriHasDirEdge f'_hit x₁ x₀ = true))) := by
      intro tp' htp' hpq_sub'
      constructor
      · intro hne_ea
        rw [List.filter_eq_nil_iff]
        intro t' ht' hdec
        obtain ⟨hea_eq, _⟩ := hHit13_props ht' (of_decide_eq_true hdec)
        exact hne_ea hea_eq
      · intro hea_eq
        obtain ⟨_, _, _, _, hHitFn, _⟩ := hSecEdgeInst tp' htp' hpq_sub'
        obtain ⟨f'_hit, hf'_mem, hf'_filt, hf'_dir⟩ := hHitFn k₀ hk₀
        have hf'_sub : ({x₀, x₁} : Finset (Fin N_pos.n)) ⊆ pbtcTriFinset f'_hit := by
          have hm : f'_hit ∈ (subTrisOf (F_sec tp')).filter (fun f' =>
              decide (({x₀, x₁} : Finset (Fin N_pos.n)) ⊆ pbtcTriFinset f')) := by
            rw [hf'_filt]; simp
          exact of_decide_eq_true (List.mem_filter.mp hm).2
        refine ⟨f'_hit, hf'_mem, ?_, hf'_sub, hf'_dir⟩
        dsimp only [tets13Of]
        rw [List.filter_map]
        have hfn : ((fun t => decide (f ⊆ zhTetFinset t)) ∘ g13 tp'.1.1) =
            (fun f' => decide (({x₀, x₁} : Finset (Fin N_pos.n)) ⊆ pbtcTriFinset f')) := by
          funext f'
          apply Bool.eq_iff_iff.mpr
          simp only [Function.comp_apply, decide_eq_true_eq]
          constructor
          · intro hsub z hz
            have hz_in : inNpos z ∈ zhTetFinset (g13 tp'.1.1 f') := by
              apply hsub
              rw [hf_x01]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
              rcases hz with rfl | rfl <;> simp
            simp only [g13, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz_in
            simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton]
            rcases hz_in with h | h | h | h
            · exact absurd h.symm (hDisjGN _ _)
            · exact Or.inl (hInjN h)
            · exact Or.inr (Or.inr (hInjN h))
            · exact Or.inr (Or.inl (hInjN h))
          · intro hsub w hw
            rw [hf_x01, hea_eq] at hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            simp only [g13, zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
            rcases hw with rfl | rfl | rfl
            · exact Or.inl rfl
            · have hx_in := hsub (by simp : x₀ ∈ ({x₀, x₁} : Finset _))
              simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx_in
              rcases hx_in with h | h | h <;> simp [h]
            · have hy_in := hsub (by simp : x₁ ∈ ({x₀, x₁} : Finset _))
              simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hy_in
              rcases hy_in with h | h | h <;> simp [h]
        rw [hfn, hf'_filt, List.map_singleton, hea_eq]

    have hG13_finset_x01 : ∀ (f' : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n) (z : Fin N_pos.n),
        pbtcTriFinset f' = insert z {x₀, x₁} →
        zhTetFinset (g13 e_a f') = insert (inNpos z) f := by
      intro f' z hz_eq
      rw [hf_x01]
      exact hG13_finset_gen (inGuard e_a) inNpos f' z x₀ x₁ hz_eq

    
    rcases hea_dichot with hea_eq_p | hea_lt_p
    · 
      
      
      have hpq_surf_edge : ({p, q} : Finset (Fin E)) ∈
          surf2Edges E (secTris.map triSetE) := by
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Finset.card_pair hpq_ne,
          ⟨triSetE tp₀, List.mem_map.mpr ⟨tp₀, htp₀_mem, rfl⟩, hpq_sub_tp₀⟩⟩
      have hSecFiltLen2 :
          (secTris.filter (fun tp => decide (({p, q} : Finset (Fin E)) ⊆ triSetE tp))).length = 2 :=
        hSecEdge2 ({p, q} : Finset (Fin E)) hpq_surf_edge
      have hSecFiltNd :
          (secTris.filter (fun tp => decide (({p, q} : Finset (Fin E)) ⊆ triSetE tp))).Nodup :=
        hSecNodup.filter _
      obtain ⟨tp₁, tp₂, hSecFilt_eq, htp12_ne, htp₁_mem, hpq_tp₁, htp₂_mem, hpq_tp₂⟩ :
          ∃ tp₁ tp₂,
            secTris.filter (fun tp => decide (({p, q} : Finset (Fin E)) ⊆ triSetE tp)) =
              [tp₁, tp₂] ∧
            tp₁ ≠ tp₂ ∧
            tp₁ ∈ secTris ∧ ({p, q} : Finset (Fin E)) ⊆ triSetE tp₁ ∧
            tp₂ ∈ secTris ∧ ({p, q} : Finset (Fin E)) ⊆ triSetE tp₂ := by
        cases hF : secTris.filter (fun tp => decide (({p, q} : Finset (Fin E)) ⊆ triSetE tp)) with
        | nil => rw [hF] at hSecFiltLen2; simp at hSecFiltLen2
        | cons a tl =>
          cases tl with
          | nil => rw [hF] at hSecFiltLen2; simp at hSecFiltLen2
          | cons b tl2 =>
            cases tl2 with
            | nil =>
              rw [hF] at hSecFiltNd
              have hab_ne : a ≠ b := by
                rcases List.nodup_cons.mp hSecFiltNd with ⟨ha_not, _⟩
                exact fun hEq => ha_not (by simp [hEq])
              have ha_mem : a ∈ secTris.filter (fun tp => decide (({p, q} : Finset (Fin E)) ⊆ triSetE tp)) := by
                rw [hF]; simp
              have hb_mem : b ∈ secTris.filter (fun tp => decide (({p, q} : Finset (Fin E)) ⊆ triSetE tp)) := by
                rw [hF]; simp
              rcases List.mem_filter.mp ha_mem with ⟨ha_s, ha_d⟩
              rcases List.mem_filter.mp hb_mem with ⟨hb_s, hb_d⟩
              exact ⟨a, b, rfl, hab_ne, ha_s, of_decide_eq_true ha_d, hb_s, of_decide_eq_true hb_d⟩
            | cons _ _ => rw [hF] at hSecFiltLen2; simp at hSecFiltLen2

      
      have hLatSecSpec : ∀ tp' ∈ secTris,
          ({p, q} : Finset (Fin E)) ⊆ triSetE tp' →
          ∃ (t_hit : Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) (d_hit : Fin N_tot),
            (tets22Of tp').filter (fun t => decide (f ⊆ zhTetFinset t)) ++
              (tets13Of tp').filter (fun t => decide (f ⊆ zhTetFinset t)) = [t_hit] ∧
            zhTetFinset t_hit = insert d_hit f ∧
            d_hit ∉ f ∧
            (if pbtcTriHasDirEdge (T_eff tp') p q then
               zhTetHasOrientedFace t_hit (inGuard e_a) (inNpos x₀) (inNpos x₁) = true
             else
               zhTetHasOrientedFace t_hit (inGuard e_a) (inNpos x₁) (inNpos x₀) = true) ∧
            ((p = tp'.1.1 ∧
              ∃ (f'_hit : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n) (z_hit : Fin N_pos.n),
                f'_hit ∈ subTrisOf (F_sec tp') ∧
                pbtcTriFinset f'_hit = insert z_hit {x₀, x₁} ∧
                d_hit = inNpos z_hit) ∨
             (p = tp'.1.2.1 ∧ q = tp'.1.2.2 ∧ d_hit = inGuard tp'.1.1)) := by
        intro tp' htp' hpq_sub'
        obtain ⟨hlt01', hlt12'⟩ := hSecLt tp' htp'
        have hp_mem' := hpq_sub' (by simp : p ∈ ({p, q} : Finset (Fin E)))
        have hq_mem' := hpq_sub' (by simp : q ∈ ({p, q} : Finset (Fin E)))
        simp only [triSetE, Finset.mem_insert, Finset.mem_singleton] at hp_mem' hq_mem'
        have hPosCases : p = tp'.1.1 ∨ (p = tp'.1.2.1 ∧ q = tp'.1.2.2) := by
          rcases hp_mem' with rfl | rfl | rfl
          · exact Or.inl rfl
          · right
            refine ⟨rfl, ?_⟩
            rcases hq_mem' with hq0 | hq1 | hq2
            · exact absurd (hq0 ▸ hpq_lt) (not_lt.mpr (le_of_lt hlt01'))
            · exact absurd hq1.symm hpq_ne
            · exact hq2
          · exfalso
            rcases hq_mem' with hq0 | hq1 | hq2
            · exact absurd (lt_trans hpq_lt (hq0 ▸ lt_trans hlt01' hlt12')) (lt_irrefl _)
            · exact absurd (lt_trans hpq_lt (hq1 ▸ hlt12')) (lt_irrefl _)
            · exact hpq_ne hq2.symm
        rcases hPosCases with hp_eq_0 | ⟨hp_eq_1, hq_eq_2⟩
        · 
          have h22_nil : (tets22Of tp').filter (fun t => decide (f ⊆ zhTetFinset t)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro t' ht' hdec
            obtain ⟨_, _, _, _, hwx', hwy'⟩ := hHit22_props ht' (of_decide_eq_true hdec)
            have hS_sub := hSub_of_carr hwx' hwy'
            have hrp_in : r_of p ∈ ({r_of tp'.1.2.1, r_of tp'.1.2.2} : Finset _) :=
              hS_sub (by rw [hSraw_pq]; simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hrp_in
            rcases hrp_in with h | h
            · have := hr_inj h; rw [hp_eq_0] at this; exact (ne_of_lt hlt01') this
            · have := hr_inj h; rw [hp_eq_0] at this; exact (ne_of_lt (lt_trans hlt01' hlt12')) this
          obtain ⟨f'_hit, hf'_mem, hf'_filt13, hf'_sub, hf'_dir⟩ :=
            (hTets13_eval tp' htp' hpq_sub').2 (hea_eq_p.trans hp_eq_0)
          have hf'_bdry_mem : f'_hit ∈ pfgsOrientedBdryFaces N_pos := (List.mem_filter.mp hf'_mem).1
          obtain ⟨z_hit, hz_not, hz_set⟩ :=
            hTriThirdVert f'_hit hx01_ne hf'_sub (hBdryFaceCard3 hf'_bdry_mem)
          have hd_not : inNpos z_hit ∉ f := by
            rw [hf_x01]
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_not
            exact ⟨(hDisjGN _ _).symm, hInjN.ne hz_not.1, hInjN.ne hz_not.2⟩
          refine ⟨g13 e_a f'_hit, inNpos z_hit, ?_, hG13_finset_x01 f'_hit z_hit hz_set,
            hd_not, ?_, Or.inl ⟨hp_eq_0, f'_hit, z_hit, hf'_mem, hz_set, rfl⟩⟩
          · rw [h22_nil, List.nil_append, hf'_filt13]
          · cases hd : pbtcTriHasDirEdge (T_eff tp') p q
            · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hf'_dir ⊢
              exact hG13_orient e_a f'_hit hf'_dir
            · simp only [hd, ↓reduceIte] at hf'_dir ⊢
              exact hG13_orient e_a f'_hit hf'_dir
        · 
          have hea_ne_0 : e_a ≠ tp'.1.1 := by
            rw [hea_eq_p, hp_eq_1]; exact ne_of_gt hlt01'
          have h13_nil : (tets13Of tp').filter (fun t => decide (f ⊆ zhTetFinset t)) = [] :=
            (hTets13_eval tp' htp' hpq_sub').1 hea_ne_0
          have h22_one := hTets22_eval tp' htp' hp_eq_1 hq_eq_2 (Or.inr hea_eq_p)
          let t_hit := kstOrientFix (inGuard tp'.1.1, inGuard p, inNpos x₁, inNpos x₀) (effParOf tp')
          have ht_set : zhTetFinset t_hit = insert (inGuard tp'.1.1) f := by
            dsimp only [t_hit]
            rw [hOrientFix_finset, hf_x01, hea_eq_p]
            exact (hTet22_set_eq _ _ _ _).1
          have hd_not : inGuard tp'.1.1 ∉ f := by
            rw [hf_x01]
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hInjG.ne hea_ne_0.symm, hDisjGN _ _, hDisjGN _ _⟩
          have ht_ori :
              if pbtcTriHasDirEdge (T_eff tp') p q then
                zhTetHasOrientedFace t_hit (inGuard e_a) (inNpos x₀) (inNpos x₁) = true
              else
                zhTetHasOrientedFace t_hit (inGuard e_a) (inNpos x₁) (inNpos x₀) = true := by
            rw [hea_eq_p]
            by_cases hEff_t : effParOf tp' = true
            · have hdir_false : pbtcTriHasDirEdge (tp'.1.1, tp'.1.2.2, tp'.1.2.1) p q = false := by
                apply Bool.eq_false_iff.mpr
                intro htrue
                have hqp_true : pbtcTriHasDirEdge (tp'.1.1, tp'.1.2.2, tp'.1.2.1) q p = true := by
                  simp [pbtcTriHasDirEdge, hp_eq_1, hq_eq_2]
                have h3 : (pbtcTriFinset (tp'.1.1, tp'.1.2.2, tp'.1.2.1)).card = 3 :=
                  hDistinct_card3 (ne_of_lt (lt_trans hlt01' hlt12')) (ne_of_lt hlt01')
                    (ne_of_gt hlt12')
                exact hTriNoBothDir _ h3 ⟨htrue, hqp_true⟩
              simp [t_hit, T_eff, hEff_t, hdir_false, kstOrientFix, zhTetHasOrientedFace,
                zhEvenCycle3]
            · have hEff_f : effParOf tp' = false := Bool.eq_false_iff.mpr hEff_t
              have hdir_true : pbtcTriHasDirEdge tp'.1 p q = true := by
                simp [pbtcTriHasDirEdge, hp_eq_1, hq_eq_2]
              simp [t_hit, T_eff, hEff_f, hdir_true, kstOrientFix, zhTetHasOrientedFace,
                zhEvenCycle3]
          refine ⟨t_hit, inGuard tp'.1.1, ?_, ht_set, hd_not, ht_ori,
            Or.inr ⟨hp_eq_1, hq_eq_2, rfl⟩⟩
          rw [h22_one, h13_nil, List.append_nil]

      obtain ⟨t_A, d_A, hFiltA, htA_set, hdA_not, hOriA, hBrA⟩ :=
        hLatSecSpec tp₁ htp₁_mem hpq_tp₁
      obtain ⟨t_B, d_B, hFiltB, htB_set, hdB_not, hOriB, hBrB⟩ :=
        hLatSecSpec tp₂ htp₂_mem hpq_tp₂

      have hTG_ab : T_filt = [t_A, t_B] := by
        rw [hTG_filt,
          hFlatMapFilter secTris (fun tp => decide (({p, q} : Finset (Fin E)) ⊆ triSetE tp)) _
            (fun tp htp hdec => hOffSecNil tp htp (of_decide_eq_false hdec)),
          hSecFilt_eq]
        simp only [List.flatMap_cons, List.flatMap_nil, hFiltA, hFiltB]
        rfl

      
      have hd_ne : d_A ≠ d_B := by
        intro hd_eq
        rcases hBrA with ⟨hp1_0, f'₁, z₁, hf'₁_sub, hz₁_set, rfl⟩ | ⟨hp1_1, hq1_2, rfl⟩ <;>
          rcases hBrB with ⟨hp2_0, f'₂, z₂, hf'₂_sub, hz₂_set, rfl⟩ | ⟨hp2_1, hq2_2, rfl⟩
        · 
          have hz_eq : z₁ = z₂ := hInjN hd_eq
          have hSetEq : pbtcTriFinset f'₁ = pbtcTriFinset f'₂ := by
            rw [hz₁_set, hz₂_set, hz_eq]
          rcases List.mem_filter.mp hf'₁_sub with ⟨hf'₁_bdry, hf'₁_c⟩
          rcases List.mem_filter.mp hf'₂_sub with ⟨hf'₂_bdry, hf'₂_c⟩
          have hf'_same : f'₁ = f'₂ := hBdrySetInj f'₁ hf'₁_bdry f'₂ hf'₂_bdry hSetEq
          subst hf'_same
          obtain ⟨h1a, h1b, h1c⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hf'₁_c
          obtain ⟨h2a, h2b, h2c⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hf'₂_c
          have hImg1 : π_pos '' zhSimplexCarrier N_pos.n {f'₁.1, f'₁.2.1, f'₁.2.2} ⊆
              zhSimplexCarrier N_raw.n (F_sec tp₁) := by
            refine hSimplexImgSub ?_
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> assumption
          have hImg2 : π_pos '' zhSimplexCarrier N_pos.n {f'₁.1, f'₁.2.1, f'₁.2.2} ⊆
              zhSimplexCarrier N_raw.n (F_sec tp₂) := by
            refine hSimplexImgSub ?_
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> assumption
          obtain ⟨F_u, _, hFu_uniq⟩ := hSub3 f'₁ hf'₁_bdry
          have hF1 : F_sec tp₁ = F_u := hFu_uniq (F_sec tp₁) ⟨(hr_sec tp₁ htp₁_mem).1, hImg1⟩
          have hF2 : F_sec tp₂ = F_u := hFu_uniq (F_sec tp₂) ⟨(hr_sec tp₂ htp₂_mem).1, hImg2⟩
          have hImgEq : (triSetE tp₁).image r_of = (triSetE tp₂).image r_of := by
            simpa [F_sec, triSetE] using hF1.trans hF2.symm
          exact htp12_ne (hSecSetInj tp₁ htp₁_mem tp₂ htp₂_mem (Finset.image_injective hr_inj hImgEq))
        · exact hDisjGN _ _ hd_eq.symm
        · exact hDisjGN _ _ hd_eq
        · 
          have h0_eq : tp₁.1.1 = tp₂.1.1 := hInjG hd_eq
          have hSetEq : triSetE tp₁ = triSetE tp₂ := by
            dsimp only [triSetE]
            rw [h0_eq, ← hp1_1, ← hq1_2, ← hp2_1, ← hq2_2]
          exact htp12_ne (hSecSetInj tp₁ htp₁_mem tp₂ htp₂_mem hSetEq)

      
      have hNoTeffClash : ∀ u v : Fin E,
          ¬ (pbtcTriHasDirEdge (T_eff tp₁) u v = true ∧
             pbtcTriHasDirEdge (T_eff tp₂) u v = true) := by
        intro u v ⟨hd1, hd2⟩
        dsimp only [T_eff, effParOf] at hd1 hd2
        cases isInner
        · simp only [Bool.false_eq_true, ↓reduceIte] at hd1 hd2
          rw [hTriDirFlip tp₁.1.1 tp₁.1.2.1 tp₁.1.2.2 u v tp₁.2] at hd1
          rw [hTriDirFlip tp₂.1.1 tp₂.1.2.1 tp₂.1.2.2 u v tp₂.2] at hd2
          exact hSecNoClash tp₁ htp₁_mem tp₂ htp₂_mem htp12_ne v u ⟨hd1, hd2⟩
        · simp only [↓reduceIte] at hd1 hd2
          exact hSecNoClash tp₁ htp₁_mem tp₂ htp₂_mem htp12_ne u v ⟨hd1, hd2⟩

      obtain ⟨hDirOr1, _, _, _, _, _⟩ := hSecEdgeInst tp₁ htp₁_mem hpq_tp₁
      obtain ⟨hDirOr2, _, _, _, _, _⟩ := hSecEdgeInst tp₂ htp₂_mem hpq_tp₂
      have hOppAB :
          (zhTetHasOrientedFace t_A (inGuard e_a) (inNpos x₀) (inNpos x₁) = true ∧
           zhTetHasOrientedFace t_B (inGuard e_a) (inNpos x₁) (inNpos x₀) = true) ∨
          (zhTetHasOrientedFace t_A (inGuard e_a) (inNpos x₁) (inNpos x₀) = true ∧
           zhTetHasOrientedFace t_B (inGuard e_a) (inNpos x₀) (inNpos x₁) = true) := by
        cases hd1 : pbtcTriHasDirEdge (T_eff tp₁) p q <;>
          cases hd2 : pbtcTriHasDirEdge (T_eff tp₂) p q
        · exfalso
          have hqp1 : pbtcTriHasDirEdge (T_eff tp₁) q p = true := by
            rcases hDirOr1 with h | h
            · rw [hd1] at h; cases h
            · exact h
          have hqp2 : pbtcTriHasDirEdge (T_eff tp₂) q p = true := by
            rcases hDirOr2 with h | h
            · rw [hd2] at h; cases h
            · exact h
          exact hNoTeffClash q p ⟨hqp1, hqp2⟩
        · right
          simp only [hd1, Bool.false_eq_true, ↓reduceIte] at hOriA
          simp only [hd2, ↓reduceIte] at hOriB
          exact ⟨hOriA, hOriB⟩
        · left
          simp only [hd1, ↓reduceIte] at hOriA
          simp only [hd2, Bool.false_eq_true, ↓reduceIte] at hOriB
          exact ⟨hOriA, hOriB⟩
        · exfalso
          exact hNoTeffClash p q ⟨hd1, hd2⟩

      exact hFinish x₀ x₁ t_A t_B d_A d_B hx01_ne hf_x01 (Or.inl hTG_ab)
        htA_set htB_set hdA_not hdB_not hd_ne hOppAB

    · 
      
      
      have hPinTuple : ∀ tp' ∈ secTris,
          ({p, q} : Finset (Fin E)) ⊆ triSetE tp' →
          (e_a = tp'.1.1 ∨ e_a = tp'.1.2.1) →
          tp'.1 = (e_a, p, q) := by
        intro tp' htp' hpq_sub' hea_01'
        obtain ⟨hlt01', hlt12'⟩ := hSecLt tp' htp'
        have hp_in := hpq_sub' (by simp : p ∈ ({p, q} : Finset (Fin E)))
        have hq_in := hpq_sub' (by simp : q ∈ ({p, q} : Finset (Fin E)))
        simp only [triSetE, Finset.mem_insert, Finset.mem_singleton] at hp_in hq_in
        have hea_0 : e_a = tp'.1.1 := by
          rcases hea_01' with h0 | h1
          · exact h0
          · exfalso
            rw [h1] at hea_lt_p
            rcases hp_in with hp0 | hp1 | hp2
            · exact absurd (lt_trans hlt01' hea_lt_p) (by rw [hp0]; exact lt_irrefl _)
            · exact (ne_of_lt hea_lt_p) hp1.symm
            · rcases hq_in with hq0 | hq1 | hq2
              · exact absurd (lt_trans hpq_lt (hq0 ▸ hp2 ▸ lt_trans hlt01' hlt12')) (lt_irrefl _)
              · exact absurd (lt_trans hpq_lt (hq1 ▸ hp2 ▸ hlt12')) (lt_irrefl _)
              · exact hpq_ne (hp2.trans hq2.symm)
        have hp_1 : p = tp'.1.2.1 := by
          rcases hp_in with hp0 | hp1 | hp2
          · exact absurd (hea_0.trans hp0.symm) (ne_of_lt hea_lt_p)
          · exact hp1
          · exfalso
            rcases hq_in with hq0 | hq1 | hq2
            · exact absurd (lt_trans hpq_lt (hq0 ▸ hp2 ▸ lt_trans hlt01' hlt12')) (lt_irrefl _)
            · exact absurd (lt_trans hpq_lt (hq1 ▸ hp2 ▸ hlt12')) (lt_irrefl _)
            · exact hpq_ne (hp2.trans hq2.symm)
        have hq_2 : q = tp'.1.2.2 := by
          rcases hq_in with hq0 | hq1 | hq2
          · exact absurd (lt_trans hea_lt_p hpq_lt) (by rw [hea_0, hq0]; exact lt_irrefl _)
          · exact absurd hpq_lt (by rw [hp_1, hq1]; exact lt_irrefl _)
          · exact hq2
        rcases tp' with ⟨⟨a₀, a₁, a₂⟩, b⟩
        dsimp only at hea_0 hp_1 hq_2 ⊢
        rw [hea_0, hp_1, hq_2]

      have htp₀_tuple : tp₀.1 = (e_a, p, q) := by
        have hea_01_0 : e_a = tp₀.1.1 ∨ e_a = tp₀.1.2.1 := by
          rcases ht₀_sec with ⟨ht₀_22, _⟩ | ⟨ht₀_13, _⟩
          · exact (hHit22_props ht₀_22 hf_t₀).1
          · exact Or.inl (hHit13_props ht₀_13 hf_t₀).1
        exact hPinTuple tp₀ htp₀_mem hpq_sub_tp₀ hea_01_0

      have hNoOther2B : ∀ tp' ∈ secTris, tp' ≠ tp₀ →
          (tets22Of tp').filter (fun t => decide (f ⊆ zhTetFinset t)) ++
          (tets13Of tp').filter (fun t => decide (f ⊆ zhTetFinset t)) = [] := by
        intro tp' htp' hne_tp
        by_cases hpq_sub' : ({p, q} : Finset (Fin E)) ⊆ triSetE tp'
        · rw [List.append_eq_nil_iff]
          constructor <;> rw [List.filter_eq_nil_iff] <;> intro t' ht' hdec
          · obtain ⟨hea_01', _⟩ := hHit22_props ht' (of_decide_eq_true hdec)
            have htup' := hPinTuple tp' htp' hpq_sub' hea_01'
            have hSetEq : triSetE tp' = triSetE tp₀ := by
              dsimp only [triSetE]; rw [htup', htp₀_tuple]
            exact hne_tp (hSecSetInj tp' htp' tp₀ htp₀_mem hSetEq)
          · obtain ⟨hea_0', _⟩ := hHit13_props ht' (of_decide_eq_true hdec)
            have htup' := hPinTuple tp' htp' hpq_sub' (Or.inl hea_0')
            have hSetEq : triSetE tp' = triSetE tp₀ := by
              dsimp only [triSetE]; rw [htup', htp₀_tuple]
            exact hne_tp (hSecSetInj tp' htp' tp₀ htp₀_mem hSetEq)
        · exact hOffSecNil tp' htp' hpq_sub'

      have hea_0 : tp₀.1.1 = e_a := congrArg Prod.fst htp₀_tuple
      have hp_1 : tp₀.1.2.1 = p := congrArg (fun z => z.2.1) htp₀_tuple
      have hq_2 : tp₀.1.2.2 = q := congrArg (fun z => z.2.2) htp₀_tuple

      let t_22 := kstOrientFix (inGuard e_a, inGuard p, inNpos x₁, inNpos x₀) (effParOf tp₀)
      have h22_tp₀ : (tets22Of tp₀).filter (fun t => decide (f ⊆ zhTetFinset t)) = [t_22] := by
        have h := hTets22_eval tp₀ htp₀_mem hp_1.symm hq_2.symm (Or.inl hea_0.symm)
        rwa [hea_0] at h

      obtain ⟨f'_0, hf'_0_mem, h13_tp₀, hf'_0_sub, hf'_0_dir⟩ :=
        (hTets13_eval tp₀ htp₀_mem hpq_sub_tp₀).2 hea_0.symm
      let t_13 := g13 e_a f'_0

      have hTG_2B : T_filt = [t_22, t_13] := by
        rw [hTG_filt, hFlatMapSingle secTris tp₀ _ hSecNodup htp₀_mem hNoOther2B,
          h22_tp₀, h13_tp₀]
        rfl

      have ht22_set : zhTetFinset t_22 = insert (inGuard p) f := by
        dsimp only [t_22]
        rw [hOrientFix_finset, hf_x01]
        exact (hTet22_set_eq _ _ _ _).2
      have hdp_not : inGuard p ∉ f := by
        rw [hf_x01]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hInjG.ne (ne_of_gt hea_lt_p), hDisjGN _ _, hDisjGN _ _⟩

      have hf'_0_bdry : f'_0 ∈ pfgsOrientedBdryFaces N_pos := (List.mem_filter.mp hf'_0_mem).1
      obtain ⟨z_0, hz_0_not, hz_0_set⟩ :=
        hTriThirdVert f'_0 hx01_ne hf'_0_sub (hBdryFaceCard3 hf'_0_bdry)
      have ht13_set : zhTetFinset t_13 = insert (inNpos z_0) f :=
        hG13_finset_x01 f'_0 z_0 hz_0_set
      have hdz_not : inNpos z_0 ∉ f := by
        rw [hf_x01]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_0_not
        exact ⟨(hDisjGN _ _).symm, hInjN.ne hz_0_not.1, hInjN.ne hz_0_not.2⟩

      have hOpp2B :
          (zhTetHasOrientedFace t_22 (inGuard e_a) (inNpos x₀) (inNpos x₁) = true ∧
           zhTetHasOrientedFace t_13 (inGuard e_a) (inNpos x₁) (inNpos x₀) = true) ∨
          (zhTetHasOrientedFace t_22 (inGuard e_a) (inNpos x₁) (inNpos x₀) = true ∧
           zhTetHasOrientedFace t_13 (inGuard e_a) (inNpos x₀) (inNpos x₁) = true) := by
        by_cases hEff_t : effParOf tp₀ = true
        · left
          have hdir_false : pbtcTriHasDirEdge (tp₀.1.1, tp₀.1.2.2, tp₀.1.2.1) p q = false := by
            rw [hea_0, hp_1, hq_2]
            apply Bool.eq_false_iff.mpr
            intro htrue
            have hqp_true : pbtcTriHasDirEdge (e_a, q, p) q p = true := by
              simp [pbtcTriHasDirEdge]
            have h3 : (pbtcTriFinset (e_a, q, p)).card = 3 :=
              hDistinct_card3 (ne_of_lt (lt_trans hea_lt_p hpq_lt)) (ne_of_lt hea_lt_p)
                (ne_of_gt hpq_lt)
            exact hTriNoBothDir _ h3 ⟨htrue, hqp_true⟩
          simp only [T_eff, hEff_t, ↓reduceIte, hdir_false, Bool.false_eq_true] at hf'_0_dir
          refine ⟨?_, hG13_orient e_a f'_0 hf'_0_dir⟩
          simp [t_22, hEff_t, kstOrientFix, zhTetHasOrientedFace, zhEvenCycle3]
        · right
          have hEff_f : effParOf tp₀ = false := Bool.eq_false_iff.mpr hEff_t
          have hdir_true : pbtcTriHasDirEdge tp₀.1 p q = true := by
            rw [htp₀_tuple]
            simp [pbtcTriHasDirEdge]
          simp only [T_eff, hEff_f, Bool.false_eq_true, ↓reduceIte, hdir_true] at hf'_0_dir
          refine ⟨?_, hG13_orient e_a f'_0 hf'_0_dir⟩
          simp [t_22, hEff_f, kstOrientFix, zhTetHasOrientedFace, zhEvenCycle3]

      exact hFinish x₀ x₁ t_22 t_13 (inGuard p) (inNpos z_0)
        hx01_ne hf_x01 (Or.inl hTG_2B)
        ht22_set ht13_set hdp_not hdz_not (hDisjGN p z_0) hOpp2B


theorem pecs_collar_tets_nodup_faces_and_orient : ∀ {N_tot E : ℕ}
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
      (T_G.map zhTetFinset).Nodup ∧
      (∀ t ∈ T_G,
        (zhTetFinset t).card = 4 ∧
        (zhTetFinset t : Set (Fin N_tot)) ⊆ Set.range inGuard ∪ Set.range inNpos ∧
        (∃ x ∈ zhTetFinset t, x ∈ Set.range inGuard) ∧
        (∃ y ∈ zhTetFinset t, y ∈ Set.range inNpos)) ∧
      (∀ t ∈ T_G, ∀ u : Fin N_pos.n, inNpos u ∈ zhTetFinset t →
        (∃ f_N : Finset (Fin N_pos.n), N_pos.isBdryFace f_N ∧ u ∈ f_N) ∧
        π_pos (Pi.single u 1) ∈ B_comp) ∧
      (∀ t₁ ∈ T_G, ∀ t₂ ∈ T_G, t₁ ≠ t₂ → ∀ a b c : Fin N_tot,
        ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true)) ∧
      (∀ f : Finset (Fin N_tot), f.card = 3 →
        (∃ x ∈ f, x ∈ Set.range inGuard) →
        (∃ y ∈ f, y ∈ Set.range inNpos) →
        (∃ t ∈ T_G, f ⊆ zhTetFinset t) →
        (T_G.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2) ∧
      (∀ f : Finset (Fin N_tot), f.card = 3 → (f : Set (Fin N_tot)) ⊆ Set.range inGuard →
        (((∃ tp ∈ secTris,
            f = ({inGuard tp.1.1, inGuard tp.1.2.1, inGuard tp.1.2.2} : Finset (Fin N_tot))) →
          (T_G.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1) ∧
         ((¬ ∃ tp ∈ secTris,
            f = ({inGuard tp.1.1, inGuard tp.1.2.1, inGuard tp.1.2.2} : Finset (Fin N_tot))) →
          (T_G.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 0))) ∧
      (∀ tp ∈ secTris, ∀ t ∈ T_G,
        ({inGuard tp.1.1, inGuard tp.1.2.1, inGuard tp.1.2.2} : Finset (Fin N_tot)) ⊆
          zhTetFinset t →
        let effPar := if isInner then tp.2 else !tp.2
        if effPar then
          zhTetHasOrientedFace t (inGuard tp.1.1) (inGuard tp.1.2.2) (inGuard tp.1.2.1) = true
        else
          zhTetHasOrientedFace t (inGuard tp.1.1) (inGuard tp.1.2.1) (inGuard tp.1.2.2) = true) ∧
      (∀ f_N : Finset (Fin N_pos.n), f_N.card = 3 →
        (((N_pos.isBdryFace f_N ∧ π_pos '' zhSimplexCarrier N_pos.n f_N ⊆ B_comp) →
          (T_G.filter (fun t => decide (f_N.image inNpos ⊆ zhTetFinset t))).length = 1 ∧
          ∀ t_N ∈ N_pos.tets, f_N ⊆ zhTetFinset t_N →
            ∀ t_G ∈ T_G, f_N.image inNpos ⊆ zhTetFinset t_G →
              ∀ a b c : Fin N_tot,
                ¬ (zhTetHasOrientedFace (pbtcMapTet inNpos t_N) a b c = true ∧
                   zhTetHasOrientedFace t_G a b c = true)) ∧
         ((¬ (N_pos.isBdryFace f_N ∧ π_pos '' zhSimplexCarrier N_pos.n f_N ⊆ B_comp)) →
          (T_G.filter (fun t => decide (f_N.image inNpos ⊆ zhTetFinset t))).length = 0))) :=
by
  intro N_tot E K_f N_raw N_pos u_f c_b π_raw π_pos cutList hLen secTris
    inGuard inNpos isInner B_comp hFC1_raw hFC1_pos hInj_pos hSubdiv hCol T_G
  have hInjG : Function.Injective inGuard := hCol.1
  have hInjN : Function.Injective inNpos := hCol.2.1
  have hDisjGN : ∀ (e : Fin E) (u : Fin N_pos.n), inGuard e ≠ inNpos u := hCol.2.2.1
  obtain ⟨hBdryNodupFull, hBdryPair, hChainRev⟩ :=
    pecs_pos_bdry_faces_closed_and_edge_chain_rev N_raw N_pos π_pos hFC1_pos hInj_pos
  obtain ⟨hC1, hC2, hC3, hC6, hC7, hC8⟩ :=
    pecs_collar_nodup_footprint_and_pure_faces K_f N_raw N_pos u_f c_b π_raw π_pos
      cutList hLen secTris inGuard inNpos isInner B_comp
      hFC1_raw hFC1_pos hInj_pos hSubdiv hCol hBdryNodupFull hChainRev
  have hLe1_eq : ∀ {α : Type} {L : List α} {p : α → Bool} {x₁ x₂ : α},
      (L.filter p).length ≤ 1 →
      x₁ ∈ L → p x₁ = true → x₂ ∈ L → p x₂ = true → x₁ = x₂ := by
    intro α L p x₁ x₂ hle hx₁ hp₁ hx₂ hp₂
    have hm₁ : x₁ ∈ L.filter p := List.mem_filter.mpr ⟨hx₁, hp₁⟩
    have hm₂ : x₂ ∈ L.filter p := List.mem_filter.mpr ⟨hx₂, hp₂⟩
    cases hF : L.filter p with
    | nil => rw [hF] at hm₁; contradiction
    | cons w tl =>
      cases tl with
      | nil =>
        rw [hF, List.mem_singleton] at hm₁ hm₂
        exact hm₁.trans hm₂.symm
      | cons _ _ =>
        rw [hF] at hle
        simp at hle
  have hCard4_distinct : ∀ {n₀ : ℕ} (t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀),
      (zhTetFinset t).card = 4 →
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    rintro n₀ ⟨a, b, c, d⟩ h4
    dsimp only [zhTetFinset] at h4 ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq
    · have hsub : ({a, c, d} : Finset (Fin n₀)) = {a, a, c, d} := by ext x; simp
      rw [← hsub] at h4
      have hle : ({a, c, d} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, d} : Finset (Fin n₀)) = {a, b, a, d} := by ext x; simp; tauto
      rw [← hsub] at h4
      have hle : ({a, b, d} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, c} : Finset (Fin n₀)) = {a, b, c, a} := by ext x; simp; tauto
      rw [← hsub] at h4
      have hle : ({a, b, c} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, d} : Finset (Fin n₀)) = {a, b, b, d} := by ext x; simp
      rw [← hsub] at h4
      have hle : ({a, b, d} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, c} : Finset (Fin n₀)) = {a, b, c, b} := by ext x; simp; tauto
      rw [← hsub] at h4
      have hle : ({a, b, c} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, c} : Finset (Fin n₀)) = {a, b, c, c} := by ext x; simp
      rw [← hsub] at h4
      have hle : ({a, b, c} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
  have hDistinct_card3 : ∀ {n₀ : ℕ} {x y z : Fin n₀},
      x ≠ y → x ≠ z → y ≠ z → ({x, y, z} : Finset (Fin n₀)).card = 3 := by
    intro n₀ x y z hxy hxz hyz
    have hx : x ∉ ({y, z} : Finset (Fin n₀)) := by simp [hxy, hxz]
    have hy : y ∉ ({z} : Finset (Fin n₀)) := by simp [hyz]
    rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hy, Finset.card_singleton]
  have hEven3_set : ∀ {n₀ : ℕ} {p q r u v w : Fin n₀},
      zhEvenCycle3 p q r u v w = true →
      ({u, v, w} : Finset (Fin n₀)) = {p, q, r} := by
    intro n₀ p q r u v w h
    unfold zhEvenCycle3 at h
    rw [decide_eq_true_iff] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (ext m; simp; try tauto)
  have hOri_sub_and_card3 : ∀ {n₀ : ℕ} {t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀} {a b c : Fin n₀},
      (zhTetFinset t).card = 4 →
      zhTetHasOrientedFace t a b c = true →
      ({a, b, c} : Finset (Fin n₀)).card = 3 ∧ ({a, b, c} : Finset (Fin n₀)) ⊆ zhTetFinset t := by
    rintro n₀ ⟨v₀, v₁, v₂, v₃⟩ a b c h4 hOri
    obtain ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩ := hCard4_distinct (v₀, v₁, v₂, v₃) h4
    unfold zhTetHasOrientedFace at hOri
    simp only [Bool.or_eq_true] at hOri
    rcases hOri with ((h1 | h2) | h3) | h4'
    · rw [hEven3_set h1]
      exact ⟨hDistinct_card3 hne12 hne13 hne23, by intro u hu; simp [zhTetFinset] at hu ⊢; tauto⟩
    · rw [hEven3_set h2]
      exact ⟨hDistinct_card3 hne03 hne02 hne23.symm, by intro u hu; simp [zhTetFinset] at hu ⊢; tauto⟩
    · rw [hEven3_set h3]
      exact ⟨hDistinct_card3 hne01 hne03 hne13, by intro u hu; simp [zhTetFinset] at hu ⊢; tauto⟩
    · rw [hEven3_set h4']
      exact ⟨hDistinct_card3 hne02 hne01 hne12.symm, by intro u hu; simp [zhTetFinset] at hu ⊢; tauto⟩
  have hPart3 : ∀ (f : Finset (Fin N_tot)), f.card = 3 →
      (∃ t₀ ∈ T_G, f ⊆ zhTetFinset t₀) →
      ((f : Set (Fin N_tot)) ⊆ Set.range inGuard) ∨
      (∃ f_N : Finset (Fin N_pos.n), f_N.card = 3 ∧ f = f_N.image inNpos) ∨
      (∃ (e_a e_b : Fin E) (w : Fin N_pos.n),
        e_a < e_b ∧ f = ({inGuard e_a, inGuard e_b, inNpos w} : Finset (Fin N_tot))) ∨
      (∃ (e_a : Fin E) (x y : Fin N_pos.n),
        x ≠ y ∧ f = ({inGuard e_a, inNpos x, inNpos y} : Finset (Fin N_tot))) := by
    intro f hf_card ⟨t₀, ht₀, hf_t₀⟩
    let f_E : Finset (Fin E) := Finset.univ.filter (fun e => inGuard e ∈ f)
    let f_N : Finset (Fin N_pos.n) := Finset.univ.filter (fun u => inNpos u ∈ f)
    have hf_union : f = f_E.image inGuard ∪ f_N.image inNpos := by
      ext z
      simp only [f_E, f_N, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hzf
        rcases (hC2 t₀ ht₀).2.1 (hf_t₀ hzf) with ⟨e, rfl⟩ | ⟨u, rfl⟩
        · exact Or.inl ⟨e, hzf, rfl⟩
        · exact Or.inr ⟨u, hzf, rfl⟩
      · rintro (⟨e, hef, rfl⟩ | ⟨u, huf, rfl⟩) <;> assumption
    have hDisj_img : Disjoint (f_E.image inGuard) (f_N.image inNpos) := by
      rw [Finset.disjoint_left]
      intro z hzE hzN
      rcases Finset.mem_image.mp hzE with ⟨e, _, rfl⟩
      rcases Finset.mem_image.mp hzN with ⟨u, _, hEq⟩
      exact hDisjGN e u hEq.symm
    have hCard_sum : f_E.card + f_N.card = 3 := by
      have hc := congrArg Finset.card hf_union
      rw [hf_card, Finset.card_union_of_disjoint hDisj_img,
        Finset.card_image_of_injective f_E hInjG,
        Finset.card_image_of_injective f_N hInjN] at hc
      exact hc.symm
    have hCases : (f_E.card = 3 ∧ f_N.card = 0) ∨
        (f_E.card = 0 ∧ f_N.card = 3) ∨
        (f_E.card = 2 ∧ f_N.card = 1) ∨
        (f_E.card = 1 ∧ f_N.card = 2) := by omega
    rcases hCases with ⟨_, hN0⟩ | ⟨hE0, hN3⟩ | ⟨hE2, hN1⟩ | ⟨hE1, hN2⟩
    · rw [Finset.card_eq_zero] at hN0
      left
      intro z hzf
      rw [hf_union, hN0, Finset.image_empty, Finset.union_empty] at hzf
      rcases Finset.mem_image.mp hzf with ⟨e, _, rfl⟩
      exact ⟨e, rfl⟩
    · rw [Finset.card_eq_zero] at hE0
      right; left
      refine ⟨f_N, hN3, ?_⟩
      rw [hf_union, hE0, Finset.image_empty, Finset.empty_union]
    · right; right; left
      obtain ⟨e₁, e₂, hne12, hfE_eq⟩ := Finset.card_eq_two.mp hE2
      obtain ⟨w, hfN_eq⟩ := Finset.card_eq_one.mp hN1
      rcases lt_or_gt_of_ne hne12 with hlt | hgt
      · refine ⟨e₁, e₂, w, hlt, ?_⟩
        rw [hf_union, hfE_eq, hfN_eq]
        ext z; simp
      · refine ⟨e₂, e₁, w, hgt, ?_⟩
        rw [hf_union, hfE_eq, Finset.pair_comm e₁ e₂, hfN_eq]
        ext z; simp
    · right; right; right
      obtain ⟨e_a, hfE_eq⟩ := Finset.card_eq_one.mp hE1
      obtain ⟨x, y, hxy, hfN_eq⟩ := Finset.card_eq_two.mp hN2
      refine ⟨e_a, x, y, hxy, ?_⟩
      rw [hf_union, hfE_eq, hfN_eq]
      ext z; simp; tauto
  have hC4 : ∀ t₁ ∈ T_G, ∀ t₂ ∈ T_G, t₁ ≠ t₂ → ∀ a b c : Fin N_tot,
      ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true) := by
    intro t₁ ht₁ t₂ ht₂ hne a b c ⟨hOri₁, hOri₂⟩
    obtain ⟨hf_card, hf_t₁⟩ := hOri_sub_and_card3 (hC2 t₁ ht₁).1 hOri₁
    obtain ⟨_, hf_t₂⟩ := hOri_sub_and_card3 (hC2 t₂ ht₂).1 hOri₂
    let f : Finset (Fin N_tot) := {a, b, c}
    rcases hPart3 f hf_card ⟨t₁, ht₁, hf_t₁⟩ with
      hSubG | ⟨f_N, hfN_card, hf_eq⟩ | ⟨e_a, e_b, w, hlt, hf_eq⟩ | ⟨e_a, x, y, hxy, hf_eq⟩
    · have hle1 : (T_G.filter (fun t => decide (f ⊆ zhTetFinset t))).length ≤ 1 := by
        by_cases hex : ∃ tp ∈ secTris,
            f = ({inGuard tp.1.1, inGuard tp.1.2.1, inGuard tp.1.2.2} : Finset (Fin N_tot))
        · exact le_of_eq ((hC6 f hf_card hSubG).1 hex)
        · exact Nat.le_trans (le_of_eq ((hC6 f hf_card hSubG).2 hex)) (Nat.zero_le 1)
      exact hne (hLe1_eq hle1 ht₁ (decide_eq_true hf_t₁) ht₂ (decide_eq_true hf_t₂))
    · have hle1 : (T_G.filter (fun t => decide (f ⊆ zhTetFinset t))).length ≤ 1 := by
        rw [hf_eq]
        by_cases hcond : N_pos.isBdryFace f_N ∧ π_pos '' zhSimplexCarrier N_pos.n f_N ⊆ B_comp
        · exact le_of_eq ((hC8 f_N hfN_card).1 hcond).1
        · exact Nat.le_trans (le_of_eq ((hC8 f_N hfN_card).2 hcond)) (Nat.zero_le 1)
      exact hne (hLe1_eq hle1 ht₁ (decide_eq_true hf_t₁) ht₂ (decide_eq_true hf_t₂))
    · exact (pecs_collar_mixed21_faces_mult_and_orient K_f N_raw N_pos u_f c_b π_raw π_pos
        cutList hLen secTris inGuard inNpos isInner B_comp
        hFC1_raw hFC1_pos hInj_pos hSubdiv hCol hChainRev
        f e_a e_b w hlt hf_eq ⟨t₁, ht₁, hf_t₁⟩).2 t₁ ht₁ t₂ ht₂ hne hf_t₁ hf_t₂ a b c
        ⟨hOri₁, hOri₂⟩
    · exact (pecs_collar_mixed12_faces_mult_and_orient K_f N_raw N_pos u_f c_b π_raw π_pos
        cutList hLen secTris inGuard inNpos isInner B_comp
        hFC1_raw hFC1_pos hInj_pos hSubdiv hCol hBdryNodupFull.1 hBdryPair hChainRev
        f e_a x y hxy hf_eq ⟨t₁, ht₁, hf_t₁⟩).2 t₁ ht₁ t₂ ht₂ hne hf_t₁ hf_t₂ a b c
        ⟨hOri₁, hOri₂⟩
  have hC5 : ∀ f : Finset (Fin N_tot), f.card = 3 →
      (∃ x ∈ f, x ∈ Set.range inGuard) →
      (∃ y ∈ f, y ∈ Set.range inNpos) →
      (∃ t ∈ T_G, f ⊆ zhTetFinset t) →
      (T_G.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 := by
    intro f hf_card ⟨xG, hxG_f, eG, heG⟩ ⟨yN, hyN_f, uN, huN⟩ hex_t
    rcases hPart3 f hf_card hex_t with
      hSubG | ⟨f_N, _, hf_eq⟩ | ⟨e_a, e_b, w, hlt, hf_eq⟩ | ⟨e_a, x, y, hxy, hf_eq⟩
    · obtain ⟨e', he'⟩ := hSubG hyN_f
      exact absurd (he'.trans huN.symm) (hDisjGN e' uN)
    · rw [hf_eq] at hxG_f
      rcases Finset.mem_image.mp hxG_f with ⟨u', _, hu'⟩
      exact absurd (heG.trans hu'.symm) (hDisjGN eG u')
    · exact (pecs_collar_mixed21_faces_mult_and_orient K_f N_raw N_pos u_f c_b π_raw π_pos
        cutList hLen secTris inGuard inNpos isInner B_comp
        hFC1_raw hFC1_pos hInj_pos hSubdiv hCol hChainRev
        f e_a e_b w hlt hf_eq hex_t).1
    · exact (pecs_collar_mixed12_faces_mult_and_orient K_f N_raw N_pos u_f c_b π_raw π_pos
        cutList hLen secTris inGuard inNpos isInner B_comp
        hFC1_raw hFC1_pos hInj_pos hSubdiv hCol hBdryNodupFull.1 hBdryPair hChainRev
        f e_a x y hxy hf_eq hex_t).1
  exact ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8⟩


theorem pecs_guard_cap_simplex_compact_homeo : ∀ {m n : ℕ} (X : Set (Fin m → ℝ)) (π : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
      (r₀ r₁ r₂ : Fin n),
      ({r₀, r₁, r₂} : Finset (Fin n)).card = 3 →
      IsCompact X →
      Set.InjOn π X →
      π '' X = zhSimplexCarrier n {r₀, r₁, r₂} →
      IsPreconnected X ∧
      ∃ (φ : (Fin m → ℝ) → R3) (ψ : R3 → (Fin m → ℝ)),
        let Cap_plus := {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2}
        ContinuousOn φ X ∧
        ContinuousOn ψ Cap_plus ∧
        Set.MapsTo φ X Cap_plus ∧
        Set.MapsTo ψ Cap_plus X ∧
        (∀ w ∈ X, ψ (φ w) = w) ∧
        (∀ x ∈ Cap_plus, φ (ψ x) = x) :=
by
  classical
  intro m n X π r₀ r₁ r₂ hCard hComp hInj hImg
  let Δ : Set (Fin n → ℝ) := zhSimplexCarrier n {r₀, r₁, r₂}
  let Cap_plus : Set R3 := {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2}

  
  have hCont_π : Continuous π := LinearMap.continuous_on_pi π
  have hMaps_π : Set.MapsTo π X Δ := by
    intro w hw
    change π w ∈ zhSimplexCarrier n {r₀, r₁, r₂}
    rw [← hImg]
    exact Set.mem_image_of_mem π hw
  let π_inv : (Fin n → ℝ) → (Fin m → ℝ) :=
    fun z => if hz : z ∈ π '' X then Classical.choose hz else 0
  have hSpec_πinv : ∀ z ∈ Δ, π_inv z ∈ X ∧ π (π_inv z) = z := by
    intro z hz
    have hz_img : z ∈ π '' X := by rwa [hImg]
    dsimp only [π_inv]
    simp only [hz_img, ↓reduceDIte]
    exact Classical.choose_spec hz_img
  have hMaps_πinv : Set.MapsTo π_inv Δ X := fun z hz => (hSpec_πinv z hz).1
  have hRight_π : ∀ z ∈ Δ, π (π_inv z) = z := fun z hz => (hSpec_πinv z hz).2
  have hLeft_π : ∀ w ∈ X, π_inv (π w) = w := by
    intro w hw
    have hπw : π w ∈ Δ := hMaps_π hw
    exact hInj (hMaps_πinv hπw) hw (hRight_π (π w) hπw)
  have hX_eq_img : X = π_inv '' Δ := by
    apply Set.Subset.antisymm
    · intro w hw
      exact ⟨π w, hMaps_π hw, hLeft_π w hw⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact hMaps_πinv hz
  have hContOn_πinv : ContinuousOn π_inv Δ := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨π '' (X ∩ C), ((hComp.inter_right hC).image hCont_π).isClosed, ?_⟩
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨hzC, hzΔ⟩
      exact ⟨⟨π_inv z, ⟨hMaps_πinv hzΔ, hzC⟩, hRight_π z hzΔ⟩, hzΔ⟩
    · rintro ⟨⟨w, ⟨hwX, hwC⟩, rfl⟩, hzΔ⟩
      rw [hLeft_π w hwX]
      exact ⟨hwC, hzΔ⟩

  
  have hr₀₁ : r₀ ≠ r₁ := by
    intro heq; subst heq
    have hsub : ({r₀, r₂} : Finset (Fin n)) = {r₀, r₀, r₂} := by ext u; simp
    rw [← hsub] at hCard
    have hle : ({r₀, r₂} : Finset (Fin n)).card ≤ 2 :=
      le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))
    omega
  have hr₀₂ : r₀ ≠ r₂ := by
    intro heq; subst heq
    have hsub : ({r₀, r₁} : Finset (Fin n)) = {r₀, r₁, r₀} := by ext u; simp; tauto
    rw [← hsub] at hCard
    have hle : ({r₀, r₁} : Finset (Fin n)).card ≤ 2 :=
      le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))
    omega
  have hr₁₂ : r₁ ≠ r₂ := by
    intro heq; subst heq
    have hsub : ({r₀, r₁} : Finset (Fin n)) = {r₀, r₁, r₁} := by ext u; simp
    rw [← hsub] at hCard
    have hle : ({r₀, r₁} : Finset (Fin n)).card ≤ 2 :=
      le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))
    omega
  have hr₀_notMem : r₀ ∉ ({r₁, r₂} : Finset (Fin n)) := by simp [hr₀₁, hr₀₂]
  have hr₁_notMem : r₁ ∉ ({r₂} : Finset (Fin n)) := by simp [hr₁₂]
  have hSum3 : ∀ f : Fin n → ℝ,
      (∀ i : Fin n, i ∉ ({r₀, r₁, r₂} : Finset (Fin n)) → f i = 0) →
      ∑ i : Fin n, f i = f r₀ + (f r₁ + f r₂) := by
    intro f hzero
    rw [← Finset.sum_subset (Finset.subset_univ ({r₀, r₁, r₂} : Finset (Fin n)))
      (fun i _ hi => hzero i hi)]
    rw [Finset.sum_insert hr₀_notMem, Finset.sum_insert hr₁_notMem, Finset.sum_singleton]

  let stdTri2 : Set (ℝ × ℝ) := {t | 0 ≤ t.1 ∧ 0 ≤ t.2 ∧ t.1 + t.2 ≤ 1}
  let toTri : (Fin n → ℝ) → ℝ × ℝ := fun z => (z r₁, z r₂)
  let fromTri : ℝ × ℝ → (Fin n → ℝ) := fun t i =>
    if i = r₀ then 1 - t.1 - t.2
    else if i = r₁ then t.1
    else if i = r₂ then t.2
    else 0
  have hCont_toTri : Continuous toTri :=
    (continuous_apply r₁).prodMk (continuous_apply r₂)
  have hCont_fromTri : Continuous fromTri := by
    refine continuous_pi fun i => ?_
    dsimp only [fromTri]
    by_cases h0 : i = r₀
    · subst h0
      simp only [↓reduceIte]
      exact (continuous_const.sub continuous_fst).sub continuous_snd
    · simp only [h0, ↓reduceIte]
      by_cases h1 : i = r₁
      · subst h1
        simp only [↓reduceIte]
        exact continuous_fst
      · simp only [h1, ↓reduceIte]
        by_cases h2 : i = r₂
        · subst h2
          simp only [↓reduceIte]
          exact continuous_snd
        · simp only [h2, ↓reduceIte]
          exact continuous_const
  have hFrom_r₀ : ∀ t : ℝ × ℝ, fromTri t r₀ = 1 - t.1 - t.2 := fun t => by simp [fromTri]
  have hFrom_r₁ : ∀ t : ℝ × ℝ, fromTri t r₁ = t.1 := fun t => by simp [fromTri, hr₀₁.symm]
  have hFrom_r₂ : ∀ t : ℝ × ℝ, fromTri t r₂ = t.2 :=
    fun t => by simp [fromTri, hr₀₂.symm, hr₁₂.symm]
  have hFrom_out : ∀ (t : ℝ × ℝ) (i : Fin n),
      i ∉ ({r₀, r₁, r₂} : Finset (Fin n)) → fromTri t i = 0 := by
    intro t i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rcases hi with ⟨hi0, hi1, hi2⟩
    simp [fromTri, hi0, hi1, hi2]
  have hMaps_toTri : Set.MapsTo toTri Δ stdTri2 := by
    intro z hz
    rcases hz with ⟨hnonneg, hsum, hzero⟩
    have hsum' : z r₀ + (z r₁ + z r₂) = 1 := by
      rw [← hSum3 z hzero]
      exact hsum
    have h0 : 0 ≤ z r₀ := hnonneg r₀
    exact ⟨hnonneg r₁, hnonneg r₂, by linarith⟩
  have hMaps_fromTri : Set.MapsTo fromTri stdTri2 Δ := by
    rintro t ⟨ht1, ht2, htsum⟩
    refine ⟨fun i => ?_, ?_, fun i hi => hFrom_out t i hi⟩
    · dsimp only [fromTri]
      split_ifs <;> linarith
    · rw [hSum3 (fromTri t) (hFrom_out t), hFrom_r₀, hFrom_r₁, hFrom_r₂]
      ring
  have hLeft_tri : ∀ z ∈ Δ, fromTri (toTri z) = z := by
    intro z hz
    rcases hz with ⟨_, hsum, hzero⟩
    have hsum' : z r₀ + (z r₁ + z r₂) = 1 := by
      rw [← hSum3 z hzero]
      exact hsum
    funext i
    by_cases h0 : i = r₀
    · subst h0; rw [hFrom_r₀]; dsimp only [toTri]; linarith
    · by_cases h1 : i = r₁
      · subst h1; rw [hFrom_r₁]
      · by_cases h2 : i = r₂
        · subst h2; rw [hFrom_r₂]
        · have hi : i ∉ ({r₀, r₁, r₂} : Finset (Fin n)) := by simp [h0, h1, h2]
          rw [hFrom_out _ i hi, hzero i hi]
  have hRight_tri : ∀ t : ℝ × ℝ, toTri (fromTri t) = t := by
    intro t
    exact Prod.ext (hFrom_r₁ t) (hFrom_r₂ t)
  have hΔ_eq_img : Δ = fromTri '' stdTri2 := by
    apply Set.Subset.antisymm
    · intro z hz
      exact ⟨toTri z, hMaps_toTri hz, hLeft_tri z hz⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact hMaps_fromTri ht
  have hConv_tri : Convex ℝ stdTri2 := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨hx1, hx2, hxsum⟩
    rcases hy with ⟨hy1, hy2, hysum⟩
    refine ⟨add_nonneg (mul_nonneg ha hx1) (mul_nonneg hb hy1),
      add_nonneg (mul_nonneg ha hx2) (mul_nonneg hb hy2), ?_⟩
    change (a * x.1 + b * y.1) + (a * x.2 + b * y.2) ≤ 1
    have hax : a * (x.1 + x.2) ≤ a * 1 := mul_le_mul_of_nonneg_left hxsum ha
    have hby : b * (y.1 + y.2) ≤ b * 1 := mul_le_mul_of_nonneg_left hysum hb
    linarith
  have hPre_Δ : IsPreconnected Δ := by
    rw [hΔ_eq_img]
    exact hConv_tri.isPreconnected.image fromTri hCont_fromTri.continuousOn
  have hPre_X : IsPreconnected X := by
    rw [hX_eq_img]
    exact hPre_Δ.image π_inv hContOn_πinv

  
  let triToSqM11 : ℝ × ℝ → ℝ × ℝ := fun t =>
    (2 * t.1 + 2 * min t.1 t.2 - 1, 2 * t.2 + 2 * min t.1 t.2 - 1)
  let sqM11ToTri : ℝ × ℝ → ℝ × ℝ := fun p =>
    ((2 * p.1 - min p.1 p.2 + 1) / 4, (2 * p.2 - min p.1 p.2 + 1) / 4)
  have hCont_min : Continuous (fun q : ℝ × ℝ => min q.1 q.2) :=
    continuous_fst.min continuous_snd
  have hCont_triToSq : Continuous triToSqM11 :=
    (((continuous_const.mul continuous_fst).add (continuous_const.mul hCont_min)).sub
      continuous_const).prodMk
    (((continuous_const.mul continuous_snd).add (continuous_const.mul hCont_min)).sub
      continuous_const)
  have hCont_sqToTri : Continuous sqM11ToTri :=
    ((((continuous_const.mul continuous_fst).sub hCont_min).add continuous_const).div_const 4).prodMk
    ((((continuous_const.mul continuous_snd).sub hCont_min).add continuous_const).div_const 4)
  have hLeft_sq : ∀ t : ℝ × ℝ, sqM11ToTri (triToSqM11 t) = t := by
    intro t
    dsimp only [triToSqM11, sqM11ToTri]
    rcases le_total t.1 t.2 with hle | hge
    · have hm1 : min t.1 t.2 = t.1 := min_eq_left hle
      rw [hm1]
      have hm2 : min (2 * t.1 + 2 * t.1 - 1) (2 * t.2 + 2 * t.1 - 1) = 2 * t.1 + 2 * t.1 - 1 :=
        min_eq_left (by linarith)
      rw [hm2]
      ext <;> ring
    · have hm1 : min t.1 t.2 = t.2 := min_eq_right hge
      rw [hm1]
      have hm2 : min (2 * t.1 + 2 * t.2 - 1) (2 * t.2 + 2 * t.2 - 1) = 2 * t.2 + 2 * t.2 - 1 :=
        min_eq_right (by linarith)
      rw [hm2]
      ext <;> ring
  have hRight_sq : ∀ p : ℝ × ℝ, triToSqM11 (sqM11ToTri p) = p := by
    intro p
    dsimp only [triToSqM11, sqM11ToTri]
    rcases le_total p.1 p.2 with hle | hge
    · have hm1 : min p.1 p.2 = p.1 := min_eq_left hle
      rw [hm1]
      have hm2 : min ((2 * p.1 - p.1 + 1) / 4) ((2 * p.2 - p.1 + 1) / 4) =
          (2 * p.1 - p.1 + 1) / 4 :=
        min_eq_left (by linarith)
      rw [hm2]
      ext <;> ring
    · have hm1 : min p.1 p.2 = p.2 := min_eq_right hge
      rw [hm1]
      have hm2 : min ((2 * p.1 - p.2 + 1) / 4) ((2 * p.2 - p.2 + 1) / 4) =
          (2 * p.2 - p.2 + 1) / 4 :=
        min_eq_right (by linarith)
      rw [hm2]
      ext <;> ring
  have hMaps_triToSq : Set.MapsTo triToSqM11 stdTri2 (closedSquare2 1) := by
    rintro t ⟨ht1, ht2, htsum⟩
    dsimp only [closedSquare2, triToSqM11]
    rcases le_total t.1 t.2 with hle | hge
    · rw [min_eq_left hle]
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · rw [min_eq_right hge]
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hMaps_sqToTri : Set.MapsTo sqM11ToTri (closedSquare2 1) stdTri2 := by
    rintro p ⟨hp1, hp2⟩
    rcases abs_le.mp hp1 with ⟨hp1_lo, hp1_hi⟩
    rcases abs_le.mp hp2 with ⟨hp2_lo, hp2_hi⟩
    dsimp only [stdTri2, sqM11ToTri]
    rcases le_total p.1 p.2 with hle | hge
    · rw [min_eq_left hle]
      exact ⟨by linarith, by linarith, by linarith⟩
    · rw [min_eq_right hge]
      exact ⟨by linarith, by linarith, by linarith⟩

  
  let m_sq : ℝ × ℝ → ℝ := fun p => max (max (|p.1|) (|p.2|)) (1 / 2)
  let Pi_inv : ℝ × ℝ → R3 := fun p =>
    BraidClosure.mkR3 (p.1 / m_sq p) (p.2 / m_sq p) (2 - 2 * m_sq p)
  let Pi_plus : R3 → ℝ × ℝ := fun x =>
    ((1 - x 2 / 2) * x 0, (1 - x 2 / 2) * x 1)
  have hm_ge : ∀ p : ℝ × ℝ, (1 / 2 : ℝ) ≤ m_sq p := fun _ => le_max_right _ _
  have hm_pos : ∀ p : ℝ × ℝ, 0 < m_sq p := fun p => by linarith [hm_ge p]
  have hm_ne : ∀ p : ℝ × ℝ, m_sq p ≠ 0 := fun p => ne_of_gt (hm_pos p)
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_m : Continuous m_sq :=
    (continuous_fst.abs.max continuous_snd.abs).max continuous_const
  have hCont_PiInv : Continuous Pi_inv := by
    have hc0 : Continuous (fun p : ℝ × ℝ => p.1 / m_sq p) :=
      continuous_fst.div hCont_m hm_ne
    have hc1 : Continuous (fun p : ℝ × ℝ => p.2 / m_sq p) :=
      continuous_snd.div hCont_m hm_ne
    have hc2 : Continuous (fun p : ℝ × ℝ => 2 - 2 * m_sq p) :=
      continuous_const.sub (continuous_const.mul hCont_m)
    change Continuous ((WithLp.toLp 2) ∘ fun (p : ℝ × ℝ) (i : Fin 3) =>
      if i.val = 0 then p.1 / m_sq p else if i.val = 1 then p.2 / m_sq p else 2 - 2 * m_sq p)
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · simpa using hc0
    · simpa using hc1
    · simpa using hc2
  have hCont_PiPlus : Continuous Pi_plus :=
    ((continuous_const.sub ((hCont_coord 2).div_const 2)).mul (hCont_coord 0)).prodMk
    ((continuous_const.sub ((hCont_coord 2).div_const 2)).mul (hCont_coord 1))
  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hMaps_PiInv : Set.MapsTo Pi_inv (closedSquare2 1) Cap_plus := by
    rintro p ⟨hp1, hp2⟩
    have hm_le1 : m_sq p ≤ 1 := max_le (max_le hp1 hp2) (by norm_num)
    have hm_lo : (1 / 2 : ℝ) ≤ m_sq p := hm_ge p
    have hp1_le : |p.1| ≤ m_sq p := le_trans (le_max_left _ _) (le_max_left _ _)
    have hp2_le : |p.2| ≤ m_sq p := le_trans (le_max_right _ _) (le_max_left _ _)
    have hdiv1 : |p.1 / m_sq p| ≤ 1 := by
      rw [abs_div, abs_of_pos (hm_pos p)]
      exact (div_le_one (hm_pos p)).mpr hp1_le
    have hdiv2 : |p.2 / m_sq p| ≤ 1 := by
      rw [abs_div, abs_of_pos (hm_pos p)]
      exact (div_le_one (hm_pos p)).mpr hp2_le
    have hz_nonneg : 0 ≤ 2 - 2 * m_sq p := by linarith
    have hz_abs : |2 - 2 * m_sq p| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i
      · change |p.1 / m_sq p| ≤ 1; exact hdiv1
      · change |p.2 / m_sq p| ≤ 1; exact hdiv2
      · change |2 - 2 * m_sq p| ≤ 1; exact hz_abs
    · intro hop
      have hop0 : |p.1 / m_sq p| < 1 := by simpa only [Pi_inv, hMk0] using hop 0
      have hop1 : |p.2 / m_sq p| < 1 := by simpa only [Pi_inv, hMk1] using hop 1
      have hop2 : |2 - 2 * m_sq p| < 1 := by simpa only [Pi_inv, hMk2] using hop 2
      rcases le_or_gt (max (|p.1|) (|p.2|)) (1 / 2) with hsmall | hbig
      · have hm_eq : m_sq p = 1 / 2 := max_eq_right hsmall
        rw [hm_eq] at hop2
        norm_num at hop2
      · have hm_eq : m_sq p = max (|p.1|) (|p.2|) := max_eq_left (le_of_lt hbig)
        rcases max_choice (|p.1|) (|p.2|) with hc1 | hc2
        · have hp1_eq : |p.1| = m_sq p := by rw [hm_eq, hc1]
          rw [abs_div, abs_of_pos (hm_pos p), hp1_eq, div_self (hm_ne p)] at hop0
          linarith
        · have hp2_eq : |p.2| = m_sq p := by rw [hm_eq, hc2]
          rw [abs_div, abs_of_pos (hm_pos p), hp2_eq, div_self (hm_ne p)] at hop1
          linarith
    · simpa only [Pi_inv, hMk2] using hz_nonneg
  have hMaps_PiPlus : Set.MapsTo Pi_plus Cap_plus (closedSquare2 1) := by
    rintro x ⟨⟨hcl, _⟩, hx2_nonneg⟩
    have hx0 : |x 0| ≤ 1 := hcl 0
    have hx1 : |x 1| ≤ 1 := hcl 1
    have hx2_le : x 2 ≤ 1 := (abs_le.mp (hcl 2)).2
    have hs_nonneg : 0 ≤ 1 - x 2 / 2 := by linarith
    have hs_le1 : 1 - x 2 / 2 ≤ 1 := by linarith
    dsimp only [closedSquare2, Pi_plus]
    refine ⟨?_, ?_⟩
    · rw [abs_mul, abs_of_nonneg hs_nonneg]
      nlinarith [abs_nonneg (x 0)]
    · rw [abs_mul, abs_of_nonneg hs_nonneg]
      nlinarith [abs_nonneg (x 1)]
  have hLeft_cap : ∀ p : ℝ × ℝ, Pi_plus (Pi_inv p) = p := by
    intro p
    dsimp only [Pi_plus, Pi_inv]
    rw [hMk0, hMk1, hMk2]
    have hm_id : 1 - (2 - 2 * m_sq p) / 2 = m_sq p := by ring
    rw [hm_id, mul_div_cancel₀ _ (hm_ne p), mul_div_cancel₀ _ (hm_ne p)]
  have hRight_cap : ∀ x ∈ Cap_plus, Pi_inv (Pi_plus x) = x := by
    rintro x ⟨⟨hcl, hnop⟩, hx2_nonneg⟩
    have hx0 : |x 0| ≤ 1 := hcl 0
    have hx1 : |x 1| ≤ 1 := hcl 1
    have hx2_le : x 2 ≤ 1 := (abs_le.mp (hcl 2)).2
    let s : ℝ := 1 - x 2 / 2
    have hs_ge : (1 / 2 : ℝ) ≤ s := by dsimp only [s]; linarith
    have hs_pos : 0 < s := by linarith
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hBdry : |x 0| = 1 ∨ |x 1| = 1 ∨ x 2 = 1 := by
      by_contra hne
      rcases not_or.mp hne with ⟨hne0, hne12⟩
      rcases not_or.mp hne12 with ⟨hne1, hne2⟩
      apply hnop
      intro i
      fin_cases i
      · change |x 0| < 1; exact lt_of_le_of_ne hx0 hne0
      · change |x 1| < 1; exact lt_of_le_of_ne hx1 hne1
      · change |x 2| < 1
        rw [abs_of_nonneg hx2_nonneg]
        exact lt_of_le_of_ne hx2_le hne2
    have hm_eq : m_sq (Pi_plus x) = s := by
      dsimp only [m_sq, Pi_plus]
      change max (max (|s * x 0|) (|s * x 1|)) (1 / 2) = s
      rw [abs_mul, abs_mul, abs_of_pos hs_pos]
      have hsx0 : s * |x 0| ≤ s := by nlinarith
      have hsx1 : s * |x 1| ≤ s := by nlinarith
      rcases hBdry with h0 | h1 | h2
      · rw [h0, mul_one, max_eq_left hsx1, max_eq_left hs_ge]
      · rw [h1, mul_one, max_eq_right hsx0, max_eq_left hs_ge]
      · have hs_half : s = 1 / 2 := by dsimp only [s]; linarith
        rw [hs_half] at hsx0 hsx1 ⊢
        exact max_eq_right (max_le hsx0 hsx1)
    ext i
    fin_cases i
    · change ((Pi_plus x).1 / m_sq (Pi_plus x)) = x 0
      rw [hm_eq]
      exact mul_div_cancel_left₀ (x 0) hs_ne
    · change ((Pi_plus x).2 / m_sq (Pi_plus x)) = x 1
      rw [hm_eq]
      exact mul_div_cancel_left₀ (x 1) hs_ne
    · change 2 - 2 * m_sq (Pi_plus x) = x 2
      rw [hm_eq]
      dsimp only [s]
      ring

  
  let φ : (Fin m → ℝ) → R3 := fun w => Pi_inv (triToSqM11 (toTri (π w)))
  let g : R3 → (Fin n → ℝ) := fun x => fromTri (sqM11ToTri (Pi_plus x))
  let ψ : R3 → (Fin m → ℝ) := fun x => π_inv (g x)
  have hCont_φ : Continuous φ :=
    hCont_PiInv.comp (hCont_triToSq.comp (hCont_toTri.comp hCont_π))
  have hCont_g : Continuous g :=
    hCont_fromTri.comp (hCont_sqToTri.comp hCont_PiPlus)
  have hMaps_g : Set.MapsTo g Cap_plus Δ :=
    hMaps_fromTri.comp (hMaps_sqToTri.comp hMaps_PiPlus)
  have hContOn_ψ : ContinuousOn ψ Cap_plus :=
    hContOn_πinv.comp hCont_g.continuousOn hMaps_g
  have hMaps_φ : Set.MapsTo φ X Cap_plus :=
    hMaps_PiInv.comp (hMaps_triToSq.comp (hMaps_toTri.comp hMaps_π))
  have hMaps_ψ : Set.MapsTo ψ Cap_plus X :=
    hMaps_πinv.comp hMaps_g
  refine ⟨hPre_X, φ, ψ, hCont_φ.continuousOn, hContOn_ψ, hMaps_φ, hMaps_ψ, ?_, ?_⟩
  · intro w hw
    dsimp only [φ, ψ, g]
    rw [hLeft_cap, hLeft_sq, hLeft_tri (π w) (hMaps_π hw), hLeft_π w hw]
  · intro x hx
    dsimp only [φ, ψ]
    rw [hRight_π (g x) (hMaps_g hx)]
    dsimp only [g]
    rw [hRight_tri, hRight_sq, hRight_cap x hx]

