import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part139

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2ep_lid_rim_cycle_walk : ∀ (M : ZHCombMan3) (c₁ : ℝ) (h_ext : Fin M.n → ℝ)
      (S : PBTCCombSurf2) (ι_S : Fin S.n → Fin M.n)
      (usOf : Fin S.n → List (Fin S.n))
      (tChainOf : Fin S.n → Fin S.n → Bool → List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
      (wChainOf : Fin S.n → Fin S.n → Bool → List (Fin M.n)),
      let V_S := Finset.univ.image ι_S
      IsFC1CombMan3 M →
      IsPBTCClosedOrientSurf2 S →
      Function.Injective ι_S →
      (∀ i : Fin S.n, ∀ f_b : Finset (Fin M.n), M.isBdryFace f_b → ι_S i ∉ f_b) →
      (∀ t ∈ M.tets, ¬ (zhTetFinset t ⊆ V_S)) →
      (∀ e : Finset (Fin M.n), e.card = 2 → e ⊆ V_S →
        (∃ t ∈ M.tets, e ⊆ zhTetFinset t) → ∃ f ∈ S.tris, e ⊆ (pbtcTriFinset f).image ι_S) →
      (∀ f ∈ S.tris,
        let g := (pbtcTriFinset f).image ι_S
        (∃ t_neg ∈ M.tets, g ⊆ zhTetFinset t_neg ∧ ∀ w ∈ zhTetFinset t_neg \ g, h_ext w < c₁) ∧
        (∃ t_pos ∈ M.tets, g ⊆ zhTetFinset t_pos ∧ ∀ w ∈ zhTetFinset t_pos \ g, c₁ < h_ext w)) →
      (∀ t ∈ M.tets, (zhTetFinset t ∩ V_S).Nonempty →
        (∀ w ∈ zhTetFinset t \ V_S, h_ext w < c₁) ∨ (∀ w ∈ zhTetFinset t \ V_S, c₁ < h_ext w)) →
      (∀ u v : Fin S.n, (∃ f ∈ S.tris, pbtcTriHasDirEdge f u v = true) → ∀ b : Bool,
        IsCut2EPSphereEdgeLinkChain M c₁ h_ext S ι_S u v b (tChainOf u v b) (wChainOf u v b)) →
      (∀ u : Fin S.n,
        let us := usOf u
        3 ≤ us.length ∧
        us.Nodup ∧
        u ∉ us ∧
        (∀ k : Fin us.length,
          let v₀ := us[k.val]'k.isLt
          let v₁ := us[(k.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
          ∃! f : Fin S.n × Fin S.n × Fin S.n, f ∈ S.tris ∧ pbtcTriFinset f = {u, v₀, v₁} ∧
            pbtcTriHasDirEdge f u v₀ = true) ∧
        (∀ f ∈ S.tris, u ∈ pbtcTriFinset f →
          ∃ k : Fin us.length,
            pbtcTriFinset f = {u, us[k.val]'k.isLt,
              us[(k.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))})) →
      ∃ cycLidOf : Fin S.n → Bool → List (Fin (cut2epSdCard M)),
        ∀ u : Fin S.n, ∀ b : Bool,
          let lidT := cut2epSphLidTris M c₁ h_ext V_S (ι_S u) b
          let cyc := cycLidOf u b
          IsBdryCycleWalk2 (cut2epSdCard M) lidT cyc ∧
          (cyc.map (fun j => ((cut2epSdEquiv M).symm j).1)) =
            (List.finRange (usOf u).length).flatMap (fun i =>
              let v := (usOf u)[i.val]'i.isLt
              (cut2epEdgeRimSimps (ι_S u) (ι_S v) (tChainOf u v b) (wChainOf u v b)).dropLast) :=
by
  classical
  intro M c₁ h_ext S ι_S usOf tChainOf wChainOf V_S
    hFC1 hClosedOri hInj hInt hNo4 hEdgeFull hTwoSided hPureSide hChains husOf

  have hTetsNodup : M.tets.Nodup := List.Nodup.of_map zhTetFinset hFC1.2.1
  have hTetFinsetInj : ∀ {t₁ t₂}, t₁ ∈ M.tets → t₂ ∈ M.tets →
      zhTetFinset t₁ = zhTetFinset t₂ → t₁ = t₂ := by
    intro t₁ t₂ ht₁ ht₂ hEq
    obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp ht₁
    obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp ht₂
    have hi₁' : i₁ < (M.tets.map zhTetFinset).length := by simpa using hi₁
    have hi₂' : i₂ < (M.tets.map zhTetFinset).length := by simpa using hi₂
    have hMapEq : (M.tets.map zhTetFinset)[i₁]'hi₁' = (M.tets.map zhTetFinset)[i₂]'hi₂' := by
      simpa using hEq
    have hIdxEq : i₁ = i₂ := (List.Nodup.getElem_inj_iff hFC1.2.1).mp hMapEq
    subst hIdxEq
    rfl

  have hMemSdOfSub : ∀ {t} (_ht : t ∈ M.tets) {s : Finset (Fin M.n)},
      s.Nonempty → s ⊆ zhTetFinset t → s ∈ cut2epSdSimps M := by
    intro t ht s hne hsub
    exact Finset.mem_biUnion.mpr ⟨t, List.mem_toFinset.mpr ht,
      Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hne, Finset.mem_powerset.mpr hsub⟩⟩

  have hLenEqOne : ∀ {α : Type} {L : List α} {f₀ : α},
      L.Nodup → f₀ ∈ L → (∀ f ∈ L, f = f₀) → L.length = 1 := by
    intro α L f₀ hnd hf₀ huniq
    rcases L with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hf₀
    · rfl
    · have ha : a = f₀ := huniq a List.mem_cons_self
      have hb : b = f₀ := huniq b (List.mem_cons_of_mem a List.mem_cons_self)
      rw [List.nodup_cons] at hnd
      exact absurd (ha.trans hb.symm) (fun hab => hnd.1 (hab ▸ List.mem_cons_self))

  have hLenNeOne : ∀ {α : Type} {L : List α} {f₁ f₂ : α},
      f₁ ∈ L → f₂ ∈ L → f₁ ≠ f₂ → L.length ≠ 1 := by
    intro α L f₁ f₂ hf₁ hf₂ hne
    rcases L with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp
    · simp only [List.mem_singleton] at hf₁ hf₂
      exact absurd (hf₁.trans hf₂.symm) hne
    · simp

  have hPairwiseOfNodup : ∀ {α : Type} {R : α → α → Prop} {l : List α},
      l.Nodup → (∀ x ∈ l, ∀ y ∈ l, x ≠ y → R x y) → List.Pairwise R l := by
    intro α R l hnd hR
    induction hnd with
    | nil => exact List.Pairwise.nil
    | @cons a l ha _ ih =>
      refine List.Pairwise.cons
        (fun y hy => hR a List.mem_cons_self y (List.mem_cons_of_mem a hy) (fun hay => ha y hy hay))
        (ih (fun x hx y hy hxy =>
          hR x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy))

  have hFlatMapCongr : ∀ {α β : Type} (l : List α) (f g : α → List β),
      (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g := by
    intro α β l f g hfg
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.flatMap_cons]
      rw [hfg a List.mem_cons_self, ih (fun x hx => hfg x (List.mem_cons_of_mem a hx))]

  have hPairLen : ∀ {α β : Type} (af bf : α → β) (Q : List α),
      (Q.flatMap (fun p => [af p, bf p])).length = 2 * Q.length := by
    intro α β af bf Q
    induction Q with
    | nil => simp
    | cons p ps ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, ih]
      omega

  have hPairGet : ∀ {α β : Type} (af bf : α → β) (Q : List α) (k : ℕ)
      (hk : k < (Q.flatMap (fun p => [af p, bf p])).length),
      (Q.flatMap (fun p => [af p, bf p]))[k]'hk =
        if k % 2 = 0 then
          af (Q[k / 2]'(by have := hPairLen af bf Q; omega))
        else
          bf (Q[k / 2]'(by have := hPairLen af bf Q; omega)) := by
    intro α β af bf Q
    induction Q with
    | nil =>
      intro k hk
      simp at hk
    | cons p ps ih =>
      intro k hk
      rcases k with _ | _ | k'
      · simp
      · simp
      · have hk' : k' < (ps.flatMap (fun q => [af q, bf q])).length := by
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons] at hk
          omega
        have hstep : ((p :: ps).flatMap (fun q => [af q, bf q]))[k' + 2]'hk =
            (ps.flatMap (fun q => [af q, bf q]))[k']'hk' := by
          simp [List.flatMap_cons]
        rw [hstep, ih k' hk']
        have hdiv : (k' + 2) / 2 = k' / 2 + 1 := by omega
        have hmod : (k' + 2) % 2 = k' % 2 := by omega
        simp only [hmod, hdiv, List.getElem_cons_succ]

  have hFlatEnds : ∀ {α : Type} (blocks : List (List α))
      (hNe : ∀ B ∈ blocks, B ≠ [])
      (hb : 0 < blocks.length),
      have hB0 : 0 < (blocks[0]'hb).length :=
        List.length_pos_of_ne_nil (hNe _ (List.getElem_mem hb))
      have hBL : 0 < (blocks[blocks.length - 1]'(Nat.sub_lt hb Nat.zero_lt_one)).length :=
        List.length_pos_of_ne_nil (hNe _ (List.getElem_mem (Nat.sub_lt hb Nat.zero_lt_one)))
      ∃ hP : 0 < (blocks.flatMap id).length,
        (blocks.flatMap id)[0]'hP = (blocks[0]'hb)[0]'hB0 ∧
        (blocks.flatMap id)[(blocks.flatMap id).length - 1]'(Nat.sub_lt hP Nat.zero_lt_one) =
          (blocks[blocks.length - 1]'(Nat.sub_lt hb Nat.zero_lt_one))[(blocks[blocks.length - 1]'(Nat.sub_lt hb Nat.zero_lt_one)).length - 1]'(Nat.sub_lt hBL Nat.zero_lt_one) := by
    intro α blocks
    induction blocks with
    | nil =>
      intro _ hb
      simp at hb
    | cons B₀ rest ih =>
      rcases rest with _ | ⟨B₁, rest'⟩
      · intro hNe _
        have hB0_pos : 0 < B₀.length := List.length_pos_of_ne_nil (hNe B₀ List.mem_cons_self)
        have hEq : ([B₀].flatMap id) = B₀ := by simp
        refine ⟨by simpa [hEq] using hB0_pos, ?_, ?_⟩
        · simp
        · simp
      · intro hNe _
        have hB0_pos : 0 < B₀.length := List.length_pos_of_ne_nil (hNe B₀ List.mem_cons_self)
        have hRestNe : ∀ B ∈ B₁ :: rest', B ≠ [] :=
          fun B hB => hNe B (List.mem_cons_of_mem B₀ hB)
        obtain ⟨hTailPos, hTail0, hTailLast⟩ := ih hRestNe (by simp)
        have hTotPos : 0 < (B₀ ++ (B₁ :: rest').flatMap id).length := by
          rw [List.length_append]
          omega
        refine ⟨hTotPos, ?_, ?_⟩
        · change (B₀ ++ (B₁ :: rest').flatMap id)[0]'hTotPos = _
          rw [List.getElem_append_left hB0_pos]
          rfl
        · change (B₀ ++ (B₁ :: rest').flatMap id)[(B₀ ++ (B₁ :: rest').flatMap id).length - 1]'(Nat.sub_lt hTotPos Nat.zero_lt_one) = _
          have hge : B₀.length ≤ (B₀ ++ (B₁ :: rest').flatMap id).length - 1 := by
            rw [List.length_append]
            omega
          rw [List.getElem_append_right hge]
          have hsub_eq : (B₀ ++ (B₁ :: rest').flatMap id).length - 1 - B₀.length =
              ((B₁ :: rest').flatMap id).length - 1 := by
            rw [List.length_append]
            omega
          have hidx_eq :
              ((B₁ :: rest').flatMap id)[(B₀ ++ (B₁ :: rest').flatMap id).length - 1 - B₀.length]'(by
                rw [hsub_eq]; exact Nat.sub_lt hTailPos Nat.zero_lt_one) =
              ((B₁ :: rest').flatMap id)[((B₁ :: rest').flatMap id).length - 1]'(Nat.sub_lt hTailPos Nat.zero_lt_one) := by
            simp only [hsub_eq]
          rw [hidx_eq, hTailLast]
          rfl

  have hFlatAdjLinear : ∀ {α : Type} (blocks : List (List α)),
      (∀ B ∈ blocks, B ≠ []) →
      ∀ (q : ℕ) (hq : q + 1 < (blocks.flatMap id).length),
        ∃ (j : ℕ) (hj : j < blocks.length),
          (∃ (r : ℕ) (hr : r + 1 < (blocks[j]'hj).length),
            (blocks.flatMap id)[q]'(Nat.lt_of_succ_lt hq) =
              (blocks[j]'hj)[r]'(Nat.lt_of_succ_lt hr) ∧
            (blocks.flatMap id)[q + 1]'hq = (blocks[j]'hj)[r + 1]'hr) ∨
          (∃ (hj1 : j + 1 < blocks.length)
             (hBj : 0 < (blocks[j]'hj).length)
             (hBj1 : 0 < (blocks[j + 1]'hj1).length),
            (blocks.flatMap id)[q]'(Nat.lt_of_succ_lt hq) =
              (blocks[j]'hj)[(blocks[j]'hj).length - 1]'(Nat.sub_lt hBj Nat.zero_lt_one) ∧
            (blocks.flatMap id)[q + 1]'hq = (blocks[j + 1]'hj1)[0]'hBj1) := by
    intro α blocks
    induction blocks with
    | nil =>
      intro _ q hq
      simp at hq
    | cons B₀ rest ih =>
      intro hNe q hq
      have hB0_pos : 0 < B₀.length := List.length_pos_of_ne_nil (hNe B₀ List.mem_cons_self)
      have hRestNe : ∀ B ∈ rest, B ≠ [] := fun B hB => hNe B (List.mem_cons_of_mem B₀ hB)
      simp only [List.flatMap_cons, id_eq] at hq
      by_cases hlt : q + 1 < B₀.length
      · refine ⟨0, by simp, Or.inl ⟨q, hlt, ?_, ?_⟩⟩
        · simp only [List.flatMap_cons, id_eq]
          rw [List.getElem_append_left (Nat.lt_of_succ_lt hlt)]
          rfl
        · simp only [List.flatMap_cons, id_eq]
          rw [List.getElem_append_left hlt]
          rfl
      · by_cases heq : q + 1 = B₀.length
        · have hRestFlatPos : 0 < (rest.flatMap id).length := by
            rw [List.length_append] at hq
            omega
          have hRestPos : 0 < rest.length := by
            rcases rest with _ | ⟨B₁, rest'⟩
            · simp at hRestFlatPos
            · simp
          obtain ⟨hP_rest, hRest0, _⟩ := hFlatEnds rest hRestNe hRestPos
          have hB1_pos : 0 < (rest[0]'hRestPos).length :=
            List.length_pos_of_ne_nil (hRestNe _ (List.getElem_mem hRestPos))
          refine ⟨0, by simp, Or.inr ⟨Nat.succ_lt_succ hRestPos, hB0_pos, hB1_pos, ?_, ?_⟩⟩
          · simp only [List.flatMap_cons, id_eq]
            have hq_lt : q < B₀.length := by omega
            rw [List.getElem_append_left hq_lt]
            have hq_sub : q = B₀.length - 1 := by omega
            simp [hq_sub]
          · simp only [List.flatMap_cons, id_eq]
            have hge : B₀.length ≤ q + 1 := by omega
            rw [List.getElem_append_right hge]
            have hsub0 : q + 1 - B₀.length = 0 := by omega
            have hidx0 : (rest.flatMap id)[q + 1 - B₀.length]'(by rw [hsub0]; exact hP_rest) =
                (rest.flatMap id)[0]'hP_rest := by
              simp only [hsub0]
            rw [hidx0, hRest0]
            rfl
        · have hge_q : B₀.length ≤ q := by omega
          have hge_q1 : B₀.length ≤ q + 1 := by omega
          have hq'_lt : (q - B₀.length) + 1 < (rest.flatMap id).length := by
            rw [List.length_append] at hq
            omega
          obtain ⟨j', hj', hCases⟩ := ih hRestNe (q - B₀.length) hq'_lt
          refine ⟨j' + 1, Nat.succ_lt_succ hj', ?_⟩
          have hEq_q : ((B₀ :: rest).flatMap id)[q]'(Nat.lt_of_succ_lt hq) =
              (rest.flatMap id)[q - B₀.length]'(Nat.lt_of_succ_lt hq'_lt) := by
            simp only [List.flatMap_cons, id_eq]
            exact List.getElem_append_right hge_q
          have hEq_q1 : ((B₀ :: rest).flatMap id)[q + 1]'hq =
              (rest.flatMap id)[(q - B₀.length) + 1]'hq'_lt := by
            simp only [List.flatMap_cons, id_eq]
            rw [List.getElem_append_right hge_q1]
            have hsub1 : q + 1 - B₀.length = (q - B₀.length) + 1 := by omega
            simp only [hsub1]
          rcases hCases with ⟨r, hr, h1, h2⟩ | ⟨hj'1, hBj, hBj1, h1, h2⟩
          · exact Or.inl ⟨r, hr, hEq_q.trans h1, hEq_q1.trans h2⟩
          · exact Or.inr ⟨Nat.succ_lt_succ hj'1, hBj, hBj1, hEq_q.trans h1, hEq_q1.trans h2⟩

  have hDropLastRim : ∀ (u_hat v_hat : Fin M.n)
      (tc : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
      (wc : List (Fin M.n)),
      1 ≤ wc.length →
      tc.length = wc.length + 1 →
      (cut2epEdgeRimSimps u_hat v_hat tc wc).dropLast =
        (List.range wc.length).flatMap (fun r =>
          if hr : r < wc.length ∧ r < tc.length then
            [zhTetFinset (tc[r]'hr.2), {u_hat, v_hat, wc[r]'hr.1}]
          else []) := by
    intro u_hat v_hat tc wc hm1 htl
    rcases tc with _ | ⟨t₀, ts⟩
    · simp at htl
    · rcases wc with _ | ⟨w₀, ws⟩
      · simp at hm1
      · have ht_pos : 0 < (t₀ :: ts).length := by simp
        have hw_pos : 0 < (w₀ :: ws).length := by simp
        let F : ℕ → List (Finset (Fin M.n)) := fun r =>
          if hr : r < (w₀ :: ws).length ∧ r < (t₀ :: ts).length then
            [zhTetFinset ((t₀ :: ts)[r]'hr.2), {u_hat, v_hat, (w₀ :: ws)[r]'hr.1}]
          else []
        have hF0 : [zhTetFinset t₀, {u_hat, v_hat, w₀}] = F 0 := by
          dsimp [F]
        have hUnfold : cut2epEdgeRimSimps u_hat v_hat (t₀ :: ts) (w₀ :: ws) =
            (F 0 ++ (List.range ((w₀ :: ws).length - 1)).flatMap (fun k => F (k + 1))) ++
              [zhTetFinset ((t₀ :: ts)[(t₀ :: ts).length - 1]'(Nat.sub_lt ht_pos Nat.zero_lt_one))] := by
          dsimp only [cut2epEdgeRimSimps]
          simp only [ht_pos, ↓reduceDIte, hF0]
          rfl
        rw [hUnfold, List.dropLast_concat]
        have hSubLen : (w₀ :: ws).length - 1 = ws.length := by simp
        rw [hSubLen]
        have hRange : List.range (w₀ :: ws).length = 0 :: (List.range ws.length).map Nat.succ := by
          simp only [List.length_cons]
          exact List.range_succ_eq_map
        rw [hRange, List.flatMap_cons, List.flatMap_map]

  have hNoSameDir : ∀ {f₁ f₂ : Fin S.n × Fin S.n × Fin S.n} {a c : Fin S.n},
      f₁ ∈ S.tris → f₂ ∈ S.tris →
      pbtcTriHasDirEdge f₁ a c = true →
      pbtcTriHasDirEdge f₂ a c = true →
      f₁ = f₂ := by
    intro f₁ f₂ a c hf₁ hf₂ hd₁ hd₂
    by_contra hne
    exact hClosedOri.2.2.2.2.2.1 f₁ hf₁ f₂ hf₂ hne a c ⟨hd₁, hd₂⟩

  have hPerUB : ∀ (u : Fin S.n) (b : Bool),
      ∃ cyc : List (Fin (cut2epSdCard M)),
        let lidT := cut2epSphLidTris M c₁ h_ext V_S (ι_S u) b
        IsBdryCycleWalk2 (cut2epSdCard M) lidT cyc ∧
        (cyc.map (fun j => ((cut2epSdEquiv M).symm j).1)) =
          (List.finRange (usOf u).length).flatMap (fun i =>
            let v := (usOf u)[i.val]'i.isLt
            (cut2epEdgeRimSimps (ι_S u) (ι_S v) (tChainOf u v b) (wChainOf u v b)).dropLast) := by
    intro u b
    let u_hat : Fin M.n := ι_S u
    let N_sd : ℕ := cut2epSdCard M
    let lidT := cut2epSphLidTris M c₁ h_ext V_S u_hat b
    let sidePred : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → Prop :=
      fun t => if b then ∀ y ∈ zhTetFinset t \ V_S, c₁ < h_ext y
               else ∀ y ∈ zhTetFinset t \ V_S, h_ext y < c₁
    let sdSimp : Fin N_sd → Finset (Fin M.n) := fun q => ((cut2epSdEquiv M).symm q).1
    let sdCard : Fin N_sd → ℕ := fun q => (sdSimp q).card

    have hu_VS : u_hat ∈ V_S := Finset.mem_image_of_mem ι_S (Finset.mem_univ u)
    have hPure_u : ∀ t ∈ M.tets, u_hat ∈ zhTetFinset t →
        (∀ y ∈ zhTetFinset t \ V_S, h_ext y < c₁) ∨
        (∀ y ∈ zhTetFinset t \ V_S, c₁ < h_ext y) :=
      fun t ht hu_t => hPureSide t ht ⟨u_hat, Finset.mem_inter.mpr ⟨hu_t, hu_VS⟩⟩

    have hSdSimpApply : ∀ (s : Finset (Fin M.n)) (hs : s ∈ cut2epSdSimps M),
        sdSimp (cut2epSdEquiv M ⟨s, hs⟩) = s := by
      intro s hs
      exact congrArg Subtype.val ((cut2epSdEquiv M).symm_apply_apply ⟨s, hs⟩)

    have hSdCardApply : ∀ (s : Finset (Fin M.n)) (hs : s ∈ cut2epSdSimps M),
        sdCard (cut2epSdEquiv M ⟨s, hs⟩) = s.card := by
      intro s hs
      dsimp [sdCard]
      rw [hSdSimpApply]

    have hSdEquivEq : ∀ {s s' : Finset (Fin M.n)} (hs : s ∈ cut2epSdSimps M)
        (hs' : s' ∈ cut2epSdSimps M),
        cut2epSdEquiv M ⟨s, hs⟩ = cut2epSdEquiv M ⟨s', hs'⟩ ↔ s = s' := by
      intro s s' hs hs'
      constructor
      · intro h
        exact Subtype.ext_iff.mp ((cut2epSdEquiv M).injective h)
      · intro h
        exact congrArg (cut2epSdEquiv M) (Subtype.ext h)

    
    have hLidNodup : lidT.Nodup := List.nodup_dedup _

    have hMemLid : ∀ f : Finset (Fin N_sd),
        f ∈ lidT ↔
          ∃ t ∈ M.tets, u_hat ∈ zhTetFinset t ∧ sidePred t ∧
            ∃ w ∈ zhTetFinset t \ V_S, ∃ x ∈ zhTetFinset t \ {u_hat, w},
            ∃ (h1 : ({u_hat, w} : Finset (Fin M.n)) ∈ cut2epSdSimps M)
              (h2 : ({u_hat, w, x} : Finset (Fin M.n)) ∈ cut2epSdSimps M)
              (h3 : zhTetFinset t ∈ cut2epSdSimps M),
              f = {cut2epSdEquiv M ⟨{u_hat, w}, h1⟩,
                   cut2epSdEquiv M ⟨{u_hat, w, x}, h2⟩,
                   cut2epSdEquiv M ⟨zhTetFinset t, h3⟩} := by
      intro f
      dsimp only [lidT, cut2epSphLidTris]
      rw [List.mem_dedup]
      constructor
      · intro hf
        obtain ⟨t, ht_ub, hf_t⟩ := List.mem_flatMap.mp hf
        rw [List.mem_filter, decide_eq_true_eq] at ht_ub
        obtain ⟨ht_mem, hu_t, hSide⟩ := ht_ub
        obtain ⟨w, hw_fl, hf_w⟩ := List.mem_flatMap.mp hf_t
        rw [List.mem_filter, decide_eq_true_eq] at hw_fl
        have hw_mem : w ∈ zhTetFinset t \ V_S := hw_fl.2
        obtain ⟨x, hx_fl, hOpt⟩ := List.mem_filterMap.mp hf_w
        rw [List.mem_filter, decide_eq_true_eq] at hx_fl
        have hx_mem : x ∈ zhTetFinset t \ {u_hat, w} := hx_fl.2
        split_ifs at hOpt with h1 h2 h3
        refine ⟨t, ht_mem, hu_t, hSide, w, hw_mem, x, hx_mem, h1, h2, h3, ?_⟩
        exact (Option.some.inj hOpt).symm
      · rintro ⟨t, ht_mem, hu_t, hSide, w, hw_mem, x, hx_mem, h1, h2, h3, rfl⟩
        refine List.mem_flatMap.mpr ⟨t, ?_, ?_⟩
        · rw [List.mem_filter, decide_eq_true_eq]
          exact ⟨ht_mem, hu_t, hSide⟩
        · refine List.mem_flatMap.mpr ⟨w, ?_, ?_⟩
          · rw [List.mem_filter, decide_eq_true_eq]
            exact ⟨List.mem_finRange w, hw_mem⟩
          · refine List.mem_filterMap.mpr ⟨x, ?_, ?_⟩
            · rw [List.mem_filter, decide_eq_true_eq]
              exact ⟨List.mem_finRange x, hx_mem⟩
            · simp only [h1, h2, h3, ↓reduceDIte]

    have hGenCards : ∀ {t w x}, t ∈ M.tets → u_hat ∈ zhTetFinset t →
        w ∈ zhTetFinset t \ V_S → x ∈ zhTetFinset t \ {u_hat, w} →
        ({u_hat, w} : Finset (Fin M.n)).card = 2 ∧
        ({u_hat, w, x} : Finset (Fin M.n)).card = 3 ∧
        (zhTetFinset t).card = 4 ∧
        ({u_hat, w} : Finset (Fin M.n)) ∈ cut2epSdSimps M ∧
        ({u_hat, w, x} : Finset (Fin M.n)) ∈ cut2epSdSimps M ∧
        zhTetFinset t ∈ cut2epSdSimps M := by
      intro t w x ht hu_t hw hx
      obtain ⟨hw_t, hw_not_VS⟩ := Finset.mem_sdiff.mp hw
      obtain ⟨hx_t, hx_not_uw⟩ := Finset.mem_sdiff.mp hx
      have hu_ne_w : u_hat ≠ w := fun h => hw_not_VS (h ▸ hu_VS)
      have hx_ne_u : x ≠ u_hat := fun h => hx_not_uw (by simp [h])
      have hx_ne_w : x ≠ w := fun h => hx_not_uw (by simp [h])
      have hc1 : ({u_hat, w} : Finset (Fin M.n)).card = 2 := Finset.card_pair hu_ne_w
      have hu_not_wx : u_hat ∉ ({w, x} : Finset (Fin M.n)) := by
        simp [hu_ne_w, Ne.symm hx_ne_u]
      have hc2 : ({u_hat, w, x} : Finset (Fin M.n)).card = 3 := by
        rw [Finset.card_insert_of_notMem hu_not_wx, Finset.card_pair (Ne.symm hx_ne_w)]
      have hc3 : (zhTetFinset t).card = 4 := hFC1.2.2.1 t ht
      have hs1_sub : ({u_hat, w} : Finset (Fin M.n)) ⊆ zhTetFinset t := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hu_t
        · rw [Finset.mem_singleton.mp hz']; exact hw_t
      have hs2_sub : ({u_hat, w, x} : Finset (Fin M.n)) ⊆ zhTetFinset t := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hu_t
        · rcases Finset.mem_insert.mp hz' with rfl | hz''
          · exact hw_t
          · rw [Finset.mem_singleton.mp hz'']; exact hx_t
      exact ⟨hc1, hc2, hc3,
        hMemSdOfSub ht ⟨u_hat, by simp⟩ hs1_sub,
        hMemSdOfSub ht ⟨u_hat, by simp⟩ hs2_sub,
        hMemSdOfSub ht ⟨u_hat, hu_t⟩ Finset.Subset.rfl⟩

    have hBdryIff : ∀ e : Finset (Fin N_sd),
        e ∈ surf2BdryEdges N_sd lidT ↔
          ∃ t ∈ M.tets, u_hat ∈ zhTetFinset t ∧ sidePred t ∧
            ∃ w ∈ zhTetFinset t \ V_S, ∃ v_hat ∈ (zhTetFinset t ∩ V_S) \ {u_hat},
            ∃ (hs2 : ({u_hat, v_hat, w} : Finset (Fin M.n)) ∈ cut2epSdSimps M)
              (hs3 : zhTetFinset t ∈ cut2epSdSimps M),
              e = {cut2epSdEquiv M ⟨{u_hat, v_hat, w}, hs2⟩,
                   cut2epSdEquiv M ⟨zhTetFinset t, hs3⟩} := by
      intro e
      constructor
      · intro he
        obtain ⟨he_edges, hfl_len⟩ := Finset.mem_filter.mp he
        obtain ⟨_, he_card, f, hf_lid, he_sub⟩ := Finset.mem_filter.mp he_edges
        obtain ⟨t, ht, hu_t, hSide, w, hw, x, hx, h1, h2, h3, hf_eq⟩ := (hMemLid f).mp hf_lid
        obtain ⟨hc1, hc2, hc3, _, _, _⟩ := hGenCards ht hu_t hw hx
        let j₁ := cut2epSdEquiv M ⟨{u_hat, w}, h1⟩
        let j₂ := cut2epSdEquiv M ⟨{u_hat, w, x}, h2⟩
        let j₃ := cut2epSdEquiv M ⟨zhTetFinset t, h3⟩
        have hsd1 : sdCard j₁ = 2 := by rw [hSdCardApply]; exact hc1
        have hsd2 : sdCard j₂ = 3 := by rw [hSdCardApply]; exact hc2
        have hsd3 : sdCard j₃ = 4 := by rw [hSdCardApply]; exact hc3
        obtain ⟨q_a, q_c, hqa_ne_qc, rfl⟩ := Finset.card_eq_two.mp he_card
        have hqa_mem : q_a ∈ ({j₁, j₂, j₃} : Finset (Fin N_sd)) := hf_eq ▸ he_sub (by simp)
        have hqc_mem : q_c ∈ ({j₁, j₂, j₃} : Finset (Fin N_sd)) := hf_eq ▸ he_sub (by simp)
        have hThreeCases :
            ({q_a, q_c} : Finset (Fin N_sd)) = {j₁, j₃} ∨
            ({q_a, q_c} : Finset (Fin N_sd)) = {j₁, j₂} ∨
            ({q_a, q_c} : Finset (Fin N_sd)) = {j₂, j₃} := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqa_mem hqc_mem
          rcases hqa_mem with rfl | rfl | rfl <;> rcases hqc_mem with rfl | rfl | rfl
          · exact absurd rfl hqa_ne_qc
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (Finset.pair_comm _ _))
          · exact absurd rfl hqa_ne_qc
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl (Finset.pair_comm _ _)
          · exact Or.inr (Or.inr (Finset.pair_comm _ _))
          · exact absurd rfl hqa_ne_qc
        rcases hThreeCases with hPair | hPair | hPair
        · 
          exfalso
          obtain ⟨hw_t, _⟩ := Finset.mem_sdiff.mp hw
          have huw_sub : ({u_hat, w} : Finset (Fin M.n)) ⊆ zhTetFinset t := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hu_t
            · rw [Finset.mem_singleton.mp hz']; exact hw_t
          have hDiffCard : (zhTetFinset t \ {u_hat, w}).card = 2 := by
            rw [Finset.card_sdiff_of_subset huw_sub, hc3, hc1]
          obtain ⟨x', hx', hx'_ne⟩ := Finset.exists_mem_ne (by omega : 1 < (zhTetFinset t \ {u_hat, w}).card) x
          obtain ⟨_, hc2', _, _, h2', _⟩ := hGenCards ht hu_t hw hx'
          let j'₂ := cut2epSdEquiv M ⟨{u_hat, w, x'}, h2'⟩
          let f' : Finset (Fin N_sd) := {j₁, j'₂, j₃}
          have hf'_lid : f' ∈ lidT :=
            (hMemLid f').mpr ⟨t, ht, hu_t, hSide, w, hw, x', hx', h1, h2', h3, rfl⟩
          have hf_fl : f ∈ lidT.filter (fun g => decide (({q_a, q_c} : Finset (Fin N_sd)) ⊆ g)) := by
            rw [List.mem_filter, decide_eq_true_eq]
            exact ⟨hf_lid, he_sub⟩
          have hf'_fl : f' ∈ lidT.filter (fun g => decide (({q_a, q_c} : Finset (Fin N_sd)) ⊆ g)) := by
            rw [List.mem_filter, decide_eq_true_eq]
            refine ⟨hf'_lid, ?_⟩
            rw [hPair]
            intro z hz
            simp only [f', Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            tauto
          have hf_ne : f ≠ f' := by
            intro hEqF
            have hj'₂_in : j'₂ ∈ ({j₁, j₂, j₃} : Finset (Fin N_sd)) := by
              rw [← hf_eq, hEqF]
              simp [f']
            have hsd2' : sdCard j'₂ = 3 := by rw [hSdCardApply]; exact hc2'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj'₂_in
            rcases hj'₂_in with hEq1 | hEq2 | hEq3
            · rw [hEq1, hsd1] at hsd2'; omega
            · have hSetEq : ({u_hat, w, x'} : Finset (Fin M.n)) = {u_hat, w, x} :=
                (hSdEquivEq h2' h2).mp hEq2
              have hx'_in : x' ∈ ({u_hat, w, x} : Finset (Fin M.n)) := by
                rw [← hSetEq]; simp
              obtain ⟨_, hx'_not_uw⟩ := Finset.mem_sdiff.mp hx'
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx'_in hx'_not_uw
              tauto
            · rw [hEq3, hsd3] at hsd2'; omega
          exact hLenNeOne hf_fl hf'_fl hf_ne hfl_len
        · 
          exfalso
          let g : Finset (Fin M.n) := {u_hat, w, x}
          obtain ⟨hw_t, _⟩ := Finset.mem_sdiff.mp hw
          obtain ⟨hx_t, _⟩ := Finset.mem_sdiff.mp hx
          have hg_sub : g ⊆ zhTetFinset t := by
            intro z hz
            simp only [g, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact hu_t
            · exact hw_t
            · exact hx_t
          let L_t := M.tets.filter (fun t' => decide (g ⊆ zhTetFinset t'))
          have hLt_or : L_t.length = 1 ∨ L_t.length = 2 :=
            hFC1.2.2.2.2.1 g hc2 ⟨t, ht, hg_sub⟩
          have hLt_ne1 : L_t.length ≠ 1 := by
            intro h1_len
            have hBdry : M.isBdryFace g := ⟨hc2, h1_len⟩
            exact hInt u g hBdry (by simp [g, u_hat])
          have hLt_len2 : L_t.length = 2 := hLt_or.resolve_left hLt_ne1
          have hLt_nodup : L_t.Nodup := List.Nodup.filter _ hTetsNodup
          have hLt_card : L_t.toFinset.card = 2 := by
            rw [List.toFinset_card_of_nodup hLt_nodup, hLt_len2]
          obtain ⟨t', ht'_fin, ht'_ne⟩ :=
            Finset.exists_mem_ne (by omega : 1 < L_t.toFinset.card) t
          have ht'_Lt : t' ∈ L_t := List.mem_toFinset.mp ht'_fin
          rw [List.mem_filter, decide_eq_true_eq] at ht'_Lt
          obtain ⟨ht'_mem, hg_sub'⟩ := ht'_Lt
          have hu_t' : u_hat ∈ zhTetFinset t' := hg_sub' (by simp [g])
          have hw_sdiff' : w ∈ zhTetFinset t' \ V_S :=
            Finset.mem_sdiff.mpr ⟨hg_sub' (by simp [g]), (Finset.mem_sdiff.mp hw).2⟩
          have hx_sdiff' : x ∈ zhTetFinset t' \ {u_hat, w} :=
            Finset.mem_sdiff.mpr ⟨hg_sub' (by simp [g]), (Finset.mem_sdiff.mp hx).2⟩
          have hSide' : sidePred t' := by
            rcases hPure_u t' ht'_mem hu_t' with hNeg' | hPos'
            · cases b with
              | false => exact hNeg'
              | true =>
                have h1w : c₁ < h_ext w := hSide w hw
                have h2w : h_ext w < c₁ := hNeg' w hw_sdiff'
                exact absurd h1w (not_lt_of_gt h2w)
            · cases b with
              | false =>
                have h1w : h_ext w < c₁ := hSide w hw
                have h2w : c₁ < h_ext w := hPos' w hw_sdiff'
                exact absurd h1w (not_lt_of_gt h2w)
              | true => exact hPos'
          obtain ⟨_, _, hc3', _, _, h3'⟩ := hGenCards ht'_mem hu_t' hw_sdiff' hx_sdiff'
          let j'₃ := cut2epSdEquiv M ⟨zhTetFinset t', h3'⟩
          let f' : Finset (Fin N_sd) := {j₁, j₂, j'₃}
          have hf'_lid : f' ∈ lidT :=
            (hMemLid f').mpr ⟨t', ht'_mem, hu_t', hSide', w, hw_sdiff', x, hx_sdiff', h1, h2, h3', rfl⟩
          have hf_fl : f ∈ lidT.filter (fun h => decide (({q_a, q_c} : Finset (Fin N_sd)) ⊆ h)) := by
            rw [List.mem_filter, decide_eq_true_eq]
            exact ⟨hf_lid, he_sub⟩
          have hf'_fl : f' ∈ lidT.filter (fun h => decide (({q_a, q_c} : Finset (Fin N_sd)) ⊆ h)) := by
            rw [List.mem_filter, decide_eq_true_eq]
            refine ⟨hf'_lid, ?_⟩
            rw [hPair]
            intro z hz
            simp only [f', Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            tauto
          have hf_ne : f ≠ f' := by
            intro hEqF
            have hj'₃_in : j'₃ ∈ ({j₁, j₂, j₃} : Finset (Fin N_sd)) := by
              rw [← hf_eq, hEqF]
              simp [f']
            have hsd3' : sdCard j'₃ = 4 := by rw [hSdCardApply]; exact hc3'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj'₃_in
            rcases hj'₃_in with hEq1 | hEq2 | hEq3
            · rw [hEq1, hsd1] at hsd3'; omega
            · rw [hEq2, hsd2] at hsd3'; omega
            · have hTetEq : zhTetFinset t' = zhTetFinset t := (hSdEquivEq h3' h3).mp hEq3
              exact ht'_ne (hTetFinsetInj ht'_mem ht hTetEq)
          exact hLenNeOne hf_fl hf'_fl hf_ne hfl_len
        · 
          by_cases hx_VS : x ∈ V_S
          · obtain ⟨hx_t, hx_not_uw⟩ := Finset.mem_sdiff.mp hx
            have hx_ne_u : x ≠ u_hat := fun h => hx_not_uw (by simp [h])
            have hx_mem_vhat : x ∈ (zhTetFinset t ∩ V_S) \ {u_hat} := by
              simp [hx_t, hx_VS, hx_ne_u]
            have hSwap : ({u_hat, x, w} : Finset (Fin M.n)) = {u_hat, w, x} := by
              ext z; simp; tauto
            have hs2_x : ({u_hat, x, w} : Finset (Fin M.n)) ∈ cut2epSdSimps M := hSwap ▸ h2
            refine ⟨t, ht, hu_t, hSide, w, hw, x, hx_mem_vhat, hs2_x, h3, ?_⟩
            rw [hPair]
            have hj₂_eq : j₂ = cut2epSdEquiv M ⟨{u_hat, x, w}, hs2_x⟩ :=
              (hSdEquivEq h2 hs2_x).mpr hSwap.symm
            rw [hj₂_eq]
          · exfalso
            obtain ⟨hx_t, hx_not_uw⟩ := Finset.mem_sdiff.mp hx
            obtain ⟨hw_t, hw_not_VS⟩ := Finset.mem_sdiff.mp hw
            have hx_sdiff : x ∈ zhTetFinset t \ V_S := Finset.mem_sdiff.mpr ⟨hx_t, hx_VS⟩
            have hw_ne_u : w ≠ u_hat := fun h => hw_not_VS (h ▸ hu_VS)
            have hw_ne_x : w ≠ x := fun h => hx_not_uw (by simp [h])
            have hw_sdiff_ux : w ∈ zhTetFinset t \ {u_hat, x} := by
              simp [hw_t, hw_ne_u, hw_ne_x]
            obtain ⟨hc1', _, _, h1', h2', _⟩ := hGenCards ht hu_t hx_sdiff hw_sdiff_ux
            let j'₁ := cut2epSdEquiv M ⟨{u_hat, x}, h1'⟩
            have hSwap : ({u_hat, x, w} : Finset (Fin M.n)) = {u_hat, w, x} := by
              ext z; simp; tauto
            have hj₂_eq : cut2epSdEquiv M ⟨{u_hat, x, w}, h2'⟩ = j₂ :=
              (hSdEquivEq h2' h2).mpr hSwap
            let f' : Finset (Fin N_sd) := {j'₁, j₂, j₃}
            have hf'_lid : f' ∈ lidT := by
              refine (hMemLid f').mpr ⟨t, ht, hu_t, hSide, x, hx_sdiff, w, hw_sdiff_ux, h1', h2', h3, ?_⟩
              dsimp only [f', j'₁, j₃]
              rw [hj₂_eq]
            have hf_fl : f ∈ lidT.filter (fun h => decide (({q_a, q_c} : Finset (Fin N_sd)) ⊆ h)) := by
              rw [List.mem_filter, decide_eq_true_eq]
              exact ⟨hf_lid, he_sub⟩
            have hf'_fl : f' ∈ lidT.filter (fun h => decide (({q_a, q_c} : Finset (Fin N_sd)) ⊆ h)) := by
              rw [List.mem_filter, decide_eq_true_eq]
              refine ⟨hf'_lid, ?_⟩
              rw [hPair]
              intro z hz
              simp only [f', Finset.mem_insert, Finset.mem_singleton] at hz ⊢
              tauto
            have hf_ne : f ≠ f' := by
              intro hEqF
              have hj'₁_in : j'₁ ∈ ({j₁, j₂, j₃} : Finset (Fin N_sd)) := by
                rw [← hf_eq, hEqF]
                simp [f']
              have hsd1' : sdCard j'₁ = 2 := by rw [hSdCardApply]; exact hc1'
              simp only [Finset.mem_insert, Finset.mem_singleton] at hj'₁_in
              rcases hj'₁_in with hEq1 | hEq2 | hEq3
              · have hSetEq : ({u_hat, x} : Finset (Fin M.n)) = {u_hat, w} :=
                  (hSdEquivEq h1' h1).mp hEq1
                have hx_in : x ∈ ({u_hat, w} : Finset (Fin M.n)) := by
                  rw [← hSetEq]; simp
                exact hx_not_uw hx_in
              · rw [hEq2, hsd2] at hsd1'; omega
              · rw [hEq3, hsd3] at hsd1'; omega
            exact hLenNeOne hf_fl hf'_fl hf_ne hfl_len
      · rintro ⟨t, ht, hu_t, hSide, w, hw, v_hat, hv_hat, hs2, hs3, rfl⟩
        obtain ⟨hw_t, hw_not_VS⟩ := Finset.mem_sdiff.mp hw
        obtain ⟨hv_inter, hv_not_u⟩ := Finset.mem_sdiff.mp hv_hat
        obtain ⟨hv_t, hv_VS⟩ := Finset.mem_inter.mp hv_inter
        have hv_ne_u : v_hat ≠ u_hat := by simpa using hv_not_u
        have hv_ne_w : v_hat ≠ w := fun h => hw_not_VS (h ▸ hv_VS)
        have hv_sdiff : v_hat ∈ zhTetFinset t \ {u_hat, w} := by
          simp [hv_t, hv_ne_u, hv_ne_w]
        obtain ⟨_, hc2', hc3, h1, h2', _⟩ := hGenCards ht hu_t hw hv_sdiff
        have hSwap : ({u_hat, w, v_hat} : Finset (Fin M.n)) = {u_hat, v_hat, w} := by
          ext z; simp; tauto
        let j_s1 := cut2epSdEquiv M ⟨{u_hat, w}, h1⟩
        let j_s2 := cut2epSdEquiv M ⟨{u_hat, v_hat, w}, hs2⟩
        let j_s3 := cut2epSdEquiv M ⟨zhTetFinset t, hs3⟩
        have hj2_eq : cut2epSdEquiv M ⟨{u_hat, w, v_hat}, h2'⟩ = j_s2 :=
          (hSdEquivEq h2' hs2).mpr hSwap
        let f₀ : Finset (Fin N_sd) := {j_s1, j_s2, j_s3}
        have hf₀_lid : f₀ ∈ lidT := by
          refine (hMemLid f₀).mpr ⟨t, ht, hu_t, hSide, w, hw, v_hat, hv_sdiff, h1, h2', hs3, ?_⟩
          dsimp only [f₀, j_s1, j_s3]
          rw [hj2_eq]
        have hsd2 : sdCard j_s2 = 3 := by
          rw [← hj2_eq, hSdCardApply]
          exact hc2'
        have hsd3 : sdCard j_s3 = 4 := by
          rw [hSdCardApply]
          exact hc3
        have hj2_ne_j3 : j_s2 ≠ j_s3 := fun h => by
          rw [h, hsd3] at hsd2; omega
        have he_sub_f0 : ({j_s2, j_s3} : Finset (Fin N_sd)) ⊆ f₀ := by
          intro z hz
          simp only [f₀, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          tauto
        have he_edges : ({j_s2, j_s3} : Finset (Fin N_sd)) ∈ surf2Edges N_sd lidT :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hj2_ne_j3, f₀, hf₀_lid, he_sub_f0⟩
        refine Finset.mem_filter.mpr ⟨he_edges, ?_⟩
        let fl := lidT.filter (fun f => decide (({j_s2, j_s3} : Finset (Fin N_sd)) ⊆ f))
        have hf₀_fl : f₀ ∈ fl := by
          rw [List.mem_filter, decide_eq_true_eq]
          exact ⟨hf₀_lid, he_sub_f0⟩
        refine hLenEqOne (List.Nodup.filter _ hLidNodup) hf₀_fl ?_
        intro f hf_fl
        rw [List.mem_filter, decide_eq_true_eq] at hf_fl
        obtain ⟨hf_lid, he_sub⟩ := hf_fl
        obtain ⟨t', ht', hu_t', _, w', hw', x', hx', h1', h2'', h3', rfl⟩ := (hMemLid f).mp hf_lid
        obtain ⟨hc1'', hc2'', hc3'', _, _, _⟩ := hGenCards ht' hu_t' hw' hx'
        let j'₁ := cut2epSdEquiv M ⟨{u_hat, w'}, h1'⟩
        let j'₂ := cut2epSdEquiv M ⟨{u_hat, w', x'}, h2''⟩
        let j'₃ := cut2epSdEquiv M ⟨zhTetFinset t', h3'⟩
        have hsd'1 : sdCard j'₁ = 2 := by rw [hSdCardApply]; exact hc1''
        have hsd'2 : sdCard j'₂ = 3 := by rw [hSdCardApply]; exact hc2''
        have hsd'3 : sdCard j'₃ = 4 := by rw [hSdCardApply]; exact hc3''
        have hj2_in : j_s2 ∈ ({j'₁, j'₂, j'₃} : Finset (Fin N_sd)) :=
          he_sub (Finset.mem_insert_self _ _)
        have hj3_in : j_s3 ∈ ({j'₁, j'₂, j'₃} : Finset (Fin N_sd)) :=
          he_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hj'₂_eq : j'₂ = j_s2 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj2_in
          rcases hj2_in with hEq | hEq | hEq
          · rw [hEq, hsd'1] at hsd2; omega
          · exact hEq.symm
          · rw [hEq, hsd'3] at hsd2; omega
        have hj'₃_eq : j'₃ = j_s3 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj3_in
          rcases hj3_in with hEq | hEq | hEq
          · rw [hEq, hsd'1] at hsd3; omega
          · rw [hEq, hsd'2] at hsd3; omega
          · exact hEq.symm
        have hSet2Eq : ({u_hat, w', x'} : Finset (Fin M.n)) = {u_hat, v_hat, w} :=
          (hSdEquivEq h2'' hs2).mp hj'₂_eq
        have hw'_in : w' ∈ ({u_hat, v_hat, w} : Finset (Fin M.n)) := by
          rw [← hSet2Eq]; simp
        have hw'_not_VS : w' ∉ V_S := (Finset.mem_sdiff.mp hw').2
        have hw'_eq : w' = w := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw'_in
          rcases hw'_in with rfl | rfl | rfl
          · exact absurd hu_VS hw'_not_VS
          · exact absurd hv_VS hw'_not_VS
          · rfl
        have hj'₁_eq : j'₁ = j_s1 :=
          (hSdEquivEq h1' h1).mpr (by rw [hw'_eq])
        change ({j'₁, j'₂, j'₃} : Finset (Fin N_sd)) = {j_s1, j_s2, j_s3}
        rw [hj'₁_eq, hj'₂_eq, hj'₃_eq]

    
    let us := usOf u
    let d := us.length
    obtain ⟨hd3_raw, hus_nodup, hu_not_us, hFan, hFanCov⟩ := husOf u
    have hd3 : 3 ≤ d := hd3_raw
    have hd_pos : 0 < d := by omega

    let nextIdx : Fin d → Fin d := fun i => ⟨(i.val + 1) % d, Nat.mod_lt _ hd_pos⟩
    let prevIdx : Fin d → Fin d := fun i => ⟨(i.val + d - 1) % d, Nat.mod_lt _ hd_pos⟩
    let vOf : Fin d → Fin S.n := fun i => us[i.val]'i.isLt
    let vHat : Fin d → Fin M.n := fun i => ι_S (vOf i)
    let tcOf : Fin d → List (Fin M.n × Fin M.n × Fin M.n × Fin M.n) :=
      fun i => tChainOf u (vOf i) b
    let wcOf : Fin d → List (Fin M.n) := fun i => wChainOf u (vOf i) b
    let mOf : Fin d → ℕ := fun i => (wcOf i).length

    have hNextPrev : ∀ i : Fin d, nextIdx (prevIdx i) = i := by
      intro i
      ext
      dsimp [nextIdx, prevIdx]
      have hi := i.isLt
      by_cases h0 : i.val = 0
      · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d),
          show d - 1 + 1 = d by omega, Nat.mod_self]
      · have hrew : i.val + d - 1 = (i.val - 1) + d := by omega
        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < d),
          show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]

    have hNextNe : ∀ i : Fin d, nextIdx i ≠ i := by
      intro i hEq
      have hVal : (i.val + 1) % d = i.val := congrArg Fin.val hEq
      have hi := i.isLt
      by_cases hlt : i.val + 1 < d
      · rw [Nat.mod_eq_of_lt hlt] at hVal
        omega
      · have heq : i.val + 1 = d := by omega
        rw [heq, Nat.mod_self] at hVal
        omega

    have hPrevNe : ∀ i : Fin d, prevIdx i ≠ i := by
      intro i hEq
      have h1 : nextIdx (prevIdx i) = nextIdx i := congrArg nextIdx hEq
      rw [hNextPrev i] at h1
      exact hNextNe i h1.symm

    have hvOf_ne_u : ∀ i : Fin d, vOf i ≠ u := by
      intro i hEq
      have hmem : vOf i ∈ us := List.getElem_mem i.isLt
      rw [hEq] at hmem
      exact hu_not_us hmem

    have hvHat_ne_u : ∀ i : Fin d, vHat i ≠ u_hat :=
      fun i hEq => hvOf_ne_u i (hInj hEq)

    have hvHat_inj : Function.Injective vHat := by
      intro i₁ i₂ hEq
      have hvEq : us[i₁.val]'i₁.isLt = us[i₂.val]'i₂.isLt := hInj hEq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hus_nodup).mp hvEq)

    have hFanTri : ∀ i : Fin d,
        ∃ f ∈ S.tris,
          pbtcTriFinset f = {u, vOf i, vOf (nextIdx i)} ∧
          pbtcTriHasDirEdge f u (vOf i) = true ∧
          pbtcTriHasDirEdge f (vOf (nextIdx i)) u = true := by
      intro i
      obtain ⟨f, ⟨hf_mem, hf_set, hf_dir⟩, _⟩ := hFan i
      refine ⟨f, hf_mem, hf_set, hf_dir, ?_⟩
      have hv1_in : vOf (nextIdx i) ∈ ({f.1, f.2.1, f.2.2} : Finset (Fin S.n)) := by
        change vOf (nextIdx i) ∈ pbtcTriFinset f
        rw [hf_set]
        dsimp [vOf, nextIdx, us, d]
        simp
      have hv1_ne_u : vOf (nextIdx i) ≠ u := hvOf_ne_u (nextIdx i)
      have hv1_ne_v0 : vOf (nextIdx i) ≠ vOf i := fun h =>
        hNextNe i (Fin.ext ((List.Nodup.getElem_inj_iff hus_nodup).mp h))
      have hf_dir' :
          (u = f.1 ∧ vOf i = f.2.1) ∨ (u = f.2.1 ∧ vOf i = f.2.2) ∨ (u = f.2.2 ∧ vOf i = f.1) := by
        simpa [pbtcTriHasDirEdge, vOf, us] using hf_dir
      dsimp only [pbtcTriHasDirEdge]
      rw [decide_eq_true_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv1_in
      rcases hf_dir' with ⟨hu_eq, hv0_eq⟩ | ⟨hu_eq, hv0_eq⟩ | ⟨hu_eq, hv0_eq⟩
      · rcases hv1_in with h | h | h
        · exact absurd (h.trans hu_eq.symm) hv1_ne_u
        · exact absurd (h.trans hv0_eq.symm) hv1_ne_v0
        · exact Or.inr (Or.inr ⟨h, hu_eq⟩)
      · rcases hv1_in with h | h | h
        · exact Or.inl ⟨h, hu_eq⟩
        · exact absurd (h.trans hu_eq.symm) hv1_ne_u
        · exact absurd (h.trans hv0_eq.symm) hv1_ne_v0
      · rcases hv1_in with h | h | h
        · exact absurd (h.trans hv0_eq.symm) hv1_ne_v0
        · exact Or.inr (Or.inl ⟨h, hu_eq⟩)
        · exact absurd (h.trans hu_eq.symm) hv1_ne_u

    have hCh : ∀ i : Fin d,
        IsCut2EPSphereEdgeLinkChain M c₁ h_ext S ι_S u (vOf i) b (tcOf i) (wcOf i) := by
      intro i
      obtain ⟨f_i, hf_i_mem, _, hf_i_dir, _⟩ := hFanTri i
      exact hChains u (vOf i) ⟨f_i, hf_i_mem, hf_i_dir⟩ b

    have hTcLen : ∀ i : Fin d, (tcOf i).length = mOf i + 1 :=
      fun i => (hCh i).2.1

    have hTcStart : ∀ (i : Fin d) (h0 : 0 < mOf i) (ht0 : 0 < (tcOf i).length),
        zhTetFinset ((tcOf i)[0]'ht0) =
          {u_hat, vHat (prevIdx i), vHat i, (wcOf i)[0]'h0} := by
      intro i h0 ht0
      obtain ⟨f_prev, hf_prev_mem, hf_prev_dir, hEq0⟩ :=
        (hCh i).2.2.2.2.2.2.2.1 h0 ht0
      obtain ⟨f_p, hf_p_mem, hf_p_set, _, hf_p_dir2⟩ := hFanTri (prevIdx i)
      rw [hNextPrev i] at hf_p_set hf_p_dir2
      have hEqF : f_prev = f_p := hNoSameDir hf_prev_mem hf_p_mem hf_prev_dir hf_p_dir2
      rw [hEq0, hEqF, hf_p_set]
      ext z
      simp [u_hat, vHat]

    have hTcEnd : ∀ (i : Fin d) (hL : 0 < mOf i) (htL : mOf i < (tcOf i).length),
        zhTetFinset ((tcOf i)[mOf i]'htL) =
          {u_hat, vHat i, vHat (nextIdx i), (wcOf i)[mOf i - 1]'(Nat.sub_lt hL Nat.zero_lt_one)} := by
      intro i hL htL
      obtain ⟨f_next, hf_next_mem, hf_next_dir, hEqL⟩ :=
        (hCh i).2.2.2.2.2.2.2.2.2 hL htL
      obtain ⟨f_i, hf_i_mem, hf_i_set, hf_i_dir, _⟩ := hFanTri i
      have hEqF : f_next = f_i := hNoSameDir hf_next_mem hf_i_mem hf_next_dir hf_i_dir
      rw [hEqL, hEqF, hf_i_set]
      ext z
      simp [u_hat, vHat, mOf]

    have hWrapAround : ∀ (i : Fin d)
        (htL : mOf i < (tcOf i).length)
        (ht0 : 0 < (tcOf (nextIdx i)).length),
        (tcOf i)[mOf i]'htL = (tcOf (nextIdx i))[0]'ht0 := by
      intro i htL ht0
      obtain ⟨f_i, hf_i_mem, hf_i_set, _, hf_i_dir2⟩ := hFanTri i
      let g_i : Finset (Fin M.n) := (pbtcTriFinset f_i).image ι_S
      have hg_i_eq : g_i = {u_hat, vHat i, vHat (nextIdx i)} := by
        dsimp [g_i]
        rw [hf_i_set]
        ext z; simp [u_hat, vHat]
      have hg_i_card : g_i.card = 3 := by
        dsimp [g_i]
        rw [Finset.card_image_of_injective _ hInj]
        exact hClosedOri.2.2.1 f_i hf_i_mem
      have hg_i_VS : g_i ⊆ V_S := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨q, _, rfl⟩
        exact Finset.mem_image_of_mem ι_S (Finset.mem_univ q)
      let t_end := (tcOf i)[mOf i]'htL
      let t_start := (tcOf (nextIdx i))[0]'ht0
      have ht_end_props := (hCh i).2.2.2.2.2.1 t_end (List.getElem_mem htL)
      have ht_start_props := (hCh (nextIdx i)).2.2.2.2.2.1 t_start (List.getElem_mem ht0)
      have hg_sub_end : g_i ⊆ zhTetFinset t_end := by
        have hL : 0 < mOf i := (hCh i).1
        rw [hg_i_eq, hTcEnd i hL htL]
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        tauto
      have hg_sub_start : g_i ⊆ zhTetFinset t_start := by
        have h0_next : 0 < mOf (nextIdx i) := (hCh (nextIdx i)).1
        obtain ⟨f_prev, hf_prev_mem, hf_prev_dir, hEq0⟩ :=
          (hCh (nextIdx i)).2.2.2.2.2.2.2.1 h0_next ht0
        have hEqF : f_prev = f_i := hNoSameDir hf_prev_mem hf_i_mem hf_prev_dir hf_i_dir2
        change g_i ⊆ zhTetFinset ((tcOf (nextIdx i))[0]'ht0)
        rw [hEq0, hEqF]
        exact Finset.subset_union_left
      obtain ⟨⟨t_neg, ht_neg_mem, hg_neg, hw_neg⟩, ⟨t_pos, ht_pos_mem, hg_pos, hw_pos⟩⟩ :=
        hTwoSided f_i hf_i_mem
      have hExOpp : ∃ t_opp ∈ M.tets, g_i ⊆ zhTetFinset t_opp ∧
          t_opp ≠ t_end ∧ t_opp ≠ t_start := by
        cases b with
        | false =>
          refine ⟨t_pos, ht_pos_mem, hg_pos, ?_, ?_⟩
          · intro hEq
            obtain ⟨w_opp, hw_tet, hw_not_VS⟩ := Finset.not_subset.mp (hNo4 t_pos ht_pos_mem)
            have hw_pos_lt : c₁ < h_ext w_opp :=
              hw_pos w_opp (Finset.mem_sdiff.mpr ⟨hw_tet, fun hg => hw_not_VS (hg_i_VS hg)⟩)
            have hw_end_lt : h_ext w_opp < c₁ :=
              ht_end_props.2.2 w_opp (Finset.mem_sdiff.mpr ⟨hEq ▸ hw_tet, hw_not_VS⟩)
            exact lt_asymm hw_pos_lt hw_end_lt
          · intro hEq
            obtain ⟨w_opp, hw_tet, hw_not_VS⟩ := Finset.not_subset.mp (hNo4 t_pos ht_pos_mem)
            have hw_pos_lt : c₁ < h_ext w_opp :=
              hw_pos w_opp (Finset.mem_sdiff.mpr ⟨hw_tet, fun hg => hw_not_VS (hg_i_VS hg)⟩)
            have hw_start_lt : h_ext w_opp < c₁ :=
              ht_start_props.2.2 w_opp (Finset.mem_sdiff.mpr ⟨hEq ▸ hw_tet, hw_not_VS⟩)
            exact lt_asymm hw_pos_lt hw_start_lt
        | true =>
          refine ⟨t_neg, ht_neg_mem, hg_neg, ?_, ?_⟩
          · intro hEq
            obtain ⟨w_opp, hw_tet, hw_not_VS⟩ := Finset.not_subset.mp (hNo4 t_neg ht_neg_mem)
            have hw_neg_lt : h_ext w_opp < c₁ :=
              hw_neg w_opp (Finset.mem_sdiff.mpr ⟨hw_tet, fun hg => hw_not_VS (hg_i_VS hg)⟩)
            have hw_end_lt : c₁ < h_ext w_opp :=
              ht_end_props.2.2 w_opp (Finset.mem_sdiff.mpr ⟨hEq ▸ hw_tet, hw_not_VS⟩)
            exact lt_asymm hw_neg_lt hw_end_lt
          · intro hEq
            obtain ⟨w_opp, hw_tet, hw_not_VS⟩ := Finset.not_subset.mp (hNo4 t_neg ht_neg_mem)
            have hw_neg_lt : h_ext w_opp < c₁ :=
              hw_neg w_opp (Finset.mem_sdiff.mpr ⟨hw_tet, fun hg => hw_not_VS (hg_i_VS hg)⟩)
            have hw_start_lt : c₁ < h_ext w_opp :=
              ht_start_props.2.2 w_opp (Finset.mem_sdiff.mpr ⟨hEq ▸ hw_tet, hw_not_VS⟩)
            exact lt_asymm hw_neg_lt hw_start_lt
      obtain ⟨t_opp, ht_opp_mem, hg_sub_opp, hopp_ne_end, hopp_ne_start⟩ := hExOpp
      let L_g := M.tets.filter (fun t => decide (g_i ⊆ zhTetFinset t))
      have hLg_or : L_g.length = 1 ∨ L_g.length = 2 :=
        hFC1.2.2.2.2.1 g_i hg_i_card ⟨t_end, ht_end_props.1, hg_sub_end⟩
      have hLg_card : L_g.toFinset.card ≤ 2 := by
        rw [List.toFinset_card_of_nodup (List.Nodup.filter _ hTetsNodup)]
        change L_g.length ≤ 2
        rcases hLg_or with hlen | hlen <;> omega
      by_contra hend_ne_start
      have hThreeSub : ({t_opp, t_end, t_start} : Finset _) ⊆ L_g.toFinset := by
        intro t ht_in
        rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_in
        rcases ht_in with rfl | rfl | rfl
        · exact ⟨ht_opp_mem, hg_sub_opp⟩
        · exact ⟨ht_end_props.1, hg_sub_end⟩
        · exact ⟨ht_start_props.1, hg_sub_start⟩
      have hThreeCard : ({t_opp, t_end, t_start} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hopp_ne_end, hopp_ne_start]),
          Finset.card_pair hend_ne_start]
      have hLe : 3 ≤ L_g.toFinset.card := hThreeCard ▸ Finset.card_le_card hThreeSub
      omega

    
    let R_list : List (Finset (Fin M.n)) :=
      (List.finRange d).flatMap (fun i =>
        let v := us[i.val]'i.isLt
        (cut2epEdgeRimSimps u_hat (ι_S v) (tChainOf u v b) (wChainOf u v b)).dropLast)
    let B_idx : Fin d → List (Fin d × ℕ) :=
      fun i => (List.range (mOf i)).map (fun r => (i, r))
    let P : List (Fin d × ℕ) := (List.finRange d).flatMap B_idx
    let evenAt : Fin d × ℕ → Finset (Fin M.n) :=
      fun p => if hr : p.2 < (tcOf p.1).length then zhTetFinset ((tcOf p.1)[p.2]'hr) else ∅
    let oddAt : Fin d × ℕ → Finset (Fin M.n) :=
      fun p => if hr : p.2 < mOf p.1 then ({u_hat, vHat p.1, (wcOf p.1)[p.2]'hr} : Finset (Fin M.n)) else ∅

    have hMemP : ∀ p : Fin d × ℕ, p ∈ P ↔ p.2 < mOf p.1 := by
      intro ⟨i, r⟩
      dsimp [P, B_idx]
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨i', _, hr_map⟩
        obtain ⟨r', hr'_range, hEq⟩ := List.mem_map.mp hr_map
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact List.mem_range.mp hr'_range
      · intro hr
        exact ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩⟩

    have hREqPairFlat : R_list = P.flatMap (fun p => [evenAt p, oddAt p]) := by
      dsimp only [R_list, P, B_idx]
      rw [List.flatMap_assoc]
      refine hFlatMapCongr (List.finRange d) _ _ ?_
      intro i _
      rw [List.flatMap_map, hDropLastRim u_hat (vHat i) (tcOf i) (wcOf i) (hCh i).1 (hCh i).2.1]
      refine hFlatMapCongr (List.range (mOf i)) _ _ ?_
      intro r hr_mem
      have hr : r < mOf i := List.mem_range.mp hr_mem
      have hr_wc : r < (wcOf i).length := hr
      have htr : r < (tcOf i).length := by rw [hTcLen i]; omega
      simp only [hr, hr_wc, htr, and_self, ↓reduceDIte, evenAt, oddAt]

    have hPLenGe2 : 2 ≤ P.length := by
      let p₀ : Fin d × ℕ := (⟨0, by omega⟩, 0)
      let p₁ : Fin d × ℕ := (⟨1, by omega⟩, 0)
      have hp₀ : p₀ ∈ P := (hMemP p₀).mpr (hCh ⟨0, by omega⟩).1
      have hp₁ : p₁ ∈ P := (hMemP p₁).mpr (hCh ⟨1, by omega⟩).1
      have hp_ne : p₀ ≠ p₁ := by
        intro h
        have h1 : (0 : ℕ) = 1 := congrArg (fun q : Fin d × ℕ => q.1.val) h
        omega
      rcases hP_cases : P with _ | ⟨a, _ | ⟨c, rest⟩⟩
      · rw [hP_cases] at hp₀; simp at hp₀
      · rw [hP_cases] at hp₀ hp₁
        simp only [List.mem_singleton] at hp₀ hp₁
        exact absurd (hp₀.trans hp₁.symm) hp_ne
      · simp

    have hRLen3 : 3 ≤ R_list.length := by
      rw [hREqPairFlat, hPairLen]
      omega

    have hPNodup : P.Nodup := by
      dsimp only [P, B_idx]
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro i _
        exact List.Nodup.map (fun r₁ r₂ h => (Prod.mk.inj h).2) List.nodup_range
      · refine hPairwiseOfNodup (List.nodup_finRange d) ?_
        intro i₁ _ i₂ _ hi_ne
        dsimp only [Function.onFun]
        rw [List.disjoint_left]
        intro p hp₁ hp₂
        obtain ⟨r₁, _, rfl⟩ := List.mem_map.mp hp₁
        obtain ⟨r₂, _, hEq⟩ := List.mem_map.mp hp₂
        exact hi_ne (Prod.mk.inj hEq).1.symm

    have hWcInTet : ∀ (i : Fin d) (r : ℕ) (hr : r < mOf i) (htr : r < (tcOf i).length),
        (wcOf i)[r]'hr ∈ zhTetFinset ((tcOf i)[r]'htr) \ V_S := by
      intro i r hr htr
      have hw_not_VS : (wcOf i)[r]'hr ∉ V_S := (hCh i).2.2.2.2.1 _ (List.getElem_mem hr)
      refine Finset.mem_sdiff.mpr ⟨?_, hw_not_VS⟩
      rcases r with _ | r'
      · rw [hTcStart i hr htr]
        simp
      · rw [(hCh i).2.2.2.2.2.2.2.2.1 r' hr htr]
        simp

    have hEvenInterVS : ∀ (i : Fin d) (r : ℕ) (hr : r < mOf i) (htr : r < (tcOf i).length),
        (r = 0 →
          zhTetFinset ((tcOf i)[r]'htr) ∩ V_S = {u_hat, vHat (prevIdx i), vHat i} ∧
          (zhTetFinset ((tcOf i)[r]'htr) ∩ V_S).card = 3) ∧
        (0 < r →
          zhTetFinset ((tcOf i)[r]'htr) ∩ V_S = {u_hat, vHat i} ∧
          (zhTetFinset ((tcOf i)[r]'htr) ∩ V_S).card = 2) := by
      intro i r hr htr
      have hv_VS : ∀ j : Fin d, vHat j ∈ V_S :=
        fun j => Finset.mem_image_of_mem ι_S (Finset.mem_univ _)
      refine ⟨?_, ?_⟩
      · rintro rfl
        have hw0_not : (wcOf i)[0]'hr ∉ V_S := (hCh i).2.2.2.2.1 _ (List.getElem_mem hr)
        have hInterEq : zhTetFinset ((tcOf i)[0]'htr) ∩ V_S = {u_hat, vHat (prevIdx i), vHat i} := by
          rw [hTcStart i hr htr]
          ext z
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨ rfl | rfl | rfl | rfl, hz_VS ⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact absurd hz_VS hw0_not
          · rintro (rfl | rfl | rfl)
            · exact ⟨Or.inl rfl, hu_VS⟩
            · exact ⟨Or.inr (Or.inl rfl), hv_VS _⟩
            · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hv_VS _⟩
        refine ⟨hInterEq, ?_⟩
        rw [hInterEq]
        have hu_not_pair : u_hat ∉ ({vHat (prevIdx i), vHat i} : Finset (Fin M.n)) := by
          simp [Ne.symm (hvHat_ne_u (prevIdx i)), Ne.symm (hvHat_ne_u i)]
        have hp_ne : vHat (prevIdx i) ≠ vHat i := fun h => hPrevNe i (hvHat_inj h)
        rw [Finset.card_insert_of_notMem hu_not_pair, Finset.card_pair hp_ne]
      · intro hr_pos
        rcases r with _ | k
        · omega
        · have hk0_not : (wcOf i)[k]'(Nat.lt_of_succ_lt hr) ∉ V_S :=
            (hCh i).2.2.2.2.1 _ (List.getElem_mem _)
          have hk1_not : (wcOf i)[k + 1]'hr ∉ V_S :=
            (hCh i).2.2.2.2.1 _ (List.getElem_mem hr)
          have hInterEq : zhTetFinset ((tcOf i)[k + 1]'htr) ∩ V_S = {u_hat, vHat i} := by
            rw [(hCh i).2.2.2.2.2.2.2.2.1 k hr htr]
            ext z
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨ rfl | rfl | rfl | rfl, hz_VS ⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd hz_VS hk0_not
              · exact absurd hz_VS hk1_not
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, hu_VS⟩
              · exact ⟨Or.inr (Or.inl rfl), hv_VS _⟩
          refine ⟨hInterEq, ?_⟩
          rw [hInterEq]
          exact Finset.card_pair (Ne.symm (hvHat_ne_u i))

    have hEvenNeOdd : ∀ p ∈ P, ∀ p' ∈ P, evenAt p ≠ oddAt p' := by
      rintro ⟨i, r⟩ hp ⟨i', r'⟩ hp' hEq
      have hr : r < mOf i := (hMemP _).mp hp
      have htr : r < (tcOf i).length := by rw [hTcLen i]; omega
      have hr' : r' < mOf i' := (hMemP _).mp hp'
      have hc4 : (evenAt (i, r)).card = 4 := by
        simp only [evenAt, htr, ↓reduceDIte]
        exact hFC1.2.2.1 _ ((hCh i).2.2.2.2.2.1 _ (List.getElem_mem htr)).1
      have hc3 : (oddAt (i', r')).card ≤ 3 := by
        simp only [oddAt, hr', ↓reduceDIte]
        calc ({u_hat, vHat i', (wcOf i')[r']'hr'} : Finset (Fin M.n)).card
            ≤ ({vHat i', (wcOf i')[r']'hr'} : Finset (Fin M.n)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({(wcOf i')[r']'hr'} : Finset (Fin M.n)).card + 1 + 1 :=
              Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = 3 := by simp
      rw [hEq] at hc4
      omega

    have hRNodup : R_list.Nodup := by
      rw [hREqPairFlat, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro p hp
        rw [List.nodup_cons, List.mem_singleton]
        exact ⟨hEvenNeOdd p hp p hp, List.nodup_singleton _⟩
      · refine hPairwiseOfNodup hPNodup ?_
        rintro ⟨i, r⟩ hp ⟨i', r'⟩ hp' hp_ne
        dsimp only [Function.onFun]
        rw [List.disjoint_left]
        intro s hs₁ hs₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs₁ hs₂
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with hEq | hEq
        · 
          have hr : r < mOf i := (hMemP _).mp hp
          have htr : r < (tcOf i).length := by rw [hTcLen i]; omega
          have hr' : r' < mOf i' := (hMemP _).mp hp'
          have htr' : r' < (tcOf i').length := by rw [hTcLen i']; omega
          simp only [evenAt, htr, htr', ↓reduceDIte] at hEq
          obtain ⟨hInt0, hIntPos⟩ := hEvenInterVS i r hr htr
          obtain ⟨hInt0', hIntPos'⟩ := hEvenInterVS i' r' hr' htr'
          have hInterEq :
              zhTetFinset ((tcOf i)[r]'htr) ∩ V_S = zhTetFinset ((tcOf i')[r']'htr') ∩ V_S :=
            congrArg (· ∩ V_S) hEq
          have hi_eq : i = i' := by
            by_cases hr0 : r = 0
            · by_cases hr'0 : r' = 0
              · have hSet3 : ({u_hat, vHat (prevIdx i), vHat i} : Finset (Fin M.n)) =
                    {u_hat, vHat (prevIdx i'), vHat i'} := by
                  rw [← (hInt0 hr0).1, ← (hInt0' hr'0).1, hInterEq]
                have hv_in : vHat i ∈ ({u_hat, vHat (prevIdx i'), vHat i'} : Finset (Fin M.n)) := by
                  rw [← hSet3]; simp
                have hp_in : vHat (prevIdx i) ∈
                    ({u_hat, vHat (prevIdx i'), vHat i'} : Finset (Fin M.n)) := by
                  rw [← hSet3]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in hp_in
                by_contra hi_ne
                have hi_prev' : i = prevIdx i' := by
                  rcases hv_in with h1 | h2 | h3
                  · exact absurd h1 (hvHat_ne_u i)
                  · exact hvHat_inj h2
                  · exact absurd (hvHat_inj h3) hi_ne
                have hp_eq_i' : prevIdx i = i' := by
                  rcases hp_in with h1 | h2 | h3
                  · exact absurd h1 (hvHat_ne_u (prevIdx i))
                  · have hpi_eq : prevIdx i = prevIdx i' := hvHat_inj h2
                    have hi_eq' : i = i' := by
                      rw [← hNextPrev i, ← hNextPrev i', hpi_eq]
                    exact absurd hi_eq' hi_ne
                  · exact hvHat_inj h3
                have hNextEqPrev : nextIdx i' = prevIdx i' :=
                  calc nextIdx i' = nextIdx (prevIdx i) := by rw [hp_eq_i']
                    _ = i := hNextPrev i
                    _ = prevIdx i' := hi_prev'
                have hModEq : (i'.val + 1) % d = (i'.val + d - 1) % d :=
                  congrArg Fin.val hNextEqPrev
                have hi'_lt := i'.isLt
                by_cases hx0 : i'.val = 0
                · have hL : (i'.val + 1) % d = 1 := by
                    rw [hx0, show 0 + 1 = 1 by rfl]
                    exact Nat.mod_eq_of_lt (by omega)
                  have hR : (i'.val + d - 1) % d = d - 1 := by
                    rw [hx0, show 0 + d - 1 = d - 1 by omega]
                    exact Nat.mod_eq_of_lt (by omega)
                  rw [hL, hR] at hModEq
                  omega
                · have hrew : i'.val + d - 1 = (i'.val - 1) + d := by omega
                  rw [hrew, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega : i'.val - 1 < d)] at hModEq
                  by_cases hx1 : i'.val + 1 < d
                  · rw [Nat.mod_eq_of_lt hx1] at hModEq
                    omega
                  · have hxd : i'.val + 1 = d := by omega
                    rw [hxd, Nat.mod_self] at hModEq
                    omega
              · have hcL := (hInt0 hr0).2
                have hcR := (hIntPos' (Nat.pos_of_ne_zero hr'0)).2
                rw [hInterEq, hcR] at hcL
                omega
            · by_cases hr'0 : r' = 0
              · have hcL := (hIntPos (Nat.pos_of_ne_zero hr0)).2
                have hcR := (hInt0' hr'0).2
                rw [hInterEq, hcR] at hcL
                omega
              · have hSet2 : ({u_hat, vHat i} : Finset (Fin M.n)) = {u_hat, vHat i'} := by
                  rw [← (hIntPos (Nat.pos_of_ne_zero hr0)).1,
                    ← (hIntPos' (Nat.pos_of_ne_zero hr'0)).1, hInterEq]
                have hv_in : vHat i ∈ ({u_hat, vHat i'} : Finset (Fin M.n)) := by
                  rw [← hSet2]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
                rcases hv_in with h1 | h2
                · exact absurd h1 (hvHat_ne_u i)
                · exact hvHat_inj h2
          subst hi_eq
          have ht_mem1 : (tcOf i)[r]'htr ∈ M.tets :=
            ((hCh i).2.2.2.2.2.1 _ (List.getElem_mem htr)).1
          have ht_mem2 : (tcOf i)[r']'htr' ∈ M.tets :=
            ((hCh i).2.2.2.2.2.1 _ (List.getElem_mem htr')).1
          have htEq : (tcOf i)[r]'htr = (tcOf i)[r']'htr' :=
            hTetFinsetInj ht_mem1 ht_mem2 hEq
          have hr_eq : r = r' := (List.Nodup.getElem_inj_iff (hCh i).2.2.1).mp htEq
          exact hp_ne (Prod.ext rfl hr_eq)
        · exact hEvenNeOdd (i, r) hp (i', r') hp' hEq
        · exact hEvenNeOdd (i', r') hp' (i, r) hp hEq.symm
        · 
          have hr : r < mOf i := (hMemP _).mp hp
          have hr' : r' < mOf i' := (hMemP _).mp hp'
          simp only [oddAt, hr, hr', ↓reduceDIte] at hEq
          have hw_not : (wcOf i)[r]'hr ∉ V_S := (hCh i).2.2.2.2.1 _ (List.getElem_mem hr)
          have hw'_not : (wcOf i')[r']'hr' ∉ V_S := (hCh i').2.2.2.2.1 _ (List.getElem_mem hr')
          have hv_VS : vHat i ∈ V_S := Finset.mem_image_of_mem ι_S (Finset.mem_univ _)
          have hv'_VS : vHat i' ∈ V_S := Finset.mem_image_of_mem ι_S (Finset.mem_univ _)
          have hw_in : (wcOf i)[r]'hr ∈ ({u_hat, vHat i', (wcOf i')[r']'hr'} : Finset (Fin M.n)) := by
            rw [← hEq]; simp
          have hv_in : vHat i ∈ ({u_hat, vHat i', (wcOf i')[r']'hr'} : Finset (Fin M.n)) := by
            rw [← hEq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in hv_in
          have hw_eq : (wcOf i)[r]'hr = (wcOf i')[r']'hr' := by
            rcases hw_in with h1 | h2 | h3
            · exact absurd (h1 ▸ hu_VS) hw_not
            · exact absurd (h2 ▸ hv'_VS) hw_not
            · exact h3
          have hi_eq : i = i' := by
            rcases hv_in with h1 | h2 | h3
            · exact absurd h1 (hvHat_ne_u i)
            · exact hvHat_inj h2
            · exact absurd (h3 ▸ hv_VS) hw'_not
          subst hi_eq
          have hr_eq : r = r' := (List.Nodup.getElem_inj_iff (hCh i).2.2.2.1).mp hw_eq
          exact hp_ne (Prod.ext rfl hr_eq)

    have hPCyclicStep : ∀ (q : ℕ) (hq : q < P.length),
        ∃ i : Fin d,
          (∃ (r : ℕ) (hr : r + 1 < mOf i),
            P[q]'hq = (i, r) ∧
            P[(q + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hq)) = (i, r + 1)) ∨
          (P[q]'hq = (i, mOf i - 1) ∧
            P[(q + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hq)) = (nextIdx i, 0)) := by
      intro q hq
      let blocks : List (List (Fin d × ℕ)) := (List.finRange d).map B_idx
      have hBlocksEq : blocks.flatMap id = P := by
        dsimp [blocks, P]
        exact List.flatMap_map B_idx id (List.finRange d)
      have hBlocksLen : blocks.length = d := by
        simp [blocks]
      have hBlocksGet : ∀ (j : ℕ) (hj : j < blocks.length) (hjd : j < d),
          blocks[j]'hj = B_idx ⟨j, hjd⟩ := by
        intro j hj hjd
        simp [blocks, List.getElem_finRange]
      have hBIdxLen : ∀ i : Fin d, (B_idx i).length = mOf i := by
        intro i; simp [B_idx]
      have hBIdxGet : ∀ (i : Fin d) (r : ℕ) (hr : r < (B_idx i).length),
          (B_idx i)[r]'hr = (i, r) := by
        intro i r hr
        simp [B_idx]
      have hBlocksNe : ∀ B ∈ blocks, B ≠ [] := by
        intro B hB
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hB
        exact List.ne_nil_of_length_pos (by rw [hBIdxLen]; exact (hCh i).1)
      by_cases hq1 : q + 1 < P.length
      · have hmod : (q + 1) % P.length = q + 1 := Nat.mod_eq_of_lt hq1
        have hq1_bl : q + 1 < (blocks.flatMap id).length := hBlocksEq.symm ▸ hq1
        obtain ⟨j, hj, hCases⟩ := hFlatAdjLinear blocks hBlocksNe q hq1_bl
        have hj_d : j < d := by omega
        let i_j : Fin d := ⟨j, hj_d⟩
        have hbj : blocks[j]'hj = B_idx i_j := hBlocksGet j hj hj_d
        have hGet_q : (blocks.flatMap id)[q]'(Nat.lt_of_succ_lt hq1_bl) = P[q]'hq := by
          simp only [hBlocksEq]
        have hGet_q1 : (blocks.flatMap id)[q + 1]'hq1_bl =
            P[(q + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hq)) := by
          simp only [hBlocksEq, hmod]
        rcases hCases with ⟨r, hr, h1, h2⟩ | ⟨hj1, hBj, hBj1, h1, h2⟩
        · have hr_m : r + 1 < mOf i_j := by
            rw [← hBIdxLen i_j, ← hbj]
            exact hr
          refine ⟨i_j, Or.inl ⟨r, hr_m, ?_, ?_⟩⟩
          · rw [← hGet_q, h1]
            simp only [hbj, hBIdxGet]
          · rw [← hGet_q1, h2]
            simp only [hbj, hBIdxGet]
        · refine ⟨i_j, Or.inr ⟨?_, ?_⟩⟩
          · rw [← hGet_q, h1]
            simp only [hbj, hBIdxGet, hBIdxLen]
          · rw [← hGet_q1, h2]
            have hj1_d : j + 1 < d := by omega
            have hbj1 : blocks[j + 1]'hj1 = B_idx (nextIdx i_j) := by
              rw [hBlocksGet (j + 1) hj1 hj1_d]
              congr 1
              ext
              dsimp [nextIdx, i_j]
              exact (Nat.mod_eq_of_lt hj1_d).symm
            simp only [hbj1, hBIdxGet]
      · have hq_last : q = P.length - 1 := by omega
        have hq1_eq : q + 1 = P.length := by omega
        have hbl_pos : 0 < blocks.length := by rw [hBlocksLen]; exact hd_pos
        obtain ⟨hP_bl, hEnd0, hEndL⟩ := hFlatEnds blocks hBlocksNe hbl_pos
        let i_last : Fin d := ⟨d - 1, Nat.sub_lt hd_pos Nat.zero_lt_one⟩
        refine ⟨i_last, Or.inr ⟨?_, ?_⟩⟩
        · have hGet_q : P[q]'hq =
              (blocks.flatMap id)[(blocks.flatMap id).length - 1]'(Nat.sub_lt hP_bl Nat.zero_lt_one) := by
            simp only [hBlocksEq, hq_last]
          rw [hGet_q, hEndL]
          have hbl_sub_d : blocks.length - 1 < d := by omega
          have hbj : blocks[blocks.length - 1]'(Nat.sub_lt hbl_pos Nat.zero_lt_one) = B_idx i_last := by
            rw [hBlocksGet (blocks.length - 1) (Nat.sub_lt hbl_pos Nat.zero_lt_one) hbl_sub_d]
            congr 1
            ext
            dsimp [i_last]
            omega
          simp only [hbj, hBIdxGet, hBIdxLen]
        · have hGet_0 : P[(q + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hq)) =
              (blocks.flatMap id)[0]'hP_bl := by
            simp only [hBlocksEq, hq1_eq, Nat.mod_self]
          rw [hGet_0, hEnd0]
          have hb0 : blocks[0]'hbl_pos = B_idx (nextIdx i_last) := by
            rw [hBlocksGet 0 hbl_pos hd_pos]
            congr 1
            ext
            dsimp [nextIdx, i_last]
            rw [show d - 1 + 1 = d by omega, Nat.mod_self]
          simp only [hb0, hBIdxGet]

    have hRAdj : ∀ k : Fin R_list.length,
        let s₀ := R_list[k.val]'k.isLt
        let s₁ := R_list[(k.val + 1) % R_list.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        ∃ t ∈ M.tets, u_hat ∈ zhTetFinset t ∧ sidePred t ∧
          ∃ w ∈ zhTetFinset t \ V_S, ∃ v_hat ∈ (zhTetFinset t ∩ V_S) \ {u_hat},
            (s₀ = {u_hat, v_hat, w} ∧ s₁ = zhTetFinset t) ∨
            (s₀ = zhTetFinset t ∧ s₁ = {u_hat, v_hat, w}) := by
      intro k
      have hRLenEq : R_list.length = 2 * P.length := by
        rw [hREqPairFlat, hPairLen]
      have hk_lt2 : k.val < 2 * P.length := hRLenEq ▸ k.isLt
      let q : ℕ := k.val / 2
      have hq : q < P.length := by omega
      have hGetR : ∀ (idx : ℕ) (hidx : idx < R_list.length),
          R_list[idx]'hidx =
            if idx % 2 = 0 then
              evenAt (P[idx / 2]'(by omega))
            else
              oddAt (P[idx / 2]'(by omega)) := by
        intro idx hidx
        have hidx' : idx < (P.flatMap (fun p => [evenAt p, oddAt p])).length := hREqPairFlat ▸ hidx
        have h1 : R_list[idx]'hidx = (P.flatMap (fun p => [evenAt p, oddAt p]))[idx]'hidx' := by
          simp only [hREqPairFlat]
        rw [h1, hPairGet evenAt oddAt P idx hidx']
      by_cases hpar : k.val % 2 = 0
      · have hk_eq : k.val = 2 * q := by omega
        have hk1_lt : k.val + 1 < R_list.length := by omega
        have hmod1 : (k.val + 1) % R_list.length = k.val + 1 := Nat.mod_eq_of_lt hk1_lt
        have hpar1_ne : ¬ (((k.val + 1) % R_list.length) % 2 = 0) := by
          rw [hmod1]; omega
        have hdiv1_mod : ((k.val + 1) % R_list.length) / 2 = q := by
          rw [hmod1]; omega
        have hs0_eq : R_list[k.val]'k.isLt = evenAt (P[q]'hq) := by
          rw [hGetR k.val k.isLt]
          simp only [hpar, ↓reduceIte]
          rfl
        have hs1_eq : R_list[(k.val + 1) % R_list.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            oddAt (P[q]'hq) := by
          rw [hGetR]
          simp only [hpar1_ne, ↓reduceIte, hdiv1_mod]
        rcases hpq : P[q]'hq with ⟨i, r⟩
        have hr : r < mOf i := (hMemP (i, r)).mp (hpq ▸ List.getElem_mem hq)
        have htr : r < (tcOf i).length := by rw [hTcLen i]; omega
        let t := (tcOf i)[r]'htr
        have ht_props := (hCh i).2.2.2.2.2.1 t (List.getElem_mem htr)
        have hu_t : u_hat ∈ zhTetFinset t := ht_props.2.1 (Finset.mem_insert_self _ _)
        have hv_t : vHat i ∈ zhTetFinset t :=
          ht_props.2.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hv_VS : vHat i ∈ V_S := Finset.mem_image_of_mem ι_S (Finset.mem_univ _)
        have hv_mem : vHat i ∈ (zhTetFinset t ∩ V_S) \ {u_hat} := by
          simp [hv_t, hv_VS, hvHat_ne_u i]
        refine ⟨t, ht_props.1, hu_t, ht_props.2.2, (wcOf i)[r]'hr,
          hWcInTet i r hr htr, vHat i, hv_mem, Or.inr ⟨?_, ?_⟩⟩
        · rw [hs0_eq, hpq]
          simp only [evenAt, htr, ↓reduceDIte]
          rfl
        · rw [hs1_eq, hpq]
          simp only [oddAt, hr, ↓reduceDIte]
      · have hk_eq : k.val = 2 * q + 1 := by omega
        have hs0_eq : R_list[k.val]'k.isLt = oddAt (P[q]'hq) := by
          rw [hGetR k.val k.isLt]
          simp only [hpar, ↓reduceIte]
          rfl
        have hNextModPar : ((k.val + 1) % R_list.length) % 2 = 0 ∧
            ((k.val + 1) % R_list.length) / 2 = (q + 1) % P.length := by
          by_cases hq1 : q + 1 < P.length
          · have hk1_lt : k.val + 1 < R_list.length := by omega
            rw [Nat.mod_eq_of_lt hk1_lt, Nat.mod_eq_of_lt hq1]
            omega
          · have hq1_eq : q + 1 = P.length := by omega
            have hk1_eq : k.val + 1 = R_list.length := by omega
            rw [hk1_eq, hq1_eq, Nat.mod_self, Nat.mod_self]
            omega
        have hs1_eq : R_list[(k.val + 1) % R_list.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            evenAt (P[(q + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hq))) := by
          rw [hGetR]
          simp only [hNextModPar.1, ↓reduceIte, hNextModPar.2]
        obtain ⟨i, hCases⟩ := hPCyclicStep q hq
        rcases hCases with ⟨r, hr1, hpq, hpq1⟩ | ⟨hpq, hpq1⟩
        · have hr : r < mOf i := Nat.lt_of_succ_lt hr1
          have htr1 : r + 1 < (tcOf i).length := by rw [hTcLen i]; omega
          let t := (tcOf i)[r + 1]'htr1
          have ht_props := (hCh i).2.2.2.2.2.1 t (List.getElem_mem htr1)
          have hu_t : u_hat ∈ zhTetFinset t := ht_props.2.1 (Finset.mem_insert_self _ _)
          have hv_t : vHat i ∈ zhTetFinset t :=
            ht_props.2.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          have hv_VS : vHat i ∈ V_S := Finset.mem_image_of_mem ι_S (Finset.mem_univ _)
          have hv_mem : vHat i ∈ (zhTetFinset t ∩ V_S) \ {u_hat} := by
            simp [hv_t, hv_VS, hvHat_ne_u i]
          have hw_sdiff : (wcOf i)[r]'hr ∈ zhTetFinset t \ V_S := by
            refine Finset.mem_sdiff.mpr ⟨?_, (hCh i).2.2.2.2.1 _ (List.getElem_mem hr)⟩
            dsimp [t]
            rw [(hCh i).2.2.2.2.2.2.2.2.1 r hr1 htr1]
            simp
          refine ⟨t, ht_props.1, hu_t, ht_props.2.2, (wcOf i)[r]'hr, hw_sdiff,
            vHat i, hv_mem, Or.inl ⟨?_, ?_⟩⟩
          · rw [hs0_eq, hpq]
            simp only [oddAt, hr, ↓reduceDIte]
          · rw [hs1_eq, hpq1]
            simp only [evenAt, htr1, ↓reduceDIte]
            rfl
        · have hm_pos : 0 < mOf i := (hCh i).1
          have hr_last : mOf i - 1 < mOf i := Nat.sub_lt hm_pos Nat.zero_lt_one
          have htL : mOf i < (tcOf i).length := by rw [hTcLen i]; omega
          have ht0_next : 0 < (tcOf (nextIdx i)).length := by rw [hTcLen (nextIdx i)]; omega
          let t := (tcOf i)[mOf i]'htL
          have ht_props := (hCh i).2.2.2.2.2.1 t (List.getElem_mem htL)
          have hu_t : u_hat ∈ zhTetFinset t := ht_props.2.1 (Finset.mem_insert_self _ _)
          have hv_t : vHat i ∈ zhTetFinset t :=
            ht_props.2.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          have hv_VS : vHat i ∈ V_S := Finset.mem_image_of_mem ι_S (Finset.mem_univ _)
          have hv_mem : vHat i ∈ (zhTetFinset t ∩ V_S) \ {u_hat} := by
            simp [hv_t, hv_VS, hvHat_ne_u i]
          have hw_sdiff : (wcOf i)[mOf i - 1]'hr_last ∈ zhTetFinset t \ V_S := by
            refine Finset.mem_sdiff.mpr ⟨?_, (hCh i).2.2.2.2.1 _ (List.getElem_mem hr_last)⟩
            dsimp [t]
            rw [hTcEnd i hm_pos htL]
            simp
          refine ⟨t, ht_props.1, hu_t, ht_props.2.2, (wcOf i)[mOf i - 1]'hr_last, hw_sdiff,
            vHat i, hv_mem, Or.inl ⟨?_, ?_⟩⟩
          · rw [hs0_eq, hpq]
            simp only [oddAt, hr_last, ↓reduceDIte]
          · rw [hs1_eq, hpq1]
            simp only [evenAt, ht0_next, ↓reduceDIte]
            rw [← hWrapAround i htL ht0_next]

    have hRCov : ∀ t ∈ M.tets, u_hat ∈ zhTetFinset t → sidePred t →
        ∀ w ∈ zhTetFinset t \ V_S, ∀ v_hat ∈ (zhTetFinset t ∩ V_S) \ {u_hat},
          ({u_hat, v_hat, w} : Finset (Fin M.n)) ∈ R_list ∧ zhTetFinset t ∈ R_list := by
      intro t ht hu_t hSide w hw v_hat hv_hat
      obtain ⟨hw_t, hw_not_VS⟩ := Finset.mem_sdiff.mp hw
      obtain ⟨hv_inter, hv_not_u⟩ := Finset.mem_sdiff.mp hv_hat
      obtain ⟨hv_t, hv_VS⟩ := Finset.mem_inter.mp hv_inter
      have hv_ne_u : v_hat ≠ u_hat := by simpa using hv_not_u
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hv_VS
      have hv_ne_u_S : v ≠ u := fun h => hv_ne_u (congrArg ι_S h)
      have he_sub_tet : ({u_hat, ι_S v} : Finset (Fin M.n)) ⊆ zhTetFinset t := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hu_t
        · rw [Finset.mem_singleton.mp hz']; exact hv_t
      have he_sub_VS : ({u_hat, ι_S v} : Finset (Fin M.n)) ⊆ V_S := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hu_VS
        · rw [Finset.mem_singleton.mp hz']; exact hv_VS
      obtain ⟨f, hf_mem, hf_sub⟩ := hEdgeFull {u_hat, ι_S v}
        (Finset.card_pair hv_ne_u.symm) he_sub_VS ⟨t, ht, he_sub_tet⟩
      have hu_f : u ∈ pbtcTriFinset f := by
        have hu_img : u_hat ∈ (pbtcTriFinset f).image ι_S :=
          hf_sub (Finset.mem_insert_self u_hat {ι_S v})
        obtain ⟨q, hq, hq_eq⟩ := Finset.mem_image.mp hu_img
        exact hInj hq_eq ▸ hq
      have hv_f : v ∈ pbtcTriFinset f := by
        have hv_img : ι_S v ∈ (pbtcTriFinset f).image ι_S :=
          hf_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self (ι_S v)))
        obtain ⟨q, hq, hq_eq⟩ := Finset.mem_image.mp hv_img
        exact hInj hq_eq ▸ hq
      obtain ⟨k_fan, hk_fan⟩ := hFanCov f hf_mem hu_f
      have hv_sector : ∃ i : Fin d, v = vOf i := by
        rw [hk_fan] at hv_f
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_f
        rcases hv_f with rfl | h0 | h1
        · exact absurd rfl hv_ne_u_S
        · exact ⟨k_fan, h0⟩
        · exact ⟨nextIdx k_fan, h1⟩
      obtain ⟨i, rfl⟩ := hv_sector
      have ht_in_tc : t ∈ tcOf i :=
        (hCh i).2.2.2.2.2.2.1 t ht he_sub_tet hSide
      obtain ⟨r, htr, ht_eq⟩ := List.mem_iff_getElem.mp ht_in_tc
      have hMemEven : ∀ (j : Fin d) (q : ℕ) (hq : q < mOf j) (htq : q < (tcOf j).length),
          zhTetFinset ((tcOf j)[q]'htq) ∈ R_list := by
        intro j q hq htq
        rw [hREqPairFlat, List.mem_flatMap]
        refine ⟨(j, q), (hMemP (j, q)).mpr hq, ?_⟩
        simp [evenAt, htq]
      have hMemOdd : ∀ (j : Fin d) (q : ℕ) (hq : q < mOf j),
          ({u_hat, vHat j, (wcOf j)[q]'hq} : Finset (Fin M.n)) ∈ R_list := by
        intro j q hq
        rw [hREqPairFlat, List.mem_flatMap]
        refine ⟨(j, q), (hMemP (j, q)).mpr hq, ?_⟩
        simp [oddAt, hq]
      have hTetInR : zhTetFinset t ∈ R_list := by
        by_cases hr_lt : r < mOf i
        · rw [← ht_eq]
          exact hMemEven i r hr_lt htr
        · have hr_eq : r = mOf i := by have := hTcLen i; omega
          have htL : mOf i < (tcOf i).length := hr_eq ▸ htr
          have h0_next : 0 < mOf (nextIdx i) := (hCh (nextIdx i)).1
          have ht0_next : 0 < (tcOf (nextIdx i)).length := by rw [hTcLen (nextIdx i)]; omega
          have ht_wrap : t = (tcOf (nextIdx i))[0]'ht0_next := by
            rw [← hWrapAround i htL ht0_next]
            simpa [hr_eq] using ht_eq.symm
          rw [ht_wrap]
          exact hMemEven (nextIdx i) 0 h0_next ht0_next
      refine ⟨?_, hTetInR⟩
      have hw_tet_r : w ∈ zhTetFinset ((tcOf i)[r]'htr) := ht_eq ▸ hw_t
      have hv_VS_j : ∀ j : Fin d, vHat j ∈ V_S :=
        fun j => Finset.mem_image_of_mem ι_S (Finset.mem_univ _)
      by_cases hr0 : r = 0
      · subst hr0
        have hm_pos : 0 < mOf i := (hCh i).1
        rw [hTcStart i hm_pos htr] at hw_tet_r
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_tet_r
        rcases hw_tet_r with rfl | rfl | rfl | rfl
        · exact absurd hu_VS hw_not_VS
        · exact absurd (hv_VS_j _) hw_not_VS
        · exact absurd (hv_VS_j _) hw_not_VS
        · exact hMemOdd i 0 hm_pos
      · by_cases hr_lt : r < mOf i
        · rcases r with _ | q
          · omega
          · rw [(hCh i).2.2.2.2.2.2.2.2.1 q hr_lt htr] at hw_tet_r
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw_tet_r
            rcases hw_tet_r with rfl | rfl | rfl | rfl
            · exact absurd hu_VS hw_not_VS
            · exact absurd (hv_VS_j _) hw_not_VS
            · exact hMemOdd i q (Nat.lt_of_succ_lt hr_lt)
            · exact hMemOdd i (q + 1) hr_lt
        · have hr_eq : r = mOf i := by have := hTcLen i; omega
          subst hr_eq
          have hm_pos : 0 < mOf i := (hCh i).1
          rw [hTcEnd i hm_pos htr] at hw_tet_r
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw_tet_r
          rcases hw_tet_r with rfl | rfl | rfl | rfl
          · exact absurd hu_VS hw_not_VS
          · exact absurd (hv_VS_j _) hw_not_VS
          · exact absurd (hv_VS_j _) hw_not_VS
          · exact hMemOdd i (mOf i - 1) (Nat.sub_lt hm_pos Nat.zero_lt_one)

    
    have hMemSdR : ∀ s ∈ R_list, s ∈ cut2epSdSimps M := by
      intro s hs
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
      obtain ⟨t, ht, hu_t, _, w, hw, v_hat, hv_hat, hOr⟩ := hRAdj ⟨k, hk⟩
      dsimp only at hOr
      rcases hOr with ⟨hs0, _⟩ | ⟨hs0, _⟩
      · rw [hs0]
        have hw_t : w ∈ zhTetFinset t := (Finset.mem_sdiff.mp hw).1
        have hv_t : v_hat ∈ zhTetFinset t := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv_hat).1).1
        refine hMemSdOfSub ht ⟨u_hat, by simp⟩ ?_
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hu_t
        · exact hv_t
        · exact hw_t
      · rw [hs0]
        exact hMemSdOfSub ht ⟨u_hat, hu_t⟩ Finset.Subset.rfl

    let cyc : List (Fin N_sd) := R_list.pmap (fun s hs => cut2epSdEquiv M ⟨s, hs⟩) hMemSdR

    have hMapEq : cyc.map (fun j => ((cut2epSdEquiv M).symm j).1) = R_list := by
      dsimp only [cyc]
      rw [List.map_pmap]
      have hFunEq : (fun (s : Finset (Fin M.n)) (hs : s ∈ cut2epSdSimps M) =>
          ((cut2epSdEquiv M).symm (cut2epSdEquiv M ⟨s, hs⟩)).1) = (fun s _ => s) := by
        funext s hs
        exact congrArg Subtype.val ((cut2epSdEquiv M).symm_apply_apply ⟨s, hs⟩)
      rw [hFunEq, List.pmap_eq_map]
      simp

    have hCycLen : cyc.length = R_list.length := List.length_pmap
    have hCycLen3 : 3 ≤ cyc.length := hCycLen.symm ▸ hRLen3
    have hCycNodup : cyc.Nodup :=
      List.Nodup.of_map (fun j => ((cut2epSdEquiv M).symm j).1) (hMapEq.symm ▸ hRNodup)

    have hCycEdges : ∀ k : Fin cyc.length,
        ({cyc[k.val]'k.isLt,
          cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
            Finset (Fin N_sd)) ∈ surf2BdryEdges N_sd lidT := by
      intro k
      have hkR : k.val < R_list.length := hCycLen ▸ k.isLt
      have hk1_cyc : (k.val + 1) % cyc.length < cyc.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
      have hk1R : (k.val + 1) % R_list.length < R_list.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt hkR)
      obtain ⟨t, ht, hu_t, hSide, w, hw, v_hat, hv_hat, hOr⟩ := hRAdj ⟨k.val, hkR⟩
      dsimp only at hOr
      have hGet0 : cyc[k.val]'k.isLt =
          cut2epSdEquiv M ⟨R_list[k.val]'hkR, hMemSdR _ (List.getElem_mem hkR)⟩ := by
        dsimp [cyc]
        exact List.getElem_pmap _ hMemSdR k.isLt
      have hGet1 : cyc[(k.val + 1) % cyc.length]'hk1_cyc =
          cut2epSdEquiv M ⟨R_list[(k.val + 1) % R_list.length]'hk1R,
            hMemSdR _ (List.getElem_mem hk1R)⟩ := by
        have hModEq : (k.val + 1) % cyc.length = (k.val + 1) % R_list.length :=
          congrArg ((k.val + 1) % ·) hCycLen
        have hIdxEq : cyc[(k.val + 1) % cyc.length]'hk1_cyc =
            cyc[(k.val + 1) % R_list.length]'(hModEq ▸ hk1_cyc) := by
          simp only [hModEq]
        rw [hIdxEq]
        dsimp [cyc]
        exact List.getElem_pmap _ hMemSdR (hModEq ▸ hk1_cyc)
      rw [hGet0, hGet1]
      rcases hOr with ⟨hs0, hs1⟩ | ⟨hs0, hs1⟩
      · have hs2_mem : ({u_hat, v_hat, w} : Finset (Fin M.n)) ∈ cut2epSdSimps M :=
          hs0 ▸ hMemSdR _ (List.getElem_mem hkR)
        have hs3_mem : zhTetFinset t ∈ cut2epSdSimps M :=
          hs1 ▸ hMemSdR _ (List.getElem_mem hk1R)
        refine (hBdryIff _).mpr ⟨t, ht, hu_t, hSide, w, hw, v_hat, hv_hat, hs2_mem, hs3_mem, ?_⟩
        rw [(hSdEquivEq _ hs2_mem).mpr hs0, (hSdEquivEq _ hs3_mem).mpr hs1]
      · have hs3_mem : zhTetFinset t ∈ cut2epSdSimps M :=
          hs0 ▸ hMemSdR _ (List.getElem_mem hkR)
        have hs2_mem : ({u_hat, v_hat, w} : Finset (Fin M.n)) ∈ cut2epSdSimps M :=
          hs1 ▸ hMemSdR _ (List.getElem_mem hk1R)
        refine (hBdryIff _).mpr ⟨t, ht, hu_t, hSide, w, hw, v_hat, hv_hat, hs2_mem, hs3_mem, ?_⟩
        rw [(hSdEquivEq _ hs3_mem).mpr hs0, (hSdEquivEq _ hs2_mem).mpr hs1, Finset.pair_comm]

    have hCycVerts : ∀ q : Fin N_sd, q ∈ cyc ↔ ∃ e ∈ surf2BdryEdges N_sd lidT, q ∈ e := by
      intro q
      constructor
      · intro hq_mem
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq_mem
        exact ⟨_, hCycEdges ⟨k, hk⟩, Finset.mem_insert_self _ _⟩
      · rintro ⟨e, he_bdry, hq_e⟩
        obtain ⟨t, ht, hu_t, hSide, w, hw, v_hat, hv_hat, hs2, hs3, rfl⟩ :=
          (hBdryIff e).mp he_bdry
        obtain ⟨hCov2, hCov3⟩ := hRCov t ht hu_t hSide w hw v_hat hv_hat
        have hq_simp_in : ((cut2epSdEquiv M).symm q).1 ∈ R_list := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq_e
          rcases hq_e with rfl | rfl
          · simpa [hSdSimpApply] using hCov2
          · simpa [hSdSimpApply] using hCov3
        rw [← hMapEq, List.mem_map] at hq_simp_in
        obtain ⟨j, hj_cyc, hj_eq⟩ := hq_simp_in
        have hj_eq_q : j = q :=
          (cut2epSdEquiv M).symm.injective (Subtype.ext hj_eq)
        exact hj_eq_q ▸ hj_cyc

    exact ⟨cyc, ⟨hCycLen3, hCycNodup, hCycVerts, hCycEdges⟩, hMapEq⟩

  exact ⟨fun u b => Classical.choose (hPerUB u b),
    fun u b => Classical.choose_spec (hPerUB u b)⟩


theorem cut2ep_lid_global_conn : ∀ (M : ZHCombMan3) (c₁ : ℝ) (h_ext : Fin M.n → ℝ)
      (S : PBTCCombSurf2) (ι_S : Fin S.n → Fin M.n)
      (usOf : Fin S.n → List (Fin S.n))
      (tChainOf : Fin S.n → Fin S.n → Bool → List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
      (wChainOf : Fin S.n → Fin S.n → Bool → List (Fin M.n))
      (u : Fin S.n) (b : Bool),
      let V_S := Finset.univ.image ι_S
      IsFC1CombMan3 M →
      IsPBTCClosedOrientSurf2 S →
      Function.Injective ι_S →
      (∀ i : Fin S.n, ∀ f_b : Finset (Fin M.n), M.isBdryFace f_b → ι_S i ∉ f_b) →
      (∀ t ∈ M.tets, ¬ (zhTetFinset t ⊆ V_S)) →
      (∀ e : Finset (Fin M.n), e.card = 2 → e ⊆ V_S →
        (∃ t ∈ M.tets, e ⊆ zhTetFinset t) → ∃ f ∈ S.tris, e ⊆ (pbtcTriFinset f).image ι_S) →
      (∀ f ∈ S.tris,
        let g := (pbtcTriFinset f).image ι_S
        (∃ t_neg ∈ M.tets, g ⊆ zhTetFinset t_neg ∧ ∀ w ∈ zhTetFinset t_neg \ g, h_ext w < c₁) ∧
        (∃ t_pos ∈ M.tets, g ⊆ zhTetFinset t_pos ∧ ∀ w ∈ zhTetFinset t_pos \ g, c₁ < h_ext w)) →
      (∀ t ∈ M.tets, (zhTetFinset t ∩ V_S).Nonempty →
        (∀ w ∈ zhTetFinset t \ V_S, h_ext w < c₁) ∨ (∀ w ∈ zhTetFinset t \ V_S, c₁ < h_ext w)) →
      (∀ v : Fin S.n, (∃ f ∈ S.tris, pbtcTriHasDirEdge f u v = true) →
        IsCut2EPSphereEdgeLinkChain M c₁ h_ext S ι_S u v b (tChainOf u v b) (wChainOf u v b)) →
      (let us := usOf u;
        3 ≤ us.length ∧
        us.Nodup ∧
        u ∉ us ∧
        (∀ k : Fin us.length,
          let v₀ := us[k.val]'k.isLt
          let v₁ := us[(k.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
          ∃! f : Fin S.n × Fin S.n × Fin S.n, f ∈ S.tris ∧ pbtcTriFinset f = {u, v₀, v₁} ∧
            pbtcTriHasDirEdge f u v₀ = true) ∧
        (∀ f ∈ S.tris, u ∈ pbtcTriFinset f →
          ∃ k : Fin us.length,
            pbtcTriFinset f = {u, us[k.val]'k.isLt,
              us[(k.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))})) →
      let lidT := cut2epSphLidTris M c₁ h_ext V_S (ι_S u) b
      IsSimpleGraphConn (surf2Verts (cut2epSdCard M) lidT) lidT :=
by
  intro M c₁ h_ext S ι_S usOf tChainOf wChainOf u b V_S
    hFC1 hClosedOri hInj hInt hNo4 hEdgeFull hTwoSided hPureSide hChains hus lidT
  let u_hat : Fin M.n := ι_S u
  have hu_VS : u_hat ∈ V_S := Finset.mem_image_of_mem ι_S (Finset.mem_univ u)
  let N_sd : ℕ := cut2epSdCard M
  let R_lid : Fin N_sd → Fin N_sd → Prop := fun a c => ∃ f ∈ lidT, a ∈ f ∧ c ∈ f
  let sidePred : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → Prop :=
    fun t => if b then ∀ w ∈ zhTetFinset t \ V_S, c₁ < h_ext w
             else ∀ w ∈ zhTetFinset t \ V_S, h_ext w < c₁
  let inTetsUb : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → Prop :=
    fun t => t ∈ M.tets ∧ u_hat ∈ zhTetFinset t ∧ sidePred t

  have hSubMemSd : ∀ {t} (_ht : t ∈ M.tets) {s : Finset (Fin M.n)},
      s ≠ ∅ → s ⊆ zhTetFinset t → s ∈ cut2epSdSimps M := by
    intro t ht s hs_ne hs_sub
    exact Finset.mem_biUnion.mpr
      ⟨t, List.mem_toFinset.mpr ht, Finset.mem_erase.mpr ⟨hs_ne, Finset.mem_powerset.mpr hs_sub⟩⟩

  let tetVert : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n), t ∈ M.tets → Fin N_sd :=
    fun t ht => cut2epSdEquiv M
      ⟨zhTetFinset t, hSubMemSd ht (Finset.insert_ne_empty _ _) Finset.Subset.rfl⟩

  have hTetVertCongr : ∀ {t₁ t₂} (ht₁ : t₁ ∈ M.tets) (ht₂ : t₂ ∈ M.tets),
      t₁ = t₂ → tetVert t₁ ht₁ = tetVert t₂ ht₂ :=
    fun _ _ h => congrArg (cut2epSdEquiv M) (Subtype.ext (congrArg zhTetFinset h))

  have hSymm : ∀ {x y : Fin N_sd},
      Relation.ReflTransGen R_lid x y → Relation.ReflTransGen R_lid y x := by
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨f, hf, ha, hc⟩
      exact Relation.ReflTransGen.head ⟨f, hf, hc, ha⟩ ih

  have hVertToTet : ∀ {q : Fin N_sd}, q ∈ surf2Verts N_sd lidT →
      ∃ t, ∃ (ht : t ∈ M.tets), inTetsUb t ∧ R_lid q (tetVert t ht) := by
    intro q hq
    obtain ⟨_, f, hf_lid, hq_f⟩ := Finset.mem_filter.mp hq
    have hf_lid' : f ∈ cut2epSphLidTris M c₁ h_ext V_S u_hat b := hf_lid
    unfold cut2epSphLidTris at hf_lid'
    rw [List.mem_dedup, List.mem_flatMap] at hf_lid'
    rcases hf_lid' with ⟨t, ht_ub, hf_w⟩
    rw [List.mem_filter] at ht_ub
    obtain ⟨ht_mem, ht_dec⟩ := ht_ub
    obtain ⟨hu_t, hside_t⟩ := of_decide_eq_true ht_dec
    rw [List.mem_flatMap] at hf_w
    rcases hf_w with ⟨w, _, hf_x⟩
    rw [List.mem_filterMap] at hf_x
    rcases hf_x with ⟨x, _, h_opt⟩
    dsimp only at h_opt
    split_ifs at h_opt with h1 h2 h3
    have hf_eq :
        ({cut2epSdEquiv M ⟨{u_hat, w}, h1⟩,
          cut2epSdEquiv M ⟨{u_hat, w, x}, h2⟩,
          tetVert t ht_mem} : Finset (Fin N_sd)) = f :=
      Option.some.inj h_opt
    have htv_f : tetVert t ht_mem ∈ f := by
      rw [← hf_eq]
      simp
    exact ⟨t, ht_mem, ⟨ht_mem, hu_t, hside_t⟩, ⟨f, hf_lid, hq_f, htv_f⟩⟩

  have hMkLidTri : ∀ {t w x} (htub : inTetsUb t)
      (hw : w ∈ zhTetFinset t \ V_S) (hx : x ∈ zhTetFinset t \ {u_hat, w}),
      let s1 : Finset (Fin M.n) := {u_hat, w}
      let s2 : Finset (Fin M.n) := {u_hat, w, x}
      ∃ (h1 : s1 ∈ cut2epSdSimps M) (h2 : s2 ∈ cut2epSdSimps M),
        ({cut2epSdEquiv M ⟨s1, h1⟩, cut2epSdEquiv M ⟨s2, h2⟩, tetVert t htub.1} :
          Finset (Fin N_sd)) ∈ lidT := by
    intro t w x htub hw hx s1 s2
    have ht : t ∈ M.tets := htub.1
    have hu_t : u_hat ∈ zhTetFinset t := htub.2.1
    have hside : sidePred t := htub.2.2
    have hw_t : w ∈ zhTetFinset t := (Finset.mem_sdiff.mp hw).1
    have hx_t : x ∈ zhTetFinset t := (Finset.mem_sdiff.mp hx).1
    have hs1_sub : s1 ⊆ zhTetFinset t :=
      Finset.insert_subset_iff.mpr ⟨hu_t, Finset.singleton_subset_iff.mpr hw_t⟩
    have hs2_sub : s2 ⊆ zhTetFinset t :=
      Finset.insert_subset_iff.mpr ⟨hu_t,
        Finset.insert_subset_iff.mpr ⟨hw_t, Finset.singleton_subset_iff.mpr hx_t⟩⟩
    have h1 : s1 ∈ cut2epSdSimps M := hSubMemSd ht (Finset.insert_ne_empty _ _) hs1_sub
    have h2 : s2 ∈ cut2epSdSimps M := hSubMemSd ht (Finset.insert_ne_empty _ _) hs2_sub
    have h3 : zhTetFinset t ∈ cut2epSdSimps M :=
      hSubMemSd ht (Finset.insert_ne_empty _ _) Finset.Subset.rfl
    refine ⟨h1, h2, ?_⟩
    show _ ∈ cut2epSphLidTris M c₁ h_ext V_S u_hat b
    unfold cut2epSphLidTris
    refine List.mem_dedup.mpr
      (List.mem_flatMap.mpr ⟨t, List.mem_filter.mpr ⟨ht, @decide_eq_true _ _ ⟨hu_t, hside⟩⟩, ?_⟩)
    refine List.mem_flatMap.mpr
      ⟨w, List.mem_filter.mpr ⟨List.mem_finRange w, @decide_eq_true _ _ hw⟩, ?_⟩
    refine List.mem_filterMap.mpr
      ⟨x, List.mem_filter.mpr ⟨List.mem_finRange x, @decide_eq_true _ _ hx⟩, ?_⟩
    dsimp only [s1, s2] at h1 h2 ⊢
    simp only [h1, h2, h3, ↓reduceDIte]
    rfl

  have hExThird : ∀ {t} (_ht : t ∈ M.tets) (w : Fin M.n),
      (zhTetFinset t \ {u_hat, w}).Nonempty := by
    intro t ht w
    have hcard4 : (zhTetFinset t).card = 4 := hFC1.2.2.1 t ht
    have hpair_le : ({u_hat, w} : Finset (Fin M.n)).card ≤ 2 :=
      le_trans (Finset.card_insert_le _ _) (by simp)
    have hsdiff : 4 - ({u_hat, w} : Finset (Fin M.n)).card ≤ (zhTetFinset t \ {u_hat, w}).card := by
      simpa only [hcard4] using Finset.le_card_sdiff ({u_hat, w} : Finset (Fin M.n)) (zhTetFinset t)
    exact Finset.card_pos.mp (by omega)

  have hTetInVerts : ∀ {t} (htub : inTetsUb t), tetVert t htub.1 ∈ surf2Verts N_sd lidT := by
    intro t htub
    obtain ⟨w, hw_t, hw_nVS⟩ := Finset.not_subset.mp (hNo4 t htub.1)
    have hw : w ∈ zhTetFinset t \ V_S := Finset.mem_sdiff.mpr ⟨hw_t, hw_nVS⟩
    obtain ⟨x, hx⟩ := hExThird htub.1 w
    obtain ⟨h1, h2, hf_lid⟩ := hMkLidTri htub hw hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hf_lid, by simp⟩

  have hShareOff : ∀ {t₁ t₂ w} (htub₁ : inTetsUb t₁) (htub₂ : inTetsUb t₂),
      w ∈ zhTetFinset t₁ \ V_S → w ∈ zhTetFinset t₂ \ V_S →
      Relation.ReflTransGen R_lid (tetVert t₁ htub₁.1) (tetVert t₂ htub₂.1) := by
    intro t₁ t₂ w htub₁ htub₂ hw₁ hw₂
    obtain ⟨x₁, hx₁⟩ := hExThird htub₁.1 w
    obtain ⟨x₂, hx₂⟩ := hExThird htub₂.1 w
    obtain ⟨h1₁, h2₁, hf₁⟩ := hMkLidTri htub₁ hw₁ hx₁
    obtain ⟨h1₂, h2₂, hf₂⟩ := hMkLidTri htub₂ hw₂ hx₂
    let qw := cut2epSdEquiv M ⟨{u_hat, w}, h1₁⟩
    have hq_eq : qw = cut2epSdEquiv M ⟨{u_hat, w}, h1₂⟩ := rfl
    have hstep₁ : R_lid (tetVert t₁ htub₁.1) qw := ⟨_, hf₁, by simp, by simp [qw]⟩
    have hstep₂ : R_lid qw (tetVert t₂ htub₂.1) := by
      rw [hq_eq]
      exact ⟨_, hf₂, by simp, by simp⟩
    exact Relation.ReflTransGen.head hstep₁ (Relation.ReflTransGen.single hstep₂)

  let us := usOf u
  obtain ⟨hd3, _hus_nodup, hu_not_us, hus_fan, hus_exhaust⟩ := hus
  have hd_pos : 0 < us.length := Nat.lt_of_lt_of_le (by decide : 0 < 3) hd3

  have hFanChain : ∀ i : Fin us.length,
      let v := us[i.val]'i.isLt
      IsCut2EPSphereEdgeLinkChain M c₁ h_ext S ι_S u v b (tChainOf u v b) (wChainOf u v b) := by
    intro i
    obtain ⟨f_i, ⟨hf_i_mem, _, hf_i_dir⟩, _⟩ := hus_fan i
    exact hChains (us[i.val]'i.isLt) ⟨f_i, hf_i_mem, hf_i_dir⟩

  have hChainTetUb : ∀ (i : Fin us.length) {t},
      t ∈ tChainOf u (us[i.val]'i.isLt) b → inTetsUb t := by
    intro i t ht_mem
    obtain ⟨ht_M, huv_sub, hside⟩ := (hFanChain i).2.2.2.2.2.1 t ht_mem
    exact ⟨ht_M, huv_sub (Finset.mem_insert_self _ _), hside⟩

  have hChainToHead : ∀ (i : Fin us.length),
      let v := us[i.val]'i.isLt
      let tc := tChainOf u v b
      let wc := wChainOf u v b
      ∀ (r : ℕ) (hr_le : r ≤ wc.length) (hr_t : r < tc.length) (h0_t : 0 < tc.length),
        Relation.ReflTransGen R_lid
          (tetVert (tc[r]'hr_t) (hChainTetUb i (List.getElem_mem hr_t)).1)
          (tetVert (tc[0]'h0_t) (hChainTetUb i (List.getElem_mem h0_t)).1) := by
    intro i v tc wc
    have hCh := hFanChain i
    have hm1 : 1 ≤ wc.length := hCh.1
    have htc_len : tc.length = wc.length + 1 := hCh.2.1
    have hw_off : ∀ w ∈ wc, w ∉ V_S := hCh.2.2.2.2.1
    have hFirst := hCh.2.2.2.2.2.2.2.1
    have hMid := hCh.2.2.2.2.2.2.2.2.1
    have hLast := hCh.2.2.2.2.2.2.2.2.2
    have hAdjStep : ∀ (r : ℕ) (hr : r < wc.length) (hr_t : r < tc.length)
        (hr1_t : r + 1 < tc.length),
        Relation.ReflTransGen R_lid
          (tetVert (tc[r + 1]'hr1_t) (hChainTetUb i (List.getElem_mem hr1_t)).1)
          (tetVert (tc[r]'hr_t) (hChainTetUb i (List.getElem_mem hr_t)).1) := by
      intro r hr hr_t hr1_t
      let w_r := wc[r]'hr
      have hwr_nVS : w_r ∉ V_S := hw_off w_r (List.getElem_mem hr)
      have hwr_t0 : w_r ∈ zhTetFinset (tc[r]'hr_t) := by
        cases r with
        | zero =>
          obtain ⟨f_prev, _, _, htet0⟩ := hFirst hr hr_t
          dsimp only [w_r, wc, tc, v] at htet0 ⊢
          rw [htet0]
          exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
        | succ k =>
          dsimp only [w_r, wc, tc, v]
          rw [hMid k hr hr_t]
          simp
      have hwr_t1 : w_r ∈ zhTetFinset (tc[r + 1]'hr1_t) := by
        rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hr) with hr1_lt | hr1_eq
        · dsimp only [w_r, wc, tc, v]
          rw [hMid r hr1_lt hr1_t]
          simp
        · have hm_pos : 0 < wc.length := Nat.lt_of_lt_of_le Nat.zero_lt_one hm1
          have htL : wc.length < tc.length := by
            dsimp only [wc, tc] at htc_len ⊢; omega
          obtain ⟨f_next, _, _, htetL⟩ := hLast hm_pos htL
          have htc_eq : tc[r + 1]'hr1_t = tc[wc.length]'htL := by
            congr 1
          have hwc_eq : w_r = wc[wc.length - 1]'(Nat.sub_lt hm_pos Nat.zero_lt_one) := by
            dsimp only [w_r]
            congr 1
            omega
          rw [htc_eq, hwc_eq]
          dsimp only [wc, tc, v] at htetL ⊢
          rw [htetL]
          exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      exact hShareOff (hChainTetUb i (List.getElem_mem hr1_t))
        (hChainTetUb i (List.getElem_mem hr_t))
        (Finset.mem_sdiff.mpr ⟨hwr_t1, hwr_nVS⟩)
        (Finset.mem_sdiff.mpr ⟨hwr_t0, hwr_nVS⟩)
    intro r
    induction r with
    | zero =>
      intro _ _ _
      exact Relation.ReflTransGen.refl
    | succ r ih =>
      intro hr1_le hr1_t h0_t
      have hr : r < wc.length := Nat.lt_of_succ_le hr1_le
      have hr_le : r ≤ wc.length := Nat.le_of_lt hr
      have hr_t : r < tc.length := Nat.lt_of_succ_lt hr1_t
      exact Relation.ReflTransGen.trans
        (hAdjStep r hr hr_t hr1_t) (ih hr_le hr_t h0_t)

  have hSectorWrap : ∀ (i : Fin us.length),
      let i' : Fin us.length := ⟨(i.val + 1) % us.length, Nat.mod_lt _ hd_pos⟩
      let v₀ := us[i.val]'i.isLt
      let v₁ := us[i'.val]'i'.isLt
      let tc₀ := tChainOf u v₀ b
      let wc₀ := wChainOf u v₀ b
      let tc₁ := tChainOf u v₁ b
      ∀ (htL₀ : wc₀.length < tc₀.length) (ht0₁ : 0 < tc₁.length),
        tc₀[wc₀.length]'htL₀ = tc₁[0]'ht0₁ := by
    intro i i' v₀ v₁ tc₀ wc₀ tc₁ htL₀ ht0₁
    obtain ⟨f_i, ⟨hf_i_mem, hf_i_set, hf_i_dir⟩, _⟩ := hus_fan i
    have hf_i_rev : pbtcTriHasDirEdge f_i v₁ u = true := by
      rcases f_i with ⟨a, c, e⟩
      have hcard3 : ({a, c, e} : Finset (Fin S.n)).card = 3 :=
        hClosedOri.2.2.1 (a, c, e) hf_i_mem
      have hac : a ≠ c := by
        rintro rfl
        have hle : ({a, a, e} : Finset (Fin S.n)).card ≤ 2 := by
          simpa using Finset.card_insert_le a ({e} : Finset (Fin S.n))
        omega
      have hce : c ≠ e := by
        rintro rfl
        have hle : ({a, c, c} : Finset (Fin S.n)).card ≤ 2 := by
          simpa using Finset.card_insert_le a ({c} : Finset (Fin S.n))
        omega
      have hea : e ≠ a := by
        rintro rfl
        have h_eq : ({e, c, e} : Finset (Fin S.n)) = {c, e} := by
          ext z; simp [or_comm]
        have hle : ({e, c, e} : Finset (Fin S.n)).card ≤ 2 := by
          rw [h_eq]
          exact le_trans (Finset.card_insert_le c {e}) (by simp)
        omega
      change pbtcTriFinset (a, c, e) = {u, v₀, v₁} at hf_i_set
      dsimp only [pbtcTriFinset] at hf_i_set
      rcases of_decide_eq_true hf_i_dir with ⟨hu, hv0⟩ | ⟨hu, hv0⟩ | ⟨hu, hv0⟩
      · have he_mem : e ∈ ({u, v₀, v₁} : Finset (Fin S.n)) := by
          rw [← hf_i_set]; simp
        rcases Finset.mem_insert.mp he_mem with he_u | he_rest
        · exact absurd (he_u.trans hu) hea
        · rcases Finset.mem_insert.mp he_rest with he_v0 | he_sing
          · exact absurd (he_v0.trans hv0) hce.symm
          · have he_v1 : e = v₁ := Finset.mem_singleton.mp he_sing
            exact decide_eq_true (Or.inr (Or.inr ⟨he_v1.symm, hu⟩))
      · have ha_mem : a ∈ ({u, v₀, v₁} : Finset (Fin S.n)) := by
          rw [← hf_i_set]; simp
        rcases Finset.mem_insert.mp ha_mem with ha_u | ha_rest
        · exact absurd (ha_u.trans hu) hac
        · rcases Finset.mem_insert.mp ha_rest with ha_v0 | ha_sing
          · exact absurd (ha_v0.trans hv0) hea.symm
          · have ha_v1 : a = v₁ := Finset.mem_singleton.mp ha_sing
            exact decide_eq_true (Or.inl ⟨ha_v1.symm, hu⟩)
      · have hc_mem : c ∈ ({u, v₀, v₁} : Finset (Fin S.n)) := by
          rw [← hf_i_set]; simp
        rcases Finset.mem_insert.mp hc_mem with hc_u | hc_rest
        · exact absurd (hc_u.trans hu) hce
        · rcases Finset.mem_insert.mp hc_rest with hc_v0 | hc_sing
          · exact absurd (hc_v0.trans hv0) hac.symm
          · have hc_v1 : c = v₁ := Finset.mem_singleton.mp hc_sing
            exact decide_eq_true (Or.inr (Or.inl ⟨hc_v1.symm, hu⟩))
    have hCh₀ := hFanChain i
    have hCh₁ := hFanChain i'
    have hm0_pos : 0 < wc₀.length := Nat.lt_of_lt_of_le Nat.zero_lt_one hCh₀.1
    have hm1_pos : 0 < (wChainOf u v₁ b).length := Nat.lt_of_lt_of_le Nat.zero_lt_one hCh₁.1
    obtain ⟨f_next, hf_next_mem, hf_next_dir, htet_m0⟩ :=
      hCh₀.2.2.2.2.2.2.2.2.2 hm0_pos htL₀
    obtain ⟨f_prev, hf_prev_mem, hf_prev_dir, htet_01⟩ :=
      hCh₁.2.2.2.2.2.2.2.1 hm1_pos ht0₁
    have hf_next_eq : f_next = f_i := by
      by_contra hne
      exact hClosedOri.2.2.2.2.2.1 f_next hf_next_mem f_i hf_i_mem hne u v₀
        ⟨hf_next_dir, hf_i_dir⟩
    have hf_prev_eq : f_prev = f_i := by
      by_contra hne
      exact hClosedOri.2.2.2.2.2.1 f_prev hf_prev_mem f_i hf_i_mem hne v₁ u
        ⟨hf_prev_dir, hf_i_rev⟩
    let g_i : Finset (Fin M.n) := (pbtcTriFinset f_i).image ι_S
    have hgi_card : g_i.card = 3 := by
      dsimp only [g_i]
      rw [Finset.card_image_of_injective _ hInj]
      exact hClosedOri.2.2.1 f_i hf_i_mem
    have hgi_sub_VS : g_i ⊆ V_S :=
      Finset.image_subset_image (Finset.subset_univ _)
    let t_a := tc₀[wc₀.length]'htL₀
    let t_b := tc₁[0]'ht0₁
    have hta_ub : inTetsUb t_a := hChainTetUb i (List.getElem_mem htL₀)
    have htb_ub : inTetsUb t_b := hChainTetUb i' (List.getElem_mem ht0₁)
    have hgi_ta : g_i ⊆ zhTetFinset t_a := by
      dsimp only [t_a, g_i]
      rw [htet_m0, hf_next_eq]
      exact Finset.subset_union_left
    have hgi_tb : g_i ⊆ zhTetFinset t_b := by
      dsimp only [t_b, g_i]
      rw [htet_01, hf_prev_eq]
      exact Finset.subset_union_left
    obtain ⟨⟨t_neg, ht_neg_M, hgi_neg, hw_neg⟩, ⟨t_pos, ht_pos_M, hgi_pos, hw_pos⟩⟩ :=
      hTwoSided f_i hf_i_mem
    have hExOpp : ∃ t_opp ∈ M.tets, g_i ⊆ zhTetFinset t_opp ∧ ¬ sidePred t_opp := by
      cases b with
      | false =>
        refine ⟨t_pos, ht_pos_M, hgi_pos, ?_⟩
        dsimp only [sidePred]
        simp only [Bool.false_eq_true, ↓reduceIte]
        intro hbad
        obtain ⟨w_o, hw_o_t, hw_o_nVS⟩ := Finset.not_subset.mp (hNo4 t_pos ht_pos_M)
        have h1 : c₁ < h_ext w_o :=
          hw_pos w_o (Finset.mem_sdiff.mpr ⟨hw_o_t, fun hg => hw_o_nVS (hgi_sub_VS hg)⟩)
        have h2 : h_ext w_o < c₁ := hbad w_o (Finset.mem_sdiff.mpr ⟨hw_o_t, hw_o_nVS⟩)
        exact lt_asymm h1 h2
      | true =>
        refine ⟨t_neg, ht_neg_M, hgi_neg, ?_⟩
        dsimp only [sidePred]
        simp only [↓reduceIte]
        intro hbad
        obtain ⟨w_o, hw_o_t, hw_o_nVS⟩ := Finset.not_subset.mp (hNo4 t_neg ht_neg_M)
        have h1 : h_ext w_o < c₁ :=
          hw_neg w_o (Finset.mem_sdiff.mpr ⟨hw_o_t, fun hg => hw_o_nVS (hgi_sub_VS hg)⟩)
        have h2 : c₁ < h_ext w_o := hbad w_o (Finset.mem_sdiff.mpr ⟨hw_o_t, hw_o_nVS⟩)
        exact lt_asymm h1 h2
    obtain ⟨t_opp, ht_opp_M, hgi_opp, hn_opp⟩ := hExOpp
    have hopp_ne_a : t_opp ≠ t_a := fun h => hn_opp (h ▸ hta_ub.2.2)
    have hopp_ne_b : t_opp ≠ t_b := fun h => hn_opp (h ▸ htb_ub.2.2)
    let L_gi := M.tets.filter (fun t => decide (g_i ⊆ zhTetFinset t))
    have ha_L : t_a ∈ L_gi := List.mem_filter.mpr ⟨hta_ub.1, decide_eq_true hgi_ta⟩
    have hb_L : t_b ∈ L_gi := List.mem_filter.mpr ⟨htb_ub.1, decide_eq_true hgi_tb⟩
    have hopp_L : t_opp ∈ L_gi := List.mem_filter.mpr ⟨ht_opp_M, decide_eq_true hgi_opp⟩
    dsimp only [L_gi] at ha_L hb_L hopp_L
    rcases hFC1.2.2.2.2.1 g_i hgi_card ⟨t_a, hta_ub.1, hgi_ta⟩ with hlen1 | hlen2
    · obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp hlen1
      rw [hz] at ha_L hb_L
      simp only [List.mem_singleton] at ha_L hb_L
      exact ha_L.trans hb_L.symm
    · obtain ⟨z₁, z₂, hz⟩ := List.length_eq_two.mp hlen2
      rw [hz] at ha_L hb_L hopp_L
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha_L hb_L hopp_L
      rcases hopp_L with hopp1 | hopp2
      · rcases ha_L with ha1 | ha2
        · exact absurd (hopp1.trans ha1.symm) hopp_ne_a
        · rcases hb_L with hb1 | hb2
          · exact absurd (hopp1.trans hb1.symm) hopp_ne_b
          · exact ha2.trans hb2.symm
      · rcases ha_L with ha1 | ha2
        · rcases hb_L with hb1 | hb2
          · exact ha1.trans hb1.symm
          · exact absurd (hopp2.trans hb2.symm) hopp_ne_b
        · exact absurd (hopp2.trans ha2.symm) hopp_ne_a

  have htc_pos : ∀ i : Fin us.length,
      0 < (tChainOf u (us[i.val]'i.isLt) b).length := by
    intro i
    have hCh := hFanChain i
    have := hCh.1
    have := hCh.2.1
    omega

  let q_sec : ∀ (k : ℕ) (hk : k < us.length), Fin N_sd :=
    fun k hk =>
      let ik : Fin us.length := ⟨k, hk⟩
      let h0 := htc_pos ik
      tetVert ((tChainOf u (us[k]'hk) b)[0]'h0)
        (hChainTetUb ik (List.getElem_mem h0)).1

  let q_base : Fin N_sd := q_sec 0 hd_pos

  have hSecToBase : ∀ (k : ℕ) (hk : k < us.length),
      Relation.ReflTransGen R_lid (q_sec k hk) q_base := by
    intro k
    induction k with
    | zero =>
      intro _
      exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk1
      have hk : k < us.length := Nat.lt_of_succ_lt hk1
      let ik : Fin us.length := ⟨k, hk⟩
      let ik1 : Fin us.length := ⟨k + 1, hk1⟩
      have hlen_eq :
          (tChainOf u (us[k]'hk) b).length = (wChainOf u (us[k]'hk) b).length + 1 :=
        (hFanChain ik).2.1
      have htL_k : (wChainOf u (us[k]'hk) b).length < (tChainOf u (us[k]'hk) b).length := by
        omega
      have hmod : (k + 1) % us.length = k + 1 := Nat.mod_eq_of_lt hk1
      have hWrap0 := hSectorWrap ik htL_k (by
        show 0 < (tChainOf u (us[(k + 1) % us.length]'(Nat.mod_lt _ hd_pos)) b).length
        simp only [hmod]
        exact htc_pos ik1)
      dsimp only [ik] at hWrap0
      have hWrap :
          (tChainOf u (us[k]'hk) b)[(wChainOf u (us[k]'hk) b).length]'htL_k =
          (tChainOf u (us[k + 1]'hk1) b)[0]'(htc_pos ik1) := by
        simpa only [hmod] using hWrap0
      have hq_eq :
          q_sec (k + 1) hk1 =
          tetVert ((tChainOf u (us[k]'hk) b)[(wChainOf u (us[k]'hk) b).length]'htL_k)
            (hChainTetUb ik (List.getElem_mem htL_k)).1 :=
        hTetVertCongr
          (hChainTetUb ik1 (List.getElem_mem (htc_pos ik1))).1
          (hChainTetUb ik (List.getElem_mem htL_k)).1
          hWrap.symm
      rw [hq_eq]
      exact Relation.ReflTransGen.trans
        (hChainToHead ik (wChainOf u (us[k]'hk) b).length le_rfl htL_k (htc_pos ik))
        (ih hk)

  have hChainTetToBase : ∀ (i : Fin us.length) {t}
      (ht_mem : t ∈ tChainOf u (us[i.val]'i.isLt) b) (ht : t ∈ M.tets),
      Relation.ReflTransGen R_lid (tetVert t ht) q_base := by
    intro i t ht_mem ht
    obtain ⟨r, hr_t, htr_eq⟩ := List.mem_iff_getElem.mp ht_mem
    have hCh := hFanChain i
    have hr_le : r ≤ (wChainOf u (us[i.val]'i.isLt) b).length := by
      have := hCh.2.1; omega
    have htv_eq :
        tetVert t ht =
        tetVert ((tChainOf u (us[i.val]'i.isLt) b)[r]'hr_t)
          (hChainTetUb i (List.getElem_mem hr_t)).1 :=
      hTetVertCongr ht (hChainTetUb i (List.getElem_mem hr_t)).1 htr_eq.symm
    rw [htv_eq]
    exact Relation.ReflTransGen.trans
      (hChainToHead i r hr_le hr_t (htc_pos i))
      (hSecToBase i.val i.isLt)

  have hEqTetToBase : ∀ {t} (htub : inTetsUb t) {v_hat : Fin M.n},
      v_hat ∈ zhTetFinset t → v_hat ∈ V_S → v_hat ≠ u_hat →
      Relation.ReflTransGen R_lid (tetVert t htub.1) q_base := by
    intro t htub v_hat hv_t hv_VS hv_ne_u
    let e : Finset (Fin M.n) := {u_hat, v_hat}
    have he_card : e.card = 2 := Finset.card_pair hv_ne_u.symm
    have he_VS : e ⊆ V_S :=
      Finset.insert_subset_iff.mpr ⟨hu_VS, Finset.singleton_subset_iff.mpr hv_VS⟩
    have he_sub_t : e ⊆ zhTetFinset t :=
      Finset.insert_subset_iff.mpr ⟨htub.2.1, Finset.singleton_subset_iff.mpr hv_t⟩
    obtain ⟨f, hf_mem, he_sub_f⟩ := hEdgeFull e he_card he_VS ⟨t, htub.1, he_sub_t⟩
    have hu_img : u_hat ∈ (pbtcTriFinset f).image ι_S :=
      he_sub_f (Finset.mem_insert_self _ _)
    obtain ⟨u', hu'_f, hu'_eq⟩ := Finset.mem_image.mp hu_img
    have hu_f : u ∈ pbtcTriFinset f := hInj hu'_eq ▸ hu'_f
    have hv_img : v_hat ∈ (pbtcTriFinset f).image ι_S :=
      he_sub_f (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨v, hv_f, hv_eq⟩ := Finset.mem_image.mp hv_img
    have hv_ne : v ≠ u := fun h => hv_ne_u (hv_eq.symm.trans (congrArg ι_S h))
    obtain ⟨k, hk_eq⟩ := hus_exhaust f hf_mem hu_f
    rw [hk_eq] at hv_f
    have h_i_ex : ∃ i : Fin us.length, v = us[i.val]'i.isLt := by
      rcases Finset.mem_insert.mp hv_f with rfl | hv_rest
      · exact absurd rfl hv_ne
      · rcases Finset.mem_insert.mp hv_rest with hv0 | hv1
        · exact ⟨k, hv0⟩
        · exact ⟨⟨(k.val + 1) % us.length, Nat.mod_lt _ hd_pos⟩,
            Finset.mem_singleton.mp hv1⟩
    obtain ⟨i, rfl⟩ := h_i_ex
    have huv_t : ({u_hat, ι_S (us[i.val]'i.isLt)} : Finset (Fin M.n)) ⊆ zhTetFinset t := by
      simpa only [hv_eq] using he_sub_t
    have ht_in_chain : t ∈ tChainOf u (us[i.val]'i.isLt) b :=
      (hFanChain i).2.2.2.2.2.2.1 t htub.1 huv_t htub.2.2
    exact hChainTetToBase i ht_in_chain htub.1

  let lkTris := (M.tets.filter (fun t => decide (u_hat ∈ zhTetFinset t))).map
    (fun t => zhTetFinset t \ {u_hat})
  let R_lk : Fin M.n → Fin M.n → Prop := fun a c => ∃ τ ∈ lkTris, a ∈ τ ∧ c ∈ τ
  have hLkConn : IsSimpleGraphConn (surf2Verts M.n lkTris) lkTris :=
    ((hFC1.2.2.2.2.2.2 u_hat).1 (hInt u)).2.1

  let i0 : Fin us.length := ⟨0, hd_pos⟩
  let v0_hat : Fin M.n := ι_S (us[0]'hd_pos)
  have hv0_VS : v0_hat ∈ V_S := Finset.mem_image_of_mem ι_S (Finset.mem_univ _)
  have hv0_ne_u : v0_hat ≠ u_hat := by
    intro hEq
    have h0_eq : us[0]'hd_pos = u := hInj hEq
    have h0_mem : us[0]'hd_pos ∈ us := List.getElem_mem hd_pos
    rw [h0_eq] at h0_mem
    exact hu_not_us h0_mem

  let t_base := (tChainOf u (us[0]'hd_pos) b)[0]'(htc_pos i0)
  have ht_base_ub : inTetsUb t_base := hChainTetUb i0 (List.getElem_mem (htc_pos i0))
  have hv0_tbase : v0_hat ∈ zhTetFinset t_base :=
    ((hFanChain i0).2.2.2.2.2.1 t_base (List.getElem_mem (htc_pos i0))).2.1
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hv0_lk : v0_hat ∈ surf2Verts M.n lkTris := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, zhTetFinset t_base \ {u_hat}, ?_, ?_⟩
    · exact List.mem_map.mpr
        ⟨t_base, List.mem_filter.mpr ⟨ht_base_ub.1, decide_eq_true ht_base_ub.2.1⟩, rfl⟩
    · exact Finset.mem_sdiff.mpr ⟨hv0_tbase, fun h => hv0_ne_u (Finset.mem_singleton.mp h)⟩

  have hLinkWalk : ∀ {z : Fin M.n} (_hWalk : Relation.ReflTransGen R_lk z v0_hat),
      ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (ht : t ∈ M.tets),
        inTetsUb t → z ∈ zhTetFinset t \ {u_hat} →
          Relation.ReflTransGen R_lid (tetVert t ht) q_base := by
    intro z hWalk
    refine Relation.ReflTransGen.head_induction_on hWalk ?_ ?_
    · intro t ht htub hz
      have htv_eq : tetVert t ht = tetVert t htub.1 := rfl
      rw [htv_eq]
      exact hEqTetToBase htub (Finset.mem_sdiff.mp hz).1 hv0_VS hv0_ne_u
    · intro a c hstep _hrest ih t ht htub ha
      obtain ⟨ha_t, ha_not_u⟩ := Finset.mem_sdiff.mp ha
      have ha_ne_u : a ≠ u_hat := fun h => ha_not_u (Finset.mem_singleton.mpr h)
      by_cases ha_VS : a ∈ V_S
      · have htv_eq : tetVert t ht = tetVert t htub.1 := rfl
        rw [htv_eq]
        exact hEqTetToBase htub ha_t ha_VS ha_ne_u
      · rcases hstep with ⟨τ, hτ_mem, ha_τ, hc_τ⟩
        obtain ⟨t_step, ht_step_flt, rfl⟩ := List.mem_map.mp hτ_mem
        obtain ⟨ht_step, hu_step_dec⟩ := List.mem_filter.mp ht_step_flt
        have hu_step : u_hat ∈ zhTetFinset t_step := of_decide_eq_true hu_step_dec
        have ha_step : a ∈ zhTetFinset t_step := (Finset.mem_sdiff.mp ha_τ).1
        have ha_off_t : a ∈ zhTetFinset t \ V_S := Finset.mem_sdiff.mpr ⟨ha_t, ha_VS⟩
        have ha_off_step : a ∈ zhTetFinset t_step \ V_S := Finset.mem_sdiff.mpr ⟨ha_step, ha_VS⟩
        have hne_inter : (zhTetFinset t_step ∩ V_S).Nonempty :=
          ⟨u_hat, Finset.mem_inter.mpr ⟨hu_step, hu_VS⟩⟩
        have hside_step : sidePred t_step := by
          rcases hPureSide t_step ht_step hne_inter with hneg | hpos
          · cases b with
            | false =>
              dsimp only [sidePred]
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact hneg
            | true =>
              exfalso
              have h1 : c₁ < h_ext a := by
                have hs := htub.2.2
                dsimp only [sidePred] at hs
                simp only [↓reduceIte] at hs
                exact hs a ha_off_t
              exact lt_asymm h1 (hneg a ha_off_step)
          · cases b with
            | false =>
              exfalso
              have h1 : h_ext a < c₁ := by
                have hs := htub.2.2
                dsimp only [sidePred] at hs
                simp only [Bool.false_eq_true, ↓reduceIte] at hs
                exact hs a ha_off_t
              exact lt_asymm h1 (hpos a ha_off_step)
            | true =>
              dsimp only [sidePred]
              simp only [↓reduceIte]
              exact hpos
        have htub_step : inTetsUb t_step := ⟨ht_step, hu_step, hside_step⟩
        have htv_eq : tetVert t ht = tetVert t htub.1 := rfl
        rw [htv_eq]
        exact Relation.ReflTransGen.trans
          (hShareOff htub htub_step ha_off_t ha_off_step)
          (ih t_step ht_step htub_step hc_τ)

  have hToBase : ∀ q ∈ surf2Verts N_sd lidT, Relation.ReflTransGen R_lid q q_base := by
    intro q hq
    obtain ⟨t, ht, htub, hq_tv⟩ := hVertToTet hq
    obtain ⟨w, hw_t, hw_nVS⟩ := Finset.not_subset.mp (hNo4 t ht)
    have hw_ne_u : w ≠ u_hat := fun h => hw_nVS (h ▸ hu_VS)
    have hw_sdiff : w ∈ zhTetFinset t \ {u_hat} :=
      Finset.mem_sdiff.mpr ⟨hw_t, fun h => hw_ne_u (Finset.mem_singleton.mp h)⟩
    have hw_lk : w ∈ surf2Verts M.n lkTris := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, zhTetFinset t \ {u_hat}, ?_, hw_sdiff⟩
      exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true htub.2.1⟩, rfl⟩
    have hWalk : Relation.ReflTransGen R_lk w v0_hat := hLkConn.2 w hw_lk v0_hat hv0_lk
    exact Relation.ReflTransGen.head hq_tv (hLinkWalk hWalk t ht htub hw_sdiff)

  refine ⟨⟨q_base, hTetInVerts ht_base_ub⟩, ?_⟩
  intro q₁ hq₁ q₂ hq₂
  exact Relation.ReflTransGen.trans (hToBase q₁ hq₁) (hSymm (hToBase q₂ hq₂))


theorem cut2ep_hemi_off_eq_euler_sum_two : ∀ (M : ZHCombMan3) (c₁ : ℝ) (h_ext : Fin M.n → ℝ)
      (S : PBTCCombSurf2) (ι_S : Fin S.n → Fin M.n)
      (us : List (Fin S.n)) (u : Fin S.n)
      (tets_neg tets_pos : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n)),
      let V_S := Finset.univ.image ι_S
      let u_hat := ι_S u
      IsFC1CombMan3 M →
      Function.Injective ι_S →
      (∀ f_b : Finset (Fin M.n), M.isBdryFace f_b → u_hat ∉ f_b) →
      (∀ t ∈ M.tets, ¬ (zhTetFinset t ⊆ V_S)) →
      (∀ e : Finset (Fin M.n), e.card = 2 → e ⊆ V_S →
        (∃ t ∈ M.tets, e ⊆ zhTetFinset t) → ∃ f ∈ S.tris, e ⊆ (pbtcTriFinset f).image ι_S) →
      (∀ g : Finset (Fin M.n), g.card = 3 → g ⊆ V_S →
        (∃ t ∈ M.tets, g ⊆ zhTetFinset t) → ∃ f ∈ S.tris, g = (pbtcTriFinset f).image ι_S) →
      (∀ f ∈ S.tris,
        let g := (pbtcTriFinset f).image ι_S
        (∃ t_neg ∈ M.tets, g ⊆ zhTetFinset t_neg ∧ ∀ w ∈ zhTetFinset t_neg \ g, h_ext w < c₁) ∧
        (∃ t_pos ∈ M.tets, g ⊆ zhTetFinset t_pos ∧ ∀ w ∈ zhTetFinset t_pos \ g, c₁ < h_ext w)) →
      (∀ t ∈ M.tets, u_hat ∈ zhTetFinset t →
        (∀ w ∈ zhTetFinset t \ V_S, h_ext w < c₁) ∨ (∀ w ∈ zhTetFinset t \ V_S, c₁ < h_ext w)) →
      (3 ≤ us.length ∧
        us.Nodup ∧
        u ∉ us ∧
        (∀ k : Fin us.length,
          let v₀ := us[k.val]'k.isLt
          let v₁ := us[(k.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
          ∃! f : Fin S.n × Fin S.n × Fin S.n, f ∈ S.tris ∧ pbtcTriFinset f = {u, v₀, v₁} ∧
            pbtcTriHasDirEdge f u v₀ = true) ∧
        (∀ f ∈ S.tris, u ∈ pbtcTriFinset f →
          ∃ k : Fin us.length,
            pbtcTriFinset f = {u, us[k.val]'k.isLt,
              us[(k.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))})) →
      tets_neg.Nodup →
      (∀ t, t ∈ tets_neg ↔
        (t ∈ M.tets ∧ u_hat ∈ zhTetFinset t ∧ ∀ w ∈ zhTetFinset t \ V_S, h_ext w < c₁)) →
      tets_pos.Nodup →
      (∀ t, t ∈ tets_pos ↔
        (t ∈ M.tets ∧ u_hat ∈ zhTetFinset t ∧ ∀ w ∈ zhTetFinset t \ V_S, c₁ < h_ext w)) →
      let sigma_neg := tets_neg.map (fun t => zhTetFinset t \ {u_hat})
      let sigma_pos := tets_pos.map (fun t => zhTetFinset t \ {u_hat})
      (((surf2Verts M.n sigma_neg \ V_S).card : ℤ) -
        (((surf2Edges M.n sigma_neg).filter (fun e => ¬ (e ⊆ V_S))).card : ℤ) +
        (tets_neg.length : ℤ)) +
      (((surf2Verts M.n sigma_pos \ V_S).card : ℤ) -
        (((surf2Edges M.n sigma_pos).filter (fun e => ¬ (e ⊆ V_S))).card : ℤ) +
        (tets_pos.length : ℤ)) = 2 :=
by
  intro M c₁ h_ext S ι_S us u tets_neg tets_pos V_S u_hat
    hFC1 hInj hInt hNo4 hEdgeFull hTriFull hTwoSided hPure_u hus
    hneg_nodup hneg_mem hpos_nodup hpos_mem sigma_neg sigma_pos
  rcases hus with ⟨hd3, hus_nodup, hu_not_us, hus_fan, hus_exh⟩
  have hu_VS : u_hat ∈ V_S := Finset.mem_image_of_mem ι_S (Finset.mem_univ u)
  let lkTets := M.tets.filter (fun t => decide (u_hat ∈ zhTetFinset t))
  let Sigma := lkTets.map (fun t => zhTetFinset t \ {u_hat})
  have hChiSigma :
      ((surf2Verts M.n Sigma).card : ℤ) - ((surf2Edges M.n Sigma).card : ℤ) +
        (Sigma.length : ℤ) = 2 :=
    ((hFC1.2.2.2.2.2.2 u_hat).1 hInt).2.2
  have hlk_nodup : lkTets.Nodup :=
    (List.Nodup.of_map zhTetFinset hFC1.2.1).filter _
  have hlk_mem : ∀ t, t ∈ lkTets ↔ (t ∈ M.tets ∧ u_hat ∈ zhTetFinset t) := by
    intro t
    simp only [lkTets, List.mem_filter, decide_eq_true_eq]
  have hOffWitness : ∀ t ∈ M.tets, ∃ w₀, w₀ ∈ zhTetFinset t \ V_S := by
    intro t ht
    obtain ⟨w₀, hw₀_tet, hw₀_not_VS⟩ := Finset.not_subset.mp (hNo4 t ht)
    exact ⟨w₀, Finset.mem_sdiff.mpr ⟨hw₀_tet, hw₀_not_VS⟩⟩
  have hlk_split : ∀ t, t ∈ lkTets ↔ (t ∈ tets_neg ∨ t ∈ tets_pos) := by
    intro t
    rw [hlk_mem]
    constructor
    · rintro ⟨ht, hu_t⟩
      rcases hPure_u t ht hu_t with hneg | hpos
      · exact Or.inl ((hneg_mem t).mpr ⟨ht, hu_t, hneg⟩)
      · exact Or.inr ((hpos_mem t).mpr ⟨ht, hu_t, hpos⟩)
    · rintro (ht_neg | ht_pos)
      · obtain ⟨ht, hu_t, _⟩ := (hneg_mem t).mp ht_neg
        exact ⟨ht, hu_t⟩
      · obtain ⟨ht, hu_t, _⟩ := (hpos_mem t).mp ht_pos
        exact ⟨ht, hu_t⟩
  have htets_disj : Disjoint tets_neg.toFinset tets_pos.toFinset := by
    rw [Finset.disjoint_left]
    intro t ht_neg ht_pos
    rw [List.mem_toFinset] at ht_neg ht_pos
    obtain ⟨ht, _, hneg⟩ := (hneg_mem t).mp ht_neg
    obtain ⟨_, _, hpos⟩ := (hpos_mem t).mp ht_pos
    obtain ⟨w₀, hw₀⟩ := hOffWitness t ht
    exact lt_asymm (hneg w₀ hw₀) (hpos w₀ hw₀)
  have hlk_toFinset : lkTets.toFinset = tets_neg.toFinset ∪ tets_pos.toFinset := by
    ext t
    simp only [List.mem_toFinset, Finset.mem_union, hlk_split]
  have hLen_eq : Sigma.length = tets_neg.length + tets_pos.length := by
    have hcard := congrArg Finset.card hlk_toFinset
    rw [Finset.card_union_of_disjoint htets_disj,
      List.toFinset_card_of_nodup hlk_nodup,
      List.toFinset_card_of_nodup hneg_nodup,
      List.toFinset_card_of_nodup hpos_nodup] at hcard
    simpa only [Sigma, List.length_map] using hcard
  let u0 : Fin us.length → Fin S.n := fun k => us[k.val]'k.isLt
  let u1 : Fin us.length → Fin S.n := fun k =>
    us[(k.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
  let C_u : Finset (Fin M.n) := us.toFinset.image ι_S
  let ecFn : Fin us.length → Finset (Fin M.n) := fun k => {ι_S (u0 k), ι_S (u1 k)}
  let E_C : Finset (Finset (Fin M.n)) := (Finset.univ : Finset (Fin us.length)).image ecFn
  have hmod_succ : ∀ n < us.length,
      (n + 1) % us.length = if n + 1 < us.length then n + 1 else 0 := by
    intro n hn
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have heq : n + 1 = us.length := by omega
      rw [heq, Nat.mod_self]
  have hu0_ne_u1 : ∀ k : Fin us.length, u0 k ≠ u1 k := by
    intro k heq
    have hidx : k.val = (k.val + 1) % us.length :=
      (List.Nodup.getElem_inj_iff hus_nodup).mp heq
    rw [hmod_succ k.val k.isLt] at hidx
    split_ifs at hidx <;> omega
  have hno_two_cycle : ∀ k₁ k₂ : Fin us.length,
      ¬ (k₁.val = (k₂.val + 1) % us.length ∧ (k₁.val + 1) % us.length = k₂.val) := by
    rintro k₁ k₂ ⟨h1, h2⟩
    rw [hmod_succ k₂.val k₂.isLt] at h1
    rw [hmod_succ k₁.val k₁.isLt] at h2
    split_ifs at h1 h2 <;> omega
  have hecFn_inj : Function.Injective ecFn := by
    intro k₁ k₂ heq
    have hm0 : ι_S (u0 k₁) ∈ ecFn k₂ := by
      rw [← heq]
      exact Finset.mem_insert_self _ _
    have hm1 : ι_S (u1 k₁) ∈ ecFn k₂ := by
      rw [← heq]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hc0 : u0 k₁ = u0 k₂ ∨ u0 k₁ = u1 k₂ := by
      rcases Finset.mem_insert.mp hm0 with h | h
      · exact Or.inl (hInj h)
      · exact Or.inr (hInj (Finset.mem_singleton.mp h))
    have hc1 : u1 k₁ = u0 k₂ ∨ u1 k₁ = u1 k₂ := by
      rcases Finset.mem_insert.mp hm1 with h | h
      · exact Or.inl (hInj h)
      · exact Or.inr (hInj (Finset.mem_singleton.mp h))
    rcases hc0 with h00 | h01
    · exact Fin.ext ((List.Nodup.getElem_inj_iff hus_nodup).mp h00)
    · rcases hc1 with h10 | h11
      · exfalso
        exact hno_two_cycle k₁ k₂
          ⟨(List.Nodup.getElem_inj_iff hus_nodup).mp h01,
           (List.Nodup.getElem_inj_iff hus_nodup).mp h10⟩
      · exfalso
        exact hu0_ne_u1 k₁ (h01.trans h11.symm)
  have hCu_card : C_u.card = us.length := by
    dsimp only [C_u]
    rw [Finset.card_image_of_injective us.toFinset hInj, List.toFinset_card_of_nodup hus_nodup]
  have hEC_card : E_C.card = us.length := by
    dsimp only [E_C]
    rw [Finset.card_image_of_injective Finset.univ hecFn_inj, Finset.card_fin]
  have hu_not_ec : ∀ k : Fin us.length, u_hat ∉ ecFn k := by
    intro k hmem
    rcases Finset.mem_insert.mp hmem with h | h
    · exact hu_not_us (hInj h ▸ List.getElem_mem _)
    · exact hu_not_us (hInj (Finset.mem_singleton.mp h) ▸ List.getElem_mem _)
  have hFanSigma : ∀ k : Fin us.length, ∃ τ ∈ Sigma, ecFn k ⊆ τ := by
    intro k
    obtain ⟨f, ⟨hf_mem, hf_eq, _⟩, _⟩ := hus_fan k
    obtain ⟨_, ⟨t_pos, ht_pos_mem, hg_sub, _⟩⟩ := hTwoSided f hf_mem
    have hg_eq : (pbtcTriFinset f).image ι_S = insert u_hat (ecFn k) := by
      rw [hf_eq]
      simp only [u_hat, ecFn, u0, u1, Finset.image_insert, Finset.image_singleton]
    have hins_sub : insert u_hat (ecFn k) ⊆ zhTetFinset t_pos := by
      simpa only [hg_eq] using hg_sub
    have hu_tpos : u_hat ∈ zhTetFinset t_pos :=
      hins_sub (Finset.mem_insert_self _ _)
    have ht_lk : t_pos ∈ lkTets := (hlk_mem t_pos).mpr ⟨ht_pos_mem, hu_tpos⟩
    refine ⟨zhTetFinset t_pos \ {u_hat}, List.mem_map.mpr ⟨t_pos, ht_lk, rfl⟩, ?_⟩
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨hins_sub (Finset.mem_insert_of_mem hx), ?_⟩
    intro hxu
    exact hu_not_ec k (Finset.mem_singleton.mp hxu ▸ hx)
  let W_neg := surf2Verts M.n sigma_neg \ V_S
  let W_pos := surf2Verts M.n sigma_pos \ V_S
  have hDisj_W : Disjoint W_neg W_pos := by
    rw [Finset.disjoint_left]
    intro z hz_neg hz_pos
    obtain ⟨hz_vneg, hz_not_VS⟩ := Finset.mem_sdiff.mp hz_neg
    obtain ⟨hz_vpos, _⟩ := Finset.mem_sdiff.mp hz_pos
    obtain ⟨_, ⟨τ₁, hτ₁_mem, hz_τ₁⟩⟩ := Finset.mem_filter.mp hz_vneg
    obtain ⟨_, ⟨τ₂, hτ₂_mem, hz_τ₂⟩⟩ := Finset.mem_filter.mp hz_vpos
    obtain ⟨t₁, ht₁_neg, rfl⟩ := List.mem_map.mp hτ₁_mem
    obtain ⟨t₂, ht₂_pos, rfl⟩ := List.mem_map.mp hτ₂_mem
    have hz_t1 : z ∈ zhTetFinset t₁ \ V_S :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz_τ₁).1, hz_not_VS⟩
    have hz_t2 : z ∈ zhTetFinset t₂ \ V_S :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz_τ₂).1, hz_not_VS⟩
    exact lt_asymm (((hneg_mem t₁).mp ht₁_neg).2.2 z hz_t1)
      (((hpos_mem t₂).mp ht₂_pos).2.2 z hz_t2)
  have hDisj_W_Cu : Disjoint (W_neg ∪ W_pos) C_u := by
    rw [Finset.disjoint_left]
    intro z hz_W hz_Cu
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hz_Cu
    have hv_VS : ι_S v ∈ V_S := Finset.mem_image_of_mem ι_S (Finset.mem_univ v)
    rcases Finset.mem_union.mp hz_W with hz_neg | hz_pos
    · exact (Finset.mem_sdiff.mp hz_neg).2 hv_VS
    · exact (Finset.mem_sdiff.mp hz_pos).2 hv_VS
  have hVerts_part : surf2Verts M.n Sigma = (W_neg ∪ W_pos) ∪ C_u := by
    ext z
    simp only [Finset.mem_union]
    constructor
    · intro hz
      obtain ⟨_, ⟨τ, hτ_mem, hz_τ⟩⟩ := Finset.mem_filter.mp hz
      obtain ⟨t, ht_lk, rfl⟩ := List.mem_map.mp hτ_mem
      obtain ⟨ht_M, hu_t⟩ := (hlk_mem t).mp ht_lk
      obtain ⟨hz_t, hz_not_u⟩ := Finset.mem_sdiff.mp hz_τ
      have hz_ne_u : z ≠ u_hat := fun h => hz_not_u (Finset.mem_singleton.mpr h)
      by_cases hz_VS : z ∈ V_S
      · right
        have he_card : ({u_hat, z} : Finset (Fin M.n)).card = 2 :=
          Finset.card_pair hz_ne_u.symm
        have he_VS : ({u_hat, z} : Finset (Fin M.n)) ⊆ V_S :=
          Finset.insert_subset_iff.mpr ⟨hu_VS, Finset.singleton_subset_iff.mpr hz_VS⟩
        have he_tet : ({u_hat, z} : Finset (Fin M.n)) ⊆ zhTetFinset t :=
          Finset.insert_subset_iff.mpr ⟨hu_t, Finset.singleton_subset_iff.mpr hz_t⟩
        obtain ⟨f, hf_mem, hf_sub⟩ := hEdgeFull {u_hat, z} he_card he_VS ⟨t, ht_M, he_tet⟩
        have hu_img : u_hat ∈ (pbtcTriFinset f).image ι_S :=
          hf_sub (Finset.mem_insert_self _ _)
        have hz_img : z ∈ (pbtcTriFinset f).image ι_S :=
          hf_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        obtain ⟨u', hu'_f, hu'_eq⟩ := Finset.mem_image.mp hu_img
        have hu_f : u ∈ pbtcTriFinset f := hInj hu'_eq ▸ hu'_f
        obtain ⟨v, hv_f, rfl⟩ := Finset.mem_image.mp hz_img
        have hv_ne_u : v ≠ u := fun hvu => hz_ne_u (congrArg ι_S hvu)
        obtain ⟨k, hk_eq⟩ := hus_exh f hf_mem hu_f
        rw [hk_eq] at hv_f
        have hv_us : v ∈ us := by
          rcases Finset.mem_insert.mp hv_f with rfl | hv_rest
          · exact absurd rfl hv_ne_u
          · rcases Finset.mem_insert.mp hv_rest with rfl | hv_last
            · exact List.getElem_mem _
            · rw [Finset.mem_singleton.mp hv_last]
              exact List.getElem_mem _
        exact Finset.mem_image_of_mem ι_S (List.mem_toFinset.mpr hv_us)
      · left
        rcases (hlk_split t).mp ht_lk with ht_neg | ht_pos
        · left
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩, hz_VS⟩
          exact ⟨zhTetFinset t \ {u_hat}, List.mem_map.mpr ⟨t, ht_neg, rfl⟩, hz_τ⟩
        · right
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩, hz_VS⟩
          exact ⟨zhTetFinset t \ {u_hat}, List.mem_map.mpr ⟨t, ht_pos, rfl⟩, hz_τ⟩
    · rintro ((hz_neg | hz_pos) | hz_Cu)
      · obtain ⟨hz_vneg, _⟩ := Finset.mem_sdiff.mp hz_neg
        obtain ⟨_, ⟨τ, hτ_mem, hz_τ⟩⟩ := Finset.mem_filter.mp hz_vneg
        obtain ⟨t, ht_neg, rfl⟩ := List.mem_map.mp hτ_mem
        have ht_lk : t ∈ lkTets := (hlk_split t).mpr (Or.inl ht_neg)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ z,
          ⟨zhTetFinset t \ {u_hat}, List.mem_map.mpr ⟨t, ht_lk, rfl⟩, hz_τ⟩⟩
      · obtain ⟨hz_vpos, _⟩ := Finset.mem_sdiff.mp hz_pos
        obtain ⟨_, ⟨τ, hτ_mem, hz_τ⟩⟩ := Finset.mem_filter.mp hz_vpos
        obtain ⟨t, ht_pos, rfl⟩ := List.mem_map.mp hτ_mem
        have ht_lk : t ∈ lkTets := (hlk_split t).mpr (Or.inr ht_pos)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ z,
          ⟨zhTetFinset t \ {u_hat}, List.mem_map.mpr ⟨t, ht_lk, rfl⟩, hz_τ⟩⟩
      · obtain ⟨v, hv_tf, rfl⟩ := Finset.mem_image.mp hz_Cu
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv_tf)
        let k : Fin us.length := ⟨i, hi⟩
        obtain ⟨τ, hτ_mem, hτ_sub⟩ := hFanSigma k
        have hz_τ : ι_S (us[i]'hi) ∈ τ :=
          hτ_sub (Finset.mem_insert_self _ _)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨τ, hτ_mem, hz_τ⟩⟩
  have hVerts_eq : (surf2Verts M.n Sigma).card = W_neg.card + W_pos.card + us.length := by
    rw [hVerts_part, Finset.card_union_of_disjoint hDisj_W_Cu,
      Finset.card_union_of_disjoint hDisj_W, hCu_card]
  let E_neg := (surf2Edges M.n sigma_neg).filter (fun e => ¬ (e ⊆ V_S))
  let E_pos := (surf2Edges M.n sigma_pos).filter (fun e => ¬ (e ⊆ V_S))
  have hDisj_E : Disjoint E_neg E_pos := by
    rw [Finset.disjoint_left]
    intro e he_neg he_pos
    obtain ⟨he_sneg, he_not_VS⟩ := Finset.mem_filter.mp he_neg
    obtain ⟨he_spos, _⟩ := Finset.mem_filter.mp he_pos
    obtain ⟨w₀, hw₀_e, hw₀_not_VS⟩ := Finset.not_subset.mp he_not_VS
    obtain ⟨_, _, ⟨τ₁, hτ₁_mem, he_τ₁⟩⟩ := Finset.mem_filter.mp he_sneg
    obtain ⟨_, _, ⟨τ₂, hτ₂_mem, he_τ₂⟩⟩ := Finset.mem_filter.mp he_spos
    obtain ⟨t₁, ht₁_neg, rfl⟩ := List.mem_map.mp hτ₁_mem
    obtain ⟨t₂, ht₂_pos, rfl⟩ := List.mem_map.mp hτ₂_mem
    have hw₀_t1 : w₀ ∈ zhTetFinset t₁ \ V_S :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (he_τ₁ hw₀_e)).1, hw₀_not_VS⟩
    have hw₀_t2 : w₀ ∈ zhTetFinset t₂ \ V_S :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (he_τ₂ hw₀_e)).1, hw₀_not_VS⟩
    exact lt_asymm (((hneg_mem t₁).mp ht₁_neg).2.2 w₀ hw₀_t1)
      (((hpos_mem t₂).mp ht₂_pos).2.2 w₀ hw₀_t2)
  have hDisj_E_EC : Disjoint (E_neg ∪ E_pos) E_C := by
    rw [Finset.disjoint_left]
    intro e he_E he_EC
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he_EC
    have hec_VS : ecFn k ⊆ V_S :=
      Finset.insert_subset_iff.mpr
        ⟨Finset.mem_image_of_mem ι_S (Finset.mem_univ (u0 k)),
         Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem ι_S (Finset.mem_univ (u1 k)))⟩
    rcases Finset.mem_union.mp he_E with he_neg | he_pos
    · exact (Finset.mem_filter.mp he_neg).2 hec_VS
    · exact (Finset.mem_filter.mp he_pos).2 hec_VS
  have hEdges_part : surf2Edges M.n Sigma = (E_neg ∪ E_pos) ∪ E_C := by
    ext e
    simp only [Finset.mem_union]
    constructor
    · intro he
      obtain ⟨_, he_card, ⟨τ, hτ_mem, he_τ⟩⟩ := Finset.mem_filter.mp he
      obtain ⟨t, ht_lk, rfl⟩ := List.mem_map.mp hτ_mem
      obtain ⟨ht_M, hu_t⟩ := (hlk_mem t).mp ht_lk
      by_cases he_VS : e ⊆ V_S
      · right
        have hu_not_e : u_hat ∉ e := fun hu_e =>
          (Finset.mem_sdiff.mp (he_τ hu_e)).2 (Finset.mem_singleton_self _)
        let g : Finset (Fin M.n) := insert u_hat e
        have hg_card : g.card = 3 := by
          dsimp only [g]
          rw [Finset.card_insert_of_notMem hu_not_e, he_card]
        have hg_VS : g ⊆ V_S :=
          Finset.insert_subset_iff.mpr ⟨hu_VS, he_VS⟩
        have hg_tet : g ⊆ zhTetFinset t :=
          Finset.insert_subset_iff.mpr ⟨hu_t, fun x hx => (Finset.mem_sdiff.mp (he_τ hx)).1⟩
        obtain ⟨f, hf_mem, hg_eq⟩ := hTriFull g hg_card hg_VS ⟨t, ht_M, hg_tet⟩
        have hu_img : u_hat ∈ (pbtcTriFinset f).image ι_S := by
          rw [← hg_eq]
          exact Finset.mem_insert_self _ _
        obtain ⟨u', hu'_f, hu'_eq⟩ := Finset.mem_image.mp hu_img
        have hu_f : u ∈ pbtcTriFinset f := hInj hu'_eq ▸ hu'_f
        obtain ⟨k, hk_eq⟩ := hus_exh f hf_mem hu_f
        have hins_eq : insert u_hat e = insert u_hat (ecFn k) := by
          calc insert u_hat e
              = (pbtcTriFinset f).image ι_S := hg_eq
            _ = ({u, u0 k, u1 k} : Finset (Fin S.n)).image ι_S := by rw [hk_eq]
            _ = insert u_hat (ecFn k) := by
                simp only [u_hat, ecFn, Finset.image_insert, Finset.image_singleton]
        have he_eq_ec : e = ecFn k := by
          have herase := congrArg (fun s => s.erase u_hat) hins_eq
          simpa only [Finset.erase_insert hu_not_e, Finset.erase_insert (hu_not_ec k)] using herase
        rw [he_eq_ec]
        exact Finset.mem_image_of_mem ecFn (Finset.mem_univ k)
      · left
        rcases (hlk_split t).mp ht_lk with ht_neg | ht_pos
        · left
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_card, ?_⟩, he_VS⟩
          exact ⟨zhTetFinset t \ {u_hat}, List.mem_map.mpr ⟨t, ht_neg, rfl⟩, he_τ⟩
        · right
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_card, ?_⟩, he_VS⟩
          exact ⟨zhTetFinset t \ {u_hat}, List.mem_map.mpr ⟨t, ht_pos, rfl⟩, he_τ⟩
    · rintro ((he_neg | he_pos) | he_EC)
      · obtain ⟨he_sneg, _⟩ := Finset.mem_filter.mp he_neg
        obtain ⟨_, he_card, ⟨τ, hτ_mem, he_τ⟩⟩ := Finset.mem_filter.mp he_sneg
        obtain ⟨t, ht_neg, rfl⟩ := List.mem_map.mp hτ_mem
        have ht_lk : t ∈ lkTets := (hlk_split t).mpr (Or.inl ht_neg)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_card,
          ⟨zhTetFinset t \ {u_hat}, List.mem_map.mpr ⟨t, ht_lk, rfl⟩, he_τ⟩⟩
      · obtain ⟨he_spos, _⟩ := Finset.mem_filter.mp he_pos
        obtain ⟨_, he_card, ⟨τ, hτ_mem, he_τ⟩⟩ := Finset.mem_filter.mp he_spos
        obtain ⟨t, ht_pos, rfl⟩ := List.mem_map.mp hτ_mem
        have ht_lk : t ∈ lkTets := (hlk_split t).mpr (Or.inr ht_pos)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_card,
          ⟨zhTetFinset t \ {u_hat}, List.mem_map.mpr ⟨t, ht_lk, rfl⟩, he_τ⟩⟩
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he_EC
        have hne_img : ι_S (u0 k) ≠ ι_S (u1 k) := fun h => hu0_ne_u1 k (hInj h)
        have he_card : (ecFn k).card = 2 := Finset.card_pair hne_img
        obtain ⟨τ, hτ_mem, hτ_sub⟩ := hFanSigma k
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_card, ⟨τ, hτ_mem, hτ_sub⟩⟩
  have hEdges_eq : (surf2Edges M.n Sigma).card = E_neg.card + E_pos.card + us.length := by
    rw [hEdges_part, Finset.card_union_of_disjoint hDisj_E_EC,
      Finset.card_union_of_disjoint hDisj_E, hEC_card]
  dsimp only [W_neg, W_pos] at hVerts_eq
  dsimp only [E_neg, E_pos] at hEdges_eq
  omega


theorem cut2ep_hemi_surf_and_eq_cycle_props : ∀ (M : ZHCombMan3) (c₁ : ℝ) (h_ext : Fin M.n → ℝ)
      (S : PBTCCombSurf2) (ι_S : Fin S.n → Fin M.n)
      (us : List (Fin S.n))
      (tChainOf : Fin S.n → Fin S.n → Bool → List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
      (wChainOf : Fin S.n → Fin S.n → Bool → List (Fin M.n))
      (u : Fin S.n) (b' : Bool)
      (tets_side : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n)),
      let V_S := Finset.univ.image ι_S
      let u_hat := ι_S u
      let eqV := us.map ι_S
      let trisH := tets_side.map (fun t => zhTetFinset t \ {u_hat})
      let E_cyc : Finset (Finset (Fin M.n)) :=
        (Finset.univ : Finset (Fin eqV.length)).image (fun k =>
          ({eqV[k.val]'k.isLt,
            eqV[(k.val + 1) % eqV.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
              Finset (Fin M.n)))
      IsFC1CombMan3 M →
      IsPBTCClosedOrientSurf2 S →
      Function.Injective ι_S →
      (∀ f_b : Finset (Fin M.n), M.isBdryFace f_b → u_hat ∉ f_b) →
      (∀ t ∈ M.tets, ¬ (zhTetFinset t ⊆ V_S)) →
      (∀ e : Finset (Fin M.n), e.card = 2 → e ⊆ V_S →
        (∃ t ∈ M.tets, e ⊆ zhTetFinset t) → ∃ f ∈ S.tris, e ⊆ (pbtcTriFinset f).image ι_S) →
      (∀ g : Finset (Fin M.n), g.card = 3 → g ⊆ V_S →
        (∃ t ∈ M.tets, g ⊆ zhTetFinset t) → ∃ f ∈ S.tris, g = (pbtcTriFinset f).image ι_S) →
      (∀ f ∈ S.tris,
        let g := (pbtcTriFinset f).image ι_S
        (∃ t_neg ∈ M.tets, g ⊆ zhTetFinset t_neg ∧ ∀ w ∈ zhTetFinset t_neg \ g, h_ext w < c₁) ∧
        (∃ t_pos ∈ M.tets, g ⊆ zhTetFinset t_pos ∧ ∀ w ∈ zhTetFinset t_pos \ g, c₁ < h_ext w)) →
      (∀ t ∈ M.tets, u_hat ∈ zhTetFinset t →
        (∀ w ∈ zhTetFinset t \ V_S, h_ext w < c₁) ∨ (∀ w ∈ zhTetFinset t \ V_S, c₁ < h_ext w)) →
      (∀ v : Fin S.n, (∃ f ∈ S.tris, pbtcTriHasDirEdge f u v = true) →
        IsCut2EPSphereEdgeLinkChain M c₁ h_ext S ι_S u v b' (tChainOf u v b') (wChainOf u v b')) →
      (3 ≤ us.length ∧
        us.Nodup ∧
        u ∉ us ∧
        (∀ k : Fin us.length,
          let v₀ := us[k.val]'k.isLt
          let v₁ := us[(k.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
          ∃! f : Fin S.n × Fin S.n × Fin S.n, f ∈ S.tris ∧ pbtcTriFinset f = {u, v₀, v₁} ∧
            pbtcTriHasDirEdge f u v₀ = true) ∧
        (∀ f ∈ S.tris, u ∈ pbtcTriFinset f →
          ∃ k : Fin us.length,
            pbtcTriFinset f = {u, us[k.val]'k.isLt,
              us[(k.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))})) →
      tets_side.Nodup →
      (∀ t, t ∈ tets_side ↔
        (t ∈ M.tets ∧ u_hat ∈ zhTetFinset t ∧
          (if b' then ∀ w ∈ zhTetFinset t \ V_S, c₁ < h_ext w
           else ∀ w ∈ zhTetFinset t \ V_S, h_ext w < c₁))) →
      3 ≤ eqV.length ∧
      eqV.Nodup ∧
      trisH.Nodup ∧
      (∀ f ∈ trisH, f.card = 3) ∧
      E_cyc ⊆ surf2Edges M.n trisH ∧
      (∀ e ∈ E_cyc, (trisH.filter (fun f => decide (e ⊆ f))).length = 1) ∧
      (∀ e ∈ surf2Edges M.n trisH, e ∉ E_cyc →
        (trisH.filter (fun f => decide (e ⊆ f))).length = 2) ∧
      (∀ v ∈ surf2Verts M.n trisH,
        let lkEdges := (trisH.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun z => ∃ s ∈ lkEdges, z ∈ s)
        IsSimpleGraphConn lkVerts lkEdges) ∧
      (∀ z ∈ surf2Verts M.n trisH,
        ∃ v_eq ∈ eqV, Relation.ReflTransGen (fun a c => ∃ f ∈ trisH, a ∈ f ∧ c ∈ f) z v_eq) ∧
      (((surf2Verts M.n trisH).card : ℤ) - ((surf2Edges M.n trisH).card : ℤ) +
        (trisH.length : ℤ)) =
      (((surf2Verts M.n trisH \ V_S).card : ℤ) -
        (((surf2Edges M.n trisH).filter (fun e => ¬ (e ⊆ V_S))).card : ℤ) +
        (tets_side.length : ℤ)) :=
by
  intro M c₁ h_ext S ι_S us tChainOf wChainOf u b' tets_side
    V_S u_hat eqV trisH E_cyc
    hFC1 hClosedOri hInj hInt_u hNo4 hEdgeFull hTriFull hTwoSided hPure_u
    hChains hus htets_side_nodup htets_side
  rcases hus with ⟨hus_len, hus_nodup, hu_not_us, hus_fan, hus_exhaust⟩
  have hu_VS : u_hat ∈ V_S := Finset.mem_image_of_mem ι_S (Finset.mem_univ u)
  let sidePred : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → Prop :=
    fun t => if b' then ∀ w ∈ zhTetFinset t \ V_S, c₁ < h_ext w
             else ∀ w ∈ zhTetFinset t \ V_S, h_ext w < c₁

  have hPureTransfer : ∀ {t₀ t : Fin M.n × Fin M.n × Fin M.n × Fin M.n} {w : Fin M.n},
      sidePred t₀ → w ∈ zhTetFinset t₀ \ V_S →
      t ∈ M.tets → u_hat ∈ zhTetFinset t → w ∈ zhTetFinset t \ V_S →
      sidePred t := by
    intro t₀ t w hs₀ hw₀ ht hu_t hw
    rcases hPure_u t ht hu_t with hneg | hpos
    · cases b' with
      | false => exact hneg
      | true =>
        dsimp only [sidePred] at hs₀
        simp only [↓reduceIte] at hs₀
        exact (lt_asymm (hs₀ w hw₀) (hneg w hw)).elim
    · cases b' with
      | false =>
        dsimp only [sidePred] at hs₀
        simp only [Bool.false_eq_true, ↓reduceIte] at hs₀
        exact (lt_asymm (hs₀ w hw₀) (hpos w hw)).elim
      | true => exact hpos

  
  have hd_eq : eqV.length = us.length := by simp only [eqV, List.length_map]
  have hd3 : 3 ≤ eqV.length := by rw [hd_eq]; exact hus_len
  have hd_pos : 0 < eqV.length := by omega
  have hus_pos : 0 < us.length := by omega
  have heqV_nodup : eqV.Nodup := hus_nodup.map hInj
  have hu_not_eqV : u_hat ∉ eqV := by
    intro hmem
    rcases List.mem_map.mp hmem with ⟨x, hx, hxeq⟩
    exact hu_not_us (hInj hxeq ▸ hx)
  have heqV_card : eqV.toFinset.card = eqV.length :=
    List.toFinset_card_of_nodup heqV_nodup

  have hMtets_nodup : M.tets.Nodup := List.Nodup.of_map zhTetFinset hFC1.2.1
  have hTetInj : ∀ t₁ ∈ M.tets, ∀ t₂ ∈ M.tets, zhTetFinset t₁ = zhTetFinset t₂ → t₁ = t₂ :=
    (List.nodup_map_iff_inj_on hMtets_nodup).mp hFC1.2.1

  have htrisH_nodup : trisH.Nodup := by
    refine List.Nodup.map_on (fun t₁ ht₁ t₂ ht₂ h_eq => ?_) htets_side_nodup
    obtain ⟨ht₁_M, hu₁, _⟩ := (htets_side t₁).mp ht₁
    obtain ⟨ht₂_M, hu₂, _⟩ := (htets_side t₂).mp ht₂
    have h_fset : zhTetFinset t₁ = zhTetFinset t₂ := by
      rw [← Finset.insert_erase hu₁, ← Finset.insert_erase hu₂,
          ← Finset.sdiff_singleton_eq_erase, ← Finset.sdiff_singleton_eq_erase, h_eq]
    exact hTetInj t₁ ht₁_M t₂ ht₂_M h_fset

  have htrisH_card3 : ∀ f ∈ trisH, f.card = 3 := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨t, ht, rfl⟩
    obtain ⟨ht_M, hu_t, _⟩ := (htets_side t).mp ht
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hu_t, hFC1.2.2.1 t ht_M]

  have heqV_get : ∀ (i : ℕ) (hi_e : i < eqV.length) (hi_u : i < us.length),
      eqV[i]'hi_e = ι_S (us[i]'hi_u) := by
    intro i hi_e _
    exact List.getElem_map ι_S

  let eCyc : Fin eqV.length → Finset (Fin M.n) := fun k =>
    {eqV[k.val]'k.isLt,
     eqV[(k.val + 1) % eqV.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))}

  have hNextNe : ∀ k : Fin eqV.length, (k.val + 1) % eqV.length ≠ k.val := by
    intro k
    by_cases hk1 : k.val + 1 < eqV.length
    · rw [Nat.mod_eq_of_lt hk1]; omega
    · have hk_eq : k.val + 1 = eqV.length := by have := k.isLt; omega
      rw [hk_eq, Nat.mod_self]; omega

  have heCyc_card : ∀ k : Fin eqV.length, (eCyc k).card = 2 := by
    intro k
    have hne : eqV[k.val]'k.isLt ≠
        eqV[(k.val + 1) % eqV.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) :=
      (List.Nodup.getElem_inj_iff heqV_nodup).not.mpr (hNextNe k).symm
    exact Finset.card_pair hne

  have heqV_mem_VS : ∀ (j : ℕ) (hj : j < eqV.length),
      eqV[j]'hj ∈ V_S ∧ eqV[j]'hj ≠ u_hat := by
    intro j hj
    refine ⟨?_, ?_⟩
    · rw [heqV_get j hj (hd_eq ▸ hj)]
      exact Finset.mem_image_of_mem ι_S (Finset.mem_univ _)
    · intro hEq
      have hmem : eqV[j]'hj ∈ eqV := List.getElem_mem hj
      rw [hEq] at hmem
      exact hu_not_eqV hmem

  have heCyc_sub_VS : ∀ k : Fin eqV.length, eCyc k ⊆ V_S := by
    intro k
    exact Finset.insert_subset_iff.mpr
      ⟨(heqV_mem_VS k.val k.isLt).1,
       Finset.singleton_subset_iff.mpr
         (heqV_mem_VS _ (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))).1⟩

  have hu_not_eCyc : ∀ k : Fin eqV.length, u_hat ∉ eCyc k := by
    intro k hk_in
    rcases Finset.mem_insert.mp hk_in with h1 | h2
    · exact (heqV_mem_VS k.val k.isLt).2 h1.symm
    · exact (heqV_mem_VS _ (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))).2
        (Finset.mem_singleton.mp h2).symm

  have heCyc_inj : Function.Injective eCyc := by
    intro k₁ k₂ h_eq
    have hj₁_lt : (k₁.val + 1) % eqV.length < eqV.length :=
      Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt)
    have hj₂_lt : (k₂.val + 1) % eqV.length < eqV.length :=
      Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt)
    have hmem₁ : eqV[k₁.val]'k₁.isLt ∈ eCyc k₂ := by
      rw [← h_eq]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hmem₁ with h_k1_k2 | h_k1_j2
    · exact Fin.ext ((List.Nodup.getElem_inj_iff heqV_nodup).mp h_k1_k2)
    · have hk1_eq_j2 : k₁.val = (k₂.val + 1) % eqV.length :=
        (List.Nodup.getElem_inj_iff heqV_nodup).mp (Finset.mem_singleton.mp h_k1_j2)
      have hmem₂ : eqV[(k₁.val + 1) % eqV.length]'hj₁_lt ∈ eCyc k₂ := by
        rw [← h_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.mp hmem₂ with h_j1_k2 | h_j1_j2
      · have hj1_eq_k2 : (k₁.val + 1) % eqV.length = k₂.val :=
          (List.Nodup.getElem_inj_iff heqV_nodup).mp h_j1_k2
        by_cases hb1 : k₁.val + 1 < eqV.length
        · rw [Nat.mod_eq_of_lt hb1] at hj1_eq_k2
          by_cases hb2 : k₂.val + 1 < eqV.length
          · rw [Nat.mod_eq_of_lt hb2] at hk1_eq_j2; omega
          · have hk2_end : k₂.val + 1 = eqV.length := by have := k₂.isLt; omega
            rw [hk2_end, Nat.mod_self] at hk1_eq_j2; omega
        · have hk1_end : k₁.val + 1 = eqV.length := by have := k₁.isLt; omega
          rw [hk1_end, Nat.mod_self] at hj1_eq_k2
          by_cases hb2 : k₂.val + 1 < eqV.length
          · rw [Nat.mod_eq_of_lt hb2] at hk1_eq_j2; omega
          · have hk2_end : k₂.val + 1 = eqV.length := by have := k₂.isLt; omega
            exact Fin.ext (by omega)
      · have hj1_eq_j2 : (k₁.val + 1) % eqV.length = (k₂.val + 1) % eqV.length :=
          (List.Nodup.getElem_inj_iff heqV_nodup).mp (Finset.mem_singleton.mp h_j1_j2)
        exact absurd (hj1_eq_j2.trans hk1_eq_j2.symm) (hNextNe k₁)

  have hEcyc_card : E_cyc.card = eqV.length := by
    change (Finset.univ.image eCyc).card = eqV.length
    rw [Finset.card_image_of_injective _ heCyc_inj, Finset.card_fin]

  
  have hFilterLen : ∀ (e : Finset (Fin M.n)), u_hat ∉ e →
      (trisH.filter (fun f => decide (e ⊆ f))).length =
      (tets_side.filter (fun t => decide (insert u_hat e ⊆ zhTetFinset t))).length := by
    intro e hu_not_e
    dsimp only [trisH]
    rw [List.filter_map, List.length_map]
    refine congrArg List.length (List.filter_congr fun t ht => ?_)
    have hu_t : u_hat ∈ zhTetFinset t := ((htets_side t).mp ht).2.1
    dsimp only [Function.comp_apply]
    refine decide_eq_decide.mpr ⟨fun hsub => ?_, fun hsub x hx => ?_⟩
    · exact Finset.insert_subset_iff.mpr ⟨hu_t, hsub.trans Finset.sdiff_subset⟩
    · exact Finset.mem_sdiff.mpr
        ⟨hsub (Finset.mem_insert_of_mem hx),
         fun hxu => hu_not_e (Finset.mem_singleton.mp hxu ▸ hx)⟩

  have hIntFace2 : ∀ (g : Finset (Fin M.n)), g.card = 3 → u_hat ∈ g →
      (∃ t ∈ M.tets, g ⊆ zhTetFinset t) →
      (M.tets.filter (fun t => decide (g ⊆ zhTetFinset t))).length = 2 := by
    intro g hg_card hu_g hex
    rcases hFC1.2.2.2.2.1 g hg_card hex with hlen1 | hlen2
    · exact (hInt_u g ⟨hg_card, hlen1⟩ hu_g).elim
    · exact hlen2

  have hFanImgEq : ∀ (k_u : Fin us.length),
      let k : Fin eqV.length := ⟨k_u.val, hd_eq.symm ▸ k_u.isLt⟩
      ({u, us[k_u.val]'k_u.isLt,
        us[(k_u.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_u.isLt))} :
          Finset (Fin S.n)).image ι_S = insert u_hat (eCyc k) := by
    intro k_u k
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    have h0 : eqV[k.val]'k.isLt = ι_S (us[k_u.val]'k_u.isLt) :=
      heqV_get k.val k.isLt k_u.isLt
    have hmod_eq : (k.val + 1) % eqV.length = (k_u.val + 1) % us.length := by
      dsimp only [k]; rw [hd_eq]
    have h1 : eqV[(k.val + 1) % eqV.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
        ι_S (us[(k_u.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_u.isLt))) := by
      have h_lt_u : (k.val + 1) % eqV.length < us.length :=
        hd_eq ▸ Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
      rw [heqV_get _ (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) h_lt_u]
      exact congrArg ι_S (by simp only [hmod_eq])
    dsimp only [eCyc, u_hat]
    rw [h0, h1]

  have hEcycCore : ∀ k : Fin eqV.length,
      eCyc k ∈ surf2Edges M.n trisH ∧
      (trisH.filter (fun f => decide (eCyc k ⊆ f))).length = 1 := by
    intro k
    let k_u : Fin us.length := ⟨k.val, hd_eq ▸ k.isLt⟩
    obtain ⟨f_k, ⟨hf_k_mem, hf_k_set, _⟩, _⟩ := hus_fan k_u
    let g_k : Finset (Fin M.n) := insert u_hat (eCyc k)
    have hfk_img : (pbtcTriFinset f_k).image ι_S = g_k := by
      rw [hf_k_set]; exact hFanImgEq k_u
    have hgk_card : g_k.card = 3 := by
      dsimp only [g_k]
      rw [Finset.card_insert_of_notMem (hu_not_eCyc k), heCyc_card k]
    have hu_gk : u_hat ∈ g_k := Finset.mem_insert_self _ _
    have hgk_VS : g_k ⊆ V_S := Finset.insert_subset_iff.mpr ⟨hu_VS, heCyc_sub_VS k⟩
    obtain ⟨⟨t_neg, ht_neg_M, hgk_neg, hw_neg⟩, ⟨t_pos, ht_pos_M, hgk_pos, hw_pos⟩⟩ :=
      hTwoSided f_k hf_k_mem
    rw [hfk_img] at hgk_neg hw_neg hgk_pos hw_pos
    have hneg_off : ∀ w ∈ zhTetFinset t_neg \ V_S, h_ext w < c₁ := fun w hw =>
      hw_neg w (Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp hw).1, fun hg => (Finset.mem_sdiff.mp hw).2 (hgk_VS hg)⟩)
    have hpos_off : ∀ w ∈ zhTetFinset t_pos \ V_S, c₁ < h_ext w := fun w hw =>
      hw_pos w (Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp hw).1, fun hg => (Finset.mem_sdiff.mp hw).2 (hgk_VS hg)⟩)
    have hnot_neg_pos : ¬ (∀ w ∈ zhTetFinset t_neg \ V_S, c₁ < h_ext w) := by
      intro hbad
      obtain ⟨w₀, hw₀_t, hw₀_nVS⟩ := Finset.not_subset.mp (hNo4 t_neg ht_neg_M)
      have hw₀ : w₀ ∈ zhTetFinset t_neg \ V_S := Finset.mem_sdiff.mpr ⟨hw₀_t, hw₀_nVS⟩
      exact lt_asymm (hneg_off w₀ hw₀) (hbad w₀ hw₀)
    have hnot_pos_neg : ¬ (∀ w ∈ zhTetFinset t_pos \ V_S, h_ext w < c₁) := by
      intro hbad
      obtain ⟨w₀, hw₀_t, hw₀_nVS⟩ := Finset.not_subset.mp (hNo4 t_pos ht_pos_M)
      have hw₀ : w₀ ∈ zhTetFinset t_pos \ V_S := Finset.mem_sdiff.mpr ⟨hw₀_t, hw₀_nVS⟩
      exact lt_asymm (hpos_off w₀ hw₀) (hbad w₀ hw₀)
    have ht_np_ne : t_neg ≠ t_pos := fun h => hnot_neg_pos (h ▸ hpos_off)
    let P : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → Bool :=
      fun t => decide (g_k ⊆ zhTetFinset t)
    have hM_card2 : ((M.tets.filter P).toFinset).card = 2 := by
      rw [List.toFinset_card_of_nodup (hMtets_nodup.filter P)]
      exact hIntFace2 g_k hgk_card hu_gk ⟨t_neg, ht_neg_M, hgk_neg⟩
    have hM_set : (M.tets.filter P).toFinset = {t_neg, t_pos} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro t ht
        rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        rcases Finset.mem_insert.mp ht with rfl | ht_s
        · exact ⟨ht_neg_M, hgk_neg⟩
        · rw [Finset.mem_singleton.mp ht_s]
          exact ⟨ht_pos_M, hgk_pos⟩
      · rw [hM_card2, Finset.card_pair ht_np_ne]
    let t_side := if b' then t_pos else t_neg
    have htside_in : t_side ∈ tets_side ∧ g_k ⊆ zhTetFinset t_side := by
      cases b' with
      | false =>
        dsimp only [t_side]
        exact ⟨(htets_side t_neg).mpr ⟨ht_neg_M, hgk_neg hu_gk, hneg_off⟩, hgk_neg⟩
      | true =>
        dsimp only [t_side]
        exact ⟨(htets_side t_pos).mpr ⟨ht_pos_M, hgk_pos hu_gk, hpos_off⟩, hgk_pos⟩
    have hSide_set : (tets_side.filter P).toFinset = {t_side} := by
      ext t
      rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_singleton]
      constructor
      · rintro ⟨ht_in, hgk_t⟩
        obtain ⟨ht_M, _, hside_t⟩ := (htets_side t).mp ht_in
        have ht_in_Mset : t ∈ ({t_neg, t_pos} : Finset _) := by
          rw [← hM_set, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
          exact ⟨ht_M, hgk_t⟩
        rcases Finset.mem_insert.mp ht_in_Mset with rfl | ht_p
        · cases b' with
          | false => rfl
          | true => exact (hnot_neg_pos hside_t).elim
        · rw [Finset.mem_singleton.mp ht_p] at hside_t ⊢
          cases b' with
          | false => exact (hnot_pos_neg hside_t).elim
          | true => rfl
      · rintro rfl
        exact htside_in
    refine ⟨?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, heCyc_card k,
        zhTetFinset t_side \ {u_hat}, List.mem_map_of_mem htside_in.1, ?_⟩
      intro x hx
      exact Finset.mem_sdiff.mpr
        ⟨htside_in.2 (Finset.mem_insert_of_mem hx),
         fun hxu => hu_not_eCyc k (Finset.mem_singleton.mp hxu ▸ hx)⟩
    · rw [hFilterLen (eCyc k) (hu_not_eCyc k),
          ← List.toFinset_card_of_nodup (htets_side_nodup.filter P),
          hSide_set, Finset.card_singleton]

  have hEcyc_sub : E_cyc ⊆ surf2Edges M.n trisH := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
    exact (hEcycCore k).1

  have hEcyc_mult1 : ∀ e ∈ E_cyc, (trisH.filter (fun f => decide (e ⊆ f))).length = 1 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
    exact (hEcycCore k).2

  
  have heqV_sub_verts : eqV.toFinset ⊆ surf2Verts M.n trisH := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hz)
    let k : Fin eqV.length := ⟨i, hi⟩
    obtain ⟨_, _, f, hf, he_sub⟩ := Finset.mem_filter.mp (hEcycCore k).1
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, f, hf, he_sub (Finset.mem_insert_self _ _)⟩

  have hVertOnVS : ∀ z ∈ surf2Verts M.n trisH, z ∈ V_S ↔ z ∈ eqV.toFinset := by
    intro z hz
    constructor
    · intro hz_VS
      obtain ⟨_, f₀, hf₀, hz_f0⟩ := Finset.mem_filter.mp hz
      rcases List.mem_map.mp hf₀ with ⟨t₀, ht₀, rfl⟩
      obtain ⟨ht₀_M, hu_t0, _⟩ := (htets_side t₀).mp ht₀
      obtain ⟨hz_t0, hz_not_u⟩ := Finset.mem_sdiff.mp hz_f0
      have hz_ne_u : z ≠ u_hat := fun h => hz_not_u (Finset.mem_singleton.mpr h)
      let e : Finset (Fin M.n) := {u_hat, z}
      have he_card : e.card = 2 := Finset.card_pair hz_ne_u.symm
      have he_VS : e ⊆ V_S :=
        Finset.insert_subset_iff.mpr ⟨hu_VS, Finset.singleton_subset_iff.mpr hz_VS⟩
      have he_t0 : e ⊆ zhTetFinset t₀ :=
        Finset.insert_subset_iff.mpr ⟨hu_t0, Finset.singleton_subset_iff.mpr hz_t0⟩
      obtain ⟨f, hf_mem, he_f⟩ := hEdgeFull e he_card he_VS ⟨t₀, ht₀_M, he_t0⟩
      obtain ⟨u', hu'_f, hu'_eq⟩ :=
        Finset.mem_image.mp (he_f (Finset.mem_insert_self _ _))
      have hu_f : u ∈ pbtcTriFinset f := hInj hu'_eq ▸ hu'_f
      obtain ⟨v', hv'_f, hv'_eq⟩ :=
        Finset.mem_image.mp (he_f (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have hv'_ne_u : v' ≠ u := fun h => hz_ne_u (hv'_eq.symm.trans (congrArg ι_S h))
      obtain ⟨k_u, hk_eq⟩ := hus_exhaust f hf_mem hu_f
      rw [hk_eq] at hv'_f
      have hv'_us : v' ∈ us := by
        rcases Finset.mem_insert.mp hv'_f with rfl | hrest
        · exact absurd rfl hv'_ne_u
        · rcases Finset.mem_insert.mp hrest with rfl | hsing
          · exact List.getElem_mem k_u.isLt
          · rw [Finset.mem_singleton.mp hsing]
            exact List.getElem_mem (Nat.mod_lt _ (Nat.zero_lt_of_lt k_u.isLt))
      exact List.mem_toFinset.mpr (hv'_eq ▸ List.mem_map_of_mem hv'_us)
    · intro hz_eqV
      rcases List.mem_map.mp (List.mem_toFinset.mp hz_eqV) with ⟨x, _, rfl⟩
      exact Finset.mem_image_of_mem ι_S (Finset.mem_univ x)

  have hEdgeOnVS : ∀ e ∈ surf2Edges M.n trisH, e ⊆ V_S ↔ e ∈ E_cyc := by
    intro e he
    constructor
    · intro he_VS
      obtain ⟨_, he_card, f₀, hf₀, he_f0⟩ := Finset.mem_filter.mp he
      rcases List.mem_map.mp hf₀ with ⟨t₀, ht₀, rfl⟩
      obtain ⟨ht₀_M, hu_t0, _⟩ := (htets_side t₀).mp ht₀
      have hu_not_e : u_hat ∉ e := fun hu_e =>
        (Finset.mem_sdiff.mp (he_f0 hu_e)).2 (Finset.mem_singleton_self _)
      have he_t0 : e ⊆ zhTetFinset t₀ := he_f0.trans Finset.sdiff_subset
      let g : Finset (Fin M.n) := insert u_hat e
      have hg_card : g.card = 3 := by
        dsimp only [g]; rw [Finset.card_insert_of_notMem hu_not_e, he_card]
      have hg_VS : g ⊆ V_S := Finset.insert_subset_iff.mpr ⟨hu_VS, he_VS⟩
      have hg_t0 : g ⊆ zhTetFinset t₀ := Finset.insert_subset_iff.mpr ⟨hu_t0, he_t0⟩
      obtain ⟨f, hf_mem, hg_eq⟩ := hTriFull g hg_card hg_VS ⟨t₀, ht₀_M, hg_t0⟩
      have hu_img : u_hat ∈ (pbtcTriFinset f).image ι_S := by
        rw [← hg_eq]; exact Finset.mem_insert_self _ _
      obtain ⟨u', hu'_f, hu'_eq⟩ := Finset.mem_image.mp hu_img
      have hu_f : u ∈ pbtcTriFinset f := hInj hu'_eq ▸ hu'_f
      obtain ⟨k_u, hk_eq⟩ := hus_exhaust f hf_mem hu_f
      let k : Fin eqV.length := ⟨k_u.val, hd_eq.symm ▸ k_u.isLt⟩
      have hg_ecyc : g = insert u_hat (eCyc k) := by
        rw [hg_eq, hk_eq]; exact hFanImgEq k_u
      have he_eq : e = eCyc k := by
        have h_er := congrArg (fun s => Finset.erase s u_hat) hg_ecyc
        dsimp only [g] at h_er
        rwa [Finset.erase_insert hu_not_e, Finset.erase_insert (hu_not_eCyc k)] at h_er
      rw [he_eq]
      exact Finset.mem_image_of_mem eCyc (Finset.mem_univ k)
    · intro he_cyc
      rcases Finset.mem_image.mp he_cyc with ⟨k, _, rfl⟩
      exact heCyc_sub_VS k

  have hOff_mult2 : ∀ e ∈ surf2Edges M.n trisH, e ∉ E_cyc →
      (trisH.filter (fun f => decide (e ⊆ f))).length = 2 := by
    intro e he he_not
    have hnot_VS : ¬ (e ⊆ V_S) := fun hsub => he_not ((hEdgeOnVS e he).mp hsub)
    obtain ⟨w₀, hw₀_e, hw₀_nVS⟩ := Finset.not_subset.mp hnot_VS
    obtain ⟨_, he_card, f₀, hf₀, he_f0⟩ := Finset.mem_filter.mp he
    rcases List.mem_map.mp hf₀ with ⟨t₀, ht₀, rfl⟩
    obtain ⟨ht₀_M, hu_t0, hside₀⟩ := (htets_side t₀).mp ht₀
    have hu_not_e : u_hat ∉ e := fun hu_e =>
      (Finset.mem_sdiff.mp (he_f0 hu_e)).2 (Finset.mem_singleton_self _)
    have he_t0 : e ⊆ zhTetFinset t₀ := he_f0.trans Finset.sdiff_subset
    have hw₀_t0 : w₀ ∈ zhTetFinset t₀ \ V_S :=
      Finset.mem_sdiff.mpr ⟨he_t0 hw₀_e, hw₀_nVS⟩
    let g : Finset (Fin M.n) := insert u_hat e
    have hg_card : g.card = 3 := by
      dsimp only [g]; rw [Finset.card_insert_of_notMem hu_not_e, he_card]
    have hu_g : u_hat ∈ g := Finset.mem_insert_self _ _
    have hg_t0 : g ⊆ zhTetFinset t₀ := Finset.insert_subset_iff.mpr ⟨hu_t0, he_t0⟩
    let P : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → Bool :=
      fun t => decide (g ⊆ zhTetFinset t)
    have hSetEq : (tets_side.filter P).toFinset = (M.tets.filter P).toFinset := by
      ext t
      rw [List.mem_toFinset, List.mem_toFinset, List.mem_filter, List.mem_filter,
          decide_eq_true_eq]
      constructor
      · rintro ⟨ht_in, hg_t⟩
        exact ⟨((htets_side t).mp ht_in).1, hg_t⟩
      · rintro ⟨ht_M, hg_t⟩
        have hu_t : u_hat ∈ zhTetFinset t := hg_t hu_g
        have hw₀_t : w₀ ∈ zhTetFinset t \ V_S :=
          Finset.mem_sdiff.mpr ⟨hg_t (Finset.mem_insert_of_mem hw₀_e), hw₀_nVS⟩
        exact ⟨(htets_side t).mpr ⟨ht_M, hu_t, hPureTransfer hside₀ hw₀_t0 ht_M hu_t hw₀_t⟩,
               hg_t⟩
    rw [hFilterLen e hu_not_e,
        ← List.toFinset_card_of_nodup (htets_side_nodup.filter P),
        hSetEq,
        List.toFinset_card_of_nodup (hMtets_nodup.filter P)]
    exact hIntFace2 g hg_card hu_g ⟨t₀, ht₀_M, hg_t0⟩

  have hEulerEq :
      (((surf2Verts M.n trisH).card : ℤ) - ((surf2Edges M.n trisH).card : ℤ) +
        (trisH.length : ℤ)) =
      (((surf2Verts M.n trisH \ V_S).card : ℤ) -
        (((surf2Edges M.n trisH).filter (fun e => ¬ (e ⊆ V_S))).card : ℤ) +
        (tets_side.length : ℤ)) := by
    have hVertSdiff : surf2Verts M.n trisH \ V_S = surf2Verts M.n trisH \ eqV.toFinset := by
      ext z
      simp only [Finset.mem_sdiff]
      exact and_congr_right fun hz => not_congr (hVertOnVS z hz)
    have hCardV : (surf2Verts M.n trisH).card =
        (surf2Verts M.n trisH \ V_S).card + eqV.length := by
      rw [hVertSdiff, ← heqV_card, ← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
          Finset.sdiff_union_of_subset heqV_sub_verts]
    have hEdgeFlt : (surf2Edges M.n trisH).filter (fun e => ¬ (e ⊆ V_S)) =
        surf2Edges M.n trisH \ E_cyc := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      exact and_congr_right fun he => not_congr (hEdgeOnVS e he)
    have hCardE : (surf2Edges M.n trisH).card =
        ((surf2Edges M.n trisH).filter (fun e => ¬ (e ⊆ V_S))).card + eqV.length := by
      rw [hEdgeFlt, ← hEcyc_card, ← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
          Finset.sdiff_union_of_subset hEcyc_sub]
    have hLenF : trisH.length = tets_side.length := by simp only [trisH, List.length_map]
    rw [hCardV, hCardE, hLenF]
    omega

  
  let lkTris := (M.tets.filter (fun t => decide (u_hat ∈ zhTetFinset t))).map
    (fun t => zhTetFinset t \ {u_hat})
  obtain ⟨hClosedAmb, hLkConn, _⟩ := (hFC1.2.2.2.2.2.2 u_hat).1 hInt_u

  
  have hLkVertConn : ∀ v ∈ surf2Verts M.n trisH,
      let lkEdges := (trisH.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun z => ∃ s ∈ lkEdges, z ∈ s)
      IsSimpleGraphConn lkVerts lkEdges := by
    intro v hv lkEdges lkVerts
    by_cases hv_VS : v ∈ V_S
    · 
      have hv_eqV : v ∈ eqV := List.mem_toFinset.mp ((hVertOnVS v hv).mp hv_VS)
      have hv_ne_u : v ≠ u_hat := fun h => hu_not_eqV (h ▸ hv_eqV)
      obtain ⟨idx, hidx_e, hidx_eq⟩ := List.mem_iff_getElem.mp hv_eqV
      have hidx_u : idx < us.length := hd_eq ▸ hidx_e
      let k_u : Fin us.length := ⟨idx, hidx_u⟩
      let v₀ : Fin S.n := us[idx]'hidx_u
      have hv_iota : v = ι_S v₀ := by
        rw [← hidx_eq, heqV_get idx hidx_e hidx_u]
      let k_prev : Fin us.length := ⟨(idx + us.length - 1) % us.length, Nat.mod_lt _ hus_pos⟩
      let k_next : Fin us.length := ⟨(idx + 1) % us.length, Nat.mod_lt _ hus_pos⟩
      have h_kp_succ : (k_prev.val + 1) % us.length = idx := by
        dsimp only [k_prev]
        by_cases h0 : idx = 0
        · subst h0
          rw [Nat.mod_eq_of_lt (show 0 + us.length - 1 < us.length by omega),
              show 0 + us.length - 1 + 1 = us.length by omega, Nat.mod_self]
        · rw [show idx + us.length - 1 = (idx - 1) + us.length by omega,
              Nat.add_mod_right,
              Nat.mod_eq_of_lt (show idx - 1 < us.length by omega),
              show idx - 1 + 1 = idx by omega,
              Nat.mod_eq_of_lt hidx_u]
      have hkn_ne : k_next.val ≠ idx := by
        dsimp only [k_next]
        by_cases h1 : idx + 1 < us.length
        · rw [Nat.mod_eq_of_lt h1]; omega
        · rw [show idx + 1 = us.length by omega, Nat.mod_self]; omega
      have hkp_ne : k_prev.val ≠ idx := fun h_eq =>
        hkn_ne (by dsimp only [k_next]; rw [← h_eq, h_kp_succ]; exact h_eq.symm)
      let v_prev : Fin S.n := us[k_prev.val]'k_prev.isLt
      let v_next : Fin S.n := us[k_next.val]'k_next.isLt
      let z_prev : Fin M.n := ι_S v_prev
      let z_next : Fin M.n := ι_S v_next
      have hzp_ne_u : z_prev ≠ u_hat := fun h =>
        hu_not_us (hInj h ▸ List.getElem_mem k_prev.isLt)
      have hzn_ne_u : z_next ≠ u_hat := fun h =>
        hu_not_us (hInj h ▸ List.getElem_mem k_next.isLt)
      have hzp_ne_v : z_prev ≠ v := by
        rw [hv_iota]
        intro h
        exact hkp_ne ((List.Nodup.getElem_inj_iff hus_nodup).mp (hInj h))
      have hzn_ne_v : z_next ≠ v := by
        rw [hv_iota]
        intro h
        exact hkn_ne ((List.Nodup.getElem_inj_iff hus_nodup).mp (hInj h))

      obtain ⟨f_k, ⟨hf_k_mem, hf_k_set, hf_k_dir⟩, _⟩ := hus_fan k_u
      obtain ⟨f_kp, ⟨hf_kp_mem, hf_kp_set, hf_kp_dir⟩, _⟩ := hus_fan k_prev
      have hf_kp_set' : pbtcTriFinset f_kp = {u, v_prev, v₀} := by
        rw [hf_kp_set]
        have h_v0_eq : us[(k_prev.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_prev.isLt)) = v₀ := by
          dsimp only [v₀]
          simp only [h_kp_succ]
        rw [h_v0_eq]
      have hf_kp_rev : pbtcTriHasDirEdge f_kp v₀ u = true := by
        rcases f_kp with ⟨a, c, e⟩
        have hcard3 : ({a, c, e} : Finset (Fin S.n)).card = 3 :=
          hClosedOri.2.2.1 (a, c, e) hf_kp_mem
        have hac : a ≠ c := by
          rintro rfl
          have hle : ({a, a, e} : Finset (Fin S.n)).card ≤ 2 := by
            simpa using Finset.card_insert_le a ({e} : Finset (Fin S.n))
          omega
        have hce : c ≠ e := by
          rintro rfl
          have hle : ({a, c, c} : Finset (Fin S.n)).card ≤ 2 := by
            simpa using Finset.card_insert_le a ({c} : Finset (Fin S.n))
          omega
        have hea : e ≠ a := by
          rintro rfl
          have h_eq : ({e, c, e} : Finset (Fin S.n)) = {c, e} := by
            ext q; simp [or_comm]
          have hle : ({e, c, e} : Finset (Fin S.n)).card ≤ 2 := by
            rw [h_eq]; exact le_trans (Finset.card_insert_le c {e}) (by simp)
          omega
        change pbtcTriFinset (a, c, e) = {u, v_prev, v₀} at hf_kp_set'
        dsimp only [pbtcTriFinset] at hf_kp_set'
        rcases of_decide_eq_true hf_kp_dir with ⟨hu_a, hvp_c⟩ | ⟨hu_c, hvp_e⟩ | ⟨hu_e, hvp_a⟩
        · have he_mem : e ∈ ({u, v_prev, v₀} : Finset (Fin S.n)) := by
            rw [← hf_kp_set']; simp
          rcases Finset.mem_insert.mp he_mem with he_u | he_rest
          · exact absurd (he_u.trans hu_a) hea
          · rcases Finset.mem_insert.mp he_rest with he_vp | he_s
            · exact absurd (he_vp.trans hvp_c) hce.symm
            · exact decide_eq_true (Or.inr (Or.inr ⟨(Finset.mem_singleton.mp he_s).symm, hu_a⟩))
        · have ha_mem : a ∈ ({u, v_prev, v₀} : Finset (Fin S.n)) := by
            rw [← hf_kp_set']; simp
          rcases Finset.mem_insert.mp ha_mem with ha_u | ha_rest
          · exact absurd (ha_u.trans hu_c) hac
          · rcases Finset.mem_insert.mp ha_rest with ha_vp | ha_s
            · exact absurd (ha_vp.trans hvp_e) hea.symm
            · exact decide_eq_true (Or.inl ⟨(Finset.mem_singleton.mp ha_s).symm, hu_c⟩)
        · have hc_mem : c ∈ ({u, v_prev, v₀} : Finset (Fin S.n)) := by
            rw [← hf_kp_set']; simp
          rcases Finset.mem_insert.mp hc_mem with hc_u | hc_rest
          · exact absurd (hc_u.trans hu_e) hce
          · rcases Finset.mem_insert.mp hc_rest with hc_vp | hc_s
            · exact absurd (hc_vp.trans hvp_a) hac.symm
            · exact decide_eq_true (Or.inr (Or.inl ⟨(Finset.mem_singleton.mp hc_s).symm, hu_e⟩))

      let tc := tChainOf u v₀ b'
      let wc := wChainOf u v₀ b'
      let m := wc.length
      have hCh := hChains v₀ ⟨f_k, hf_k_mem, hf_k_dir⟩
      have hm1 : 1 ≤ m := hCh.1
      have hm_pos : 0 < m := by omega
      have htc_len : tc.length = m + 1 := hCh.2.1
      have hw_off : ∀ w ∈ wc, w ∉ V_S := hCh.2.2.2.2.1
      have htc_mem := hCh.2.2.2.2.2.1
      have htc_complete := hCh.2.2.2.2.2.2.1
      have htc_first := hCh.2.2.2.2.2.2.2.1
      have htc_mid := hCh.2.2.2.2.2.2.2.2.1
      have htc_last := hCh.2.2.2.2.2.2.2.2.2

      have hTetInTc : ∀ t, (t ∈ tets_side ∧ v ∈ zhTetFinset t \ {u_hat}) ↔ t ∈ tc := by
        intro t
        constructor
        · rintro ⟨ht_in, hv_sdiff⟩
          obtain ⟨ht_M, hu_t, hside_t⟩ := (htets_side t).mp ht_in
          have huv_sub : ({u_hat, ι_S v₀} : Finset (Fin M.n)) ⊆ zhTetFinset t := by
            rw [← hv_iota]
            exact Finset.insert_subset_iff.mpr
              ⟨hu_t, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hv_sdiff).1⟩
          exact htc_complete t ht_M huv_sub hside_t
        · intro ht_tc
          obtain ⟨ht_M, huv_sub, hside_t⟩ := htc_mem t ht_tc
          have hu_t : u_hat ∈ zhTetFinset t := huv_sub (Finset.mem_insert_self _ _)
          have hv_t : v ∈ zhTetFinset t := by
            rw [hv_iota]
            exact huv_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          exact ⟨(htets_side t).mpr ⟨ht_M, hu_t, hside_t⟩,
                 Finset.mem_sdiff.mpr ⟨hv_t, fun h => hv_ne_u (Finset.mem_singleton.mp h)⟩⟩

      have hFourSdiff : ∀ {T : Finset (Fin M.n)} {a c : Fin M.n},
          T = {u_hat, v, a, c} →
          a ≠ u_hat → a ≠ v → c ≠ u_hat → c ≠ v →
          (T \ {u_hat}) \ {v} = {a, c} := by
        intro T a c hT hau hav hcu hcv
        ext x
        rw [hT]
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨rfl | rfl | rfl | rfl, hnu⟩, hnv⟩
          · exact absurd rfl hnu
          · exact absurd rfl hnv
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨⟨Or.inr (Or.inr (Or.inl rfl)), hau⟩, hav⟩
          · exact ⟨⟨Or.inr (Or.inr (Or.inr rfl)), hcu⟩, hcv⟩

      have hwc_ne_uv : ∀ (j : ℕ) (hj : j < m), wc[j]'hj ≠ u_hat ∧ wc[j]'hj ≠ v := by
        intro j hj
        have h_nVS : wc[j]'hj ∉ V_S := hw_off _ (List.getElem_mem hj)
        exact ⟨fun h => h_nVS (h ▸ hu_VS), fun h => h_nVS (h ▸ hv_VS)⟩

      let W : ℕ → Fin M.n := fun r =>
        if r = 0 then z_prev
        else if hr : r - 1 < m then wc[r - 1]'hr
        else z_next

      have hTcEdgeAt : ∀ (r : ℕ) (hr_le : r ≤ m) (hr_t : r < tc.length),
          (zhTetFinset (tc[r]'hr_t) \ {u_hat}) \ {v} = {W r, W (r + 1)} := by
        intro r hr_le hr_t
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · obtain ⟨f_prev, hf_prev_mem, hf_prev_dir, htet0⟩ := htc_first hm_pos hr_t
          have hf_prev_eq : f_prev = f_kp := by
            by_contra hne
            exact hClosedOri.2.2.2.2.2.1 f_prev hf_prev_mem f_kp hf_kp_mem hne v₀ u
              ⟨hf_prev_dir, hf_kp_rev⟩
          have hT0 : zhTetFinset (tc[0]'hr_t) = {u_hat, v, z_prev, wc[0]'hm_pos} := by
            dsimp only [tc, wc] at htet0 ⊢
            rw [htet0, hf_prev_eq, hf_kp_set',
                Finset.image_insert, Finset.image_insert, Finset.image_singleton]
            dsimp only [u_hat, z_prev]
            rw [← hv_iota]
            ext x
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            tauto
          have hW0 : W 0 = z_prev := rfl
          have hW1 : W 1 = wc[0]'hm_pos := by
            dsimp only [W]; simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, hm_pos, ↓reduceDIte]
          rw [hW0, hW1]
          exact hFourSdiff hT0 hzp_ne_u hzp_ne_v (hwc_ne_uv 0 hm_pos).1 (hwc_ne_uv 0 hm_pos).2
        · rcases lt_or_eq_of_le hr_le with hr_lt_m | rfl
          · let j := r - 1
            have hj_succ : j + 1 = r := Nat.sub_add_cancel hr_pos
            have hj1_lt : j + 1 < m := hj_succ.symm ▸ hr_lt_m
            have htj1 : j + 1 < tc.length := hj_succ.symm ▸ hr_t
            have hTmid : zhTetFinset (tc[r]'hr_t) =
                {u_hat, v, wc[j]'(Nat.lt_of_succ_lt hj1_lt), wc[j + 1]'hj1_lt} := by
              have hmid := htc_mid j hj1_lt htj1
              have htc_idx : tc[r]'hr_t = tc[j + 1]'htj1 := by simp only [hj_succ]
              rw [htc_idx]
              dsimp only [tc, wc] at hmid ⊢
              rw [hmid, ← hv_iota]
            have hWr : W r = wc[j]'(Nat.lt_of_succ_lt hj1_lt) := by
              have hr_ne0 : r ≠ 0 := Nat.pos_iff_ne_zero.mp hr_pos
              have hr_sub : r - 1 < m := Nat.lt_of_succ_lt hj1_lt
              dsimp only [W, j]
              simp only [hr_ne0, ↓reduceIte, hr_sub, ↓reduceDIte]
            have hWr1 : W (r + 1) = wc[j + 1]'hj1_lt := by
              have hr1_ne0 : r + 1 ≠ 0 := Nat.succ_ne_zero r
              dsimp only [W]
              simp only [hr1_ne0, ↓reduceIte, Nat.add_sub_cancel, hr_lt_m, ↓reduceDIte]
              simp only [hj_succ]
            rw [hWr, hWr1]
            exact hFourSdiff hTmid
              (hwc_ne_uv j (Nat.lt_of_succ_lt hj1_lt)).1
              (hwc_ne_uv j (Nat.lt_of_succ_lt hj1_lt)).2
              (hwc_ne_uv (j + 1) hj1_lt).1
              (hwc_ne_uv (j + 1) hj1_lt).2
          · obtain ⟨f_next, hf_next_mem, hf_next_dir, htetL⟩ := htc_last hm_pos hr_t
            have hf_next_eq : f_next = f_k := by
              by_contra hne
              exact hClosedOri.2.2.2.2.2.1 f_next hf_next_mem f_k hf_k_mem hne u v₀
                ⟨hf_next_dir, hf_k_dir⟩
            have hm_sub : m - 1 < m := Nat.sub_lt hm_pos Nat.zero_lt_one
            have hTlast : zhTetFinset (tc[m]'hr_t) = {u_hat, v, wc[m - 1]'hm_sub, z_next} := by
              dsimp only [tc, wc, m] at htetL ⊢
              rw [htetL, hf_next_eq, hf_k_set,
                  Finset.image_insert, Finset.image_insert, Finset.image_singleton]
              dsimp only [u_hat, z_next, v_next, v₀] at hv_iota ⊢
              rw [← hv_iota]
              ext x
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
              tauto
            have hWm : W m = wc[m - 1]'hm_sub := by
              have hm_ne0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm_pos
              dsimp only [W]
              simp only [hm_ne0, ↓reduceIte, hm_sub, ↓reduceDIte]
            have hWm1 : W (m + 1) = z_next := by
              have hm1_ne0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
              have hm_not_lt : ¬ (m < m) := lt_irrefl m
              dsimp only [W]
              simp only [hm1_ne0, ↓reduceIte, Nat.add_sub_cancel, hm_not_lt, ↓reduceDIte]
            rw [hWm, hWm1]
            exact hFourSdiff hTlast
              (hwc_ne_uv (m - 1) hm_sub).1 (hwc_ne_uv (m - 1) hm_sub).2
              hzn_ne_u hzn_ne_v

      have hLkEdgesW : ∀ s, s ∈ lkEdges ↔ ∃ r ≤ m, s = {W r, W (r + 1)} := by
        intro s
        simp only [lkEdges, trisH, List.mem_map, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨_, ⟨⟨t, ht_in, rfl⟩, hv_f⟩, rfl⟩
          have ht_tc : t ∈ tc := (hTetInTc t).mp ⟨ht_in, hv_f⟩
          obtain ⟨r, hr_t, rfl⟩ := List.mem_iff_getElem.mp ht_tc
          have hr_le : r ≤ m := by omega
          exact ⟨r, hr_le, hTcEdgeAt r hr_le hr_t⟩
        · rintro ⟨r, hr_le, rfl⟩
          have hr_t : r < tc.length := by omega
          obtain ⟨ht_in, hv_f⟩ := (hTetInTc (tc[r]'hr_t)).mpr (List.getElem_mem hr_t)
          exact ⟨zhTetFinset (tc[r]'hr_t) \ {u_hat},
                 ⟨⟨tc[r]'hr_t, ht_in, rfl⟩, hv_f⟩,
                 hTcEdgeAt r hr_le hr_t⟩

      let R_lkv : Fin M.n → Fin M.n → Prop := fun a c => ∃ s ∈ lkEdges, a ∈ s ∧ c ∈ s
      have hSymm_lkv : ∀ {x y},
          Relation.ReflTransGen R_lkv x y → Relation.ReflTransGen R_lkv y x := by
        intro x y hxy
        induction hxy with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          rcases hstep with ⟨s, hs, ha, hc⟩
          exact Relation.ReflTransGen.head ⟨s, hs, hc, ha⟩ ih
      have hReachW : ∀ r ≤ m + 1, Relation.ReflTransGen R_lkv (W 0) (W r) := by
        intro r
        induction r with
        | zero => intro _; exact Relation.ReflTransGen.refl
        | succ r ih =>
          intro hr1
          have hr_le : r ≤ m := Nat.le_of_succ_le_succ hr1
          have hs_mem : ({W r, W (r + 1)} : Finset (Fin M.n)) ∈ lkEdges :=
            (hLkEdgesW _).mpr ⟨r, hr_le, rfl⟩
          exact Relation.ReflTransGen.tail (ih (Nat.le_of_succ_le hr1))
            ⟨{W r, W (r + 1)}, hs_mem, Finset.mem_insert_self _ _,
             Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      have hToW0 : ∀ z ∈ lkVerts, Relation.ReflTransGen R_lkv (W 0) z := by
        intro z hz
        obtain ⟨_, s, hs, hz_s⟩ := Finset.mem_filter.mp hz
        obtain ⟨r, hr_le, rfl⟩ := (hLkEdgesW s).mp hs
        rcases Finset.mem_insert.mp hz_s with rfl | hz_r1
        · exact hReachW r (Nat.le_succ_of_le hr_le)
        · rw [Finset.mem_singleton.mp hz_r1]
          exact hReachW (r + 1) (Nat.succ_le_succ hr_le)
      have hs0_mem : ({W 0, W 1} : Finset (Fin M.n)) ∈ lkEdges :=
        (hLkEdgesW _).mpr ⟨0, Nat.zero_le m, rfl⟩
      have hW0_in : W 0 ∈ lkVerts :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, {W 0, W 1}, hs0_mem, Finset.mem_insert_self _ _⟩
      exact ⟨⟨W 0, hW0_in⟩, fun x hx y hy =>
        Relation.ReflTransGen.trans (hSymm_lkv (hToW0 x hx)) (hToW0 y hy)⟩
    · 
      obtain ⟨_, f₀, hf₀, hv_f0⟩ := Finset.mem_filter.mp hv
      rcases List.mem_map.mp hf₀ with ⟨t₀, ht₀, rfl⟩
      obtain ⟨ht₀_M, hu_t0, hside₀⟩ := (htets_side t₀).mp ht₀
      have hv_off0 : v ∈ zhTetFinset t₀ \ V_S :=
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv_f0).1, hv_VS⟩
      have hv_Amb : v ∈ surf2Verts M.n lkTris := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, zhTetFinset t₀ \ {u_hat}, ?_, hv_f0⟩
        exact List.mem_map.mpr ⟨t₀, List.mem_filter.mpr ⟨ht₀_M, decide_eq_true hu_t0⟩, rfl⟩
      let lkEdges_Amb := (lkTris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts_Amb := Finset.univ.filter (fun z => ∃ s ∈ lkEdges_Amb, z ∈ s)
      have hEdgesIff : ∀ s, s ∈ lkEdges ↔ s ∈ lkEdges_Amb := by
        intro s
        simp only [lkEdges, lkEdges_Amb, trisH, lkTris,
          List.mem_map, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨_, ⟨⟨t, ht_in, rfl⟩, hv_f⟩, rfl⟩
          obtain ⟨ht_M, hu_t, _⟩ := (htets_side t).mp ht_in
          exact ⟨zhTetFinset t \ {u_hat}, ⟨⟨t, ⟨ht_M, hu_t⟩, rfl⟩, hv_f⟩, rfl⟩
        · rintro ⟨_, ⟨⟨t, ⟨ht_M, hu_t⟩, rfl⟩, hv_f⟩, rfl⟩
          have hv_off : v ∈ zhTetFinset t \ V_S :=
            Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv_f).1, hv_VS⟩
          have ht_in : t ∈ tets_side :=
            (htets_side t).mpr ⟨ht_M, hu_t, hPureTransfer hside₀ hv_off0 ht_M hu_t hv_off⟩
          exact ⟨zhTetFinset t \ {u_hat}, ⟨⟨t, ht_in, rfl⟩, hv_f⟩, rfl⟩
      have hVertsEq : lkVerts = lkVerts_Amb := by
        ext z
        simp only [lkVerts, lkVerts_Amb, Finset.mem_filter, Finset.mem_univ, true_and]
        exact exists_congr fun s => and_congr_left fun _ => hEdgesIff s
      have hConnAmb : IsSimpleGraphConn lkVerts_Amb lkEdges_Amb :=
        (hClosedAmb.2.2.2.2 v hv_Amb).1
      have hLiftWalk : ∀ {x y : Fin M.n},
          Relation.ReflTransGen (fun a c => ∃ s ∈ lkEdges_Amb, a ∈ s ∧ c ∈ s) x y →
          Relation.ReflTransGen (fun a c => ∃ s ∈ lkEdges, a ∈ s ∧ c ∈ s) x y := by
        intro x y hWalkAmb
        induction hWalkAmb with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          rcases hstep with ⟨s, hs_Amb, ha, hc⟩
          exact Relation.ReflTransGen.tail ih ⟨s, (hEdgesIff s).mpr hs_Amb, ha, hc⟩
      exact ⟨hVertsEq ▸ hConnAmb.1, fun x hx y hy =>
        hLiftWalk (hConnAmb.2 x (hVertsEq ▸ hx) y (hVertsEq ▸ hy))⟩

  
  let R_H : Fin M.n → Fin M.n → Prop := fun a c => ∃ f ∈ trisH, a ∈ f ∧ c ∈ f
  let R_lk : Fin M.n → Fin M.n → Prop := fun a c => ∃ τ ∈ lkTris, a ∈ τ ∧ c ∈ τ

  have hVertsSubLk : surf2Verts M.n trisH ⊆ surf2Verts M.n lkTris := by
    intro z hz
    obtain ⟨_, f, hf, hz_f⟩ := Finset.mem_filter.mp hz
    rcases List.mem_map.mp hf with ⟨t, ht_in, rfl⟩
    obtain ⟨ht_M, hu_t, _⟩ := (htets_side t).mp ht_in
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, zhTetFinset t \ {u_hat}, ?_, hz_f⟩
    exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht_M, decide_eq_true hu_t⟩, rfl⟩

  let v_base : Fin M.n := eqV[0]'hd_pos
  have hv_base_eqV : v_base ∈ eqV := List.getElem_mem hd_pos
  have hv_base_lk : v_base ∈ surf2Verts M.n lkTris :=
    hVertsSubLk (heqV_sub_verts (List.mem_toFinset.mpr hv_base_eqV))

  have hWalkToEq : ∀ {z : Fin M.n},
      Relation.ReflTransGen R_lk z v_base →
      z ∈ surf2Verts M.n trisH →
      ∃ v_eq ∈ eqV, Relation.ReflTransGen R_H z v_eq := by
    intro z hWalk
    refine Relation.ReflTransGen.head_induction_on hWalk ?_ ?_
    · intro _
      exact ⟨v_base, hv_base_eqV, Relation.ReflTransGen.refl⟩
    · intro a c hstep _hrest ih ha_H
      by_cases ha_VS : a ∈ V_S
      · exact ⟨a, List.mem_toFinset.mp ((hVertOnVS a ha_H).mp ha_VS),
               Relation.ReflTransGen.refl⟩
      · obtain ⟨_, f₀, hf₀, ha_f0⟩ := Finset.mem_filter.mp ha_H
        rcases List.mem_map.mp hf₀ with ⟨t₀, ht₀, rfl⟩
        obtain ⟨_, _, hside₀⟩ := (htets_side t₀).mp ht₀
        have ha_off0 : a ∈ zhTetFinset t₀ \ V_S :=
          Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp ha_f0).1, ha_VS⟩
        rcases hstep with ⟨τ, hτ_lk, ha_τ, hc_τ⟩
        rcases List.mem_map.mp hτ_lk with ⟨t_step, ht_step_flt, rfl⟩
        obtain ⟨ht_step, hu_step_dec⟩ := List.mem_filter.mp ht_step_flt
        have hu_step : u_hat ∈ zhTetFinset t_step := of_decide_eq_true hu_step_dec
        have ha_off_step : a ∈ zhTetFinset t_step \ V_S :=
          Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp ha_τ).1, ha_VS⟩
        have ht_step_in : t_step ∈ tets_side :=
          (htets_side t_step).mpr
            ⟨ht_step, hu_step, hPureTransfer hside₀ ha_off0 ht_step hu_step ha_off_step⟩
        have hτ_H : zhTetFinset t_step \ {u_hat} ∈ trisH := List.mem_map_of_mem ht_step_in
        have hc_H : c ∈ surf2Verts M.n trisH :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hτ_H, hc_τ⟩
        obtain ⟨v_eq, hv_eq, h_rest_H⟩ := ih hc_H
        exact ⟨v_eq, hv_eq, Relation.ReflTransGen.head ⟨_, hτ_H, ha_τ, hc_τ⟩ h_rest_H⟩

  have hReachEq : ∀ z ∈ surf2Verts M.n trisH,
      ∃ v_eq ∈ eqV, Relation.ReflTransGen R_H z v_eq :=
    fun z hz => hWalkToEq (hLkConn.2 z (hVertsSubLk hz) v_base hv_base_lk) hz

  exact ⟨hd3, heqV_nodup, htrisH_nodup, htrisH_card3,
         hEcyc_sub, hEcyc_mult1, hOff_mult2, hLkVertConn, hReachEq, hEulerEq⟩


theorem cut2ep_hemi_telescoping_ori_and_eq_sign : ∀ (M : ZHCombMan3) (c₁ : ℝ) (h_ext : Fin M.n → ℝ)
      (S : PBTCCombSurf2) (ι_S : Fin S.n → Fin M.n)
      (us : List (Fin S.n))
      (tChainOf : Fin S.n → Fin S.n → Bool → List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
      (wChainOf : Fin S.n → Fin S.n → Bool → List (Fin M.n))
      (u : Fin S.n) (b' : Bool)
      (tets_side : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n)),
      let V_S := Finset.univ.image ι_S
      let u_hat := ι_S u
      let eqV := us.map ι_S
      let trisH := tets_side.map (fun t => zhTetFinset t \ {u_hat})
      IsFC1CombMan3 M →
      IsPBTCClosedOrientSurf2 S →
      Function.Injective ι_S →
      (∀ f_b : Finset (Fin M.n), M.isBdryFace f_b → u_hat ∉ f_b) →
      (∀ t ∈ M.tets, ¬ (zhTetFinset t ⊆ V_S)) →
      (∀ f ∈ S.tris,
        let g := (pbtcTriFinset f).image ι_S
        (∃ t_neg ∈ M.tets, g ⊆ zhTetFinset t_neg ∧ ∀ w ∈ zhTetFinset t_neg \ g, h_ext w < c₁) ∧
        (∃ t_pos ∈ M.tets, g ⊆ zhTetFinset t_pos ∧ ∀ w ∈ zhTetFinset t_pos \ g, c₁ < h_ext w)) →
      (∀ v : Fin S.n, (∃ f ∈ S.tris, pbtcTriHasDirEdge f u v = true) →
        IsCut2EPSphereEdgeLinkChain M c₁ h_ext S ι_S u v b' (tChainOf u v b') (wChainOf u v b')) →
      (3 ≤ us.length ∧
        us.Nodup ∧
        u ∉ us ∧
        (∀ k : Fin us.length,
          let v₀ := us[k.val]'k.isLt
          let v₁ := us[(k.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
          ∃! f : Fin S.n × Fin S.n × Fin S.n, f ∈ S.tris ∧ pbtcTriFinset f = {u, v₀, v₁} ∧
            pbtcTriHasDirEdge f u v₀ = true)) →
      tets_side.Nodup →
      (∀ t, t ∈ tets_side ↔
        (t ∈ M.tets ∧ u_hat ∈ zhTetFinset t ∧
          (if b' then ∀ w ∈ zhTetFinset t \ V_S, c₁ < h_ext w
           else ∀ w ∈ zhTetFinset t \ V_S, h_ext w < c₁))) →
      ∃ (oriH : List (Fin M.n × Fin M.n × Fin M.n)) (eqFwd : Bool),
        oriH.map (fun q => ({q.1, q.2.1, q.2.2} : Finset (Fin M.n))) = trisH ∧
        (∀ q₁ ∈ oriH, ∀ q₂ ∈ oriH, q₁ ≠ q₂ →
          ∀ x y : Fin M.n,
            ¬ (fc1edTriHasDirEdge q₁ x y = true ∧ fc1edTriHasDirEdge q₂ x y = true)) ∧
        (∀ k : Fin eqV.length,
          ∃ q ∈ oriH,
            if eqFwd then
              fc1edTriHasDirEdge q (eqV[k.val]'k.isLt)
                (eqV[(k.val + 1) % eqV.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) = true
            else
              fc1edTriHasDirEdge q
                (eqV[(k.val + 1) % eqV.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
                (eqV[k.val]'k.isLt) = true) :=
by
  intro M c₁ h_ext S ι_S us tChainOf wChainOf u b' tets_side V_S u_hat eqV trisH
    hFC1 hClosedOri hInj _hInt_u hNo4 hTwoSided hChains hus htets_nodup htets_mem
  obtain ⟨_hTetsNe, hTetNodupMap, hTetCard4, _hTetCov, hFaceMult, hNoDupFace, _hVertLk⟩ := hFC1
  obtain ⟨_hTrisNe, _hTriNodupMap, hTriCard3, _hSurfCov, _hSurfEdge2, hNoSameDir, _hLkPre⟩ :=
    hClosedOri

  let lkOriTri : ∀ {n : ℕ}, Fin n → (Fin n × Fin n × Fin n × Fin n) → (Fin n × Fin n × Fin n) :=
    fun u₀ t =>
      if u₀ = t.1 then (t.2.1, t.2.2.1, t.2.2.2)
      else if u₀ = t.2.1 then (t.1, t.2.2.2, t.2.2.1)
      else if u₀ = t.2.2.1 then (t.1, t.2.1, t.2.2.2)
      else (t.1, t.2.2.1, t.2.1)
  let tStd : Fin 4 × Fin 4 × Fin 4 × Fin 4 := (0, 1, 2, 3)
  have hStd_set : ∀ i₀ : Fin 4,
      ({(lkOriTri i₀ tStd).1, (lkOriTri i₀ tStd).2.1, (lkOriTri i₀ tStd).2.2} : Finset (Fin 4)) =
        zhTetFinset tStd \ {i₀} := by decide
  have hStd_face : ∀ i₀ i₁ i₂ : Fin 4,
      fc1edTriHasDirEdge (lkOriTri i₀ tStd) i₁ i₂ = zhTetHasOrientedFace tStd i₀ i₂ i₁ := by decide
  have hStd_anti : ∀ i₀ i₁ i₂ : Fin 4, i₀ ≠ i₁ → i₀ ≠ i₂ → i₁ ≠ i₂ →
      fc1edTriHasDirEdge (lkOriTri i₀ tStd) i₂ i₁ = ! fc1edTriHasDirEdge (lkOriTri i₀ tStd) i₁ i₂ := by
    decide
  have hStd_trans3 : ∀ i₀ i₁ i₂ i₃ : Fin 4,
      i₀ ≠ i₁ → i₀ ≠ i₂ → i₀ ≠ i₃ → i₁ ≠ i₂ → i₂ ≠ i₃ → i₃ ≠ i₁ →
      fc1edTriHasDirEdge (lkOriTri i₀ tStd) i₁ i₂ =
        fc1edTriHasDirEdge (lkOriTri i₀ tStd) i₂ i₃ := by decide

  have congr3 : ∀ {α β γ δ : Type} (F : α → β → γ → δ) {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ},
      a₁ = a₂ → b₁ = b₂ → c₁ = c₂ → F a₁ b₁ c₁ = F a₂ b₂ c₂ := by
    rintro _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl
    rfl

  have hCard3_le : ∀ (x y z : Fin M.n), ({x, y, z} : Finset (Fin M.n)).card ≤ 3 := by
    intro x y z
    calc ({x, y, z} : Finset (Fin M.n)).card
        ≤ ({y, z} : Finset (Fin M.n)).card + 1 := Finset.card_insert_le x {y, z}
      _ ≤ ({z} : Finset (Fin M.n)).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le y {z}) 1
      _ = 3 := by rw [Finset.card_singleton]

  have hCard4_distinct : ∀ {a b c d : Fin M.n},
      ({a, b, c, d} : Finset (Fin M.n)).card = 4 →
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    intro a b c d hc4
    have hsub3 : ∀ (x y z : Fin M.n), ({a, b, c, d} : Finset (Fin M.n)) ⊆ {x, y, z} → False := by
      intro x y z hsub
      have hle : ({a, b, c, d} : Finset (Fin M.n)).card ≤ 3 :=
        le_trans (Finset.card_le_card hsub) (hCard3_le x y z)
      omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hEq; rw [hEq] at hsub3
      exact hsub3 b c d (by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto)
    · intro hEq; rw [hEq] at hsub3
      exact hsub3 c b d (by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto)
    · intro hEq; rw [hEq] at hsub3
      exact hsub3 d b c (by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto)
    · intro hEq; rw [hEq] at hsub3
      exact hsub3 a c d (by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto)
    · intro hEq; rw [hEq] at hsub3
      exact hsub3 a d c (by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto)
    · intro hEq; rw [hEq] at hsub3
      exact hsub3 a b d (by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto)

  let slotOf : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → Fin 4 → Fin M.n :=
    fun t i =>
      if i = 0 then t.1
      else if i = 1 then t.2.1
      else if i = 2 then t.2.2.1
      else t.2.2.2
  have hSlot_mem : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (i : Fin 4),
      slotOf t i ∈ zhTetFinset t := by
    intro t i
    fin_cases i <;> simp [slotOf, zhTetFinset]
  have hSlot_surj : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (z : Fin M.n),
      z ∈ zhTetFinset t → ∃ i : Fin 4, slotOf t i = z := by
    intro t z hz
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  have hSlot_inj : ∀ t ∈ M.tets, Function.Injective (slotOf t) := by
    intro t ht i j hij
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hCard4_distinct (hTetCard4 t ht)
    fin_cases i <;> fin_cases j <;>
      simp [slotOf, h01, h01.symm, h02, h02.symm, h03, h03.symm,
        h12, h12.symm, h13, h13.symm, h23, h23.symm] at hij ⊢

  have hLk_map : ∀ t ∈ M.tets, ∀ i₀ : Fin 4,
      lkOriTri (slotOf t i₀) t =
        (slotOf t (lkOriTri i₀ tStd).1,
         slotOf t (lkOriTri i₀ tStd).2.1,
         slotOf t (lkOriTri i₀ tStd).2.2) := by
    intro t ht i₀
    change lkOriTri (slotOf t i₀) (slotOf t 0, slotOf t 1, slotOf t 2, slotOf t 3) = _
    fin_cases i₀ <;> simp [lkOriTri, tStd, (hSlot_inj t ht).eq_iff]
  have hDir_map : ∀ t ∈ M.tets,
      ∀ (q : Fin 4 × Fin 4 × Fin 4) (i₁ i₂ : Fin 4),
        fc1edTriHasDirEdge (slotOf t q.1, slotOf t q.2.1, slotOf t q.2.2)
            (slotOf t i₁) (slotOf t i₂) =
          fc1edTriHasDirEdge q i₁ i₂ := by
    intro t ht q i₁ i₂
    unfold fc1edTriHasDirEdge
    refine decide_eq_decide.mpr ?_
    simp only [(hSlot_inj t ht).eq_iff]
  have hFace_map : ∀ t ∈ M.tets,
      ∀ i₀ i₁ i₂ : Fin 4,
        zhTetHasOrientedFace t (slotOf t i₀) (slotOf t i₁) (slotOf t i₂) =
          zhTetHasOrientedFace tStd i₀ i₁ i₂ := by
    intro t ht i₀ i₁ i₂
    have hCyc : ∀ a b c : Fin 4,
        zhEvenCycle3 (slotOf t a) (slotOf t b) (slotOf t c)
            (slotOf t i₀) (slotOf t i₁) (slotOf t i₂) =
          zhEvenCycle3 a b c i₀ i₁ i₂ := by
      intro a b c
      unfold zhEvenCycle3
      refine decide_eq_decide.mpr ?_
      simp only [(hSlot_inj t ht).eq_iff]
    change zhTetHasOrientedFace (slotOf t 0, slotOf t 1, slotOf t 2, slotOf t 3)
        (slotOf t i₀) (slotOf t i₁) (slotOf t i₂) = _
    unfold zhTetHasOrientedFace
    dsimp only [tStd]
    rw [hCyc 1 2 3, hCyc 0 3 2, hCyc 0 1 3, hCyc 0 2 1]

  have hLkSet : ∀ t ∈ M.tets, u_hat ∈ zhTetFinset t →
      ({(lkOriTri u_hat t).1, (lkOriTri u_hat t).2.1, (lkOriTri u_hat t).2.2} : Finset (Fin M.n)) =
        zhTetFinset t \ {u_hat} := by
    intro t ht hu
    have hg : Function.Injective (slotOf t) := hSlot_inj t ht
    obtain ⟨i₀, hi₀⟩ := hSlot_surj t u_hat hu
    have hlk_eq : lkOriTri u_hat t =
        (slotOf t (lkOriTri i₀ tStd).1,
         slotOf t (lkOriTri i₀ tStd).2.1,
         slotOf t (lkOriTri i₀ tStd).2.2) := by
      rw [congrArg (fun a => lkOriTri a t) hi₀.symm]
      exact hLk_map t ht i₀
    rw [hlk_eq]
    ext z
    by_cases hz : z ∈ zhTetFinset t
    · obtain ⟨j, rfl⟩ := hSlot_surj t z hz
      have hne_iff : slotOf t j = u_hat ↔ j = i₀ :=
        ⟨fun h => hg (h.trans hi₀.symm), fun h => (congrArg (slotOf t) h).trans hi₀⟩
      have hstd := Finset.ext_iff.mp (hStd_set i₀) j
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff, hg.eq_iff, hne_iff] at hstd ⊢
      exact ⟨fun h => ⟨hz, (hstd.mp h).2⟩,
        fun h => hstd.mpr ⟨by fin_cases j <;> simp [tStd, zhTetFinset], h.2⟩⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff]
      constructor
      · rintro (rfl | rfl | rfl) <;> exact absurd (hSlot_mem t _) hz
      · rintro ⟨hz_in, _⟩
        exact absurd hz_in hz

  have hFace : ∀ t ∈ M.tets, u_hat ∈ zhTetFinset t → ∀ x y : Fin M.n,
      fc1edTriHasDirEdge (lkOriTri u_hat t) x y = zhTetHasOrientedFace t u_hat y x := by
    intro t ht hu x y
    by_cases hxy_in : x ∈ zhTetFinset t ∧ y ∈ zhTetFinset t
    · obtain ⟨i₀, hi₀⟩ := hSlot_surj t u_hat hu
      obtain ⟨i₁, hi₁⟩ := hSlot_surj t x hxy_in.1
      obtain ⟨i₂, hi₂⟩ := hSlot_surj t y hxy_in.2
      have h1 : fc1edTriHasDirEdge (lkOriTri u_hat t) x y =
          fc1edTriHasDirEdge (lkOriTri i₀ tStd) i₁ i₂ := by
        rw [congr3 (fun a b c => fc1edTriHasDirEdge (lkOriTri a t) b c) hi₀.symm hi₁.symm hi₂.symm,
            hLk_map t ht i₀, hDir_map t ht (lkOriTri i₀ tStd) i₁ i₂]
      have h2 : zhTetHasOrientedFace t u_hat y x =
          zhTetHasOrientedFace tStd i₀ i₂ i₁ := by
        rw [congr3 (fun a b c => zhTetHasOrientedFace t a b c) hi₀.symm hi₂.symm hi₁.symm]
        exact hFace_map t ht i₀ i₂ i₁
      rw [h1, h2]
      exact hStd_face i₀ i₁ i₂
    · have hlhs : fc1edTriHasDirEdge (lkOriTri u_hat t) x y = false := by
        by_contra htrue
        simp only [Bool.not_eq_false] at htrue
        let q := lkOriTri u_hat t
        change fc1edTriHasDirEdge q x y = true at htrue
        have hmem_q : x ∈ ({q.1, q.2.1, q.2.2} : Finset (Fin M.n)) ∧
            y ∈ ({q.1, q.2.1, q.2.2} : Finset (Fin M.n)) := by
          rcases of_decide_eq_true htrue with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        rw [hLkSet t ht hu] at hmem_q
        exact hxy_in ⟨(Finset.mem_sdiff.mp hmem_q.1).1, (Finset.mem_sdiff.mp hmem_q.2).1⟩
      have hrhs : zhTetHasOrientedFace t u_hat y x = false := by
        by_contra htrue
        simp only [Bool.not_eq_false] at htrue
        have h_in_cyc : ∀ {a b c : Fin M.n},
            zhEvenCycle3 a b c u_hat y x = true →
            x ∈ ({a, b, c} : Finset (Fin M.n)) ∧ y ∈ ({a, b, c} : Finset (Fin M.n)) := by
          intro a b c hc
          rcases of_decide_eq_true hc with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> simp
        unfold zhTetHasOrientedFace at htrue
        simp only [Bool.or_eq_true] at htrue
        have hsub : ∀ {a b c : Fin M.n},
            ({a, b, c} : Finset (Fin M.n)) ⊆ zhTetFinset t →
            zhEvenCycle3 a b c u_hat y x = true → False := by
          intro a b c hsub hc
          obtain ⟨hx_c, hy_c⟩ := h_in_cyc hc
          exact hxy_in ⟨hsub hx_c, hsub hy_c⟩
        rcases htrue with ((h1 | h2) | h3) | h4
        · exact hsub (by intro w hw; simp [zhTetFinset] at hw ⊢; tauto) h1
        · exact hsub (by intro w hw; simp [zhTetFinset] at hw ⊢; tauto) h2
        · exact hsub (by intro w hw; simp [zhTetFinset] at hw ⊢; tauto) h3
        · exact hsub (by intro w hw; simp [zhTetFinset] at hw ⊢; tauto) h4
      rw [hlhs, hrhs]

  have hAnti : ∀ t ∈ M.tets, ∀ x y z : Fin M.n,
      zhTetFinset t = {u_hat, x, y, z} →
      fc1edTriHasDirEdge (lkOriTri u_hat t) y x = ! fc1edTriHasDirEdge (lkOriTri u_hat t) x y := by
    intro t ht x y z hEq
    have hc4 : ({u_hat, x, y, z} : Finset (Fin M.n)).card = 4 := hEq ▸ hTetCard4 t ht
    obtain ⟨hux, huy, _, hxy, _, _⟩ := hCard4_distinct hc4
    obtain ⟨i₀, hi₀⟩ := hSlot_surj t u_hat (by rw [hEq]; simp)
    obtain ⟨i₁, hi₁⟩ := hSlot_surj t x (by rw [hEq]; simp)
    obtain ⟨i₂, hi₂⟩ := hSlot_surj t y (by rw [hEq]; simp)
    have h_yx : fc1edTriHasDirEdge (lkOriTri u_hat t) y x =
        fc1edTriHasDirEdge (lkOriTri i₀ tStd) i₂ i₁ := by
      rw [congr3 (fun a b c => fc1edTriHasDirEdge (lkOriTri a t) b c) hi₀.symm hi₂.symm hi₁.symm,
          hLk_map t ht i₀, hDir_map t ht (lkOriTri i₀ tStd) i₂ i₁]
    have h_xy : fc1edTriHasDirEdge (lkOriTri u_hat t) x y =
        fc1edTriHasDirEdge (lkOriTri i₀ tStd) i₁ i₂ := by
      rw [congr3 (fun a b c => fc1edTriHasDirEdge (lkOriTri a t) b c) hi₀.symm hi₁.symm hi₂.symm,
          hLk_map t ht i₀, hDir_map t ht (lkOriTri i₀ tStd) i₁ i₂]
    rw [h_yx, h_xy]
    exact hStd_anti i₀ i₁ i₂
      (fun h => hux (hi₀.symm.trans ((congrArg (slotOf t) h).trans hi₁)))
      (fun h => huy (hi₀.symm.trans ((congrArg (slotOf t) h).trans hi₂)))
      (fun h => hxy (hi₁.symm.trans ((congrArg (slotOf t) h).trans hi₂)))

  have hTrans3 : ∀ t ∈ M.tets, ∀ a b c : Fin M.n,
      zhTetFinset t = {u_hat, a, b, c} →
      fc1edTriHasDirEdge (lkOriTri u_hat t) a b = fc1edTriHasDirEdge (lkOriTri u_hat t) b c := by
    intro t ht a b c hEq
    have hc4 : ({u_hat, a, b, c} : Finset (Fin M.n)).card = 4 := hEq ▸ hTetCard4 t ht
    obtain ⟨hua, hub, huc, hab, hac, hbc⟩ := hCard4_distinct hc4
    obtain ⟨i₀, hi₀⟩ := hSlot_surj t u_hat (by rw [hEq]; simp)
    obtain ⟨i₁, hi₁⟩ := hSlot_surj t a (by rw [hEq]; simp)
    obtain ⟨i₂, hi₂⟩ := hSlot_surj t b (by rw [hEq]; simp)
    obtain ⟨i₃, hi₃⟩ := hSlot_surj t c (by rw [hEq]; simp)
    have h_ab : fc1edTriHasDirEdge (lkOriTri u_hat t) a b =
        fc1edTriHasDirEdge (lkOriTri i₀ tStd) i₁ i₂ := by
      rw [congr3 (fun u₀ x y => fc1edTriHasDirEdge (lkOriTri u₀ t) x y) hi₀.symm hi₁.symm hi₂.symm,
          hLk_map t ht i₀, hDir_map t ht (lkOriTri i₀ tStd) i₁ i₂]
    have h_bc : fc1edTriHasDirEdge (lkOriTri u_hat t) b c =
        fc1edTriHasDirEdge (lkOriTri i₀ tStd) i₂ i₃ := by
      rw [congr3 (fun u₀ x y => fc1edTriHasDirEdge (lkOriTri u₀ t) x y) hi₀.symm hi₂.symm hi₃.symm,
          hLk_map t ht i₀, hDir_map t ht (lkOriTri i₀ tStd) i₂ i₃]
    rw [h_ab, h_bc]
    exact hStd_trans3 i₀ i₁ i₂ i₃
      (fun h => hua (hi₀.symm.trans ((congrArg (slotOf t) h).trans hi₁)))
      (fun h => hub (hi₀.symm.trans ((congrArg (slotOf t) h).trans hi₂)))
      (fun h => huc (hi₀.symm.trans ((congrArg (slotOf t) h).trans hi₃)))
      (fun h => hab (hi₁.symm.trans ((congrArg (slotOf t) h).trans hi₂)))
      (fun h => hbc (hi₂.symm.trans ((congrArg (slotOf t) h).trans hi₃)))
      (fun h => hac.symm (hi₃.symm.trans ((congrArg (slotOf t) h).trans hi₁)))

  have hFlipTet : ∀ t₁ ∈ M.tets, ∀ t₂ ∈ M.tets, t₁ ≠ t₂ → ∀ x y z₁ z₂ : Fin M.n,
      zhTetFinset t₁ = {u_hat, x, y, z₁} →
      zhTetFinset t₂ = {u_hat, x, y, z₂} →
      fc1edTriHasDirEdge (lkOriTri u_hat t₂) y x = fc1edTriHasDirEdge (lkOriTri u_hat t₁) x y := by
    intro t₁ ht₁ t₂ ht₂ ht_ne x y z₁ z₂ ht₁_eq ht₂_eq
    have hu₁ : u_hat ∈ zhTetFinset t₁ := by rw [ht₁_eq]; simp
    have hu₂ : u_hat ∈ zhTetFinset t₂ := by rw [ht₂_eq]; simp
    cases hd₁ : fc1edTriHasDirEdge (lkOriTri u_hat t₁) x y <;>
      cases hd₂ : fc1edTriHasDirEdge (lkOriTri u_hat t₂) y x
    · rfl
    · exfalso
      have hd₁_opp : fc1edTriHasDirEdge (lkOriTri u_hat t₁) y x = true := by
        rw [hAnti t₁ ht₁ x y z₁ ht₁_eq, hd₁]
        rfl
      rw [hFace t₁ ht₁ hu₁ y x] at hd₁_opp
      rw [hFace t₂ ht₂ hu₂ y x] at hd₂
      exact hNoDupFace t₁ ht₁ t₂ ht₂ ht_ne u_hat x y ⟨hd₁_opp, hd₂⟩
    · exfalso
      have ht₂_eq' : zhTetFinset t₂ = {u_hat, y, x, z₂} := by
        rw [ht₂_eq]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hd₂_opp : fc1edTriHasDirEdge (lkOriTri u_hat t₂) x y = true := by
        rw [hAnti t₂ ht₂ y x z₂ ht₂_eq', hd₂]
        rfl
      rw [hFace t₁ ht₁ hu₁ x y] at hd₁
      rw [hFace t₂ ht₂ hu₂ x y] at hd₂_opp
      exact hNoDupFace t₁ ht₁ t₂ ht₂ ht_ne u_hat y x ⟨hd₁, hd₂_opp⟩
    · rfl

  have hSurfThirdDir : ∀ f ∈ S.tris, ∀ a c : Fin S.n,
      pbtcTriFinset f = {u, a, c} →
      pbtcTriHasDirEdge f u a = true →
      pbtcTriHasDirEdge f c u = true := by
    intro f hf a c hf_set hf_dir
    have hc3 : ({u, a, c} : Finset (Fin S.n)).card = 3 := hf_set ▸ hTriCard3 f hf
    have hcu : c ≠ u := by
      rintro rfl
      have hsub : ({c, a, c} : Finset (Fin S.n)) ⊆ {c, a} := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto
      have hle : ({c, a, c} : Finset (Fin S.n)).card ≤ 2 :=
        le_trans (Finset.card_le_card hsub)
          (le_trans (Finset.card_insert_le c {a}) (by rw [Finset.card_singleton]))
      omega
    have hca : c ≠ a := by
      rintro rfl
      have hsub : ({u, c, c} : Finset (Fin S.n)) ⊆ {u, c} := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto
      have hle : ({u, c, c} : Finset (Fin S.n)).card ≤ 2 :=
        le_trans (Finset.card_le_card hsub)
          (le_trans (Finset.card_insert_le u {c}) (by rw [Finset.card_singleton]))
      omega
    have hc_in : c ∈ pbtcTriFinset f := by rw [hf_set]; simp
    simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hc_in
    simp only [pbtcTriHasDirEdge, decide_eq_true_eq] at hf_dir ⊢
    rcases hf_dir with ⟨hu, ha⟩ | ⟨hu, ha⟩ | ⟨hu, ha⟩
    · rcases hc_in with hc1 | hc2 | hc3
      · exact absurd (hc1.trans hu.symm) hcu
      · exact absurd (hc2.trans ha.symm) hca
      · exact Or.inr (Or.inr ⟨hc3, hu⟩)
    · rcases hc_in with hc1 | hc2 | hc3
      · exact Or.inl ⟨hc1, hu⟩
      · exact absurd (hc2.trans hu.symm) hcu
      · exact absurd (hc3.trans ha.symm) hca
    · rcases hc_in with hc1 | hc2 | hc3
      · exact absurd (hc1.trans ha.symm) hca
      · exact Or.inr (Or.inl ⟨hc2, hu⟩)
      · exact absurd (hc3.trans hu.symm) hcu

  have hNodupTets : M.tets.Nodup := List.Nodup.of_map zhTetFinset hTetNodupMap
  have hSideTetUnique : ∀ f ∈ S.tris, ∀ t₁ ∈ tets_side, ∀ t₂ ∈ tets_side,
      (pbtcTriFinset f).image ι_S ⊆ zhTetFinset t₁ →
      (pbtcTriFinset f).image ι_S ⊆ zhTetFinset t₂ →
      t₁ = t₂ := by
    intro f hf t₁ ht₁ t₂ ht₂ hg_t₁ hg_t₂
    by_contra ht_ne
    let g := (pbtcTriFinset f).image ι_S
    have hg_card : g.card = 3 := by
      dsimp only [g]
      rw [Finset.card_image_of_injective _ hInj]
      exact hTriCard3 f hf
    have hg_VS : g ⊆ V_S := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨v, _, rfl⟩
      exact Finset.mem_image_of_mem ι_S (Finset.mem_univ v)
    obtain ⟨⟨t_neg, ht_neg_M, hg_neg, hw_neg⟩, ⟨t_pos, ht_pos_M, hg_pos, hw_pos⟩⟩ :=
      hTwoSided f hf
    obtain ⟨w_neg, hw_neg_tet, hw_neg_nVS⟩ := Finset.not_subset.mp (hNo4 t_neg ht_neg_M)
    have hw_neg_lt : h_ext w_neg < c₁ :=
      hw_neg w_neg (Finset.mem_sdiff.mpr ⟨hw_neg_tet, fun hg => hw_neg_nVS (hg_VS hg)⟩)
    obtain ⟨w_pos, hw_pos_tet, hw_pos_nVS⟩ := Finset.not_subset.mp (hNo4 t_pos ht_pos_M)
    have hw_pos_gt : c₁ < h_ext w_pos :=
      hw_pos w_pos (Finset.mem_sdiff.mpr ⟨hw_pos_tet, fun hg => hw_pos_nVS (hg_VS hg)⟩)
    let L_g := M.tets.filter (fun t => decide (g ⊆ zhTetFinset t))
    have hLg_nodup : L_g.Nodup := hNodupTets.filter _
    have hLg_len : L_g.length = 1 ∨ L_g.length = 2 :=
      hFaceMult g hg_card ⟨t_neg, ht_neg_M, hg_neg⟩
    have hLg_card : L_g.toFinset.card ≤ 2 := by
      rw [List.toFinset_card_of_nodup hLg_nodup]
      omega
    obtain ⟨ht₁_M, _, hside₁⟩ := (htets_mem t₁).mp ht₁
    obtain ⟨ht₂_M, _, hside₂⟩ := (htets_mem t₂).mp ht₂
    have ht₁_Lg : t₁ ∈ L_g.toFinset :=
      List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht₁_M, decide_eq_true hg_t₁⟩)
    have ht₂_Lg : t₂ ∈ L_g.toFinset :=
      List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht₂_M, decide_eq_true hg_t₂⟩)
    have hCard3_not_le2 : ∀ (t_opp : Fin M.n × Fin M.n × Fin M.n × Fin M.n),
        t_opp ∈ L_g.toFinset → t₁ ≠ t_opp → t₂ ≠ t_opp → False := by
      intro t_opp ht_opp_Lg hne1 hne2
      have hsub : ({t₁, t₂, t_opp} : Finset _) ⊆ L_g.toFinset := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact ht₁_Lg
        · exact ht₂_Lg
        · exact ht_opp_Lg
      have h1_not : t₁ ∉ ({t₂, t_opp} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨ht_ne, hne1⟩
      have h2_not : t₂ ∉ ({t_opp} : Finset _) := by
        simp only [Finset.mem_singleton]
        exact hne2
      have hc3 : ({t₁, t₂, t_opp} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem h1_not, Finset.card_insert_of_notMem h2_not,
            Finset.card_singleton]
      have hle := Finset.card_le_card hsub
      omega
    cases b'
    · simp only [Bool.false_eq_true, ↓reduceIte] at hside₁ hside₂
      have ht_pos_Lg : t_pos ∈ L_g.toFinset :=
        List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht_pos_M, decide_eq_true hg_pos⟩)
      have hw_pos_sd : w_pos ∈ zhTetFinset t_pos \ V_S :=
        Finset.mem_sdiff.mpr ⟨hw_pos_tet, hw_pos_nVS⟩
      exact hCard3_not_le2 t_pos ht_pos_Lg
        (fun h => lt_asymm hw_pos_gt (hside₁ w_pos (by rw [h]; exact hw_pos_sd)))
        (fun h => lt_asymm hw_pos_gt (hside₂ w_pos (by rw [h]; exact hw_pos_sd)))
    · simp only [↓reduceIte] at hside₁ hside₂
      have ht_neg_Lg : t_neg ∈ L_g.toFinset :=
        List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht_neg_M, decide_eq_true hg_neg⟩)
      have hw_neg_sd : w_neg ∈ zhTetFinset t_neg \ V_S :=
        Finset.mem_sdiff.mpr ⟨hw_neg_tet, hw_neg_nVS⟩
      exact hCard3_not_le2 t_neg ht_neg_Lg
        (fun h => lt_asymm hw_neg_lt (hside₁ w_neg (by rw [h]; exact hw_neg_sd)))
        (fun h => lt_asymm hw_neg_lt (hside₂ w_neg (by rw [h]; exact hw_neg_sd)))

  let d : ℕ := us.length
  have hd3 : 3 ≤ d := hus.1
  have hd_pos : 0 < d := by omega
  let nextIdx : Fin d → Fin d := fun k => ⟨(k.val + 1) % d, Nat.mod_lt _ hd_pos⟩
  let vAt : Fin d → Fin S.n := fun k => us[k.val]'k.isLt
  let eqAt : Fin d → Fin M.n := fun k => ι_S (vAt k)

  have hFan : ∀ k : Fin d,
      ∃ f ∈ S.tris,
        pbtcTriFinset f = {u, vAt k, vAt (nextIdx k)} ∧
        pbtcTriHasDirEdge f u (vAt k) = true ∧
        pbtcTriHasDirEdge f (vAt (nextIdx k)) u = true ∧
        (pbtcTriFinset f).image ι_S = {u_hat, eqAt k, eqAt (nextIdx k)} := by
    intro k
    obtain ⟨f, hf_mem, hf_set, hf_out⟩ := (hus.2.2.2 k).exists
    have hf_set' : pbtcTriFinset f = {u, vAt k, vAt (nextIdx k)} := hf_set
    have hf_in : pbtcTriHasDirEdge f (vAt (nextIdx k)) u = true :=
      hSurfThirdDir f hf_mem (vAt k) (vAt (nextIdx k)) hf_set' hf_out
    have hf_img : (pbtcTriFinset f).image ι_S = {u_hat, eqAt k, eqAt (nextIdx k)} := by
      rw [hf_set']
      simp only [Finset.image_insert, Finset.image_singleton, u_hat, eqAt]
    exact ⟨f, hf_mem, hf_set', hf_out, hf_in, hf_img⟩

  let tc : Fin d → List (Fin M.n × Fin M.n × Fin M.n × Fin M.n) :=
    fun k => tChainOf u (vAt (nextIdx k)) b'
  let wc : Fin d → List (Fin M.n) :=
    fun k => wChainOf u (vAt (nextIdx k)) b'

  have hCh : ∀ k : Fin d,
      IsCut2EPSphereEdgeLinkChain M c₁ h_ext S ι_S u (vAt (nextIdx k)) b' (tc k) (wc k) := by
    intro k
    obtain ⟨f, hf_mem, _, hf_out, _, _⟩ := hFan (nextIdx k)
    exact hChains (vAt (nextIdx k)) ⟨f, hf_mem, hf_out⟩

  have hm_pos : ∀ k : Fin d, 0 < (wc k).length := fun k =>
    Nat.lt_of_lt_of_le Nat.zero_lt_one (hCh k).1
  have ht_len : ∀ k : Fin d, (tc k).length = (wc k).length + 1 := fun k => (hCh k).2.1
  have ht0 : ∀ k : Fin d, 0 < (tc k).length := fun k => by
    have := ht_len k; omega
  have htL : ∀ k : Fin d, (wc k).length < (tc k).length := fun k => by
    have := ht_len k; omega
  have htc_nodup : ∀ k : Fin d, (tc k).Nodup := fun k => (hCh k).2.2.1
  have htc_side : ∀ (k : Fin d), ∀ t ∈ tc k, t ∈ tets_side ∧ t ∈ M.tets := by
    intro k t ht
    obtain ⟨ht_M, huv_sub, hside⟩ := (hCh k).2.2.2.2.2.1 t ht
    have hu_in : u_hat ∈ zhTetFinset t := huv_sub (Finset.mem_insert_self _ _)
    exact ⟨(htets_mem t).mpr ⟨ht_M, hu_in, hside⟩, ht_M⟩

  let t_init : Fin d → Fin M.n × Fin M.n × Fin M.n × Fin M.n :=
    fun k => (tc k)[0]'(ht0 k)
  let sgn : Fin d → Bool :=
    fun k => fc1edTriHasDirEdge (lkOriTri u_hat (t_init k)) (eqAt k) (eqAt (nextIdx k))

  have htet0_eq : ∀ k : Fin d,
      zhTetFinset (t_init k) = {u_hat, eqAt k, eqAt (nextIdx k), (wc k)[0]'(hm_pos k)} := by
    intro k
    obtain ⟨f_prev, hf_prev_mem, hf_prev_dir, htet0⟩ :=
      (hCh k).2.2.2.2.2.2.2.1 (hm_pos k) (ht0 k)
    obtain ⟨f_k, hf_k_mem, _, _, hf_k_in, hf_k_img⟩ := hFan k
    have hf_eq : f_prev = f_k := by
      by_contra hne
      exact hNoSameDir f_prev hf_prev_mem f_k hf_k_mem hne (vAt (nextIdx k)) u ⟨hf_prev_dir, hf_k_in⟩
    change zhTetFinset ((tc k)[0]'(ht0 k)) = _
    rw [htet0, hf_eq, hf_k_img]
    ext w
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto

  have hStep_k : ∀ k : Fin d, sgn (nextIdx k) = sgn k := by
    intro k
    obtain ⟨_, _, _, _, _, _, _, _, hMid, hLast⟩ := hCh k
    let k1 := nextIdx k
    let k2 := nextIdx k1
    let m := (wc k).length
    have hm : 0 < m := hm_pos k
    have hChainInv : ∀ (r : ℕ) (hr : r < m),
        let htr : r < (tc k).length := by have := ht_len k; omega
        (∃ z : Fin M.n, zhTetFinset ((tc k)[r]'htr) = {u_hat, eqAt k1, (wc k)[r]'hr, z}) ∧
        fc1edTriHasDirEdge (lkOriTri u_hat ((tc k)[r]'htr)) (eqAt k1) ((wc k)[r]'hr) = sgn k := by
      intro r
      induction r with
      | zero =>
        intro hr
        have ht0_M : t_init k ∈ M.tets := (htc_side k (t_init k) (List.getElem_mem _)).2
        have hset0 : zhTetFinset (t_init k) = {u_hat, eqAt k, eqAt k1, (wc k)[0]'hr} :=
          htet0_eq k
        refine ⟨⟨eqAt k, ?_⟩, ?_⟩
        · change zhTetFinset (t_init k) = _
          rw [hset0]
          ext w
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto
        · exact (hTrans3 (t_init k) ht0_M (eqAt k) (eqAt k1) ((wc k)[0]'hr) hset0).symm
      | succ r ih =>
        intro hr1
        have hr : r < m := Nat.lt_of_succ_lt hr1
        have htr : r < (tc k).length := by have := ht_len k; omega
        have htr1 : r + 1 < (tc k).length := by have := ht_len k; omega
        obtain ⟨⟨z_r, hz_r⟩, h_dir_r⟩ := ih hr
        have htet_r1 : zhTetFinset ((tc k)[r + 1]'htr1) =
            {u_hat, eqAt k1, (wc k)[r]'hr, (wc k)[r + 1]'hr1} :=
          hMid r hr1 htr1
        refine ⟨⟨(wc k)[r]'hr, ?_⟩, ?_⟩
        · rw [htet_r1]
          ext w
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto
        · have ht_r_M : (tc k)[r]'htr ∈ M.tets :=
            (htc_side k _ (List.getElem_mem _)).2
          have ht_r1_M : (tc k)[r + 1]'htr1 ∈ M.tets :=
            (htc_side k _ (List.getElem_mem _)).2
          have ht_ne : (tc k)[r]'htr ≠ (tc k)[r + 1]'htr1 :=
            (List.Nodup.getElem_inj_iff (htc_nodup k)).not.mpr (by omega)
          have hflip := hFlipTet ((tc k)[r]'htr) ht_r_M ((tc k)[r + 1]'htr1) ht_r1_M ht_ne
            (eqAt k1) ((wc k)[r]'hr) z_r ((wc k)[r + 1]'hr1) hz_r htet_r1
          have htet_r1' : zhTetFinset ((tc k)[r + 1]'htr1) =
              {u_hat, (wc k)[r]'hr, eqAt k1, (wc k)[r + 1]'hr1} := by
            rw [htet_r1]
            ext w
            simp only [Finset.mem_insert, Finset.mem_singleton]
            tauto
          have htr3 := hTrans3 ((tc k)[r + 1]'htr1) ht_r1_M
            ((wc k)[r]'hr) (eqAt k1) ((wc k)[r + 1]'hr1) htet_r1'
          exact htr3.symm.trans (hflip.trans h_dir_r)
    have hm1_lt : m - 1 < m := Nat.sub_lt hm Nat.zero_lt_one
    have htm1_lt : m - 1 < (tc k).length := by have := ht_len k; omega
    obtain ⟨⟨z_last, hz_last⟩, h_dir_last⟩ := hChainInv (m - 1) hm1_lt
    let t_prev := (tc k)[m - 1]'htm1_lt
    let t_end := (tc k)[m]'(htL k)
    let w_last := (wc k)[m - 1]'hm1_lt
    obtain ⟨f_next, hf_next_mem, hf_next_dir, htetL⟩ := hLast hm (htL k)
    obtain ⟨f_k1, hf_k1_mem, _, hf_k1_out, _, hf_k1_img⟩ := hFan k1
    have hf_next_eq : f_next = f_k1 := by
      by_contra hne
      exact hNoSameDir f_next hf_next_mem f_k1 hf_k1_mem hne u (vAt k1) ⟨hf_next_dir, hf_k1_out⟩
    have htetL_set : zhTetFinset t_end = {u_hat, eqAt k1, w_last, eqAt k2} := by
      change zhTetFinset ((tc k)[(wc k).length]'(htL k)) = _
      rw [htetL, hf_next_eq, hf_k1_img]
      ext w
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, w_last]
      tauto
    have htetL_set' : zhTetFinset t_end = {u_hat, w_last, eqAt k1, eqAt k2} := by
      rw [htetL_set]
      ext w
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have ht_prev_M : t_prev ∈ M.tets := (htc_side k t_prev (List.getElem_mem _)).2
    have ht_end_pair : t_end ∈ tets_side ∧ t_end ∈ M.tets :=
      htc_side k t_end (List.getElem_mem _)
    have ht_ne_last : t_prev ≠ t_end :=
      (List.Nodup.getElem_inj_iff (htc_nodup k)).not.mpr (by omega)
    have hflip_last := hFlipTet t_prev ht_prev_M t_end ht_end_pair.2 ht_ne_last
      (eqAt k1) w_last z_last (eqAt k2) hz_last htetL_set
    have htr3_last := hTrans3 t_end ht_end_pair.2 w_last (eqAt k1) (eqAt k2) htetL_set'
    have h_end_dir : fc1edTriHasDirEdge (lkOriTri u_hat t_end) (eqAt k1) (eqAt k2) = sgn k :=
      htr3_last.symm.trans (hflip_last.trans h_dir_last)
    have ht_init_k1_side : t_init k1 ∈ tets_side :=
      (htc_side k1 (t_init k1) (List.getElem_mem _)).1
    have hsub_end : (pbtcTriFinset f_k1).image ι_S ⊆ zhTetFinset t_end := by
      rw [hf_k1_img, htetL_set]
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      tauto
    have hsub_init : (pbtcTriFinset f_k1).image ι_S ⊆ zhTetFinset (t_init k1) := by
      rw [hf_k1_img, htet0_eq k1]
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      tauto
    have ht_eq_init : t_end = t_init k1 :=
      hSideTetUnique f_k1 hf_k1_mem t_end ht_end_pair.1 (t_init k1) ht_init_k1_side
        hsub_end hsub_init
    change fc1edTriHasDirEdge (lkOriTri u_hat (t_init k1)) (eqAt k1) (eqAt k2) = sgn k
    rw [← ht_eq_init]
    exact h_end_dir

  have hSgnConst : ∀ (r : ℕ) (hr : r < d), sgn ⟨r, hr⟩ = sgn ⟨0, hd_pos⟩ := by
    intro r
    induction r with
    | zero =>
      intro _
      rfl
    | succ r ih =>
      intro hr1
      have hr : r < d := Nat.lt_of_succ_lt hr1
      have hnext : nextIdx ⟨r, hr⟩ = ⟨r + 1, hr1⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hr1)
      calc sgn ⟨r + 1, hr1⟩
          = sgn (nextIdx ⟨r, hr⟩) := congrArg sgn hnext.symm
        _ = sgn ⟨r, hr⟩ := hStep_k ⟨r, hr⟩
        _ = sgn ⟨0, hd_pos⟩ := ih hr

  let oriH : List (Fin M.n × Fin M.n × Fin M.n) := tets_side.map (lkOriTri u_hat)
  let eqFwd : Bool := sgn ⟨0, hd_pos⟩
  refine ⟨oriH, eqFwd, ?_, ?_, ?_⟩
  · dsimp only [oriH, trisH]
    rw [List.map_map]
    refine List.map_congr_left (fun t ht => ?_)
    obtain ⟨ht_M, hu_t, _⟩ := (htets_mem t).mp ht
    exact hLkSet t ht_M hu_t
  · rintro q₁ hq₁ q₂ hq₂ hq_ne x y ⟨hd₁, hd₂⟩
    obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp hq₁
    obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp hq₂
    have ht_ne : t₁ ≠ t₂ := fun h => hq_ne (congrArg (lkOriTri u_hat) h)
    obtain ⟨ht₁_M, hu₁, _⟩ := (htets_mem t₁).mp ht₁
    obtain ⟨ht₂_M, hu₂, _⟩ := (htets_mem t₂).mp ht₂
    rw [hFace t₁ ht₁_M hu₁ x y] at hd₁
    rw [hFace t₂ ht₂_M hu₂ x y] at hd₂
    exact hNoDupFace t₁ ht₁_M t₂ ht₂_M ht_ne u_hat y x ⟨hd₁, hd₂⟩
  · intro k
    have hLen_eqV : eqV.length = d := by simp [eqV, d]
    let k' : Fin d := ⟨k.val, by have := k.isLt; omega⟩
    have hGetCongr : ∀ (l : List (Fin S.n)) {i j : ℕ} (hi : i < l.length) (hj : j < l.length),
        i = j → l[i]'hi = l[j]'hj := by
      intro l i j hi _ h
      subst h
      rfl
    have heq0 : eqV[k.val]'k.isLt = eqAt k' := by
      simp only [eqV, eqAt, vAt, k', List.getElem_map]
    have heq1 :
        eqV[(k.val + 1) % eqV.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
          eqAt (nextIdx k') := by
      have hm_lt : (k.val + 1) % eqV.length < us.length := by
        have := Nat.mod_lt (k.val + 1) (Nat.zero_lt_of_lt k.isLt)
        change (k.val + 1) % eqV.length < d
        omega
      calc eqV[(k.val + 1) % eqV.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
          = ι_S (us[(k.val + 1) % eqV.length]'hm_lt) := by simp only [eqV, List.getElem_map]
        _ = ι_S (us[(k.val + 1) % d]'(Nat.mod_lt _ hd_pos)) :=
            congrArg ι_S (hGetCongr us hm_lt (Nat.mod_lt _ hd_pos)
              (congrArg (fun L => (k.val + 1) % L) hLen_eqV))
        _ = eqAt (nextIdx k') := rfl
    let q := lkOriTri u_hat (t_init k')
    have hq_mem : q ∈ oriH :=
      List.mem_map_of_mem ((htc_side k' (t_init k') (List.getElem_mem _)).1)
    refine ⟨q, hq_mem, ?_⟩
    rw [heq0, heq1]
    have h_sgn : fc1edTriHasDirEdge q (eqAt k') (eqAt (nextIdx k')) = eqFwd :=
      hSgnConst k'.val k'.isLt
    cases heq : eqFwd
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ht_init_M : t_init k' ∈ M.tets :=
        (htc_side k' (t_init k') (List.getElem_mem _)).2
      rw [hAnti (t_init k') ht_init_M (eqAt k') (eqAt (nextIdx k'))
            ((wc k')[0]'(hm_pos k')) (htet0_eq k'),
          h_sgn, heq]
      rfl
    · simp only [↓reduceIte]
      exact h_sgn.trans heq


theorem cut2ep_single_cycle_cone_cap_coherent_euler : ∀ (N : ℕ) (trisH : List (Finset (Fin N)))
      (oriH : List (Fin N × Fin N × Fin N))
      (eqV : List (Fin N)) (eqFwd : Bool),
      let E_cyc : Finset (Finset (Fin N)) :=
        (Finset.univ : Finset (Fin eqV.length)).image (fun k =>
          ({eqV[k.val]'k.isLt,
            eqV[(k.val + 1) % eqV.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
              Finset (Fin N)))
      3 ≤ eqV.length →
      eqV.Nodup →
      trisH.Nodup →
      (∀ f ∈ trisH, f.card = 3) →
      E_cyc ⊆ surf2Edges N trisH →
      (∀ e ∈ E_cyc, (trisH.filter (fun f => decide (e ⊆ f))).length = 1) →
      (∀ e ∈ surf2Edges N trisH, e ∉ E_cyc →
        (trisH.filter (fun f => decide (e ⊆ f))).length = 2) →
      (∀ v ∈ surf2Verts N trisH,
        let lkEdges := (trisH.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun z => ∃ s ∈ lkEdges, z ∈ s)
        IsSimpleGraphConn lkVerts lkEdges) →
      (∀ z ∈ surf2Verts N trisH,
        ∃ v_eq ∈ eqV, Relation.ReflTransGen (fun a c => ∃ f ∈ trisH, a ∈ f ∧ c ∈ f) z v_eq) →
      oriH.map (fun q => ({q.1, q.2.1, q.2.2} : Finset (Fin N))) = trisH →
      (∀ q₁ ∈ oriH, ∀ q₂ ∈ oriH, q₁ ≠ q₂ →
        ∀ x y : Fin N,
          ¬ (fc1edTriHasDirEdge q₁ x y = true ∧ fc1edTriHasDirEdge q₂ x y = true)) →
      (∀ k : Fin eqV.length,
        ∃ q ∈ oriH,
          if eqFwd then
            fc1edTriHasDirEdge q (eqV[k.val]'k.isLt)
              (eqV[(k.val + 1) % eqV.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) = true
          else
            fc1edTriHasDirEdge q
              (eqV[(k.val + 1) % eqV.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
              (eqV[k.val]'k.isLt) = true) →
      ∃ (C_cap : Finset (Fin (N + 1))) (tris_cap : List (Finset (Fin (N + 1)))),
        FC1EDCoherentOriSurf2 (N + 1) C_cap tris_cap ∧
        ((C_cap.card : ℤ) - ((surf2Edges (N + 1) tris_cap).card : ℤ) + (tris_cap.length : ℤ)) =
          (((surf2Verts N trisH).card : ℤ) - ((surf2Edges N trisH).card : ℤ) +
            (trisH.length : ℤ)) + 1 :=
by
  intro N trisH oriH eqV eqFwd E_cyc hLen3 hEqNodup hTrisNodup hCard3 hSubEdges hMult1 hMult2
    hLkConnH hReachEq hMapOri hNoDupOri hEqSign
  let d : ℕ := eqV.length
  have hd3 : 3 ≤ d := hLen3
  have hd_pos : 0 < d := by omega
  let old : Fin N → Fin (N + 1) := Fin.castSucc
  let p_cap : Fin (N + 1) := Fin.last N
  have hold_inj : Function.Injective old := Fin.castSucc_injective N
  have hold_ne_cap : ∀ x : Fin N, old x ≠ p_cap := Fin.castSucc_ne_last
  have hp_not_img : ∀ s : Finset (Fin N), p_cap ∉ s.image old := by
    intro s hm
    rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩
    exact hold_ne_cap x hx

  let v₀ : Fin d → Fin N := fun k => eqV[k.val]'k.isLt
  let v₁ : Fin d → Fin N := fun k =>
    eqV[(k.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
  let e_cyc : Fin d → Finset (Fin N) := fun k => {v₀ k, v₁ k}
  have hEcyc_eq : E_cyc = (Finset.univ : Finset (Fin d)).image e_cyc := rfl
  have hEcyc_mem : ∀ k : Fin d, e_cyc k ∈ E_cyc := fun k =>
    Finset.mem_image_of_mem e_cyc (Finset.mem_univ k)

  
  have hModNextNe : ∀ k : Fin d, (k.val + 1) % d ≠ k.val := by
    intro k
    have hk_lt : k.val < d := k.isLt
    by_cases hk1 : k.val + 1 < d
    · rw [Nat.mod_eq_of_lt hk1]; omega
    · have hk_eq : k.val + 1 = d := by omega
      rw [hk_eq, Nat.mod_self]; omega

  have hV0NeV1 : ∀ k : Fin d, v₀ k ≠ v₁ k := by
    intro k heq
    have hidx : k.val = (k.val + 1) % d := hEqNodup.getElem_inj_iff.mp heq
    exact hModNextNe k hidx.symm

  have hEcycCard : ∀ k : Fin d, (e_cyc k).card = 2 :=
    fun k => Finset.card_pair (hV0NeV1 k)

  have hV0Inj : Function.Injective v₀ := by
    intro k₁ k₂ heq
    exact Fin.ext (hEqNodup.getElem_inj_iff.mp heq)

  have hV1Inj : Function.Injective v₁ := by
    intro k₁ k₂ heq
    have hidx : (k₁.val + 1) % d = (k₂.val + 1) % d := hEqNodup.getElem_inj_iff.mp heq
    have hk1_lt : k₁.val < d := k₁.isLt
    have hk2_lt : k₂.val < d := k₂.isLt
    apply Fin.ext
    by_cases h1 : k₁.val + 1 < d <;> by_cases h2 : k₂.val + 1 < d
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hidx; omega
    · have he2 : k₂.val + 1 = d := by omega
      rw [Nat.mod_eq_of_lt h1, he2, Nat.mod_self] at hidx; omega
    · have he1 : k₁.val + 1 = d := by omega
      rw [he1, Nat.mod_self, Nat.mod_eq_of_lt h2] at hidx; omega
    · omega

  have hEcycInj : Function.Injective e_cyc := by
    intro k₁ k₂ heq
    have hm0 : v₀ k₁ ∈ e_cyc k₂ := by
      rw [← heq]
      exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hm0 with h00 | h01
    · exact hV0Inj h00
    · have h01' : v₀ k₁ = v₁ k₂ := Finset.mem_singleton.mp h01
      have hm1 : v₁ k₁ ∈ e_cyc k₂ := by
        rw [← heq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.mp hm1 with h10 | h11
      · have hidx1 : k₁.val = (k₂.val + 1) % d := hEqNodup.getElem_inj_iff.mp h01'
        have hidx2 : (k₁.val + 1) % d = k₂.val := hEqNodup.getElem_inj_iff.mp h10
        have hk1_lt : k₁.val < d := k₁.isLt
        have hk2_lt : k₂.val < d := k₂.isLt
        exfalso
        by_cases c1 : k₁.val + 1 < d <;> by_cases c2 : k₂.val + 1 < d
        · rw [Nat.mod_eq_of_lt c2] at hidx1
          rw [Nat.mod_eq_of_lt c1] at hidx2
          omega
        · have he2 : k₂.val + 1 = d := by omega
          rw [he2, Nat.mod_self] at hidx1
          rw [Nat.mod_eq_of_lt c1] at hidx2
          omega
        · have he1 : k₁.val + 1 = d := by omega
          rw [Nat.mod_eq_of_lt c2] at hidx1
          rw [he1, Nat.mod_self] at hidx2
          omega
        · have he1 : k₁.val + 1 = d := by omega
          rw [he1, Nat.mod_self] at hidx2
          omega
      · have h11' : v₁ k₁ = v₁ k₂ := Finset.mem_singleton.mp h11
        exact absurd (h01'.trans h11'.symm) (hV0NeV1 k₁)

  let k_prev : Fin d → Fin d := fun i =>
    if i.val = 0 then ⟨d - 1, by omega⟩ else ⟨i.val - 1, by omega⟩

  have hKprevNe : ∀ i : Fin d, k_prev i ≠ i := by
    intro i h
    have hv : (k_prev i).val = i.val := congrArg Fin.val h
    dsimp only [k_prev] at hv
    split_ifs at hv with hi0 <;> simp only at hv <;> omega

  have hModPred : ∀ (i k : Fin d), (k.val + 1) % d = i.val ↔ k = k_prev i := by
    intro i k
    have hk_lt : k.val < d := k.isLt
    have hi_lt : i.val < d := i.isLt
    rw [Fin.ext_iff]
    dsimp only [k_prev]
    by_cases hk1 : k.val + 1 < d <;> by_cases hi0 : i.val = 0
    · rw [Nat.mod_eq_of_lt hk1]; simp [hi0]; omega
    · rw [Nat.mod_eq_of_lt hk1]; simp [hi0]; omega
    · have hek : k.val + 1 = d := by omega
      rw [hek, Nat.mod_self]; simp [hi0]; omega
    · have hek : k.val + 1 = d := by omega
      rw [hek, Nat.mod_self]; simp [hi0]; omega

  have hMemEcycIff : ∀ (i k : Fin d), v₀ i ∈ e_cyc k ↔ (k = i ∨ k = k_prev i) := by
    intro i k
    simp only [e_cyc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h0 | h1)
      · exact Or.inl (hV0Inj h0).symm
      · have hidx : i.val = (k.val + 1) % d := hEqNodup.getElem_inj_iff.mp h1
        exact Or.inr ((hModPred i k).mp hidx.symm)
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · right
        have hidx : ((k_prev i).val + 1) % d = i.val := (hModPred i (k_prev i)).mpr rfl
        exact (hEqNodup.getElem_inj_iff.mpr hidx.symm)

  
  let tris_old : List (Finset (Fin (N + 1))) := trisH.map (fun f => f.image old)
  let f_cone : Fin d → Finset (Fin (N + 1)) := fun k => insert p_cap ((e_cyc k).image old)
  let tris_cone : List (Finset (Fin (N + 1))) := (List.finRange d).map f_cone
  let tris_cap : List (Finset (Fin (N + 1))) := tris_old ++ tris_cone
  let C_cap : Finset (Fin (N + 1)) := insert p_cap ((surf2Verts N trisH).image old)

  have hp_not_old : ∀ f' ∈ tris_old, p_cap ∉ f' := by
    intro f' hf'
    rcases List.mem_map.mp hf' with ⟨f, _, rfl⟩
    exact hp_not_img f

  have hp_mem_cone : ∀ f' ∈ tris_cone, p_cap ∈ f' := by
    intro f' hf'
    rcases List.mem_map.mp hf' with ⟨k, _, rfl⟩
    exact Finset.mem_insert_self _ _

  have hC_ne : C_cap.Nonempty := ⟨p_cap, Finset.mem_insert_self _ _⟩

  have htris_len : tris_cap.length = trisH.length + d := by
    simp [tris_cap, tris_old, tris_cone, d]

  have htris_ne : tris_cap ≠ [] := by
    apply List.ne_nil_of_length_pos
    omega

  have hf_cone_inj : Function.Injective f_cone := by
    intro k₁ k₂ heq
    have her : (f_cone k₁).erase p_cap = (f_cone k₂).erase p_cap := congrArg (·.erase p_cap) heq
    dsimp only [f_cone] at her
    rw [Finset.erase_insert (hp_not_img _), Finset.erase_insert (hp_not_img _)] at her
    exact hEcycInj (Finset.image_injective hold_inj her)

  have htris_nd : tris_cap.Nodup := by
    refine List.nodup_append.mpr ⟨hTrisNodup.map (Finset.image_injective hold_inj),
      (List.nodup_finRange d).map hf_cone_inj, ?_⟩
    intro f₁ hf₁ f₂ hf₂ heq
    subst heq
    exact hp_not_old f₁ hf₁ (hp_mem_cone f₁ hf₂)

  have hcard3_cap : ∀ f' ∈ tris_cap, f'.card = 3 := by
    intro f' hf'
    rcases List.mem_append.mp hf' with h_old | h_cone
    · rcases List.mem_map.mp h_old with ⟨f, hf, rfl⟩
      rw [Finset.card_image_of_injective f hold_inj]
      exact hCard3 f hf
    · rcases List.mem_map.mp h_cone with ⟨k, _, rfl⟩
      dsimp only [f_cone]
      rw [Finset.card_insert_of_notMem (hp_not_img _),
        Finset.card_image_of_injective _ hold_inj, hEcycCard k]

  have hEcycSubVerts : ∀ k : Fin d, e_cyc k ⊆ surf2Verts N trisH := by
    intro k x hx
    have he_edge : e_cyc k ∈ surf2Edges N trisH := hSubEdges (hEcyc_mem k)
    simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he_edge
    rcases he_edge.2 with ⟨f, hf, hsub⟩
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨f, hf, hsub hx⟩

  have hVerts_cap : surf2Verts (N + 1) tris_cap = C_cap := by
    ext w
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨f', hf', hw⟩
      rcases List.mem_append.mp hf' with h_old | h_cone
      · rcases List.mem_map.mp h_old with ⟨f, hf, rfl⟩
        rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, ?_, rfl⟩)
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨f, hf, hx⟩
      · rcases List.mem_map.mp h_cone with ⟨k, _, rfl⟩
        rcases Finset.mem_insert.mp hw with rfl | h_img
        · exact Finset.mem_insert_self _ _
        · rcases Finset.mem_image.mp h_img with ⟨x, hx, rfl⟩
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem old (hEcycSubVerts k hx))
    · intro hw
      rcases Finset.mem_insert.mp hw with rfl | h_img
      · let k₀ : Fin d := ⟨0, hd_pos⟩
        refine ⟨f_cone k₀, List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange k₀)),
          Finset.mem_insert_self _ _⟩
      · rcases Finset.mem_image.mp h_img with ⟨x, hx, rfl⟩
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨f, hf, hxf⟩
        exact ⟨f.image old, List.mem_append_left _ (List.mem_map_of_mem hf),
          Finset.mem_image_of_mem old hxf⟩

  let E_old : Finset (Finset (Fin (N + 1))) := (surf2Edges N trisH).image (fun e => e.image old)
  let r_edge : Fin d → Finset (Fin (N + 1)) := fun i => {p_cap, old (v₀ i)}
  let E_rad : Finset (Finset (Fin (N + 1))) := (Finset.univ : Finset (Fin d)).image r_edge

  have hDisjEdges : Disjoint E_old E_rad := by
    rw [Finset.disjoint_left]
    intro e' he_old he_rad
    rcases Finset.mem_image.mp he_old with ⟨e, _, rfl⟩
    rcases Finset.mem_image.mp he_rad with ⟨i, _, he_eq⟩
    have hp_in : p_cap ∈ e.image old := by
      rw [← he_eq]
      exact Finset.mem_insert_self _ _
    exact hp_not_img e hp_in

  have hEdgesEq : surf2Edges (N + 1) tris_cap = E_old ∪ E_rad := by
    ext e'
    simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨he'_card, f', hf', he'_sub⟩
      by_cases hp : p_cap ∈ e'
      · right
        have hf'_cone : f' ∈ tris_cone := by
          rcases List.mem_append.mp hf' with h_old | h_cone
          · exact absurd (he'_sub hp) (hp_not_old f' h_old)
          · exact h_cone
        rcases List.mem_map.mp hf'_cone with ⟨k, _, rfl⟩
        rcases Finset.card_eq_two.mp he'_card with ⟨a, b, hab, rfl⟩
        have h_other : ∃ w : Fin (N + 1), w ≠ p_cap ∧ ({a, b} : Finset (Fin (N + 1))) = {p_cap, w} := by
          rcases Finset.mem_insert.mp hp with rfl | hb_eq
          · exact ⟨b, hab.symm, rfl⟩
          · rw [Finset.mem_singleton] at hb_eq
            subst hb_eq
            exact ⟨a, hab, Finset.pair_comm a p_cap⟩
        rcases h_other with ⟨w, hw_ne, he'_pair⟩
        have hw_mem : w ∈ f_cone k := he'_sub (by rw [he'_pair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rcases Finset.mem_insert.mp hw_mem with hw_cap | hw_img
        · exact absurd hw_cap hw_ne
        · rcases Finset.mem_image.mp hw_img with ⟨x, hx, rfl⟩
          rw [he'_pair]
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
          · rw [Finset.mem_singleton] at hx1
            subst hx1
            let k' : Fin d := ⟨(k.val + 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
            exact Finset.mem_image.mpr ⟨k', Finset.mem_univ k', rfl⟩
      · left
        let e₀ : Finset (Fin N) := Finset.univ.filter (fun x : Fin N => old x ∈ e')
        have he₀_img : e₀.image old = e' := by
          ext w
          constructor
          · intro hw
            rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
            simp only [e₀, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact hx
          · intro hw
            by_cases hwN : w.val = N
            · have hw_cap : w = p_cap := Fin.ext hwN
              exact absurd (hw_cap ▸ hw) hp
            · have hw_lt : w.val < N := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ w.isLt) hwN
              let x : Fin N := ⟨w.val, hw_lt⟩
              have hwx : old x = w := Fin.ext rfl
              refine Finset.mem_image.mpr ⟨x, ?_, hwx⟩
              simp only [e₀, Finset.mem_filter, Finset.mem_univ, true_and]
              rwa [hwx]
        have he₀_card : e₀.card = 2 := by
          rw [← Finset.card_image_of_injective e₀ hold_inj, he₀_img, he'_card]
        refine Finset.mem_image.mpr ⟨e₀, ?_, he₀_img⟩
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨he₀_card, ?_⟩
        rcases List.mem_append.mp hf' with h_old | h_cone
        · rcases List.mem_map.mp h_old with ⟨f, hf, rfl⟩
          rw [← he₀_img] at he'_sub
          exact ⟨f, hf, (Finset.image_subset_image_iff hold_inj).mp he'_sub⟩
        · rcases List.mem_map.mp h_cone with ⟨k, _, rfl⟩
          have hsub_img : e₀.image old ⊆ (e_cyc k).image old := by
            intro z hz
            rw [he₀_img] at hz
            rcases Finset.mem_insert.mp (he'_sub hz) with rfl | hz'
            · exact absurd hz hp
            · exact hz'
          have hsub_cyc : e₀ ⊆ e_cyc k := (Finset.image_subset_image_iff hold_inj).mp hsub_img
          have he_edge : e_cyc k ∈ surf2Edges N trisH := hSubEdges (hEcyc_mem k)
          simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he_edge
          rcases he_edge.2 with ⟨f, hf, hfk⟩
          exact ⟨f, hf, hsub_cyc.trans hfk⟩
    · rintro (he_old | he_rad)
      · rcases Finset.mem_image.mp he_old with ⟨e₀, he₀, rfl⟩
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he₀
        rcases he₀ with ⟨he₀_card, f, hf, hsub⟩
        refine ⟨by rw [Finset.card_image_of_injective e₀ hold_inj]; exact he₀_card,
          f.image old, List.mem_append_left _ (List.mem_map_of_mem hf),
          Finset.image_subset_image hsub⟩
      · rcases Finset.mem_image.mp he_rad with ⟨i, _, rfl⟩
        refine ⟨Finset.card_pair (hold_ne_cap (v₀ i)).symm,
          f_cone i, List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i)), ?_⟩
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem old (Finset.mem_insert_self _ _))⟩

  have hEdge2_cap : ∀ e' ∈ surf2Edges (N + 1) tris_cap,
      (tris_cap.filter (fun f' => decide (e' ⊆ f'))).length = 2 := by
    intro e' he'
    have hsplit : (tris_cap.filter (fun f' => decide (e' ⊆ f'))).length =
        (tris_old.filter (fun f' => decide (e' ⊆ f'))).length +
        (tris_cone.filter (fun f' => decide (e' ⊆ f'))).length := by
      simp only [tris_cap, List.filter_append, List.length_append]
    rw [hsplit]
    rw [hEdgesEq, Finset.mem_union] at he'
    rcases he' with he_old | he_rad
    · rcases Finset.mem_image.mp he_old with ⟨e₀, he₀, rfl⟩
      have he₀_card : e₀.card = 2 := by
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he₀
        exact he₀.1
      have hOldCnt : (tris_old.filter (fun f' => decide (e₀.image old ⊆ f'))).length =
          (trisH.filter (fun f => decide (e₀ ⊆ f))).length := by
        dsimp only [tris_old]
        rw [List.filter_map, List.length_map]
        congr 1
        refine List.filter_congr fun f _ => ?_
        simp only [Function.comp_apply, decide_eq_decide]
        exact Finset.image_subset_image_iff hold_inj
      have hConeCnt : (tris_cone.filter (fun f' => decide (e₀.image old ⊆ f'))).length =
          ((List.finRange d).filter (fun k => decide (e₀ = e_cyc k))).length := by
        dsimp only [tris_cone]
        rw [List.filter_map, List.length_map]
        congr 1
        refine List.filter_congr fun k _ => ?_
        simp only [Function.comp_apply, decide_eq_decide]
        constructor
        · intro hsub
          have hsub_img : e₀.image old ⊆ (e_cyc k).image old := by
            intro z hz
            rcases Finset.mem_insert.mp (hsub hz) with rfl | hz'
            · exact absurd hz (hp_not_img e₀)
            · exact hz'
          have hsub_e : e₀ ⊆ e_cyc k := (Finset.image_subset_image_iff hold_inj).mp hsub_img
          exact Finset.eq_of_subset_of_card_le hsub_e (by rw [hEcycCard k, he₀_card])
        · rintro rfl
          exact Finset.subset_insert _ _
      rw [hOldCnt, hConeCnt]
      by_cases hmem : e₀ ∈ E_cyc
      · have h1 : (trisH.filter (fun f => decide (e₀ ⊆ f))).length = 1 := hMult1 e₀ hmem
        rcases Finset.mem_image.mp hmem with ⟨k₀, _, hk₀_eq⟩
        have hfilt_eq : (List.finRange d).filter (fun k => decide (e₀ = e_cyc k)) =
            (List.finRange d).filter (fun k => decide (k = k₀)) := by
          refine List.filter_congr fun k _ => ?_
          simp only [decide_eq_decide, ← hk₀_eq]
          exact ⟨fun h => (hEcycInj h).symm, fun h => h ▸ rfl⟩
        let L₁ := (List.finRange d).filter (fun k => decide (k = k₀))
        have hnd₁ : L₁.Nodup := (List.nodup_finRange d).filter _
        have htf₁ : L₁.toFinset = {k₀} := by
          ext k
          simp [L₁]
        have h2 : L₁.length = 1 := by
          rw [← List.toFinset_card_of_nodup hnd₁, htf₁, Finset.card_singleton]
        rw [h1, hfilt_eq, h2]
      · have h1 : (trisH.filter (fun f => decide (e₀ ⊆ f))).length = 2 := hMult2 e₀ he₀ hmem
        have hnil : (List.finRange d).filter (fun k => decide (e₀ = e_cyc k)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro k _
          simp only [decide_eq_true_eq]
          rintro rfl
          exact hmem (hEcyc_mem k)
        rw [h1, hnil]
        rfl
    · rcases Finset.mem_image.mp he_rad with ⟨i, _, rfl⟩
      have hOldZero : (tris_old.filter (fun f' => decide (r_edge i ⊆ f'))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro f' hf'
        simp only [decide_eq_true_eq]
        intro hsub
        exact hp_not_old f' hf' (hsub (Finset.mem_insert_self _ _))
      have hConeTwo : (tris_cone.filter (fun f' => decide (r_edge i ⊆ f'))).length = 2 := by
        dsimp only [tris_cone]
        rw [List.filter_map, List.length_map]
        have hfilt_eq : (List.finRange d).filter ((fun f' => decide (r_edge i ⊆ f')) ∘ f_cone) =
            (List.finRange d).filter (fun k => decide (k = i ∨ k = k_prev i)) := by
          refine List.filter_congr fun k _ => ?_
          simp only [Function.comp_apply, decide_eq_decide, r_edge, f_cone,
            Finset.insert_subset_iff, Finset.singleton_subset_iff]
          constructor
          · rintro ⟨_, hm⟩
            rcases Finset.mem_insert.mp hm with hcap | himg
            · exact absurd hcap (hold_ne_cap (v₀ i))
            · rcases Finset.mem_image.mp himg with ⟨x, hx, hxo⟩
              rw [hold_inj hxo] at hx
              exact (hMemEcycIff i k).mp hx
          · intro hor
            refine ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem ?_⟩
            exact Finset.mem_image_of_mem old ((hMemEcycIff i k).mpr hor)
        rw [hfilt_eq]
        let L₂ := (List.finRange d).filter (fun k => decide (k = i ∨ k = k_prev i))
        have hnd₂ : L₂.Nodup := (List.nodup_finRange d).filter _
        have htf₂ : L₂.toFinset = {i, k_prev i} := by
          ext k
          simp [L₂]
        rw [← List.toFinset_card_of_nodup hnd₂, htf₂]
        exact Finset.card_pair (hKprevNe i).symm
      rw [hOldZero, hConeTwo]

  have hC_card : C_cap.card = (surf2Verts N trisH).card + 1 := by
    dsimp only [C_cap]
    rw [Finset.card_insert_of_notMem (hp_not_img _), Finset.card_image_of_injective _ hold_inj]

  have hr_edge_inj : Function.Injective r_edge := by
    intro i₁ i₂ heq
    have her : (r_edge i₁).erase p_cap = (r_edge i₂).erase p_cap := congrArg (·.erase p_cap) heq
    dsimp only [r_edge] at her
    have hn1 : p_cap ∉ ({old (v₀ i₁)} : Finset (Fin (N + 1))) := by
      simp [(hold_ne_cap _).symm]
    have hn2 : p_cap ∉ ({old (v₀ i₂)} : Finset (Fin (N + 1))) := by
      simp [(hold_ne_cap _).symm]
    rw [Finset.erase_insert hn1, Finset.erase_insert hn2] at her
    exact hV0Inj (hold_inj (Finset.singleton_injective her))

  have hEdges_card : (surf2Edges (N + 1) tris_cap).card = (surf2Edges N trisH).card + d := by
    rw [hEdgesEq, Finset.card_union_of_disjoint hDisjEdges]
    have hc1 : E_old.card = (surf2Edges N trisH).card :=
      Finset.card_image_of_injective _ (Finset.image_injective hold_inj)
    have hc2 : E_rad.card = d := by
      dsimp only [E_rad]
      rw [Finset.card_image_of_injective _ hr_edge_inj, Finset.card_fin]
    rw [hc1, hc2]

  have hEulerEq : ((C_cap.card : ℤ) - ((surf2Edges (N + 1) tris_cap).card : ℤ) +
      (tris_cap.length : ℤ)) =
      (((surf2Verts N trisH).card : ℤ) - ((surf2Edges N trisH).card : ℤ) +
        (trisH.length : ℤ)) + 1 := by
    rw [hC_card, hEdges_card, htris_len]
    omega

  
  have hConnOfHub : ∀ {M : ℕ} (V : Finset (Fin M)) (E : List (Finset (Fin M))) (hub : Fin M),
      hub ∈ V →
      (∀ z ∈ V, Relation.ReflTransGen (fun a b => ∃ c ∈ E, a ∈ c ∧ b ∈ c) z hub) →
      IsSimpleGraphConn V E := by
    intro M V E hub hhub hReach
    have hSymm : ∀ {x y : Fin M},
        Relation.ReflTransGen (fun a b => ∃ c ∈ E, a ∈ c ∧ b ∈ c) x y →
        Relation.ReflTransGen (fun a b => ∃ c ∈ E, a ∈ c ∧ b ∈ c) y x := by
      intro x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ⟨c, hc, ha, hb⟩
        exact Relation.ReflTransGen.head ⟨c, hc, hb, ha⟩ ih
    exact ⟨⟨hub, hhub⟩, fun u hu v hv => (hReach u hu).trans (hSymm (hReach v hv))⟩

  have hLkProps_cap : ∀ w ∈ surf2Verts (N + 1) tris_cap,
      let lkEdges := (tris_cap.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
    intro w hw lkEdges lkVerts
    have hw_C : w ∈ C_cap := hVerts_cap ▸ hw
    refine ⟨?_, ?_⟩
    · 
      rcases Finset.mem_insert.mp hw_C with rfl | hw_img
      · 
        let k₀ : Fin d := ⟨0, hd_pos⟩
        let hub : Fin (N + 1) := old (v₀ k₀)
        have hConeLkEdge : ∀ k : Fin d, f_cone k \ {p_cap} ∈ lkEdges := by
          intro k
          refine List.mem_map.mpr ⟨f_cone k, List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
          · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange k))
          · exact decide_eq_true (Finset.mem_insert_self _ _)
        have hV0_in_lk : ∀ k : Fin d, old (v₀ k) ∈ f_cone k \ {p_cap} := by
          intro k
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem old (Finset.mem_insert_self _ _)), ?_⟩
          simp [hold_ne_cap (v₀ k)]
        have hV1_in_lk : ∀ k : Fin d, old (v₁ k) ∈ f_cone k \ {p_cap} := by
          intro k
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem old (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))), ?_⟩
          simp [hold_ne_cap (v₁ k)]
        have hhub_mem : hub ∈ lkVerts := by
          simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨f_cone k₀ \ {p_cap}, hConeLkEdge k₀, hV0_in_lk k₀⟩
        have hReachIdx : ∀ (m : ℕ) (hm : m < d),
            Relation.ReflTransGen (fun a b => ∃ c ∈ lkEdges, a ∈ c ∧ b ∈ c)
              (old (eqV[m]'hm)) hub := by
          intro m
          induction m with
          | zero =>
            intro _
            exact Relation.ReflTransGen.refl
          | succ m ih =>
            intro hm1
            have hm : m < d := Nat.lt_of_succ_lt hm1
            let k : Fin d := ⟨m, hm⟩
            have hmod : (k.val + 1) % d = m + 1 := Nat.mod_eq_of_lt hm1
            have hv1_eq : old (v₁ k) = old (eqV[m + 1]'hm1) := by
              dsimp only [v₁]
              simp only [hmod]
            have hstep : ∃ c ∈ lkEdges, old (eqV[m + 1]'hm1) ∈ c ∧ old (eqV[m]'hm) ∈ c := by
              refine ⟨f_cone k \ {p_cap}, hConeLkEdge k, ?_, hV0_in_lk k⟩
              rw [← hv1_eq]
              exact hV1_in_lk k
            exact Relation.ReflTransGen.head hstep (ih hm)
        refine hConnOfHub lkVerts lkEdges hub hhub_mem ?_
        intro z hz
        simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        rcases hz with ⟨s', hs', hzs'⟩
        rcases List.mem_map.mp hs' with ⟨f', hf'_filt, rfl⟩
        rcases List.mem_filter.mp hf'_filt with ⟨hf'_mem, hp_in_f'⟩
        rw [decide_eq_true_eq] at hp_in_f'
        rcases Finset.mem_sdiff.mp hzs' with ⟨hz_f', hz_ne_p⟩
        rw [Finset.mem_singleton] at hz_ne_p
        have hf'_cone : f' ∈ tris_cone := by
          rcases List.mem_append.mp hf'_mem with h_old | h_cone
          · exact absurd hp_in_f' (hp_not_old f' h_old)
          · exact h_cone
        rcases List.mem_map.mp hf'_cone with ⟨k, _, rfl⟩
        rcases Finset.mem_insert.mp hz_f' with rfl | hz_img
        · exact absurd rfl hz_ne_p
        · rcases Finset.mem_image.mp hz_img with ⟨x, hx, rfl⟩
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact hReachIdx k.val k.isLt
          · rw [Finset.mem_singleton] at hx1
            subst hx1
            exact hReachIdx ((k.val + 1) % d) (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      · 
        rcases Finset.mem_image.mp hw_img with ⟨v, hv, rfl⟩
        let lkE_v := (trisH.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkV_v := Finset.univ.filter (fun z => ∃ s ∈ lkE_v, z ∈ s)
        have hConn_v : IsSimpleGraphConn lkV_v lkE_v := hLkConnH v hv
        have hLiftEdge : ∀ s ∈ lkE_v, ∃ s' ∈ lkEdges, ∀ a ∈ s, old a ∈ s' := by
          intro s hs
          rcases List.mem_map.mp hs with ⟨f, hf_filt, rfl⟩
          rcases List.mem_filter.mp hf_filt with ⟨hf_mem, hv_f⟩
          rw [decide_eq_true_eq] at hv_f
          refine ⟨(f.image old) \ {old v}, ?_, ?_⟩
          · refine List.mem_map.mpr ⟨f.image old, List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
            · exact List.mem_append_left _ (List.mem_map_of_mem hf_mem)
            · exact decide_eq_true (Finset.mem_image_of_mem old hv_f)
          · intro a ha
            rcases Finset.mem_sdiff.mp ha with ⟨ha_f, ha_ne⟩
            rw [Finset.mem_singleton] at ha_ne
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem old ha_f, ?_⟩
            rw [Finset.mem_singleton]
            exact fun h_eq => ha_ne (hold_inj h_eq)
        have hLiftVert : ∀ u ∈ lkV_v, old u ∈ lkVerts := by
          intro u hu
          simp only [lkV_v, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          rcases hu with ⟨s, hs, hus⟩
          rcases hLiftEdge s hs with ⟨s', hs', hsub⟩
          simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨s', hs', hsub u hus⟩
        have hLiftWalk : ∀ {u₁ u₂ : Fin N},
            Relation.ReflTransGen (fun a b => ∃ s ∈ lkE_v, a ∈ s ∧ b ∈ s) u₁ u₂ →
            Relation.ReflTransGen (fun a b => ∃ s' ∈ lkEdges, a ∈ s' ∧ b ∈ s') (old u₁) (old u₂) := by
          intro u₁ u₂ hwk
          induction hwk with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hstep ih =>
            rcases hstep with ⟨s, hs, ha, hb⟩
            rcases hLiftEdge s hs with ⟨s', hs', hsub⟩
            exact Relation.ReflTransGen.tail ih ⟨s', hs', hsub _ ha, hsub _ hb⟩
        have hCycMemLkV : ∀ (j : Fin d) (u : Fin N),
            v ∈ e_cyc j → u ∈ e_cyc j → u ≠ v → u ∈ lkV_v := by
          intro j u hv_j hu_j huv
          have he_edge : e_cyc j ∈ surf2Edges N trisH := hSubEdges (hEcyc_mem j)
          simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he_edge
          rcases he_edge.2 with ⟨f_j, hf_j, hsub_j⟩
          simp only [lkV_v, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨f_j \ {v}, List.mem_map.mpr ⟨f_j, List.mem_filter.mpr
            ⟨hf_j, decide_eq_true (hsub_j hv_j)⟩, rfl⟩, ?_⟩
          exact Finset.mem_sdiff.mpr ⟨hsub_j hu_j, Finset.notMem_singleton.mpr huv⟩
        by_cases hv_eq : v ∈ eqV
        · 
          rcases List.mem_iff_getElem.mp hv_eq with ⟨k_idx, hk_idx, hk_val⟩
          let k : Fin d := ⟨k_idx, hk_idx⟩
          have hv0_k : v₀ k = v := hk_val
          let u₀ : Fin N := v₁ k
          have hu₀_ne : u₀ ≠ v := by
            rw [← hv0_k]
            exact (hV0NeV1 k).symm
          have hu₀_lkV : u₀ ∈ lkV_v := by
            refine hCycMemLkV k u₀ ?_ ?_ hu₀_ne
            · rw [← hv0_k]; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hhub_mem : old u₀ ∈ lkVerts := hLiftVert u₀ hu₀_lkV
          have hCapStep : Relation.ReflTransGen (fun a b => ∃ s' ∈ lkEdges, a ∈ s' ∧ b ∈ s')
              p_cap (old u₀) := by
            refine Relation.ReflTransGen.single ⟨f_cone k \ {old v}, ?_, ?_, ?_⟩
            · refine List.mem_map.mpr ⟨f_cone k, List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
              · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange k))
              · refine decide_eq_true (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v, ?_, rfl⟩))
                rw [← hv0_k]; exact Finset.mem_insert_self _ _
            · refine Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, ?_⟩
              exact Finset.notMem_singleton.mpr (hold_ne_cap v).symm
            · refine Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem old (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))), ?_⟩
              exact Finset.notMem_singleton.mpr (fun h => hu₀_ne (hold_inj h))
          refine hConnOfHub lkVerts lkEdges (old u₀) hhub_mem ?_
          intro z hz
          simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          rcases hz with ⟨s', hs', hzs'⟩
          rcases List.mem_map.mp hs' with ⟨f', hf'_filt, rfl⟩
          rcases List.mem_filter.mp hf'_filt with ⟨hf'_mem, hv_in_f'⟩
          rw [decide_eq_true_eq] at hv_in_f'
          rcases Finset.mem_sdiff.mp hzs' with ⟨hz_f', hz_ne_v⟩
          rw [Finset.mem_singleton] at hz_ne_v
          rcases List.mem_append.mp hf'_mem with h_old | h_cone
          · rcases List.mem_map.mp h_old with ⟨f, hf, rfl⟩
            rcases Finset.mem_image.mp hv_in_f' with ⟨v', hv'_f, hv'_eq⟩
            have rfl_v : v' = v := hold_inj hv'_eq
            subst rfl_v
            rcases Finset.mem_image.mp hz_f' with ⟨u, hu_f, rfl⟩
            have hu_ne : u ≠ v' := fun h => hz_ne_v (congrArg old h)
            have hu_lkV : u ∈ lkV_v := by
              simp only [lkV_v, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨f \ {v'}, List.mem_map.mpr ⟨f, List.mem_filter.mpr
                ⟨hf, decide_eq_true hv'_f⟩, rfl⟩,
                Finset.mem_sdiff.mpr ⟨hu_f, Finset.notMem_singleton.mpr hu_ne⟩⟩
            exact hLiftWalk (hConn_v.2 u hu_lkV u₀ hu₀_lkV)
          · rcases List.mem_map.mp h_cone with ⟨j, _, rfl⟩
            have hv_cyc : v ∈ e_cyc j := by
              rcases Finset.mem_insert.mp hv_in_f' with hcap | himg
              · exact absurd hcap (hold_ne_cap v)
              · rcases Finset.mem_image.mp himg with ⟨v', hv', hveq⟩
                rwa [← hold_inj hveq]
            rcases Finset.mem_insert.mp hz_f' with rfl | hz_img
            · exact hCapStep
            · rcases Finset.mem_image.mp hz_img with ⟨u, hu_j, rfl⟩
              have hu_ne : u ≠ v := fun h => hz_ne_v (congrArg old h)
              have hu_lkV : u ∈ lkV_v := hCycMemLkV j u hv_cyc hu_j hu_ne
              exact hLiftWalk (hConn_v.2 u hu_lkV u₀ hu₀_lkV)
        · 
          rcases hConn_v.1 with ⟨u₀, hu₀_lkV⟩
          have hhub_mem : old u₀ ∈ lkVerts := hLiftVert u₀ hu₀_lkV
          refine hConnOfHub lkVerts lkEdges (old u₀) hhub_mem ?_
          intro z hz
          simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          rcases hz with ⟨s', hs', hzs'⟩
          rcases List.mem_map.mp hs' with ⟨f', hf'_filt, rfl⟩
          rcases List.mem_filter.mp hf'_filt with ⟨hf'_mem, hv_in_f'⟩
          rw [decide_eq_true_eq] at hv_in_f'
          rcases Finset.mem_sdiff.mp hzs' with ⟨hz_f', hz_ne_v⟩
          rw [Finset.mem_singleton] at hz_ne_v
          rcases List.mem_append.mp hf'_mem with h_old | h_cone
          · rcases List.mem_map.mp h_old with ⟨f, hf, rfl⟩
            rcases Finset.mem_image.mp hv_in_f' with ⟨v', hv'_f, hv'_eq⟩
            have rfl_v : v' = v := hold_inj hv'_eq
            subst rfl_v
            rcases Finset.mem_image.mp hz_f' with ⟨u, hu_f, rfl⟩
            have hu_ne : u ≠ v' := fun h => hz_ne_v (congrArg old h)
            have hu_lkV : u ∈ lkV_v := by
              simp only [lkV_v, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨f \ {v'}, List.mem_map.mpr ⟨f, List.mem_filter.mpr
                ⟨hf, decide_eq_true hv'_f⟩, rfl⟩,
                Finset.mem_sdiff.mpr ⟨hu_f, Finset.notMem_singleton.mpr hu_ne⟩⟩
            exact hLiftWalk (hConn_v.2 u hu_lkV u₀ hu₀_lkV)
          · exfalso
            rcases List.mem_map.mp h_cone with ⟨j, _, rfl⟩
            rcases Finset.mem_insert.mp hv_in_f' with hcap | himg
            · exact hold_ne_cap v hcap
            · rcases Finset.mem_image.mp himg with ⟨v', hv', hveq⟩
              have rfl_v : v' = v := hold_inj hveq
              subst rfl_v
              rcases Finset.mem_insert.mp hv' with rfl | hv1
              · exact hv_eq (List.getElem_mem _)
              · rw [Finset.mem_singleton] at hv1
                rw [hv1] at hv_eq
                exact hv_eq (List.getElem_mem _)
    · 
      intro u' hu'
      simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hu'
      rcases hu' with ⟨s₀, hs₀, hu'_s₀⟩
      rcases List.mem_map.mp hs₀ with ⟨f₀, hf₀_filt, rfl⟩
      rcases List.mem_filter.mp hf₀_filt with ⟨hf₀_mem, hw_f₀⟩
      rw [decide_eq_true_eq] at hw_f₀
      rcases Finset.mem_sdiff.mp hu'_s₀ with ⟨hu'_f₀, hu'_ne_w⟩
      rw [Finset.mem_singleton] at hu'_ne_w
      have he_pair : ({w, u'} : Finset (Fin (N + 1))) ∈ surf2Edges (N + 1) tris_cap := by
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Finset.card_pair (Ne.symm hu'_ne_w), f₀, hf₀_mem, ?_⟩
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hw_f₀, hu'_f₀⟩
      have hDeg : (lkEdges.filter (fun s => decide (u' ∈ s))).length =
          (tris_cap.filter (fun f => decide (({w, u'} : Finset (Fin (N + 1))) ⊆ f))).length := by
        dsimp only [lkEdges]
        rw [List.filter_map, List.length_map, List.filter_filter]
        congr 1
        refine List.filter_congr fun f _ => ?_
        rw [Bool.eq_iff_iff]
        simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
          Finset.mem_sdiff, Finset.mem_singleton, Finset.insert_subset_iff,
          Finset.singleton_subset_iff]
        exact ⟨fun ⟨⟨hu, _⟩, hw⟩ => ⟨hw, hu⟩, fun ⟨hw, hu⟩ => ⟨⟨hu, hu'_ne_w⟩, hw⟩⟩
      rw [hDeg]
      exact hEdge2_cap {w, u'} he_pair

  have hGlobConn_cap : IsSimpleGraphConn C_cap tris_cap := by
    have hLiftGlob : ∀ {a b : Fin N},
        Relation.ReflTransGen (fun x y => ∃ f ∈ trisH, x ∈ f ∧ y ∈ f) a b →
        Relation.ReflTransGen (fun x y => ∃ f' ∈ tris_cap, x ∈ f' ∧ y ∈ f') (old a) (old b) := by
      intro a b hwk
      induction hwk with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ⟨f, hf, ha, hb⟩
        exact Relation.ReflTransGen.tail ih
          ⟨f.image old, List.mem_append_left _ (List.mem_map_of_mem hf),
            Finset.mem_image_of_mem old ha, Finset.mem_image_of_mem old hb⟩
    refine hConnOfHub C_cap tris_cap p_cap (Finset.mem_insert_self _ _) ?_
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw_img
    · exact Relation.ReflTransGen.refl
    · rcases Finset.mem_image.mp hw_img with ⟨z, hz, rfl⟩
      rcases hReachEq z hz with ⟨v_eq, hv_eq_mem, hwk⟩
      rcases List.mem_iff_getElem.mp hv_eq_mem with ⟨k_idx, hk_idx, hk_eq⟩
      let k : Fin d := ⟨k_idx, hk_idx⟩
      have hstep : ∃ f' ∈ tris_cap, old v_eq ∈ f' ∧ p_cap ∈ f' := by
        refine ⟨f_cone k, List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange k)),
          ?_, Finset.mem_insert_self _ _⟩
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v₀ k, Finset.mem_insert_self _ _, ?_⟩)
        exact congrArg old hk_eq
      exact Relation.ReflTransGen.tail (hLiftGlob hwk) hstep

  
  let mapTriOld : Fin N × Fin N × Fin N → Fin (N + 1) × Fin (N + 1) × Fin (N + 1) :=
    fun q => (old q.1, old q.2.1, old q.2.2)
  let ori_old : List (Fin (N + 1) × Fin (N + 1) × Fin (N + 1)) := oriH.map mapTriOld
  let q_cone : Fin d → Fin (N + 1) × Fin (N + 1) × Fin (N + 1) := fun k =>
    if eqFwd then (p_cap, old (v₁ k), old (v₀ k)) else (p_cap, old (v₀ k), old (v₁ k))
  let ori_cone : List (Fin (N + 1) × Fin (N + 1) × Fin (N + 1)) := (List.finRange d).map q_cone
  let ori_cap : List (Fin (N + 1) × Fin (N + 1) × Fin (N + 1)) := ori_old ++ ori_cone

  have hMap_cap : ori_cap.map (fun P => ({P.1, P.2.1, P.2.2} : Finset (Fin (N + 1)))) = tris_cap := by
    dsimp only [ori_cap, tris_cap]
    rw [List.map_append]
    congr 1
    · dsimp only [ori_old, tris_old, mapTriOld]
      rw [List.map_map, ← hMapOri, List.map_map]
      refine List.map_congr_left fun q _ => ?_
      simp [Finset.image_insert, Finset.image_singleton]
    · dsimp only [ori_cone, tris_cone]
      rw [List.map_map]
      refine List.map_congr_left fun k _ => ?_
      dsimp only [Function.comp_apply, q_cone, f_cone, e_cyc]
      cases eqFwd
      · simp [Finset.image_insert, Finset.image_singleton]
      · simp [Finset.image_insert, Finset.image_singleton, Finset.pair_comm]

  let triSet : Fin N × Fin N × Fin N → Finset (Fin N) := fun q => {q.1, q.2.1, q.2.2}

  have hTriCard3 : ∀ q ∈ oriH, (triSet q).card = 3 := by
    intro q hq
    have hmem : triSet q ∈ trisH := by
      rw [← hMapOri]
      exact List.mem_map_of_mem hq
    exact hCard3 (triSet q) hmem

  have hTriDist : ∀ q ∈ oriH, q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2 ∧ q.2.2 ≠ q.1 := by
    intro q hq
    have hc := hTriCard3 q hq
    refine ⟨?_, ?_, ?_⟩
    · intro h12
      have heq : triSet q = {q.2.1, q.2.2} := by ext z; simp [triSet, h12]
      rw [heq] at hc
      have hle := Finset.card_le_two (a := q.2.1) (b := q.2.2)
      omega
    · intro h23
      have heq : triSet q = {q.1, q.2.2} := by ext z; simp [triSet, h23]
      rw [heq] at hc
      have hle := Finset.card_le_two (a := q.1) (b := q.2.2)
      omega
    · intro h31
      have heq : triSet q = {q.1, q.2.1} := by
        ext z; simp [triSet, h31]; tauto
      rw [heq] at hc
      have hle := Finset.card_le_two (a := q.1) (b := q.2.1)
      omega

  have hDirAsymm : ∀ q ∈ oriH, ∀ x y : Fin N,
      fc1edTriHasDirEdge q x y = true → fc1edTriHasDirEdge q y x = true → False := by
    intro q hq x y h1 h2
    obtain ⟨hab, hbc, hca⟩ := hTriDist q hq
    rcases of_decide_eq_true h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases of_decide_eq_true h2 with ⟨he1, he2⟩ | ⟨he1, he2⟩ | ⟨he1, he2⟩
    · exact hab he2
    · exact hca he2.symm
    · exact hbc he1
    · exact hca he1
    · exact hbc he2
    · exact hab he2.symm
    · exact hbc he2.symm
    · exact hab he1
    · exact hca he2

  have hDirSub : ∀ (q : Fin N × Fin N × Fin N) (x y : Fin N),
      fc1edTriHasDirEdge q x y = true → ({x, y} : Finset (Fin N)) ⊆ triSet q := by
    intro q x y hd
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    rcases of_decide_eq_true hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [triSet]

  have hUniqueBdryOri : ∀ (k : Fin d) (q₁ q₂ : Fin N × Fin N × Fin N),
      q₁ ∈ oriH → q₂ ∈ oriH → e_cyc k ⊆ triSet q₁ → e_cyc k ⊆ triSet q₂ → q₁ = q₂ := by
    intro k q₁ q₂ hq₁ hq₂ hs₁ hs₂
    let L := oriH.filter (fun q => decide (e_cyc k ⊆ triSet q))
    have hL_len : L.length = 1 := by
      have hm : (L.map triSet).length = L.length := List.length_map _
      rw [← hm]
      have hfm : L.map triSet = (oriH.map triSet).filter (fun f => decide (e_cyc k ⊆ f)) :=
        (@List.filter_map _ _ triSet (fun f => decide (e_cyc k ⊆ f)) oriH).symm
      rw [hfm]
      have hmo : oriH.map triSet = trisH := hMapOri
      rw [hmo]
      exact hMult1 (e_cyc k) (hEcyc_mem k)
    have hm₁ : q₁ ∈ L := List.mem_filter.mpr ⟨hq₁, decide_eq_true hs₁⟩
    have hm₂ : q₂ ∈ L := List.mem_filter.mpr ⟨hq₂, decide_eq_true hs₂⟩
    match hL_eq : L with
    | [] => simp at hL_len
    | [q_only] =>
      rw [List.mem_singleton] at hm₁ hm₂
      exact hm₁.trans hm₂.symm
    | _ :: _ :: _ =>
      simp at hL_len

  have hDirOldExtract : ∀ (q : Fin N × Fin N × Fin N) (u v : Fin (N + 1)),
      fc1edTriHasDirEdge (mapTriOld q) u v = true →
      ∃ x y : Fin N, u = old x ∧ v = old y ∧ fc1edTriHasDirEdge q x y = true := by
    intro q u v hd
    rcases of_decide_eq_true hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨q.1, q.2.1, rfl, rfl, decide_eq_true (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨q.2.1, q.2.2, rfl, rfl, decide_eq_true (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨q.2.2, q.1, rfl, rfl, decide_eq_true (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

  have hDirOldPull : ∀ (q : Fin N × Fin N × Fin N) (x y : Fin N),
      fc1edTriHasDirEdge (mapTriOld q) (old x) (old y) = true →
      fc1edTriHasDirEdge q x y = true := by
    intro q x y hd
    rcases of_decide_eq_true hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact decide_eq_true (Or.inl ⟨hold_inj h1, hold_inj h2⟩)
    · exact decide_eq_true (Or.inr (Or.inl ⟨hold_inj h1, hold_inj h2⟩))
    · exact decide_eq_true (Or.inr (Or.inr ⟨hold_inj h1, hold_inj h2⟩))

  have hRefuteOldCone : ∀ (q : Fin N × Fin N × Fin N) (k : Fin d) (u v : Fin (N + 1)),
      q ∈ oriH →
      fc1edTriHasDirEdge (mapTriOld q) u v = true →
      fc1edTriHasDirEdge (q_cone k) u v = true →
      False := by
    intro q k u v hq hd_old hd_cone
    rcases hDirOldExtract q u v hd_old with ⟨x, y, rfl, rfl, hq_xy⟩
    obtain ⟨q₀, hq₀, hsign⟩ := hEqSign k
    cases eqFwd with
    | false =>
      dsimp only [q_cone] at hd_cone
      simp only [Bool.false_eq_true, ↓reduceIte] at hd_cone hsign
      rcases of_decide_eq_true hd_cone with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩
      · exact hold_ne_cap x h1
      · have rx : x = v₀ k := hold_inj h1
        have ry : y = v₁ k := hold_inj h2
        subst rx ry
        have hsub_q : e_cyc k ⊆ triSet q := hDirSub q (v₀ k) (v₁ k) hq_xy
        have hsub_q₀ : e_cyc k ⊆ triSet q₀ := by
          have hs := hDirSub q₀ (v₁ k) (v₀ k) hsign
          rwa [Finset.pair_comm] at hs
        have hqq₀ : q = q₀ := hUniqueBdryOri k q q₀ hq hq₀ hsub_q hsub_q₀
        subst hqq₀
        exact hDirAsymm q hq (v₀ k) (v₁ k) hq_xy hsign
      · exact hold_ne_cap y h2
    | true =>
      dsimp only [q_cone] at hd_cone
      simp only [↓reduceIte] at hd_cone hsign
      rcases of_decide_eq_true hd_cone with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩
      · exact hold_ne_cap x h1
      · have rx : x = v₁ k := hold_inj h1
        have ry : y = v₀ k := hold_inj h2
        subst rx ry
        have hsub_q : e_cyc k ⊆ triSet q := by
          have hs := hDirSub q (v₁ k) (v₀ k) hq_xy
          rwa [Finset.pair_comm] at hs
        have hsub_q₀ : e_cyc k ⊆ triSet q₀ := hDirSub q₀ (v₀ k) (v₁ k) hsign
        have hqq₀ : q = q₀ := hUniqueBdryOri k q q₀ hq hq₀ hsub_q hsub_q₀
        subst hqq₀
        exact hDirAsymm q hq (v₁ k) (v₀ k) hq_xy hsign
      · exact hold_ne_cap y h2

  have hNoDup_cap : ∀ P₁ ∈ ori_cap, ∀ P₂ ∈ ori_cap, P₁ ≠ P₂ →
      ∀ u v : Fin (N + 1),
        ¬ (fc1edTriHasDirEdge P₁ u v = true ∧ fc1edTriHasDirEdge P₂ u v = true) := by
    intro P₁ hP₁ P₂ hP₂ hne u v ⟨hd₁, hd₂⟩
    rcases List.mem_append.mp hP₁ with h1_old | h1_cone <;>
      rcases List.mem_append.mp hP₂ with h2_old | h2_cone
    · 
      rcases List.mem_map.mp h1_old with ⟨q₁, hq₁, rfl⟩
      rcases List.mem_map.mp h2_old with ⟨q₂, hq₂, rfl⟩
      have hq_ne : q₁ ≠ q₂ := fun h => hne (congrArg mapTriOld h)
      rcases hDirOldExtract q₁ u v hd₁ with ⟨x, y, rfl, rfl, hq₁_xy⟩
      have hq₂_xy : fc1edTriHasDirEdge q₂ x y = true := hDirOldPull q₂ x y hd₂
      exact hNoDupOri q₁ hq₁ q₂ hq₂ hq_ne x y ⟨hq₁_xy, hq₂_xy⟩
    · 
      rcases List.mem_map.mp h1_old with ⟨q₁, hq₁, rfl⟩
      rcases List.mem_map.mp h2_cone with ⟨k₂, _, rfl⟩
      exact hRefuteOldCone q₁ k₂ u v hq₁ hd₁ hd₂
    · 
      rcases List.mem_map.mp h1_cone with ⟨k₁, _, rfl⟩
      rcases List.mem_map.mp h2_old with ⟨q₂, hq₂, rfl⟩
      exact hRefuteOldCone q₂ k₁ u v hq₂ hd₂ hd₁
    · 
      rcases List.mem_map.mp h1_cone with ⟨k₁, _, rfl⟩
      rcases List.mem_map.mp h2_cone with ⟨k₂, _, rfl⟩
      have hk_ne : k₁ ≠ k₂ := fun h => hne (congrArg q_cone h)
      cases eqFwd with
      | false =>
        dsimp only [q_cone] at hd₁ hd₂
        simp only [Bool.false_eq_true, ↓reduceIte] at hd₁ hd₂
        rcases of_decide_eq_true hd₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases of_decide_eq_true hd₂ with ⟨he1, he2⟩ | ⟨he1, he2⟩ | ⟨he1, he2⟩
        · exact hk_ne (hV0Inj (hold_inj he2))
        · exact hold_ne_cap (v₀ k₂) he1.symm
        · exact hold_ne_cap (v₁ k₂) he1.symm
        · exact hold_ne_cap (v₀ k₁) he1
        · exact hk_ne (hV0Inj (hold_inj he1))
        · exact hold_ne_cap (v₁ k₁) he2
        · exact hold_ne_cap (v₁ k₁) he1
        · exact hold_ne_cap (v₁ k₂) he2.symm
        · exact hk_ne (hV1Inj (hold_inj he1))
      | true =>
        dsimp only [q_cone] at hd₁ hd₂
        simp only [↓reduceIte] at hd₁ hd₂
        rcases of_decide_eq_true hd₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases of_decide_eq_true hd₂ with ⟨he1, he2⟩ | ⟨he1, he2⟩ | ⟨he1, he2⟩
        · exact hk_ne (hV1Inj (hold_inj he2))
        · exact hold_ne_cap (v₁ k₂) he1.symm
        · exact hold_ne_cap (v₀ k₂) he1.symm
        · exact hold_ne_cap (v₁ k₁) he1
        · exact hk_ne (hV1Inj (hold_inj he1))
        · exact hold_ne_cap (v₀ k₁) he2
        · exact hold_ne_cap (v₀ k₁) he1
        · exact hold_ne_cap (v₀ k₂) he2.symm
        · exact hk_ne (hV0Inj (hold_inj he1))

  exact ⟨C_cap, tris_cap,
    ⟨hC_ne, ⟨htris_ne, htris_nd, hcard3_cap, hEdge2_cap, hLkProps_cap⟩,
      hVerts_cap, hGlobConn_cap, ⟨ori_cap, hMap_cap, hNoDup_cap⟩⟩,
    hEulerEq⟩


theorem cut2ep_link_hemi_off_eq_euler_one : (∀ (N : ℕ) (C : Finset (Fin N)) (trisC : List (Finset (Fin N))),
      FC1EDCoherentOriSurf2 N C trisC →
      let chi : ℤ := (C.card : ℤ) - ((surf2Edges N trisC).card : ℤ) + (trisC.length : ℤ)
      Even chi ∧ chi ≤ 2) →
    ∀ (M : ZHCombMan3) (c₁ : ℝ) (h_ext : Fin M.n → ℝ)
      (S : PBTCCombSurf2) (ι_S : Fin S.n → Fin M.n)
      (usOf : Fin S.n → List (Fin S.n))
      (tChainOf : Fin S.n → Fin S.n → Bool → List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
      (wChainOf : Fin S.n → Fin S.n → Bool → List (Fin M.n))
      (u : Fin S.n) (b : Bool)
      (tets_ub : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n)),
      let V_S := Finset.univ.image ι_S
      let u_hat := ι_S u
      IsFC1CombMan3 M →
      IsPBTCClosedOrientSurf2 S →
      Function.Injective ι_S →
      (∀ i : Fin S.n, ∀ f_b : Finset (Fin M.n), M.isBdryFace f_b → ι_S i ∉ f_b) →
      (∀ t ∈ M.tets, ¬ (zhTetFinset t ⊆ V_S)) →
      (∀ e : Finset (Fin M.n), e.card = 2 → e ⊆ V_S →
        (∃ t ∈ M.tets, e ⊆ zhTetFinset t) → ∃ f ∈ S.tris, e ⊆ (pbtcTriFinset f).image ι_S) →
      (∀ g : Finset (Fin M.n), g.card = 3 → g ⊆ V_S →
        (∃ t ∈ M.tets, g ⊆ zhTetFinset t) → ∃ f ∈ S.tris, g = (pbtcTriFinset f).image ι_S) →
      (∀ f ∈ S.tris,
        let g := (pbtcTriFinset f).image ι_S
        (∃ t_neg ∈ M.tets, g ⊆ zhTetFinset t_neg ∧ ∀ w ∈ zhTetFinset t_neg \ g, h_ext w < c₁) ∧
        (∃ t_pos ∈ M.tets, g ⊆ zhTetFinset t_pos ∧ ∀ w ∈ zhTetFinset t_pos \ g, c₁ < h_ext w)) →
      (∀ t ∈ M.tets, (zhTetFinset t ∩ V_S).Nonempty →
        (∀ w ∈ zhTetFinset t \ V_S, h_ext w < c₁) ∨ (∀ w ∈ zhTetFinset t \ V_S, c₁ < h_ext w)) →
      (∀ v : Fin S.n, (∃ f ∈ S.tris, pbtcTriHasDirEdge f u v = true) → ∀ b' : Bool,
        IsCut2EPSphereEdgeLinkChain M c₁ h_ext S ι_S u v b' (tChainOf u v b') (wChainOf u v b')) →
      (let us := usOf u;
        3 ≤ us.length ∧
        us.Nodup ∧
        u ∉ us ∧
        (∀ k : Fin us.length,
          let v₀ := us[k.val]'k.isLt
          let v₁ := us[(k.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
          ∃! f : Fin S.n × Fin S.n × Fin S.n, f ∈ S.tris ∧ pbtcTriFinset f = {u, v₀, v₁} ∧
            pbtcTriHasDirEdge f u v₀ = true) ∧
        (∀ f ∈ S.tris, u ∈ pbtcTriFinset f →
          ∃ k : Fin us.length,
            pbtcTriFinset f = {u, us[k.val]'k.isLt,
              us[(k.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))})) →
      tets_ub.Nodup →
      (∀ t, t ∈ tets_ub ↔
        (t ∈ M.tets ∧ u_hat ∈ zhTetFinset t ∧
          (if b then ∀ w ∈ zhTetFinset t \ V_S, c₁ < h_ext w
           else ∀ w ∈ zhTetFinset t \ V_S, h_ext w < c₁))) →
      let sigma_b := tets_ub.map (fun t => zhTetFinset t \ {u_hat})
      ((surf2Verts M.n sigma_b \ V_S).card : ℤ) -
        (((surf2Edges M.n sigma_b).filter (fun e => ¬ (e ⊆ V_S))).card : ℤ) +
        (tets_ub.length : ℤ) = 1 :=
by
  classical
  intro hCoherentEuler M c₁ h_ext S ι_S usOf tChainOf wChainOf u b tets_ub V_S u_hat
    hFC1 hClosedOri hInj hInt hNo4 hEdgeFull hTriFull hTwoSided hPureSide hChains hus
    htets_nodup htets_mem sigma_b
  have hu_VS : u_hat ∈ V_S := Finset.mem_image_of_mem ι_S (Finset.mem_univ u)
  have hPure_u : ∀ t ∈ M.tets, u_hat ∈ zhTetFinset t →
      (∀ w ∈ zhTetFinset t \ V_S, h_ext w < c₁) ∨
      (∀ w ∈ zhTetFinset t \ V_S, c₁ < h_ext w) :=
    fun t ht hu_t => hPureSide t ht ⟨u_hat, Finset.mem_inter.mpr ⟨hu_t, hu_VS⟩⟩
  have hBound : ∀ (b' : Bool) (ts : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n)),
      ts.Nodup →
      (∀ t, t ∈ ts ↔
        (t ∈ M.tets ∧ u_hat ∈ zhTetFinset t ∧
          (if b' then ∀ w ∈ zhTetFinset t \ V_S, c₁ < h_ext w
           else ∀ w ∈ zhTetFinset t \ V_S, h_ext w < c₁))) →
      let sig := ts.map (fun t => zhTetFinset t \ {u_hat})
      ((surf2Verts M.n sig \ V_S).card : ℤ) -
        (((surf2Edges M.n sig).filter (fun e => ¬ (e ⊆ V_S))).card : ℤ) +
        (ts.length : ℤ) ≤ 1 := by
    intro b' ts hts_nodup hts_mem sig
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hEulerEq⟩ :=
      cut2ep_hemi_surf_and_eq_cycle_props M c₁ h_ext S ι_S (usOf u) tChainOf wChainOf u b' ts
        hFC1 hClosedOri hInj (hInt u) hNo4 hEdgeFull hTriFull hTwoSided hPure_u
        (fun v hv => hChains v hv b') hus hts_nodup hts_mem
    obtain ⟨oriH, eqFwd, hOri1, hOri2, hOri3⟩ :=
      cut2ep_hemi_telescoping_ori_and_eq_sign M c₁ h_ext S ι_S (usOf u) tChainOf wChainOf u b' ts
        hFC1 hClosedOri hInj (hInt u) hNo4 hTwoSided
        (fun v hv => hChains v hv b') ⟨hus.1, hus.2.1, hus.2.2.1, hus.2.2.2.1⟩ hts_nodup hts_mem
    obtain ⟨C_cap, tris_cap, hCoh, hCapEq⟩ :=
      cut2ep_single_cycle_cone_cap_coherent_euler M.n sig oriH ((usOf u).map ι_S) eqFwd
        h1 h2 h3 h4 h5 h6 h7 h8 h9 hOri1 hOri2 hOri3
    have hLe2 := (hCoherentEuler (M.n + 1) C_cap tris_cap hCoh).2
    dsimp only [sig, V_S, u_hat] at hCapEq ⊢
    omega
  have hBound_ub := hBound b tets_ub htets_nodup htets_mem
  dsimp only [sigma_b, V_S, u_hat] at hBound_ub ⊢
  cases b with
  | false =>
    have hneg_mem_ub : ∀ t, t ∈ tets_ub ↔
        (t ∈ M.tets ∧ u_hat ∈ zhTetFinset t ∧ ∀ w ∈ zhTetFinset t \ V_S, h_ext w < c₁) := by
      intro t
      simpa using htets_mem t
    let tets_pos := M.tets.filter (fun t =>
      decide (u_hat ∈ zhTetFinset t ∧ ∀ w ∈ zhTetFinset t \ V_S, c₁ < h_ext w))
    have htets_pos_nodup : tets_pos.Nodup :=
      (List.Nodup.of_map zhTetFinset hFC1.2.1).filter _
    have htets_pos_mem_raw : ∀ t, t ∈ tets_pos ↔
        (t ∈ M.tets ∧ u_hat ∈ zhTetFinset t ∧ ∀ w ∈ zhTetFinset t \ V_S, c₁ < h_ext w) := by
      intro t
      simp only [tets_pos, List.mem_filter, decide_eq_true_eq]
    have htets_pos_mem_ite : ∀ t, t ∈ tets_pos ↔
        (t ∈ M.tets ∧ u_hat ∈ zhTetFinset t ∧
          (if true then ∀ w ∈ zhTetFinset t \ V_S, c₁ < h_ext w
           else ∀ w ∈ zhTetFinset t \ V_S, h_ext w < c₁)) := by
      intro t
      simpa using htets_pos_mem_raw t
    have hBound_pos := hBound true tets_pos htets_pos_nodup htets_pos_mem_ite
    have hSum :=
      cut2ep_hemi_off_eq_euler_sum_two M c₁ h_ext S ι_S (usOf u) u tets_ub tets_pos
        hFC1 hInj (hInt u) hNo4 hEdgeFull hTriFull hTwoSided hPure_u hus
        htets_nodup hneg_mem_ub htets_pos_nodup htets_pos_mem_raw
    dsimp only [V_S, u_hat] at hBound_pos hSum
    omega
  | true =>
    have hpos_mem_ub : ∀ t, t ∈ tets_ub ↔
        (t ∈ M.tets ∧ u_hat ∈ zhTetFinset t ∧ ∀ w ∈ zhTetFinset t \ V_S, c₁ < h_ext w) := by
      intro t
      simpa using htets_mem t
    let tets_neg := M.tets.filter (fun t =>
      decide (u_hat ∈ zhTetFinset t ∧ ∀ w ∈ zhTetFinset t \ V_S, h_ext w < c₁))
    have htets_neg_nodup : tets_neg.Nodup :=
      (List.Nodup.of_map zhTetFinset hFC1.2.1).filter _
    have htets_neg_mem_raw : ∀ t, t ∈ tets_neg ↔
        (t ∈ M.tets ∧ u_hat ∈ zhTetFinset t ∧ ∀ w ∈ zhTetFinset t \ V_S, h_ext w < c₁) := by
      intro t
      simp only [tets_neg, List.mem_filter, decide_eq_true_eq]
    have htets_neg_mem_ite : ∀ t, t ∈ tets_neg ↔
        (t ∈ M.tets ∧ u_hat ∈ zhTetFinset t ∧
          (if false then ∀ w ∈ zhTetFinset t \ V_S, c₁ < h_ext w
           else ∀ w ∈ zhTetFinset t \ V_S, h_ext w < c₁)) := by
      intro t
      simpa using htets_neg_mem_raw t
    have hBound_neg := hBound false tets_neg htets_neg_nodup htets_neg_mem_ite
    have hSum :=
      cut2ep_hemi_off_eq_euler_sum_two M c₁ h_ext S ι_S (usOf u) u tets_neg tets_ub
        hFC1 hInj (hInt u) hNo4 hEdgeFull hTriFull hTwoSided hPure_u hus
        htets_neg_nodup htets_neg_mem_raw htets_nodup hpos_mem_ub
    dsimp only [V_S, u_hat] at hBound_neg hSum
    omega


theorem cut2ep_lid_euler_eq_hemi_off_eq : ∀ (M : ZHCombMan3) (c₁ : ℝ) (h_ext : Fin M.n → ℝ)
      (V_S : Finset (Fin M.n)) (u_hat : Fin M.n) (b : Bool)
      (tets_ub : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n)),
      IsFC1CombMan3 M →
      u_hat ∈ V_S →
      (∀ f_b : Finset (Fin M.n), M.isBdryFace f_b → u_hat ∉ f_b) →
      (∀ t ∈ M.tets, ¬ (zhTetFinset t ⊆ V_S)) →
      (∀ t ∈ M.tets, u_hat ∈ zhTetFinset t →
        (∀ w ∈ zhTetFinset t \ V_S, h_ext w < c₁) ∨
        (∀ w ∈ zhTetFinset t \ V_S, c₁ < h_ext w)) →
      tets_ub.Nodup →
      (∀ t, t ∈ tets_ub ↔
        (t ∈ M.tets ∧ u_hat ∈ zhTetFinset t ∧
          (if b then ∀ w ∈ zhTetFinset t \ V_S, c₁ < h_ext w
           else ∀ w ∈ zhTetFinset t \ V_S, h_ext w < c₁))) →
      let lidT := cut2epSphLidTris M c₁ h_ext V_S u_hat b
      let N_sd := cut2epSdCard M
      let sigma_b := tets_ub.map (fun t => zhTetFinset t \ {u_hat})
      ((surf2Verts N_sd lidT).card : ℤ) - ((surf2Edges N_sd lidT).card : ℤ) + (lidT.length : ℤ) =
        ((surf2Verts M.n sigma_b \ V_S).card : ℤ) -
          (((surf2Edges M.n sigma_b).filter (fun e => ¬ (e ⊆ V_S))).card : ℤ) +
          (tets_ub.length : ℤ) :=
by
  intro M c₁ h_ext V_S u_hat b tets_ub hFC1 hu_VS hInt hNo4 hPure htets_nodup htets_mem lidT N_sd sigma_b
  have hTetMapNodup : (M.tets.map zhTetFinset).Nodup := hFC1.2.1
  have hTetCard4 : ∀ t ∈ M.tets, (zhTetFinset t).card = 4 := hFC1.2.2.1
  have hFace12 : ∀ g : Finset (Fin M.n), g.card = 3 → (∃ t ∈ M.tets, g ⊆ zhTetFinset t) →
      (M.tets.filter (fun t => decide (g ⊆ zhTetFinset t))).length = 1 ∨
      (M.tets.filter (fun t => decide (g ⊆ zhTetFinset t))).length = 2 := hFC1.2.2.2.2.1
  have hM_nodup : M.tets.Nodup := List.Nodup.of_map zhTetFinset hTetMapNodup
  have hTetInj : ∀ t₁ ∈ M.tets, ∀ t₂ ∈ M.tets, zhTetFinset t₁ = zhTetFinset t₂ → t₁ = t₂ :=
    (List.nodup_map_iff_inj_on hM_nodup).mp hTetMapNodup

  let T_b : Finset (Fin M.n × Fin M.n × Fin M.n × Fin M.n) := tets_ub.toFinset
  have hTb_card : T_b.card = tets_ub.length := List.toFinset_card_of_nodup htets_nodup
  let W_b : Finset (Fin M.n) := surf2Verts M.n sigma_b \ V_S
  let E_W : Finset (Finset (Fin M.n)) := (surf2Edges M.n sigma_b).filter (fun e => ¬ (e ⊆ V_S))

  have hTb_info : ∀ {t}, t ∈ T_b → t ∈ M.tets ∧ u_hat ∈ zhTetFinset t ∧
      (if b then ∀ w ∈ zhTetFinset t \ V_S, c₁ < h_ext w
       else ∀ w ∈ zhTetFinset t \ V_S, h_ext w < c₁) :=
    fun ht => (htets_mem _).mp (List.mem_toFinset.mp ht)

  let sOf : Fin N_sd → Finset (Fin M.n) := fun j => ((cut2epSdEquiv M).symm j).1
  have hsOf_inj : Function.Injective sOf := by
    intro j₁ j₂ h
    exact (cut2epSdEquiv M).symm.injective (Subtype.ext h)
  have hsOf_img_inj : Function.Injective (Finset.image sOf) :=
    Finset.image_injective hsOf_inj
  have hsOf_idx : ∀ (s : Finset (Fin M.n)) (hs : s ∈ cut2epSdSimps M),
      sOf (cut2epSdEquiv M ⟨s, hs⟩) = s := fun s hs =>
    congrArg Subtype.val ((cut2epSdEquiv M).symm_apply_apply ⟨s, hs⟩)
  have hMemSd : ∀ {t} {s : Finset (Fin M.n)},
      t ∈ M.tets → s.Nonempty → s ⊆ zhTetFinset t → s ∈ cut2epSdSimps M := by
    intro t s ht hne hsub
    exact Finset.mem_biUnion.mpr
      ⟨t, List.mem_toFinset.mpr ht, Finset.mem_erase.mpr ⟨hne.ne_empty, Finset.mem_powerset.mpr hsub⟩⟩

  let mathcalT : Finset ((Fin M.n × Fin M.n × Fin M.n × Fin M.n) × Fin M.n × Fin M.n) :=
    (T_b ×ˢ (Finset.univ ×ˢ Finset.univ)).filter
      (fun q => q.2.1 ∈ zhTetFinset q.1 \ V_S ∧ q.2.2 ∈ zhTetFinset q.1 \ {u_hat, q.2.1})
  let triSimps : ((Fin M.n × Fin M.n × Fin M.n × Fin M.n) × Fin M.n × Fin M.n) →
      Finset (Finset (Fin M.n)) :=
    fun q => {({u_hat, q.2.1} : Finset (Fin M.n)), {u_hat, q.2.1, q.2.2}, zhTetFinset q.1}

  have hT_props : ∀ {q}, q ∈ mathcalT →
      q.1 ∈ T_b ∧ q.1 ∈ M.tets ∧ u_hat ∈ zhTetFinset q.1 ∧
      q.2.1 ∈ zhTetFinset q.1 ∧ q.2.1 ∉ V_S ∧ u_hat ≠ q.2.1 ∧
      q.2.2 ∈ zhTetFinset q.1 ∧ q.2.2 ≠ u_hat ∧ q.2.2 ≠ q.2.1 ∧
      ({u_hat, q.2.1} : Finset (Fin M.n)).card = 2 ∧
      ({u_hat, q.2.1, q.2.2} : Finset (Fin M.n)).card = 3 ∧
      (zhTetFinset q.1).card = 4 := by
    intro q hq
    obtain ⟨hq_prod, hw_sdiff, hx_sdiff⟩ := Finset.mem_filter.mp hq
    have ht_Tb : q.1 ∈ T_b := (Finset.mem_product.mp hq_prod).1
    obtain ⟨ht_mem, hu_tet, _⟩ := hTb_info ht_Tb
    obtain ⟨hw_tet, hw_not_VS⟩ := Finset.mem_sdiff.mp hw_sdiff
    obtain ⟨hx_tet, hx_not_pair⟩ := Finset.mem_sdiff.mp hx_sdiff
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hx_not_pair
    have hu_ne_w : u_hat ≠ q.2.1 := fun h => hw_not_VS (h ▸ hu_VS)
    have hc2 : ({u_hat, q.2.1} : Finset (Fin M.n)).card = 2 := Finset.card_pair hu_ne_w
    have hu_not_wx : u_hat ∉ ({q.2.1, q.2.2} : Finset (Fin M.n)) := by
      rw [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hu_ne_w, Ne.symm hx_not_pair.1⟩
    have hc3 : ({u_hat, q.2.1, q.2.2} : Finset (Fin M.n)).card = 3 := by
      rw [Finset.card_insert_of_notMem hu_not_wx, Finset.card_pair (Ne.symm hx_not_pair.2)]
    exact ⟨ht_Tb, ht_mem, hu_tet, hw_tet, hw_not_VS, hu_ne_w,
      hx_tet, hx_not_pair.1, hx_not_pair.2, hc2, hc3, hTetCard4 q.1 ht_mem⟩

  have hLidNodup : lidT.Nodup := by
    dsimp only [lidT]
    unfold cut2epSphLidTris
    exact List.nodup_dedup _
  have hLidCard : lidT.toFinset.card = lidT.length :=
    List.toFinset_card_of_nodup hLidNodup

  have hMemLid : ∀ f, f ∈ lidT ↔ ∃ q ∈ mathcalT,
      ∃ (h1 : {u_hat, q.2.1} ∈ cut2epSdSimps M)
        (h2 : {u_hat, q.2.1, q.2.2} ∈ cut2epSdSimps M)
        (h3 : zhTetFinset q.1 ∈ cut2epSdSimps M),
        f = {cut2epSdEquiv M ⟨{u_hat, q.2.1}, h1⟩,
             cut2epSdEquiv M ⟨{u_hat, q.2.1, q.2.2}, h2⟩,
             cut2epSdEquiv M ⟨zhTetFinset q.1, h3⟩} := by
    intro f
    dsimp only [lidT]
    unfold cut2epSphLidTris
    rw [List.mem_dedup]
    constructor
    · intro hf
      rcases List.mem_flatMap.mp hf with ⟨t, ht_f, hf1⟩
      rw [List.mem_filter, decide_eq_true_eq] at ht_f
      have ht_ub : t ∈ tets_ub := (htets_mem t).mpr ⟨ht_f.1, ht_f.2.1, ht_f.2.2⟩
      rcases List.mem_flatMap.mp hf1 with ⟨w, hw_f, hf2⟩
      rw [List.mem_filter, decide_eq_true_eq] at hw_f
      rcases List.mem_filterMap.mp hf2 with ⟨x, hx_f, hopt⟩
      rw [List.mem_filter, decide_eq_true_eq] at hx_f
      have hq_mem : (t, w, x) ∈ mathcalT :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨List.mem_toFinset.mpr ht_ub,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, hw_f.2, hx_f.2⟩
      dsimp only at hopt
      split_ifs at hopt with h1 h2 h3
      simp only [Option.some.injEq] at hopt
      exact ⟨(t, w, x), hq_mem, h1, h2, h3, hopt.symm⟩
    · rintro ⟨⟨t, w, x⟩, hq_mem, h1, h2, h3, rfl⟩
      have hq_f := Finset.mem_filter.mp hq_mem
      have ht_ub : t ∈ tets_ub := List.mem_toFinset.mp (Finset.mem_product.mp hq_f.1).1
      have ht_info := (htets_mem t).mp ht_ub
      refine List.mem_flatMap.mpr ⟨t, ?_, ?_⟩
      · rw [List.mem_filter, decide_eq_true_eq]
        exact ⟨ht_info.1, ht_info.2.1, ht_info.2.2⟩
      · refine List.mem_flatMap.mpr ⟨w, ?_, ?_⟩
        · rw [List.mem_filter, decide_eq_true_eq]
          exact ⟨List.mem_finRange w, hq_f.2.1⟩
        · refine List.mem_filterMap.mpr ⟨x, ?_, ?_⟩
          · rw [List.mem_filter, decide_eq_true_eq]
            exact ⟨List.mem_finRange x, hq_f.2.2⟩
          · dsimp only at h1 h2 h3 ⊢
            split_ifs
            rfl

  have hSF_eq : lidT.toFinset.image (Finset.image sOf) = mathcalT.image triSimps := by
    ext F
    simp only [Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨q, hq, h1, h2, h3, rfl⟩ := (hMemLid f).mp hf
      refine ⟨q, hq, ?_⟩
      simp only [Finset.image_insert, Finset.image_singleton, hsOf_idx]
      rfl
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨_, ht_mem, hu_tet, hw_tet, _, _, hx_tet, _, _, _, _, _⟩ := hT_props hq
      have h1 : {u_hat, q.2.1} ∈ cut2epSdSimps M := by
        refine hMemSd ht_mem ⟨u_hat, by simp⟩ ?_
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have h2 : {u_hat, q.2.1, q.2.2} ∈ cut2epSdSimps M := by
        refine hMemSd ht_mem ⟨u_hat, by simp⟩ ?_
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have h3 : zhTetFinset q.1 ∈ cut2epSdSimps M :=
        hMemSd ht_mem ⟨u_hat, hu_tet⟩ Finset.Subset.rfl
      let f₀ : Finset (Fin N_sd) :=
        {cut2epSdEquiv M ⟨{u_hat, q.2.1}, h1⟩,
         cut2epSdEquiv M ⟨{u_hat, q.2.1, q.2.2}, h2⟩,
         cut2epSdEquiv M ⟨zhTetFinset q.1, h3⟩}
      refine ⟨f₀, (hMemLid f₀).mpr ⟨q, hq, h1, h2, h3, rfl⟩, ?_⟩
      simp only [f₀, Finset.image_insert, Finset.image_singleton, hsOf_idx]
      rfl

  have hTriInj : Set.InjOn triSimps ↑mathcalT := by
    intro q₁ hq₁ q₂ hq₂ hEq
    obtain ⟨_, ht1, _, _, _, hu_ne_w1, _, hx1_ne_u, hx1_ne_w, hc1_2, hc1_3, hc1_4⟩ := hT_props hq₁
    obtain ⟨_, ht2, _, _, _, _, _, _, _, hc2_2, hc2_3, hc2_4⟩ := hT_props hq₂
    have hm4 : zhTetFinset q₁.1 ∈ triSimps q₂ := by
      rw [← hEq]; simp [triSimps]
    simp only [triSimps, Finset.mem_insert, Finset.mem_singleton] at hm4
    have htet_eq : zhTetFinset q₁.1 = zhTetFinset q₂.1 := by
      rcases hm4 with h | h | h
      · exfalso; have := congrArg Finset.card h; omega
      · exfalso; have := congrArg Finset.card h; omega
      · exact h
    have hq1_eq : q₁.1 = q₂.1 := hTetInj q₁.1 ht1 q₂.1 ht2 htet_eq
    have hm2 : ({u_hat, q₁.2.1} : Finset (Fin M.n)) ∈ triSimps q₂ := by
      rw [← hEq]; simp [triSimps]
    simp only [triSimps, Finset.mem_insert, Finset.mem_singleton] at hm2
    have hpair_eq : ({u_hat, q₁.2.1} : Finset (Fin M.n)) = {u_hat, q₂.2.1} := by
      rcases hm2 with h | h | h
      · exact h
      · exfalso; have := congrArg Finset.card h; omega
      · exfalso; have := congrArg Finset.card h; omega
    have hw_eq : q₁.2.1 = q₂.2.1 := by
      have hw_in : q₁.2.1 ∈ ({u_hat, q₂.2.1} : Finset (Fin M.n)) := by
        rw [← hpair_eq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with h | h
      · exact absurd h.symm hu_ne_w1
      · exact h
    have hm3 : ({u_hat, q₁.2.1, q₁.2.2} : Finset (Fin M.n)) ∈ triSimps q₂ := by
      rw [← hEq]; simp [triSimps]
    simp only [triSimps, Finset.mem_insert, Finset.mem_singleton] at hm3
    have htri_eq : ({u_hat, q₁.2.1, q₁.2.2} : Finset (Fin M.n)) = {u_hat, q₂.2.1, q₂.2.2} := by
      rcases hm3 with h | h | h
      · exfalso; have := congrArg Finset.card h; omega
      · exact h
      · exfalso; have := congrArg Finset.card h; omega
    have hx_eq : q₁.2.2 = q₂.2.2 := by
      have hx_in : q₁.2.2 ∈ ({u_hat, q₂.2.1, q₂.2.2} : Finset (Fin M.n)) := by
        rw [← htri_eq]; simp
      rw [← hw_eq] at hx_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
      rcases hx_in with h | h | h
      · exact absurd h hx1_ne_u
      · exact absurd h hx1_ne_w
      · exact h
    exact Prod.ext hq1_eq (Prod.ext hw_eq hx_eq)

  have hLidLen_eq : lidT.length = mathcalT.card := by
    calc lidT.length
        = lidT.toFinset.card := hLidCard.symm
      _ = (lidT.toFinset.image (Finset.image sOf)).card :=
          (Finset.card_image_of_injective _ hsOf_img_inj).symm
      _ = (mathcalT.image triSimps).card := by rw [hSF_eq]
      _ = mathcalT.card := Finset.card_image_of_injOn hTriInj

  let S_V : Finset (Finset (Fin M.n)) := (surf2Verts N_sd lidT).image sOf
  have hVertsCard_eq_SV : (surf2Verts N_sd lidT).card = S_V.card :=
    (Finset.card_image_of_injective _ hsOf_inj).symm

  have hSV_iff : ∀ s, s ∈ S_V ↔ ∃ q ∈ mathcalT, s ∈ triSimps q := by
    intro s
    simp only [S_V, surf2Verts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, ⟨f, hf, hv⟩, rfl⟩
      have hmem : f.image sOf ∈ mathcalT.image triSimps := by
        rw [← hSF_eq]
        exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hf)
      rcases Finset.mem_image.mp hmem with ⟨q, hq, hEq⟩
      refine ⟨q, hq, ?_⟩
      rw [hEq]
      exact Finset.mem_image_of_mem sOf hv
    · rintro ⟨q, hq, hs_tri⟩
      have hmem : triSimps q ∈ lidT.toFinset.image (Finset.image sOf) := by
        rw [hSF_eq]
        exact Finset.mem_image_of_mem _ hq
      rcases Finset.mem_image.mp hmem with ⟨f, hf_fin, hf_eq⟩
      rw [← hf_eq] at hs_tri
      rcases Finset.mem_image.mp hs_tri with ⟨v, hv_f, rfl⟩
      exact ⟨v, ⟨f, List.mem_toFinset.mp hf_fin, hv_f⟩, rfl⟩

  let S_V2 := S_V.filter (fun s => s.card = 2)
  let S_V3 := S_V.filter (fun s => s.card = 3)
  let S_V4 := S_V.filter (fun s => s.card = 4)

  have hSV_union : S_V = (S_V2 ∪ S_V3) ∪ S_V4 := by
    ext s
    simp only [S_V2, S_V3, S_V4, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hs
      obtain ⟨q, hq, hs_q⟩ := (hSV_iff s).mp hs
      obtain ⟨_, _, _, _, _, _, _, _, _, hc2, hc3, hc4⟩ := hT_props hq
      simp only [triSimps, Finset.mem_insert, Finset.mem_singleton] at hs_q
      rcases hs_q with rfl | rfl | rfl
      · exact Or.inl (Or.inl ⟨hs, hc2⟩)
      · exact Or.inl (Or.inr ⟨hs, hc3⟩)
      · exact Or.inr ⟨hs, hc4⟩
    · rintro ((⟨hs, _⟩ | ⟨hs, _⟩) | ⟨hs, _⟩) <;> exact hs

  have hSV_disj23 : Disjoint S_V2 S_V3 := by
    rw [Finset.disjoint_left]
    intro s h2 h3
    have hc2 := (Finset.mem_filter.mp h2).2
    have hc3 := (Finset.mem_filter.mp h3).2
    omega

  have hSV_disj23_4 : Disjoint (S_V2 ∪ S_V3) S_V4 := by
    rw [Finset.disjoint_left]
    intro s h23 h4
    have hc4 := (Finset.mem_filter.mp h4).2
    rcases Finset.mem_union.mp h23 with h2 | h3
    · have hc2 := (Finset.mem_filter.mp h2).2; omega
    · have hc3 := (Finset.mem_filter.mp h3).2; omega

  have hSV_card_sum : S_V.card = S_V2.card + S_V3.card + S_V4.card := by
    rw [hSV_union, Finset.card_union_of_disjoint hSV_disj23_4,
      Finset.card_union_of_disjoint hSV_disj23]

  have hExThird : ∀ {t w}, t ∈ T_b → w ∈ zhTetFinset t \ V_S →
      (zhTetFinset t \ {u_hat, w}).card = 2 ∧ ∃ x, (t, w, x) ∈ mathcalT := by
    intro t w ht_Tb hw_sdiff
    obtain ⟨ht_mem, hu_tet, _⟩ := hTb_info ht_Tb
    obtain ⟨hw_tet, hw_not_VS⟩ := Finset.mem_sdiff.mp hw_sdiff
    have hu_ne_w : u_hat ≠ w := fun h => hw_not_VS (h ▸ hu_VS)
    have hsub : ({u_hat, w} : Finset (Fin M.n)) ⊆ zhTetFinset t := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hcard_rem : (zhTetFinset t \ {u_hat, w}).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsub, hTetCard4 t ht_mem, Finset.card_pair hu_ne_w]
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (zhTetFinset t \ {u_hat, w}).card)
    refine ⟨hcard_rem, x, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht_Tb,
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, hw_sdiff, hx⟩⟩

  have hSV2_eq : S_V2 = W_b.image (fun w => ({u_hat, w} : Finset (Fin M.n))) := by
    ext s
    simp only [S_V2, Finset.mem_filter, hSV_iff, Finset.mem_image]
    constructor
    · rintro ⟨⟨q, hq, hs_q⟩, hcard⟩
      obtain ⟨ht_Tb, _, _, hw_tet, hw_not_VS, hu_ne_w, _, _, _, hc2, hc3, hc4⟩ := hT_props hq
      simp only [triSimps, Finset.mem_insert, Finset.mem_singleton] at hs_q
      have hs_eq : s = {u_hat, q.2.1} := by
        rcases hs_q with h | h | h
        · exact h
        · exfalso; rw [h] at hcard; omega
        · exfalso; rw [h] at hcard; omega
      refine ⟨q.2.1, ?_, hs_eq.symm⟩
      refine Finset.mem_sdiff.mpr ⟨?_, hw_not_VS⟩
      simp only [surf2Verts, sigma_b, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map]
      exact ⟨zhTetFinset q.1 \ {u_hat}, ⟨q.1, List.mem_toFinset.mp ht_Tb, rfl⟩,
        Finset.mem_sdiff.mpr ⟨hw_tet, Finset.notMem_singleton.mpr hu_ne_w.symm⟩⟩
    · rintro ⟨w, hw_Wb, rfl⟩
      obtain ⟨hw_surf, hw_not_VS⟩ := Finset.mem_sdiff.mp hw_Wb
      simp only [surf2Verts, sigma_b, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map] at hw_surf
      rcases hw_surf with ⟨_, ⟨t, ht_ub, rfl⟩, hw_diff⟩
      have hw_tet : w ∈ zhTetFinset t := (Finset.mem_sdiff.mp hw_diff).1
      obtain ⟨_, x, hq⟩ := hExThird (List.mem_toFinset.mpr ht_ub)
        (Finset.mem_sdiff.mpr ⟨hw_tet, hw_not_VS⟩)
      have hu_ne_w : u_hat ≠ w := fun h => hw_not_VS (h ▸ hu_VS)
      exact ⟨⟨(t, w, x), hq, by simp [triSimps]⟩, Finset.card_pair hu_ne_w⟩

  have hSV2_card : S_V2.card = W_b.card := by
    rw [hSV2_eq]
    refine Finset.card_image_of_injOn ?_
    intro w₁ hw₁ w₂ _ hEq
    dsimp only at hEq
    have hw₁_not_VS : w₁ ∉ V_S := (Finset.mem_sdiff.mp hw₁).2
    have hw₁_ne : w₁ ≠ u_hat := fun h => hw₁_not_VS (h ▸ hu_VS)
    have hw_in : w₁ ∈ ({u_hat, w₂} : Finset (Fin M.n)) := by rw [← hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
    rcases hw_in with h | h
    · exact absurd h hw₁_ne
    · exact h

  have hEW_unpack : ∀ {e}, e ∈ E_W →
      e.card = 2 ∧ u_hat ∉ e ∧ ¬ (e ⊆ V_S) ∧
      (∃ t₀ ∈ T_b, e ⊆ zhTetFinset t₀) ∧
      (∃ w x : Fin M.n, w ∉ V_S ∧ x ≠ w ∧ e = {w, x}) := by
    intro e he
    obtain ⟨he_surf, he_not_VS⟩ := Finset.mem_filter.mp he
    simp only [surf2Edges, sigma_b, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_map] at he_surf
    rcases he_surf with ⟨he_card2, _, ⟨t₀, ht₀_ub, rfl⟩, he_sub_diff⟩
    have hu_not_e : u_hat ∉ e := fun hu_e =>
      (Finset.mem_sdiff.mp (he_sub_diff hu_e)).2 (Finset.mem_singleton_self u_hat)
    have he_sub_tet : e ⊆ zhTetFinset t₀ :=
      fun z hz => (Finset.mem_sdiff.mp (he_sub_diff hz)).1
    obtain ⟨w, hw_e, hw_not_VS⟩ := Finset.not_subset.mp he_not_VS
    have hcard_er : (e.erase w).card = 1 := by
      rw [Finset.card_erase_of_mem hw_e, he_card2]
    obtain ⟨x, hx_er⟩ := Finset.card_eq_one.mp hcard_er
    have hx_mem_er : x ∈ e.erase w := by rw [hx_er]; exact Finset.mem_singleton_self x
    have hx_ne_w : x ≠ w := (Finset.mem_erase.mp hx_mem_er).1
    have he_pair : e = {w, x} := by
      calc e = insert w (e.erase w) := (Finset.insert_erase hw_e).symm
        _ = {w, x} := by rw [hx_er]
    exact ⟨he_card2, hu_not_e, he_not_VS, ⟨t₀, List.mem_toFinset.mpr ht₀_ub, he_sub_tet⟩,
      ⟨w, x, hw_not_VS, hx_ne_w, he_pair⟩⟩

  have hSV3_eq : S_V3 = E_W.image (insert u_hat) := by
    ext s
    simp only [S_V3, Finset.mem_filter, hSV_iff, Finset.mem_image]
    constructor
    · rintro ⟨⟨q, hq, hs_q⟩, hcard⟩
      obtain ⟨ht_Tb, _, _, hw_tet, hw_not_VS, hu_ne_w, hx_tet, hx_ne_u, hx_ne_w,
        hc2, hc3, hc4⟩ := hT_props hq
      simp only [triSimps, Finset.mem_insert, Finset.mem_singleton] at hs_q
      have hs_eq : s = {u_hat, q.2.1, q.2.2} := by
        rcases hs_q with h | h | h
        · exfalso; rw [h] at hcard; omega
        · exact h
        · exfalso; rw [h] at hcard; omega
      refine ⟨{q.2.1, q.2.2}, ?_, hs_eq.symm⟩
      refine Finset.mem_filter.mpr ⟨?_, fun hsub => hw_not_VS (hsub (by simp))⟩
      simp only [surf2Edges, sigma_b, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map]
      refine ⟨Finset.card_pair hx_ne_w.symm, zhTetFinset q.1 \ {u_hat},
        ⟨q.1, List.mem_toFinset.mp ht_Tb, rfl⟩, ?_⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨hw_tet, Finset.notMem_singleton.mpr hu_ne_w.symm⟩
      · exact Finset.mem_sdiff.mpr ⟨hx_tet, Finset.notMem_singleton.mpr hx_ne_u⟩
    · rintro ⟨e, he_EW, rfl⟩
      obtain ⟨he_card2, hu_not_e, _, ⟨t₀, ht₀_Tb, he_sub⟩, ⟨w, x, hw_not_VS, hx_ne_w, rfl⟩⟩ :=
        hEW_unpack he_EW
      have hw_tet : w ∈ zhTetFinset t₀ := he_sub (by simp)
      have hx_tet : x ∈ zhTetFinset t₀ := he_sub (by simp)
      have hx_ne_u : x ≠ u_hat := fun h => hu_not_e (by simp [h])
      have hq : (t₀, w, x) ∈ mathcalT := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht₀_Tb,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
          Finset.mem_sdiff.mpr ⟨hw_tet, hw_not_VS⟩,
          Finset.mem_sdiff.mpr ⟨hx_tet, ?_⟩⟩
        rw [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hx_ne_u, hx_ne_w⟩
      refine ⟨⟨(t₀, w, x), hq, by simp [triSimps]⟩, ?_⟩
      rw [Finset.card_insert_of_notMem hu_not_e, he_card2]

  have hSV3_card : S_V3.card = E_W.card := by
    rw [hSV3_eq]
    refine Finset.card_image_of_injOn ?_
    intro e₁ he₁ e₂ he₂ hEq
    have hu₁ : u_hat ∉ e₁ := (hEW_unpack he₁).2.1
    have hu₂ : u_hat ∉ e₂ := (hEW_unpack he₂).2.1
    calc e₁ = (insert u_hat e₁).erase u_hat := (Finset.erase_insert hu₁).symm
      _ = (insert u_hat e₂).erase u_hat := by rw [hEq]
      _ = e₂ := Finset.erase_insert hu₂

  have hSV4_eq : S_V4 = T_b.image zhTetFinset := by
    ext s
    simp only [S_V4, Finset.mem_filter, hSV_iff, Finset.mem_image]
    constructor
    · rintro ⟨⟨q, hq, hs_q⟩, hcard⟩
      obtain ⟨ht_Tb, _, _, _, _, _, _, _, _, hc2, hc3, _⟩ := hT_props hq
      simp only [triSimps, Finset.mem_insert, Finset.mem_singleton] at hs_q
      have hs_eq : s = zhTetFinset q.1 := by
        rcases hs_q with h | h | h
        · exfalso; rw [h] at hcard; omega
        · exfalso; rw [h] at hcard; omega
        · exact h
      exact ⟨q.1, ht_Tb, hs_eq.symm⟩
    · rintro ⟨t, ht_Tb, rfl⟩
      obtain ⟨ht_mem, _, _⟩ := hTb_info ht_Tb
      obtain ⟨w, hw_tet, hw_not_VS⟩ := Finset.not_subset.mp (hNo4 t ht_mem)
      obtain ⟨_, x, hq⟩ := hExThird ht_Tb (Finset.mem_sdiff.mpr ⟨hw_tet, hw_not_VS⟩)
      exact ⟨⟨(t, w, x), hq, by simp [triSimps]⟩, hTetCard4 t ht_mem⟩

  have hSV4_card : S_V4.card = tets_ub.length := by
    rw [hSV4_eq]
    calc (T_b.image zhTetFinset).card
        = T_b.card := Finset.card_image_of_injOn (fun t₁ ht₁ t₂ ht₂ hEq =>
            hTetInj t₁ (hTb_info ht₁).1 t₂ (hTb_info ht₂).1 hEq)
      _ = tets_ub.length := hTb_card

  have hVerts_final : (surf2Verts N_sd lidT).card = W_b.card + E_W.card + tets_ub.length := by
    rw [hVertsCard_eq_SV, hSV_card_sum, hSV2_card, hSV3_card, hSV4_card]

  have hFaceMult2 : ∀ (g : Finset (Fin M.n)),
      g.card = 3 → u_hat ∈ g → (∃ w ∈ g, w ∉ V_S) → (∃ t₀ ∈ T_b, g ⊆ zhTetFinset t₀) →
      (T_b.filter (fun t => g ⊆ zhTetFinset t)).card = 2 := by
    intro g hg_card3 hu_g ⟨w, hw_g, hw_not_VS⟩ ⟨t₀, ht₀_Tb, hg_t₀⟩
    obtain ⟨ht₀_mem, _, ht₀_side⟩ := hTb_info ht₀_Tb
    let L_g := M.tets.filter (fun t => decide (g ⊆ zhTetFinset t))
    have hL_12 : L_g.length = 1 ∨ L_g.length = 2 :=
      hFace12 g hg_card3 ⟨t₀, ht₀_mem, hg_t₀⟩
    have hL_len2 : L_g.length = 2 := by
      rcases hL_12 with h1 | h2
      · exfalso
        exact hInt g ⟨hg_card3, h1⟩ hu_g
      · exact h2
    have hL_nodup : L_g.Nodup := hM_nodup.filter _
    have hEq_filt : T_b.filter (fun t => g ⊆ zhTetFinset t) = L_g.toFinset := by
      ext t
      simp only [Finset.mem_filter, List.mem_toFinset, L_g, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨ht_Tb, hg_t⟩
        exact ⟨(hTb_info ht_Tb).1, hg_t⟩
      · rintro ⟨ht_mem, hg_t⟩
        refine ⟨List.mem_toFinset.mpr ((htets_mem t).mpr ⟨ht_mem, hg_t hu_g, ?_⟩), hg_t⟩
        have hw_t₀ : w ∈ zhTetFinset t₀ \ V_S := Finset.mem_sdiff.mpr ⟨hg_t₀ hw_g, hw_not_VS⟩
        have hw_t : w ∈ zhTetFinset t \ V_S := Finset.mem_sdiff.mpr ⟨hg_t hw_g, hw_not_VS⟩
        rcases hPure t ht_mem (hg_t hu_g) with h_lt | h_gt
        · cases b
          · exact h_lt
          · exfalso
            simp only [↓reduceIte] at ht₀_side
            exact lt_asymm (h_lt w hw_t) (ht₀_side w hw_t₀)
        · cases b
          · exfalso
            simp only [Bool.false_eq_true, ↓reduceIte] at ht₀_side
            exact lt_asymm (ht₀_side w hw_t₀) (h_gt w hw_t)
          · exact h_gt
    rw [hEq_filt, List.toFinset_card_of_nodup hL_nodup, hL_len2]

  let S_E : Finset (Finset (Finset (Fin M.n))) := (surf2Edges N_sd lidT).image (Finset.image sOf)
  have hEdgesCard_eq_SE : (surf2Edges N_sd lidT).card = S_E.card :=
    (Finset.card_image_of_injective _ hsOf_img_inj).symm

  have hSE_iff : ∀ E', E' ∈ S_E ↔ E'.card = 2 ∧ ∃ q ∈ mathcalT, E' ⊆ triSimps q := by
    intro E'
    simp only [S_E, surf2Edges, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, ⟨he_card, f, hf, he_sub⟩, rfl⟩
      have hcard' : (e.image sOf).card = 2 := by
        rw [Finset.card_image_of_injective _ hsOf_inj, he_card]
      have hmem : f.image sOf ∈ mathcalT.image triSimps := by
        rw [← hSF_eq]
        exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hf)
      rcases Finset.mem_image.mp hmem with ⟨q, hq, hEq⟩
      refine ⟨hcard', q, hq, ?_⟩
      rw [hEq]
      exact Finset.image_subset_image he_sub
    · rintro ⟨hcard', q, hq, hsub'⟩
      have hmem : triSimps q ∈ lidT.toFinset.image (Finset.image sOf) := by
        rw [hSF_eq]
        exact Finset.mem_image_of_mem _ hq
      rcases Finset.mem_image.mp hmem with ⟨f, hf_fin, hf_eq⟩
      let e : Finset (Fin N_sd) := f.filter (fun v => sOf v ∈ E')
      have he_img : e.image sOf = E' := by
        ext a
        simp only [e, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨v, ⟨_, hv_E⟩, rfl⟩; exact hv_E
        · intro ha
          have ha_f : a ∈ f.image sOf := by rw [hf_eq]; exact hsub' ha
          rcases Finset.mem_image.mp ha_f with ⟨v, hv_f, rfl⟩
          exact ⟨v, ⟨hv_f, ha⟩, rfl⟩
      have he_card : e.card = 2 := by
        calc e.card = (e.image sOf).card := (Finset.card_image_of_injective _ hsOf_inj).symm
          _ = E'.card := by rw [he_img]
          _ = 2 := hcard'
      exact ⟨e, ⟨he_card, f, List.mem_toFinset.mp hf_fin, Finset.filter_subset _ _⟩, he_img⟩

  let E_24 := mathcalT.image (fun q =>
    ({({u_hat, q.2.1} : Finset (Fin M.n)), zhTetFinset q.1} : Finset (Finset (Fin M.n))))
  let E_23 := mathcalT.image (fun q =>
    ({({u_hat, q.2.1} : Finset (Fin M.n)), {u_hat, q.2.1, q.2.2}} : Finset (Finset (Fin M.n))))
  let E_34 := mathcalT.image (fun q =>
    ({({u_hat, q.2.1, q.2.2} : Finset (Fin M.n)), zhTetFinset q.1} : Finset (Finset (Fin M.n))))

  have hSE_union : S_E = (E_24 ∪ E_23) ∪ E_34 := by
    ext E'
    simp only [hSE_iff, E_24, E_23, E_34, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hcard2, q, hq, hsub⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, hc2, hc3, hc4⟩ := hT_props hq
      let s₁ : Finset (Fin M.n) := {u_hat, q.2.1}
      let s₂ : Finset (Fin M.n) := {u_hat, q.2.1, q.2.2}
      let s₃ : Finset (Fin M.n) := zhTetFinset q.1
      have hne12 : s₁ ≠ s₂ := fun h => by have := congrArg Finset.card h; dsimp [s₁, s₂] at this; omega
      have hne13 : s₁ ≠ s₃ := fun h => by have := congrArg Finset.card h; dsimp [s₁, s₃] at this; omega
      have hne23 : s₂ ≠ s₃ := fun h => by have := congrArg Finset.card h; dsimp [s₂, s₃] at this; omega
      by_cases hs1 : s₁ ∈ E'
      · by_cases hs3 : s₃ ∈ E'
        · left; left
          refine ⟨q, hq, Finset.eq_of_subset_of_card_le ?_ ?_⟩
          · intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          · rw [hcard2, Finset.card_pair hne13]
        · by_cases hs2 : s₂ ∈ E'
          · left; right
            refine ⟨q, hq, Finset.eq_of_subset_of_card_le ?_ ?_⟩
            · intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            · rw [hcard2, Finset.card_pair hne12]
          · exfalso
            have hsub1 : E' ⊆ {s₁} := by
              intro z hz
              have hz_tri := hsub hz
              simp only [triSimps, Finset.mem_insert, Finset.mem_singleton] at hz_tri
              rcases hz_tri with rfl | rfl | rfl
              · exact Finset.mem_singleton_self _
              · exact absurd hz hs2
              · exact absurd hz hs3
            have hle1 : E'.card ≤ ({s₁} : Finset _).card := Finset.card_le_card hsub1
            rw [Finset.card_singleton] at hle1
            omega
      · by_cases hs2 : s₂ ∈ E'
        · by_cases hs3 : s₃ ∈ E'
          · right
            refine ⟨q, hq, Finset.eq_of_subset_of_card_le ?_ ?_⟩
            · intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            · rw [hcard2, Finset.card_pair hne23]
          · exfalso
            have hsub2 : E' ⊆ {s₂} := by
              intro z hz
              have hz_tri := hsub hz
              simp only [triSimps, Finset.mem_insert, Finset.mem_singleton] at hz_tri
              rcases hz_tri with rfl | rfl | rfl
              · exact absurd hz hs1
              · exact Finset.mem_singleton_self _
              · exact absurd hz hs3
            have hle1 : E'.card ≤ ({s₂} : Finset _).card := Finset.card_le_card hsub2
            rw [Finset.card_singleton] at hle1
            omega
        · exfalso
          have hsub3 : E' ⊆ {s₃} := by
            intro z hz
            have hz_tri := hsub hz
            simp only [triSimps, Finset.mem_insert, Finset.mem_singleton] at hz_tri
            rcases hz_tri with rfl | rfl | rfl
            · exact absurd hz hs1
            · exact absurd hz hs2
            · exact Finset.mem_singleton_self _
          have hle1 : E'.card ≤ ({s₃} : Finset _).card := Finset.card_le_card hsub3
          rw [Finset.card_singleton] at hle1
          omega
    · rintro ((⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩)
      · obtain ⟨_, _, _, _, _, _, _, _, _, hc2, _, hc4⟩ := hT_props hq
        have hne : ({u_hat, q.2.1} : Finset (Fin M.n)) ≠ zhTetFinset q.1 :=
          fun h => by have := congrArg Finset.card h; omega
        refine ⟨Finset.card_pair hne, q, hq, ?_⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [triSimps]
      · obtain ⟨_, _, _, _, _, _, _, _, _, hc2, hc3, _⟩ := hT_props hq
        have hne : ({u_hat, q.2.1} : Finset (Fin M.n)) ≠ {u_hat, q.2.1, q.2.2} :=
          fun h => by have := congrArg Finset.card h; omega
        refine ⟨Finset.card_pair hne, q, hq, ?_⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [triSimps]
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, hc3, hc4⟩ := hT_props hq
        have hne : ({u_hat, q.2.1, q.2.2} : Finset (Fin M.n)) ≠ zhTetFinset q.1 :=
          fun h => by have := congrArg Finset.card h; omega
        refine ⟨Finset.card_pair hne, q, hq, ?_⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [triSimps]

  have hDisj_24_23 : Disjoint E_24 E_23 := by
    rw [Finset.disjoint_left]
    intro E' h24 h23
    rcases Finset.mem_image.mp h24 with ⟨q₁, hq₁, rfl⟩
    rcases Finset.mem_image.mp h23 with ⟨q₂, hq₂, hEq⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hc4⟩ := hT_props hq₁
    obtain ⟨_, _, _, _, _, _, _, _, _, hc2, hc3, _⟩ := hT_props hq₂
    have hm : zhTetFinset q₁.1 ∈
        ({({u_hat, q₂.2.1} : Finset (Fin M.n)), {u_hat, q₂.2.1, q₂.2.2}} : Finset _) := by
      rw [hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h <;> { have := congrArg Finset.card h; omega }

  have hDisj_24_23_34 : Disjoint (E_24 ∪ E_23) E_34 := by
    rw [Finset.disjoint_left]
    intro E' h24_23 h34
    rcases Finset.mem_image.mp h34 with ⟨q₂, hq₂, hEq⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hc3, hc4⟩ := hT_props hq₂
    have hex2 : ∃ a ∈ E', a.card = 2 := by
      rcases Finset.mem_union.mp h24_23 with h24 | h23
      · rcases Finset.mem_image.mp h24 with ⟨q₁, hq₁, rfl⟩
        exact ⟨{u_hat, q₁.2.1}, by simp, (hT_props hq₁).2.2.2.2.2.2.2.2.2.1⟩
      · rcases Finset.mem_image.mp h23 with ⟨q₁, hq₁, rfl⟩
        exact ⟨{u_hat, q₁.2.1}, by simp, (hT_props hq₁).2.2.2.2.2.2.2.2.2.1⟩
    rcases hex2 with ⟨a, ha_E, ha_c2⟩
    rw [← hEq] at ha_E
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_E
    rcases ha_E with rfl | rfl <;> omega

  have hSE_card_sum : S_E.card = E_24.card + E_23.card + E_34.card := by
    rw [hSE_union, Finset.card_union_of_disjoint hDisj_24_23_34,
      Finset.card_union_of_disjoint hDisj_24_23]

  let P_tw := mathcalT.image (fun q => (q.1, q.2.1))
  have hE24_eq_Ptw : E_24 = P_tw.image (fun p =>
      ({({u_hat, p.2} : Finset (Fin M.n)), zhTetFinset p.1} : Finset (Finset (Fin M.n)))) := by
    dsimp only [E_24, P_tw]
    rw [Finset.image_image]
    rfl

  have hE24_card : E_24.card = P_tw.card := by
    rw [hE24_eq_Ptw]
    refine Finset.card_image_of_injOn ?_
    intro p₁ hp₁ p₂ hp₂ hEq
    dsimp only at hEq
    rcases Finset.mem_image.mp hp₁ with ⟨q₁, hq₁, hqp₁⟩
    rcases Finset.mem_image.mp hp₂ with ⟨q₂, hq₂, hqp₂⟩
    rw [← hqp₁, ← hqp₂] at hEq ⊢
    dsimp only at hEq
    obtain ⟨_, ht1, _, _, _, hu_ne_w1, _, _, _, hc1_2, _, hc1_4⟩ := hT_props hq₁
    obtain ⟨_, ht2, _, _, _, _, _, _, _, hc2_2, _, hc2_4⟩ := hT_props hq₂
    have hm4 : zhTetFinset q₁.1 ∈
        ({({u_hat, q₂.2.1} : Finset (Fin M.n)), zhTetFinset q₂.1} : Finset _) := by
      rw [← hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm4
    have htet_eq : zhTetFinset q₁.1 = zhTetFinset q₂.1 := by
      rcases hm4 with h | h
      · exfalso; have := congrArg Finset.card h; omega
      · exact h
    have hq1_eq : q₁.1 = q₂.1 := hTetInj q₁.1 ht1 q₂.1 ht2 htet_eq
    have hm2 : ({u_hat, q₁.2.1} : Finset (Fin M.n)) ∈
        ({({u_hat, q₂.2.1} : Finset (Fin M.n)), zhTetFinset q₂.1} : Finset _) := by
      rw [← hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm2
    have hpair_eq : ({u_hat, q₁.2.1} : Finset (Fin M.n)) = {u_hat, q₂.2.1} := by
      rcases hm2 with h | h
      · exact h
      · exfalso; have := congrArg Finset.card h; omega
    have hw_eq : q₁.2.1 = q₂.2.1 := by
      have hw_in : q₁.2.1 ∈ ({u_hat, q₂.2.1} : Finset (Fin M.n)) := by rw [← hpair_eq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with h | h
      · exact absurd h.symm hu_ne_w1
      · exact h
    exact Prod.ext hq1_eq hw_eq

  have hCount24 : mathcalT.card = E_24.card * 2 := by
    rw [hE24_card, Finset.card_eq_sum_card_image (fun q => (q.1, q.2.1)) mathcalT]
    refine Finset.sum_const_nat ?_
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q₀, hq₀, rfl⟩
    obtain ⟨hq₀_prod, hw_sdiff, _⟩ := Finset.mem_filter.mp hq₀
    have ht_Tb : q₀.1 ∈ T_b := (Finset.mem_product.mp hq₀_prod).1
    have hFib : {q ∈ mathcalT | (q.1, q.2.1) = (q₀.1, q₀.2.1)} =
        (zhTetFinset q₀.1 \ {u_hat, q₀.2.1}).image (fun x => (q₀.1, q₀.2.1, x)) := by
      ext ⟨t, w, x⟩
      simp only [Finset.mem_filter, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨hq_mem, rfl, rfl⟩
        exact ⟨x, (Finset.mem_filter.mp hq_mem).2.2, rfl, rfl, rfl⟩
      · rintro ⟨x', hx_mem, rfl, rfl, rfl⟩
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht_Tb,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, hw_sdiff, hx_mem⟩,
          rfl, rfl⟩
    rw [hFib, Finset.card_image_of_injective _ (fun x₁ x₂ h => by injection h with _ h'; injection h')]
    exact (hExThird ht_Tb hw_sdiff).1

  let P_wx := mathcalT.image (fun q => (q.2.1, q.2.2))
  have hE23_eq_Pwx : E_23 = P_wx.image (fun p =>
      ({({u_hat, p.1} : Finset (Fin M.n)), {u_hat, p.1, p.2}} : Finset (Finset (Fin M.n)))) := by
    dsimp only [E_23, P_wx]
    rw [Finset.image_image]
    rfl

  have hE23_card : E_23.card = P_wx.card := by
    rw [hE23_eq_Pwx]
    refine Finset.card_image_of_injOn ?_
    intro p₁ hp₁ p₂ hp₂ hEq
    dsimp only at hEq
    rcases Finset.mem_image.mp hp₁ with ⟨q₁, hq₁, hqp₁⟩
    rcases Finset.mem_image.mp hp₂ with ⟨q₂, hq₂, hqp₂⟩
    rw [← hqp₁, ← hqp₂] at hEq ⊢
    dsimp only at hEq
    obtain ⟨_, _, _, _, _, hu_ne_w1, _, hx1_ne_u, hx1_ne_w, hc1_2, hc1_3, _⟩ := hT_props hq₁
    obtain ⟨_, _, _, _, _, _, _, _, _, hc2_2, hc2_3, _⟩ := hT_props hq₂
    have hm2 : ({u_hat, q₁.2.1} : Finset (Fin M.n)) ∈
        ({({u_hat, q₂.2.1} : Finset (Fin M.n)), {u_hat, q₂.2.1, q₂.2.2}} : Finset _) := by
      rw [← hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm2
    have hpair_eq : ({u_hat, q₁.2.1} : Finset (Fin M.n)) = {u_hat, q₂.2.1} := by
      rcases hm2 with h | h
      · exact h
      · exfalso; have := congrArg Finset.card h; omega
    have hw_eq : q₁.2.1 = q₂.2.1 := by
      have hw_in : q₁.2.1 ∈ ({u_hat, q₂.2.1} : Finset (Fin M.n)) := by rw [← hpair_eq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with h | h
      · exact absurd h.symm hu_ne_w1
      · exact h
    have hm3 : ({u_hat, q₁.2.1, q₁.2.2} : Finset (Fin M.n)) ∈
        ({({u_hat, q₂.2.1} : Finset (Fin M.n)), {u_hat, q₂.2.1, q₂.2.2}} : Finset _) := by
      rw [← hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm3
    have htri_eq : ({u_hat, q₁.2.1, q₁.2.2} : Finset (Fin M.n)) = {u_hat, q₂.2.1, q₂.2.2} := by
      rcases hm3 with h | h
      · exfalso; have := congrArg Finset.card h; omega
      · exact h
    have hx_eq : q₁.2.2 = q₂.2.2 := by
      have hx_in : q₁.2.2 ∈ ({u_hat, q₂.2.1, q₂.2.2} : Finset (Fin M.n)) := by
        rw [← htri_eq]; simp
      rw [← hw_eq] at hx_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
      rcases hx_in with h | h | h
      · exact absurd h hx1_ne_u
      · exact absurd h hx1_ne_w
      · exact h
    exact Prod.ext hw_eq hx_eq

  have hCount23 : mathcalT.card = E_23.card * 2 := by
    rw [hE23_card, Finset.card_eq_sum_card_image (fun q => (q.2.1, q.2.2)) mathcalT]
    refine Finset.sum_const_nat ?_
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q₀, hq₀, rfl⟩
    obtain ⟨ht₀_Tb, _, hu_t₀, hw_t₀, hw_not_VS, _, hx_t₀, hx_ne_u, hx_ne_w, _, hc3, _⟩ :=
      hT_props hq₀
    let g : Finset (Fin M.n) := {u_hat, q₀.2.1, q₀.2.2}
    have hFib : {q ∈ mathcalT | (q.2.1, q.2.2) = (q₀.2.1, q₀.2.2)} =
        (T_b.filter (fun t => g ⊆ zhTetFinset t)).image (fun t => (t, q₀.2.1, q₀.2.2)) := by
      ext ⟨t, w, x⟩
      simp only [Finset.mem_filter, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨hq_mem, rfl, rfl⟩
        obtain ⟨ht_Tb, _, hu_t, hw_t, _, _, hx_t, _, _, _, _, _⟩ := hT_props hq_mem
        refine ⟨t, ⟨ht_Tb, ?_⟩, rfl, rfl, rfl⟩
        intro z hz
        simp only [g, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hu_t
        · exact hw_t
        · exact hx_t
      · rintro ⟨t', ⟨ht_Tb, hg_sub⟩, rfl, rfl, rfl⟩
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht_Tb,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
          Finset.mem_sdiff.mpr ⟨hg_sub (by simp [g]), hw_not_VS⟩,
          Finset.mem_sdiff.mpr ⟨hg_sub (by simp [g]), ?_⟩⟩, rfl, rfl⟩
        rw [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hx_ne_u, hx_ne_w⟩
    rw [hFib, Finset.card_image_of_injective _ (fun t₁ t₂ h => by injection h)]
    refine hFaceMult2 g hc3 (by simp [g]) ⟨q₀.2.1, by simp [g], hw_not_VS⟩ ⟨q₀.1, ht₀_Tb, ?_⟩
    intro z hz
    simp only [g, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption

  let P_te := (T_b ×ˢ E_W).filter (fun p => p.2 ⊆ zhTetFinset p.1)
  have hE34_eq_Pte : E_34 = P_te.image (fun p =>
      ({insert u_hat p.2, zhTetFinset p.1} : Finset (Finset (Fin M.n)))) := by
    ext E'
    simp only [E_34, P_te, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨ht_Tb, _, _, hw_tet, hw_not_VS, hu_ne_w, hx_tet, hx_ne_u, hx_ne_w, _, _, _⟩ :=
        hT_props hq
      have he_EW : ({q.2.1, q.2.2} : Finset (Fin M.n)) ∈ E_W := by
        refine Finset.mem_filter.mpr ⟨?_, fun hsub => hw_not_VS (hsub (by simp))⟩
        simp only [surf2Edges, sigma_b, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map]
        refine ⟨Finset.card_pair hx_ne_w.symm, zhTetFinset q.1 \ {u_hat},
          ⟨q.1, List.mem_toFinset.mp ht_Tb, rfl⟩, ?_⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_sdiff.mpr ⟨hw_tet, Finset.notMem_singleton.mpr hu_ne_w.symm⟩
        · exact Finset.mem_sdiff.mpr ⟨hx_tet, Finset.notMem_singleton.mpr hx_ne_u⟩
      refine ⟨(q.1, {q.2.1, q.2.2}), ⟨⟨ht_Tb, he_EW⟩, ?_⟩, rfl⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · rintro ⟨⟨t, e⟩, ⟨⟨ht_Tb, he_EW⟩, he_sub⟩, rfl⟩
      obtain ⟨_, hu_not_e, _, _, ⟨w, x, hw_not_VS, hx_ne_w, rfl⟩⟩ := hEW_unpack he_EW
      have hw_tet : w ∈ zhTetFinset t := he_sub (by simp)
      have hx_tet : x ∈ zhTetFinset t := he_sub (by simp)
      have hx_ne_u : x ≠ u_hat := fun h => hu_not_e (by simp [h])
      refine ⟨(t, w, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht_Tb,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
        Finset.mem_sdiff.mpr ⟨hw_tet, hw_not_VS⟩,
        Finset.mem_sdiff.mpr ⟨hx_tet, ?_⟩⟩, rfl⟩
      rw [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hx_ne_u, hx_ne_w⟩

  have hE34_card : E_34.card = P_te.card := by
    rw [hE34_eq_Pte]
    refine Finset.card_image_of_injOn ?_
    intro p₁ hp₁ p₂ hp₂ hEq
    dsimp only at hEq
    have ht1_Tb' : p₁.1 ∈ T_b := (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1
    have he1_EW' : p₁.2 ∈ E_W := (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2
    have ht2_Tb' : p₂.1 ∈ T_b := (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1
    have he2_EW' : p₂.2 ∈ E_W := (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2
    obtain ⟨he1_c2, hu_not_e1, _, _, _⟩ := hEW_unpack he1_EW'
    obtain ⟨he2_c2, hu_not_e2, _, _, _⟩ := hEW_unpack he2_EW'
    have hc1_3 : (insert u_hat p₁.2).card = 3 := by
      rw [Finset.card_insert_of_notMem hu_not_e1, he1_c2]
    have hc2_3 : (insert u_hat p₂.2).card = 3 := by
      rw [Finset.card_insert_of_notMem hu_not_e2, he2_c2]
    have hc1_4 : (zhTetFinset p₁.1).card = 4 := hTetCard4 p₁.1 (hTb_info ht1_Tb').1
    have hc2_4 : (zhTetFinset p₂.1).card = 4 := hTetCard4 p₂.1 (hTb_info ht2_Tb').1
    have hm4 : zhTetFinset p₁.1 ∈ ({insert u_hat p₂.2, zhTetFinset p₂.1} : Finset _) := by
      rw [← hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm4
    have htet_eq : zhTetFinset p₁.1 = zhTetFinset p₂.1 := by
      rcases hm4 with h | h
      · exfalso; have := congrArg Finset.card h; omega
      · exact h
    have hp1_eq : p₁.1 = p₂.1 := hTetInj p₁.1 (hTb_info ht1_Tb').1 p₂.1 (hTb_info ht2_Tb').1 htet_eq
    have hm3 : insert u_hat p₁.2 ∈ ({insert u_hat p₂.2, zhTetFinset p₂.1} : Finset _) := by
      rw [← hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm3
    have hins_eq : insert u_hat p₁.2 = insert u_hat p₂.2 := by
      rcases hm3 with h | h
      · exact h
      · exfalso; have := congrArg Finset.card h; omega
    have he_eq : p₁.2 = p₂.2 := by
      calc p₁.2 = (insert u_hat p₁.2).erase u_hat := (Finset.erase_insert hu_not_e1).symm
        _ = (insert u_hat p₂.2).erase u_hat := by rw [hins_eq]
        _ = p₂.2 := Finset.erase_insert hu_not_e2
    exact Prod.ext hp1_eq he_eq

  have hPte_snd : P_te.image Prod.snd = E_W := by
    ext e
    simp only [P_te, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨p, ⟨⟨_, he_EW⟩, _⟩, rfl⟩; exact he_EW
    · intro he_EW
      obtain ⟨_, _, _, ⟨t₀, ht₀_Tb, he_sub⟩, _⟩ := hEW_unpack he_EW
      exact ⟨(t₀, e), ⟨⟨ht₀_Tb, he_EW⟩, he_sub⟩, rfl⟩

  have hCount34 : E_34.card = E_W.card * 2 := by
    rw [hE34_card, Finset.card_eq_sum_card_image Prod.snd P_te, hPte_snd]
    refine Finset.sum_const_nat ?_
    intro e he_EW
    obtain ⟨he_c2, hu_not_e, _, ⟨t₀, ht₀_Tb, he_sub₀⟩, ⟨w, _, hw_not_VS, _, hw_eq⟩⟩ :=
      hEW_unpack he_EW
    let g := insert u_hat e
    have hFib : {p ∈ P_te | p.2 = e} =
        (T_b.filter (fun t => g ⊆ zhTetFinset t)).image (fun t => (t, e)) := by
      ext ⟨t', e'⟩
      simp only [P_te, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨ht_Tb, _⟩, he_sub⟩, rfl⟩
        refine ⟨t', ⟨ht_Tb, ?_⟩, rfl, rfl⟩
        exact Finset.insert_subset_iff.mpr ⟨(hTb_info ht_Tb).2.1, he_sub⟩
      · rintro ⟨t, ⟨ht_Tb, hg_sub⟩, rfl, rfl⟩
        exact ⟨⟨⟨ht_Tb, he_EW⟩, fun z hz => hg_sub (Finset.mem_insert_of_mem hz)⟩, rfl⟩
    rw [hFib, Finset.card_image_of_injective _ (fun t₁ t₂ h => by injection h)]
    have hg_c3 : g.card = 3 := by
      rw [Finset.card_insert_of_notMem hu_not_e, he_c2]
    have hw_g : w ∈ g := Finset.mem_insert_of_mem (by rw [hw_eq]; simp)
    have hg_sub₀ : g ⊆ zhTetFinset t₀ :=
      Finset.insert_subset_iff.mpr ⟨(hTb_info ht₀_Tb).2.1, he_sub₀⟩
    exact hFaceMult2 g hg_c3 (Finset.mem_insert_self _ _) ⟨w, hw_g, hw_not_VS⟩ ⟨t₀, ht₀_Tb, hg_sub₀⟩

  have hEdges_final : (surf2Edges N_sd lidT).card = lidT.length + 2 * E_W.card := by
    rw [hEdgesCard_eq_SE, hSE_card_sum]
    omega
  change ((surf2Verts N_sd lidT).card : ℤ) - ((surf2Edges N_sd lidT).card : ℤ) + (lidT.length : ℤ) =
    (W_b.card : ℤ) - (E_W.card : ℤ) + (tets_ub.length : ℤ)
  rw [hVerts_final, hEdges_final]
  omega


theorem cut2ep_sphere_lid_disk_and_rim_cycle : (∀ (N : ℕ) (C : Finset (Fin N)) (trisC : List (Finset (Fin N))),
      FC1EDCoherentOriSurf2 N C trisC →
      let chi : ℤ := (C.card : ℤ) - ((surf2Edges N trisC).card : ℤ) + (trisC.length : ℤ)
      Even chi ∧ chi ≤ 2) →
    ∀ (M : ZHCombMan3) (c₁ : ℝ) (h_ext : Fin M.n → ℝ)
      (S : PBTCCombSurf2) (ι_S : Fin S.n → Fin M.n)
      (usOf : Fin S.n → List (Fin S.n))
      (tChainOf : Fin S.n → Fin S.n → Bool → List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
      (wChainOf : Fin S.n → Fin S.n → Bool → List (Fin M.n)),
      let V_S := Finset.univ.image ι_S
      IsFC1CombMan3 M →
      IsPBTCClosedOrientSurf2 S →
      Function.Injective ι_S →
      (∀ i : Fin S.n, ∀ f_b : Finset (Fin M.n), M.isBdryFace f_b → ι_S i ∉ f_b) →
      (∀ t ∈ M.tets, ¬ (zhTetFinset t ⊆ V_S)) →
      (∀ e : Finset (Fin M.n), e.card = 2 → e ⊆ V_S →
        (∃ t ∈ M.tets, e ⊆ zhTetFinset t) → ∃ f ∈ S.tris, e ⊆ (pbtcTriFinset f).image ι_S) →
      (∀ g : Finset (Fin M.n), g.card = 3 → g ⊆ V_S →
        (∃ t ∈ M.tets, g ⊆ zhTetFinset t) → ∃ f ∈ S.tris, g = (pbtcTriFinset f).image ι_S) →
      (∀ f ∈ S.tris,
        let g := (pbtcTriFinset f).image ι_S
        (∃ t_neg ∈ M.tets, g ⊆ zhTetFinset t_neg ∧ ∀ w ∈ zhTetFinset t_neg \ g, h_ext w < c₁) ∧
        (∃ t_pos ∈ M.tets, g ⊆ zhTetFinset t_pos ∧ ∀ w ∈ zhTetFinset t_pos \ g, c₁ < h_ext w)) →
      (∀ t ∈ M.tets, (zhTetFinset t ∩ V_S).Nonempty →
        (∀ w ∈ zhTetFinset t \ V_S, h_ext w < c₁) ∨ (∀ w ∈ zhTetFinset t \ V_S, c₁ < h_ext w)) →
      (∀ u v : Fin S.n, (∃ f ∈ S.tris, pbtcTriHasDirEdge f u v = true) → ∀ b : Bool,
        IsCut2EPSphereEdgeLinkChain M c₁ h_ext S ι_S u v b (tChainOf u v b) (wChainOf u v b) ∧
        tChainOf v u b = (tChainOf u v b).reverse ∧
        wChainOf v u b = (wChainOf u v b).reverse) →
      (∀ u : Fin S.n,
        let us := usOf u
        3 ≤ us.length ∧
        us.Nodup ∧
        u ∉ us ∧
        (∀ k : Fin us.length,
          let v₀ := us[k.val]'k.isLt
          let v₁ := us[(k.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
          ∃! f : Fin S.n × Fin S.n × Fin S.n, f ∈ S.tris ∧ pbtcTriFinset f = {u, v₀, v₁} ∧
            pbtcTriHasDirEdge f u v₀ = true) ∧
        (∀ f ∈ S.tris, u ∈ pbtcTriFinset f →
          ∃ k : Fin us.length,
            pbtcTriFinset f = {u, us[k.val]'k.isLt,
              us[(k.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))})) →
      ∃ cycLidOf : Fin S.n → Bool → List (Fin (cut2epSdCard M)),
        ∀ u : Fin S.n, ∀ b : Bool,
          let lidT := cut2epSphLidTris M c₁ h_ext V_S (ι_S u) b
          let cyc := cycLidOf u b
          IsCombDisk2 (cut2epSdCard M) lidT ∧
          IsBdryCycleWalk2 (cut2epSdCard M) lidT cyc ∧
          (cyc.map (fun j => ((cut2epSdEquiv M).symm j).1)) =
            (List.finRange (usOf u).length).flatMap (fun i =>
              let v := (usOf u)[i.val]'i.isLt
              (cut2epEdgeRimSimps (ι_S u) (ι_S v) (tChainOf u v b) (wChainOf u v b)).dropLast) :=
by
  classical
  intro hCoherentEuler M c₁ h_ext S ι_S usOf tChainOf wChainOf V_S
    hFC1 hClosedOri hInj hInt hNo4 hEdgeFull hTriFull hTwoSided hPureSide hChains husOf
  obtain ⟨cycLidOf, hRim⟩ :=
    cut2ep_lid_rim_cycle_walk M c₁ h_ext S ι_S usOf tChainOf wChainOf
      hFC1 hClosedOri hInj hInt hNo4 hEdgeFull hTwoSided hPureSide
      (fun u v huv b => (hChains u v huv b).1) husOf
  refine ⟨cycLidOf, fun u b => ?_⟩
  dsimp only
  let lidT := cut2epSphLidTris M c₁ h_ext V_S (ι_S u) b
  let cyc := cycLidOf u b
  obtain ⟨hBdryWalk, hMapEq⟩ := hRim u b
  have hu_VS : ι_S u ∈ V_S := Finset.mem_image_of_mem ι_S (Finset.mem_univ u)
  have hPure_u : ∀ t ∈ M.tets, ι_S u ∈ zhTetFinset t →
      (∀ w ∈ zhTetFinset t \ V_S, h_ext w < c₁) ∨
      (∀ w ∈ zhTetFinset t \ V_S, c₁ < h_ext w) :=
    fun t ht hu_t => hPureSide t ht ⟨ι_S u, Finset.mem_inter.mpr ⟨hu_t, hu_VS⟩⟩
  have hEx_t0 : ∃ t₀ ∈ M.tets, ι_S u ∈ zhTetFinset t₀ ∧
      (if b then ∀ w ∈ zhTetFinset t₀ \ V_S, c₁ < h_ext w
       else ∀ w ∈ zhTetFinset t₀ \ V_S, h_ext w < c₁) := by
    have hus_u := husOf u
    have hd3 : 3 ≤ (usOf u).length := hus_u.1
    let k₀ : Fin (usOf u).length := ⟨0, by omega⟩
    obtain ⟨f₀, ⟨hf₀_mem, hf₀_eq, _⟩, _⟩ := hus_u.2.2.2.1 k₀
    have hu_f0 : u ∈ pbtcTriFinset f₀ := by
      rw [hf₀_eq]
      simp
    have hgu_mem : ι_S u ∈ (pbtcTriFinset f₀).image ι_S :=
      Finset.mem_image_of_mem ι_S hu_f0
    have hg₀_sub_VS : (pbtcTriFinset f₀).image ι_S ⊆ V_S := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨q, _, rfl⟩
      exact Finset.mem_image_of_mem ι_S (Finset.mem_univ q)
    obtain ⟨⟨t_neg, ht_neg_mem, hg_neg, hw_neg⟩, ⟨t_pos, ht_pos_mem, hg_pos, hw_pos⟩⟩ :=
      hTwoSided f₀ hf₀_mem
    cases b with
    | false =>
      refine ⟨t_neg, ht_neg_mem, hg_neg hgu_mem, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      intro w hw
      obtain ⟨hw_tet, hw_not_VS⟩ := Finset.mem_sdiff.mp hw
      exact hw_neg w (Finset.mem_sdiff.mpr ⟨hw_tet, fun hw_g => hw_not_VS (hg₀_sub_VS hw_g)⟩)
    | true =>
      refine ⟨t_pos, ht_pos_mem, hg_pos hgu_mem, ?_⟩
      simp only [↓reduceIte]
      intro w hw
      obtain ⟨hw_tet, hw_not_VS⟩ := Finset.mem_sdiff.mp hw
      exact hw_pos w (Finset.mem_sdiff.mpr ⟨hw_tet, fun hw_g => hw_not_VS (hg₀_sub_VS hw_g)⟩)
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ :=
    cut2ep_lid_local_comb_and_links M c₁ h_ext V_S (ι_S u) b
      hFC1 hu_VS (hInt u) hNo4 hEx_t0 hPure_u
  have hc6 : IsSimpleGraphConn (surf2Verts (cut2epSdCard M) lidT) lidT :=
    cut2ep_lid_global_conn M c₁ h_ext S ι_S usOf tChainOf wChainOf u b
      hFC1 hClosedOri hInj hInt hNo4 hEdgeFull hTwoSided hPureSide
      (fun v huv => (hChains u v huv b).1) (husOf u)
  have ⟨hCycLen, _hCycNodup, hCycMem, hCycEdges⟩ := hBdryWalk
  have h0_lt : 0 < cyc.length := Nat.lt_of_lt_of_le (by decide : 0 < 3) hCycLen
  have hc7 : (surf2BdryEdges (cut2epSdCard M) lidT).Nonempty :=
    ⟨_, hCycEdges ⟨0, h0_lt⟩⟩
  let R_bdry : Fin (cut2epSdCard M) → Fin (cut2epSdCard M) → Prop :=
    fun a c => ∃ e ∈ surf2BdryEdges (cut2epSdCard M) lidT, a ∈ e ∧ c ∈ e
  have hR_symm : ∀ {x y}, Relation.ReflTransGen R_bdry x y → Relation.ReflTransGen R_bdry y x := by
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨e, he, ha, hb⟩
      exact Relation.ReflTransGen.head ⟨e, he, hb, ha⟩ ih
  have hReach0 : ∀ (m : ℕ) (hm : m < cyc.length),
      Relation.ReflTransGen R_bdry (cyc[0]'h0_lt) (cyc[m]'hm) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact Relation.ReflTransGen.refl
    | succ m ih =>
      intro hm1
      have hm : m < cyc.length := Nat.lt_of_succ_lt hm1
      have he_m := hCycEdges ⟨m, hm⟩
      have hmod : (m + 1) % cyc.length = m + 1 := Nat.mod_eq_of_lt hm1
      have h_idx_eq : cyc[(m + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hm)) =
          cyc[m + 1]'hm1 := by
        simp only [hmod]
      have hstep : R_bdry (cyc[m]'hm) (cyc[m + 1]'hm1) := by
        refine ⟨_, he_m, Finset.mem_insert_self _ _, ?_⟩
        rw [← h_idx_eq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact Relation.ReflTransGen.tail (ih hm) hstep
  have hc8 : ∀ u_b : Fin (cut2epSdCard M),
      (∃ e ∈ surf2BdryEdges (cut2epSdCard M) lidT, u_b ∈ e) →
      ∀ v_b : Fin (cut2epSdCard M),
        (∃ e ∈ surf2BdryEdges (cut2epSdCard M) lidT, v_b ∈ e) →
          Relation.ReflTransGen R_bdry u_b v_b := by
    intro u_b hu_b v_b hv_b
    have hu_mem : u_b ∈ cyc := (hCycMem u_b).mpr hu_b
    have hv_mem : v_b ∈ cyc := (hCycMem v_b).mpr hv_b
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu_mem
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv_mem
    exact Relation.ReflTransGen.trans (hR_symm (hReach0 i hi)) (hReach0 k hk)
  let tets_ub := M.tets.filter (fun t =>
    decide (ι_S u ∈ zhTetFinset t ∧
      (if b then ∀ w ∈ zhTetFinset t \ V_S, c₁ < h_ext w
       else ∀ w ∈ zhTetFinset t \ V_S, h_ext w < c₁)))
  have htets_nodup : tets_ub.Nodup :=
    (List.Nodup.of_map zhTetFinset hFC1.2.1).filter _
  have htets_mem : ∀ t, t ∈ tets_ub ↔
      (t ∈ M.tets ∧ ι_S u ∈ zhTetFinset t ∧
        (if b then ∀ w ∈ zhTetFinset t \ V_S, c₁ < h_ext w
         else ∀ w ∈ zhTetFinset t \ V_S, h_ext w < c₁)) := by
    intro t
    simp only [tets_ub, List.mem_filter, decide_eq_true_eq]
  have hEulerEq :=
    cut2ep_lid_euler_eq_hemi_off_eq M c₁ h_ext V_S (ι_S u) b tets_ub
      hFC1 hu_VS (hInt u) hNo4 hPure_u htets_nodup htets_mem
  have hEulerOne :=
    cut2ep_link_hemi_off_eq_euler_one hCoherentEuler M c₁ h_ext S ι_S usOf tChainOf wChainOf
      u b tets_ub hFC1 hClosedOri hInj hInt hNo4 hEdgeFull hTriFull hTwoSided hPureSide
      (fun v huv b' => (hChains u v huv b').1) (husOf u) htets_nodup htets_mem
  have hc9 : ((surf2Verts (cut2epSdCard M) lidT).card : ℤ) -
      ((surf2Edges (cut2epSdCard M) lidT).card : ℤ) + (lidT.length : ℤ) = 1 :=
    hEulerEq.trans hEulerOne
  exact ⟨⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9⟩, hBdryWalk, hMapEq⟩

