import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part044
import Submission.ConwayDiagram.ZeroHandle.Part053

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem pecs_guard_coarse_face_subdiv_comb_and_edge_chain : ∀ (N_raw N_pos : ZHCombMan3)
      (π_pos : (Fin N_pos.n → ℝ) →ₗ[ℝ] (Fin N_raw.n → ℝ)),
      IsFC1CombMan3 N_raw →
      IsFC1CombMan3 N_pos →
      Set.InjOn π_pos N_pos.carrier →
      PFGSPosBdrySubdivSpec N_raw N_pos π_pos →
      (∀ r₁ r₂ : Fin N_raw.n, r₁ ≠ r₂ →
        pfgsEdgeChain N_raw N_pos π_pos r₁ r₂ =
          (pfgsEdgeChain N_raw N_pos π_pos r₂ r₁).reverse) ∧
      (∀ (r₀ r₁ r₂ : Fin N_raw.n)
         (t_r : Fin N_raw.n × Fin N_raw.n × Fin N_raw.n × Fin N_raw.n),
        N_raw.isBdryFace {r₀, r₁, r₂} →
        t_r ∈ N_raw.tets →
        (zhTetHasOrientedFace t_r r₀ r₁ r₂ = true ∨
         zhTetHasOrientedFace t_r r₀ r₂ r₁ = true) →
        let subTris := (pfgsOrientedBdryFaces N_pos).filter (fun f =>
          @decide (π_pos (Pi.single f.1 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} ∧
                   π_pos (Pi.single f.2.1 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} ∧
                   π_pos (Pi.single f.2.2 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂})
            (Classical.propDecidable _))
        let tris := subTris.map pbtcTriFinset
        tris ≠ [] ∧
        tris.Nodup ∧
        (∀ s ∈ tris, s.card = 3) ∧
        (∀ e₂ ∈ surf2Edges N_pos.n tris,
          (tris.filter (fun s => decide (e₂ ⊆ s))).length = 1 ∨
          (tris.filter (fun s => decide (e₂ ⊆ s))).length = 2) ∧
        (surf2BdryEdges N_pos.n tris).Nonempty ∧
        (∀ u ∈ surf2Verts N_pos.n tris,
          let lkEdges := (tris.filter (fun s => decide (u ∈ s))).map (fun s => s \ {u})
          let lkVerts := Finset.univ.filter (fun w => ∃ s ∈ lkEdges, w ∈ s)
          IsSimpleGraphConn lkVerts lkEdges) ∧
        IsCompact (surf2Carrier N_pos.n tris) ∧
        surf2Carrier N_pos.n tris ⊆ N_pos.carrier ∧
        π_pos '' (surf2Carrier N_pos.n tris) = zhSimplexCarrier N_raw.n {r₀, r₁, r₂} ∧
        (IsPreconnected (surf2Carrier N_pos.n tris) →
          IsSimpleGraphConn (surf2Verts N_pos.n tris) tris) ∧
        (∀ a b : Fin N_raw.n,
          a ≠ b →
          a ∈ ({r₀, r₁, r₂} : Finset (Fin N_raw.n)) →
          b ∈ ({r₀, r₁, r₂} : Finset (Fin N_raw.n)) →
          let ev := pfgsEdgeChain N_raw N_pos π_pos a b
          2 ≤ ev.length ∧
          ev.Nodup ∧
          (∀ h0 : 0 < ev.length, π_pos (Pi.single (ev[0]'h0) 1) = Pi.single a 1) ∧
          (∀ hm : ev.length - 1 < ev.length,
            π_pos (Pi.single (ev[ev.length - 1]'hm) 1) = Pi.single b 1) ∧
          (∀ k : ℕ, ∀ hk : k + 1 < ev.length,
            ({ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk} : Finset (Fin N_pos.n)) ∈
              surf2Edges N_pos.n tris) ∧
          (∀ s ∈ surf2Edges N_pos.n tris,
            (∀ x ∈ s, π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {a, b}) →
            ∃ k : ℕ, ∃ hk : k + 1 < ev.length,
              s = {ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk}) ∧
          (∀ v ∈ surf2Verts N_pos.n tris,
            π_pos (Pi.single v 1) ∈ zhSimplexCarrier N_raw.n {a, b} → v ∈ ev))) :=
by
  intro N_raw N_pos π_pos _hFC1_raw hFC1_pos hInj_pos hSubdiv
  have hCard2_ub : ∀ {α : Type} [DecidableEq α] (a b : α),
      ({a, b} : Finset α).card ≤ 2 := by
    intro α _ a b
    exact le_trans (Finset.card_insert_le a {b}) (by simp)
  have hCard3_ub : ∀ {α : Type} [DecidableEq α] (a b c : α),
      ({a, b, c} : Finset α).card ≤ 3 := by
    intro α _ a b c
    exact le_trans (Finset.card_insert_le a {b, c}) (Nat.succ_le_succ (hCard2_ub b c))
  have hCard4_distinct : ∀ {α : Type} [DecidableEq α] {a b c d : α},
      ({a, b, c, d} : Finset α).card = 4 →
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    intro α _ a b c d h4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl
      have hsub : ({a, a, c, d} : Finset α) ⊆ {a, c, d} := by
        intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hle := le_trans (Finset.card_le_card hsub) (hCard3_ub a c d); omega
    · rintro rfl
      have hsub : ({a, b, a, d} : Finset α) ⊆ {a, b, d} := by
        intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hle := le_trans (Finset.card_le_card hsub) (hCard3_ub a b d); omega
    · rintro rfl
      have hsub : ({a, b, c, a} : Finset α) ⊆ {a, b, c} := by
        intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hle := le_trans (Finset.card_le_card hsub) (hCard3_ub a b c); omega
    · rintro rfl
      have hsub : ({a, b, b, d} : Finset α) ⊆ {a, b, d} := by
        intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hle := le_trans (Finset.card_le_card hsub) (hCard3_ub a b d); omega
    · rintro rfl
      have hsub : ({a, b, c, b} : Finset α) ⊆ {a, b, c} := by
        intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hle := le_trans (Finset.card_le_card hsub) (hCard3_ub a b c); omega
    · rintro rfl
      have hsub : ({a, b, c, c} : Finset α) ⊆ {a, b, c} := by
        intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hle := le_trans (Finset.card_le_card hsub) (hCard3_ub a b c); omega
  have hIns_sdiff : ∀ {n : ℕ} {F : Finset (Fin n)} {u : Fin n},
      u ∈ F → insert u (F \ {u}) = F := by
    intro n F u hu
    rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hu]
  have hSingle_mem : ∀ {n : ℕ} {s : Finset (Fin n)} {x : Fin n},
      x ∈ s → Pi.single x (1 : ℝ) ∈ zhSimplexCarrier n s := by
    intro n s x hxs
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · by_cases hix : i = x
      · subst hix; simp
      · simp [Pi.single_eq_of_ne hix]
    · rw [Finset.sum_eq_single x (fun j _ hj => Pi.single_eq_of_ne hj 1)
        (fun h => absurd (Finset.mem_univ x) h), Pi.single_eq_same]
    · have hne : i ≠ x := fun h => hi (h ▸ hxs)
      exact Pi.single_eq_of_ne hne 1
  have hSingleton_carr_eq : ∀ {n : ℕ} {r : Fin n} {w : Fin n → ℝ},
      w ∈ zhSimplexCarrier n {r} → w = Pi.single r 1 := by
    intro n r w hw
    have hsum : w r = 1 := by
      have h1 := hw.2.1
      rw [Finset.sum_eq_single r
        (fun j _ hj => hw.2.2 j (by simp [hj]))
        (fun h => absurd (Finset.mem_univ r) h)] at h1
      exact h1
    funext i
    by_cases hir : i = r
    · subst hir; simp [hsum]
    · rw [hw.2.2 i (by simp [hir]), Pi.single_eq_of_ne hir]
  have hPair_carr_sum : ∀ {n : ℕ} {r₁ r₂ : Fin n} {w : Fin n → ℝ},
      r₁ ≠ r₂ → w ∈ zhSimplexCarrier n {r₁, r₂} → w r₁ + w r₂ = 1 := by
    intro n r₁ r₂ w hne hw
    have hsub : ∑ i ∈ ({r₁, r₂} : Finset (Fin n)), w i = ∑ i : Fin n, w i :=
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)
    rw [Finset.sum_pair hne, hw.2.1] at hsub
    exact hsub
  have hLen1_mem_eq : ∀ {α : Type} {l : List α} {x y : α},
      l.length = 1 → x ∈ l → y ∈ l → x = y := by
    intro α l x y hlen hx hy
    rcases l with _ | ⟨a, _ | ⟨b, _⟩⟩
    · simp at hlen
    · simp at hx hy; rw [hx, hy]
    · simp at hlen
  have hFilt_map_len : ∀ {α β : Type} (f : α → β) (p : β → Bool) (l : List α),
      ((l.map f).filter p).length = (l.filter (fun a => p (f a))).length := by
    intro α β f p l
    rw [List.filter_map, List.length_map]
    rfl
  have hSingle_carr : ∀ x : Fin N_pos.n, Pi.single x (1 : ℝ) ∈ N_pos.carrier := by
    intro x
    obtain ⟨t, ht, hx⟩ := hFC1_pos.2.2.2.1 x
    exact ⟨t, ht, hSingle_mem hx⟩
  have hSingle_inj : ∀ {x y : Fin N_pos.n},
      π_pos (Pi.single x 1) = π_pos (Pi.single y 1) → x = y := by
    intro x y hEq
    have hxy := hInj_pos (hSingle_carr x) (hSingle_carr y) hEq
    by_contra hne
    have hval := congrFun hxy x
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval
    norm_num at hval

  
  
  
  have hRev : ∀ r₁ r₂ : Fin N_raw.n, r₁ ≠ r₂ →
      pfgsEdgeChain N_raw N_pos π_pos r₁ r₂ =
        (pfgsEdgeChain N_raw N_pos π_pos r₂ r₁).reverse := by
    intro r₁ r₂ hr₁₂
    let candOf : Finset (Fin N_raw.n) → List (Fin N_pos.n) := fun s =>
      (List.finRange N_pos.n).filter (fun x =>
        @decide ((∃ f : Finset (Fin N_pos.n), N_pos.isBdryFace f ∧ x ∈ f) ∧
          π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n s)
          (Classical.propDecidable _))
    let cmpOf : Fin N_raw.n → Fin N_pos.n → Fin N_pos.n → Bool := fun b x y =>
      @decide ((π_pos (Pi.single x 1)) b ≤ (π_pos (Pi.single y 1)) b)
        (Classical.propDecidable _)
    have hCand_eq : candOf {r₁, r₂} = candOf {r₂, r₁} :=
      congrArg candOf (Finset.pair_comm r₁ r₂)
    have hev1 : pfgsEdgeChain N_raw N_pos π_pos r₁ r₂ =
        (candOf {r₁, r₂}).mergeSort (cmpOf r₂) := rfl
    have hev2 : pfgsEdgeChain N_raw N_pos π_pos r₂ r₁ =
        (candOf {r₂, r₁}).mergeSort (cmpOf r₁) := rfl
    rw [hev1, hev2, ← hCand_eq]
    set L₀ := candOf {r₁, r₂}
    have hMem_carr : ∀ x ∈ L₀, π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂} := by
      intro x hx
      rcases List.mem_filter.mp hx with ⟨_, hdec⟩
      exact ((@decide_eq_true_eq _ (Classical.propDecidable _)).mp hdec).2
    have hCmp_trans : ∀ b : Fin N_raw.n, ∀ x y z : Fin N_pos.n,
        cmpOf b x y = true → cmpOf b y z = true → cmpOf b x z = true := by
      intro b x y z hxy hyz
      have h1 := (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hxy
      have h2 := (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hyz
      exact (@decide_eq_true_eq _ (Classical.propDecidable _)).mpr (le_trans h1 h2)
    have hCmp_total : ∀ b : Fin N_raw.n, ∀ x y : Fin N_pos.n,
        (cmpOf b x y || cmpOf b y x) = true := by
      intro b x y
      rw [Bool.or_eq_true]
      rcases le_total ((π_pos (Pi.single x 1)) b) ((π_pos (Pi.single y 1)) b) with h | h
      · exact Or.inl ((@decide_eq_true_eq _ (Classical.propDecidable _)).mpr h)
      · exact Or.inr ((@decide_eq_true_eq _ (Classical.propDecidable _)).mpr h)
    have hPerm₁ : (L₀.mergeSort (cmpOf r₂)).Perm L₀ := List.mergeSort_perm L₀ (cmpOf r₂)
    have hPerm₂ : (L₀.mergeSort (cmpOf r₁)).Perm L₀ := List.mergeSort_perm L₀ (cmpOf r₁)
    have hPerm_rev : (L₀.mergeSort (cmpOf r₂)).Perm ((L₀.mergeSort (cmpOf r₁)).reverse) :=
      hPerm₁.trans (hPerm₂.symm.trans (List.reverse_perm _).symm)
    let R_le : Fin N_pos.n → Fin N_pos.n → Prop :=
      fun x y => (π_pos (Pi.single x 1)) r₂ ≤ (π_pos (Pi.single y 1)) r₂
    have hPW₁ : List.Pairwise R_le (L₀.mergeSort (cmpOf r₂)) := by
      refine (List.pairwise_mergeSort (hCmp_trans r₂) (hCmp_total r₂) L₀).imp ?_
      intro x y hxy
      exact (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hxy
    have hPW₂_raw : List.Pairwise
        (fun x y => (π_pos (Pi.single x 1)) r₁ ≤ (π_pos (Pi.single y 1)) r₁)
        (L₀.mergeSort (cmpOf r₁)) := by
      refine (List.pairwise_mergeSort (hCmp_trans r₁) (hCmp_total r₁) L₀).imp ?_
      intro x y hxy
      exact (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hxy
    have hPW₂_rev : List.Pairwise R_le ((L₀.mergeSort (cmpOf r₁)).reverse) := by
      have hrev := List.pairwise_reverse.mpr hPW₂_raw
      refine List.Pairwise.imp_of_mem ?_ hrev
      intro x y hx hy hyx
      have hx_L₀ : x ∈ L₀ := hPerm₂.subset (List.mem_reverse.mp hx)
      have hy_L₀ : y ∈ L₀ := hPerm₂.subset (List.mem_reverse.mp hy)
      have hsx := hPair_carr_sum hr₁₂ (hMem_carr x hx_L₀)
      have hsy := hPair_carr_sum hr₁₂ (hMem_carr y hy_L₀)
      dsimp [R_le]
      linarith
    refine List.Perm.eq_of_pairwise ?_ hPW₁ hPW₂_rev hPerm_rev
    intro x y hx hy hxy hyx
    have hx_carr := hMem_carr x (hPerm₁.subset hx)
    have hy_carr := hMem_carr y (hPerm₂.subset (List.mem_reverse.mp hy))
    have heq_r2 : (π_pos (Pi.single x 1)) r₂ = (π_pos (Pi.single y 1)) r₂ :=
      le_antisymm hxy hyx
    have hsx := hPair_carr_sum hr₁₂ hx_carr
    have hsy := hPair_carr_sum hr₁₂ hy_carr
    have heq_r1 : (π_pos (Pi.single x 1)) r₁ = (π_pos (Pi.single y 1)) r₁ := by linarith
    apply hSingle_inj
    funext i
    by_cases hi1 : i = r₁
    · subst hi1; exact heq_r1
    · by_cases hi2 : i = r₂
      · subst hi2; exact heq_r2
      · have hni : i ∉ ({r₁, r₂} : Finset (Fin N_raw.n)) := by simp [hi1, hi2]
        rw [hx_carr.2.2 i hni, hy_carr.2.2 i hni]

  
  
  
  let B_all : List (Finset (Fin N_pos.n)) := (pfgsOrientedBdryFaces N_pos).map pbtcTriFinset
  have hTetFaces_nodup_sub : ∀ t ∈ N_pos.tets,
      ((pfgsTetOrientedFaces t).map pbtcTriFinset).Nodup ∧
      ∀ f ∈ pfgsTetOrientedFaces t, pbtcTriFinset f ⊆ zhTetFinset t := by
    intro t ht
    have ht4 : ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin N_pos.n)).card = 4 :=
      hFC1_pos.2.2.1 t ht
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hCard4_distinct ht4
    refine ⟨?_, ?_⟩
    · dsimp [pfgsTetOrientedFaces, pbtcTriFinset, List.map]
      rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, ?_, List.nodup_singleton _⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (hEq | hEq | hEq)
        · have hmem : t.1 ∈ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin N_pos.n)) := by
            rw [hEq]; simp
          simp [h01, h02, h03] at hmem
        · have hmem : t.1 ∈ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin N_pos.n)) := by
            rw [hEq]; simp
          simp [h01, h02, h03] at hmem
        · have hmem : t.1 ∈ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin N_pos.n)) := by
            rw [hEq]; simp
          simp [h01, h02, h03] at hmem
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (hEq | hEq)
        · have hmem : t.2.1 ∈ ({t.1, t.2.2.2, t.2.2.1} : Finset (Fin N_pos.n)) := by
            rw [hEq]; simp
          simp [h01.symm, h13, h12] at hmem
        · have hmem : t.2.1 ∈ ({t.1, t.2.2.2, t.2.2.1} : Finset (Fin N_pos.n)) := by
            rw [hEq]; simp
          simp [h01.symm, h13, h12] at hmem
      · simp only [List.mem_singleton]
        intro hEq
        have hmem : t.2.2.1 ∈ ({t.1, t.2.1, t.2.2.2} : Finset (Fin N_pos.n)) := by
          rw [hEq]; simp
        simp [h02.symm, h12.symm, h23] at hmem
    · intro f hf u hu
      simp only [pfgsTetOrientedFaces, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;>
        (simp only [pbtcTriFinset, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu ⊢;
         tauto)

  have hBall_iff : ∀ F : Finset (Fin N_pos.n), F ∈ B_all ↔ N_pos.isBdryFace F := by
    intro F
    constructor
    · intro hF
      rcases List.mem_map.mp hF with ⟨f, hf, rfl⟩
      unfold pfgsOrientedBdryFaces at hf
      rcases List.mem_filter.mp hf with ⟨_, hdec⟩
      exact (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hdec
    · rintro ⟨hF_card, hF_len⟩
      have hex_t : ∃ t ∈ N_pos.tets, F ⊆ zhTetFinset t := by
        cases hFilt : N_pos.tets.filter (fun t => decide (F ⊆ zhTetFinset t)) with
        | nil => simp [hFilt] at hF_len
        | cons t _ =>
          have hm : t ∈ N_pos.tets.filter (fun t => decide (F ⊆ zhTetFinset t)) := by
            simp [hFilt]
          rcases List.mem_filter.mp hm with ⟨ht, hsub⟩
          exact ⟨t, ht, of_decide_eq_true hsub⟩
      obtain ⟨t, ht, hF_sub⟩ := hex_t
      have ht_card4 : (zhTetFinset t).card = 4 := hFC1_pos.2.2.1 t ht
      have hnot_all : ¬ (t.1 ∈ F ∧ t.2.1 ∈ F ∧ t.2.2.1 ∈ F ∧ t.2.2.2 ∈ F) := by
        rintro ⟨h0, h1, h2, h3⟩
        have hsub_rev : zhTetFinset t ⊆ F := by
          intro u hu
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl <;> assumption
        have hle := Finset.card_le_card hsub_rev
        omega
      have hex_f : ∃ f' ∈ pfgsTetOrientedFaces t, pbtcTriFinset f' = F := by
        by_cases h0 : t.1 ∈ F
        · by_cases h1 : t.2.1 ∈ F
          · by_cases h2 : t.2.2.1 ∈ F
            · have h3 : t.2.2.2 ∉ F := fun h3 => hnot_all ⟨h0, h1, h2, h3⟩
              have hsub3 : F ⊆ {t.1, t.2.2.1, t.2.1} := by
                intro u hu
                have hut := hF_sub hu
                simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hut
                rcases hut with rfl | rfl | rfl | rfl
                · simp
                · simp
                · simp
                · exact absurd hu h3
              have hle3 : ({t.1, t.2.2.1, t.2.1} : Finset (Fin N_pos.n)).card ≤ F.card := by
                rw [hF_card]; exact hCard3_ub _ _ _
              exact ⟨(t.1, t.2.2.1, t.2.1), by simp [pfgsTetOrientedFaces],
                (Finset.eq_of_subset_of_card_le hsub3 hle3).symm⟩
            · have hsub2 : F ⊆ {t.1, t.2.1, t.2.2.2} := by
                intro u hu
                have hut := hF_sub hu
                simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hut
                rcases hut with rfl | rfl | rfl | rfl
                · simp
                · simp
                · exact absurd hu h2
                · simp
              have hle2 : ({t.1, t.2.1, t.2.2.2} : Finset (Fin N_pos.n)).card ≤ F.card := by
                rw [hF_card]; exact hCard3_ub _ _ _
              exact ⟨(t.1, t.2.1, t.2.2.2), by simp [pfgsTetOrientedFaces],
                (Finset.eq_of_subset_of_card_le hsub2 hle2).symm⟩
          · have hsub1 : F ⊆ {t.1, t.2.2.2, t.2.2.1} := by
              intro u hu
              have hut := hF_sub hu
              simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hut
              rcases hut with rfl | rfl | rfl | rfl
              · simp
              · exact absurd hu h1
              · simp
              · simp
            have hle1 : ({t.1, t.2.2.2, t.2.2.1} : Finset (Fin N_pos.n)).card ≤ F.card := by
              rw [hF_card]; exact hCard3_ub _ _ _
            exact ⟨(t.1, t.2.2.2, t.2.2.1), by simp [pfgsTetOrientedFaces],
              (Finset.eq_of_subset_of_card_le hsub1 hle1).symm⟩
        · have hsub0 : F ⊆ {t.2.1, t.2.2.1, t.2.2.2} := by
            intro u hu
            have hut := hF_sub hu
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hut
            rcases hut with rfl | rfl | rfl | rfl
            · exact absurd hu h0
            · simp
            · simp
            · simp
          have hle0 : ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin N_pos.n)).card ≤ F.card := by
            rw [hF_card]; exact hCard3_ub _ _ _
          exact ⟨(t.2.1, t.2.2.1, t.2.2.2), by simp [pfgsTetOrientedFaces],
            (Finset.eq_of_subset_of_card_le hsub0 hle0).symm⟩
      obtain ⟨f', hf'_slot, hf'_eq⟩ := hex_f
      refine List.mem_map.mpr ⟨f', ?_, hf'_eq⟩
      unfold pfgsOrientedBdryFaces
      rw [List.mem_filter]
      refine ⟨List.mem_flatMap.mpr ⟨t, ht, hf'_slot⟩, ?_⟩
      have hB : N_pos.isBdryFace {f'.1, f'.2.1, f'.2.2} := by
        change N_pos.isBdryFace (pbtcTriFinset f')
        rw [hf'_eq]
        exact ⟨hF_card, hF_len⟩
      exact (@decide_eq_true_eq _ (Classical.propDecidable _)).mpr hB

  have hBall_nodup : B_all.Nodup := by
    let P_bdry : (Fin N_pos.n × Fin N_pos.n × Fin N_pos.n) → Bool :=
      fun f => @decide (N_pos.isBdryFace {f.1, f.2.1, f.2.2}) (Classical.propDecidable _)
    let g_tet : (Fin N_pos.n × Fin N_pos.n × Fin N_pos.n × Fin N_pos.n) →
        List (Finset (Fin N_pos.n)) :=
      fun t => ((pfgsTetOrientedFaces t).filter P_bdry).map pbtcTriFinset
    have hBall_eq : B_all = N_pos.tets.flatMap g_tet := by
      dsimp [B_all, pfgsOrientedBdryFaces, P_bdry, g_tet]
      rw [List.filter_flatMap, List.map_flatMap]
    rw [hBall_eq, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro t ht
      exact (hTetFaces_nodup_sub t ht).1.sublist (List.Sublist.map pbtcTriFinset List.filter_sublist)
    · have hTets_nodup : N_pos.tets.Nodup := List.Nodup.of_map zhTetFinset hFC1_pos.2.1
      refine List.Pairwise.imp_of_mem ?_ hTets_nodup
      intro t₁ t₂ ht₁ ht₂ hne F hF₁ hF₂
      rcases List.mem_map.mp hF₁ with ⟨f₁, hf₁_filt, rfl⟩
      rcases List.mem_filter.mp hf₁_filt with ⟨hf₁_slot, hdec₁⟩
      rcases List.mem_map.mp hF₂ with ⟨f₂, hf₂_filt, hf₂_eq⟩
      rcases List.mem_filter.mp hf₂_filt with ⟨hf₂_slot, _⟩
      have hB : N_pos.isBdryFace (pbtcTriFinset f₁) :=
        (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hdec₁
      have hsub₁ : pbtcTriFinset f₁ ⊆ zhTetFinset t₁ := (hTetFaces_nodup_sub t₁ ht₁).2 f₁ hf₁_slot
      have hsub₂ : pbtcTriFinset f₁ ⊆ zhTetFinset t₂ := by
        rw [← hf₂_eq]; exact (hTetFaces_nodup_sub t₂ ht₂).2 f₂ hf₂_slot
      have hm₁ : t₁ ∈ N_pos.tets.filter (fun t => decide (pbtcTriFinset f₁ ⊆ zhTetFinset t)) :=
        List.mem_filter.mpr ⟨ht₁, decide_eq_true hsub₁⟩
      have hm₂ : t₂ ∈ N_pos.tets.filter (fun t => decide (pbtcTriFinset f₁ ⊆ zhTetFinset t)) :=
        List.mem_filter.mpr ⟨ht₂, decide_eq_true hsub₂⟩
      exact hne (hLen1_mem_eq hB.2 hm₁ hm₂)

  have hBall_Cu : ∀ u : Fin N_pos.n,
      (∃ F ∈ B_all, u ∈ F) →
      let C_u := (B_all.filter (fun F => decide (u ∈ F))).map (fun F => F \ {u})
      let V_u := Finset.univ.filter (fun w => ∃ s ∈ C_u, w ∈ s)
      C_u.Nodup ∧
      (∀ s ∈ C_u, s.card = 2) ∧
      IsSimpleGraphConn V_u C_u ∧
      (∀ w ∈ V_u, (C_u.filter (fun s => decide (w ∈ s))).length = 2) := by
    intro u ⟨F₀, hF₀_Ball, hu_F₀⟩ C_u V_u
    have hF₀_bdry : N_pos.isBdryFace F₀ := (hBall_iff F₀).mp hF₀_Ball
    let lkTris := (N_pos.tets.filter (fun t => decide (u ∈ zhTetFinset t))).map
      (fun t => zhTetFinset t \ {u})
    obtain ⟨hDisk, hBdryE, _⟩ := (hFC1_pos.2.2.2.2.2.2 u).2 ⟨F₀, hF₀_bdry, hu_F₀⟩
    have hCu_nodup : C_u.Nodup := by
      refine List.Nodup.map_on ?_ (hBall_nodup.filter _)
      intro F₁ hF₁ F₂ hF₂ hEq
      have hu₁ : u ∈ F₁ := of_decide_eq_true (List.mem_filter.mp hF₁).2
      have hu₂ : u ∈ F₂ := of_decide_eq_true (List.mem_filter.mp hF₂).2
      have hins₁ : insert u (F₁ \ {u}) = F₁ := hIns_sdiff hu₁
      have hins₂ : insert u (F₂ \ {u}) = F₂ := hIns_sdiff hu₂
      rw [← hins₁, hEq, hins₂]
    have hCu_iff : ∀ s : Finset (Fin N_pos.n), s ∈ C_u ↔ s ∈ surf2BdryEdges N_pos.n lkTris := by
      intro s
      constructor
      · intro hs
        rcases List.mem_map.mp hs with ⟨F, hF_filt, rfl⟩
        rcases List.mem_filter.mp hF_filt with ⟨hF_Ball, hu_dec⟩
        have huF : u ∈ F := of_decide_eq_true hu_dec
        have hFB : N_pos.isBdryFace F := (hBall_iff F).mp hF_Ball
        have hs_card : (F \ {u}).card = 2 := by
          rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem huF, hFB.1]
        have hu_ns : u ∉ F \ {u} := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self u)
        have hins : insert u (F \ {u}) = F := hIns_sdiff huF
        exact (hBdryE (F \ {u})).mpr ⟨hs_card, hu_ns, hins.symm ▸ hFB⟩
      · intro hs
        obtain ⟨hs_card, hu_ns, hins_bdry⟩ := (hBdryE s).mp hs
        have hins_Ball : insert u s ∈ B_all := (hBall_iff _).mpr hins_bdry
        have hins_filt : insert u s ∈ B_all.filter (fun F => decide (u ∈ F)) :=
          List.mem_filter.mpr ⟨hins_Ball, decide_eq_true (Finset.mem_insert_self u s)⟩
        have hsdiff : insert u s \ {u} = s := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | hxs, hne⟩
            · exact absurd rfl hne
            · exact hxs
          · intro hxs
            exact ⟨Or.inr hxs, fun h => hu_ns (h ▸ hxs)⟩
        exact List.mem_map.mpr ⟨insert u s, hins_filt, hsdiff⟩
    have hCu_card2 : ∀ s ∈ C_u, s.card = 2 := by
      intro s hs
      exact ((hBdryE s).mp ((hCu_iff s).mp hs)).1
    have hCu_conn : IsSimpleGraphConn V_u C_u := by
      refine ⟨?_, ?_⟩
      · obtain ⟨s₀, hs₀⟩ := hDisk.2.2.2.2.2.2.1
        have hs₀_Cu : s₀ ∈ C_u := (hCu_iff s₀).mpr hs₀
        obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by rw [hCu_card2 s₀ hs₀_Cu]; omega)
        exact ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, s₀, hs₀_Cu, hw₀⟩⟩
      · intro w₁ hw₁ w₂ hw₂
        rcases (Finset.mem_filter.mp hw₁).2 with ⟨s₁, hs₁_Cu, hw₁_s₁⟩
        rcases (Finset.mem_filter.mp hw₂).2 with ⟨s₂, hs₂_Cu, hw₂_s₂⟩
        have hRT := hDisk.2.2.2.2.2.2.2.1
          w₁ ⟨s₁, (hCu_iff s₁).mp hs₁_Cu, hw₁_s₁⟩
          w₂ ⟨s₂, (hCu_iff s₂).mp hs₂_Cu, hw₂_s₂⟩
        exact (Relation.ReflTransGen.mono fun a b ⟨e, he, ha, hb⟩ =>
          ⟨e, (hCu_iff e).mpr he, ha, hb⟩) w₁ w₂ hRT
    refine ⟨hCu_nodup, hCu_card2, hCu_conn, ?_⟩
    intro w hw_Vu
    rcases (Finset.mem_filter.mp hw_Vu).2 with ⟨s₀, hs₀_Cu, hw_s₀⟩
    have hs₀_bdry : s₀ ∈ surf2BdryEdges N_pos.n lkTris := (hCu_iff s₀).mp hs₀_Cu
    have hs₀_edge : s₀ ∈ surf2Edges N_pos.n lkTris := (Finset.mem_filter.mp hs₀_bdry).1
    rcases (Finset.mem_filter.mp hs₀_edge).2.2 with ⟨f₀, hf₀_lk, hs₀_f₀⟩
    have hw_vert : w ∈ surf2Verts N_pos.n lkTris :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ w, f₀, hf₀_lk, hs₀_f₀ hw_s₀⟩
    let lkE_uw := (lkTris.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
    let lkV_uw := Finset.univ.filter (fun z => ∃ a ∈ lkE_uw, z ∈ a)
    let Z₁ := lkV_uw.filter (fun z => (lkE_uw.filter (fun a => decide (z ∈ a))).length = 1)
    have hZ₁_card2 : Z₁.card = 2 :=
      ((hDisk.2.2.2.2.1 w hw_vert).2.1 ⟨s₀, hs₀_bdry, hw_s₀⟩).1
    have hLen_uw : ∀ z : Fin N_pos.n, z ≠ w →
        (lkE_uw.filter (fun a => decide (z ∈ a))).length =
          (lkTris.filter (fun f => decide (({w, z} : Finset (Fin N_pos.n)) ⊆ f))).length := by
      intro z hzw
      dsimp [lkE_uw]
      rw [hFilt_map_len, List.filter_filter]
      congr 1
      refine List.filter_congr fun f _ => ?_
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hzf, _⟩, hwf⟩ x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · intro hsub
        exact ⟨⟨hsub (by simp), hzw⟩, hsub (by simp)⟩
    let S_w : Finset (Finset (Fin N_pos.n)) := C_u.toFinset.filter (fun s => w ∈ s)
    have hImg_eq : Z₁.image (fun z => ({w, z} : Finset (Fin N_pos.n))) = S_w := by
      ext s
      simp only [Finset.mem_image, S_w, Finset.mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨z, hz_Z₁, rfl⟩
        rcases Finset.mem_filter.mp hz_Z₁ with ⟨hz_V, hz_len1⟩
        rcases (Finset.mem_filter.mp hz_V).2 with ⟨a, ha_lkE, hz_a⟩
        rcases List.mem_map.mp ha_lkE with ⟨f, hf_filt, rfl⟩
        rcases List.mem_filter.mp hf_filt with ⟨hf_lk, hw_dec⟩
        have hwf : w ∈ f := of_decide_eq_true hw_dec
        rcases Finset.mem_sdiff.mp hz_a with ⟨hzf, hzw_s⟩
        have hzw : z ≠ w := fun h => hzw_s (Finset.mem_singleton.mpr h)
        have hcard_wz : ({w, z} : Finset (Fin N_pos.n)).card = 2 := Finset.card_pair hzw.symm
        have hsub_wz : ({w, z} : Finset (Fin N_pos.n)) ⊆ f := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hedge_wz : ({w, z} : Finset (Fin N_pos.n)) ∈ surf2Edges N_pos.n lkTris :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard_wz, f, hf_lk, hsub_wz⟩
        rw [hLen_uw z hzw] at hz_len1
        have hbdry_wz : ({w, z} : Finset (Fin N_pos.n)) ∈ surf2BdryEdges N_pos.n lkTris :=
          Finset.mem_filter.mpr ⟨hedge_wz, hz_len1⟩
        exact ⟨(hCu_iff _).mpr hbdry_wz, by simp⟩
      · rintro ⟨hs_Cu, hw_s⟩
        have hs_bdry : s ∈ surf2BdryEdges N_pos.n lkTris := (hCu_iff s).mp hs_Cu
        rcases Finset.mem_filter.mp hs_bdry with ⟨hs_edge, hs_len1⟩
        rcases (Finset.mem_filter.mp hs_edge).2 with ⟨hs_card2, f₁, hf₁_lk, hs_f₁⟩
        have hcard1 : (s \ {w}).card = 1 := by
          rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hw_s, hs_card2]
        obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hcard1
        have hz_mem : z ∈ s \ {w} := by rw [hz_eq]; simp
        rcases Finset.mem_sdiff.mp hz_mem with ⟨hz_s, hzw_s⟩
        have hzw : z ≠ w := fun h => hzw_s (Finset.mem_singleton.mpr h)
        have hs_wz : ({w, z} : Finset (Fin N_pos.n)) = s := by
          ext x
          constructor
          · intro hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          · intro hx
            by_cases hxw : x = w
            · simp [hxw]
            · have hx_sd : x ∈ s \ {w} :=
                Finset.mem_sdiff.mpr ⟨hx, fun h => hxw (Finset.mem_singleton.mp h)⟩
              rw [hz_eq, Finset.mem_singleton] at hx_sd
              simp [hx_sd]
        refine ⟨z, ?_, hs_wz⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩, ?_⟩
        · refine ⟨f₁ \ {w}, List.mem_map.mpr ⟨f₁,
            List.mem_filter.mpr ⟨hf₁_lk, decide_eq_true (hs_f₁ hw_s)⟩, rfl⟩, ?_⟩
          exact Finset.mem_sdiff.mpr ⟨hs_f₁ hz_s, fun h => hzw (Finset.mem_singleton.mp h)⟩
        · rw [hLen_uw z hzw, hs_wz]
          exact hs_len1
    have hInj_Z₁ : Set.InjOn (fun z => ({w, z} : Finset (Fin N_pos.n))) ↑Z₁ := by
      intro z₁ hz₁ z₂ _ hEq
      dsimp only at hEq
      rcases Finset.mem_filter.mp hz₁ with ⟨hz₁_V, _⟩
      rcases (Finset.mem_filter.mp hz₁_V).2 with ⟨a, ha_lkE, hz₁_a⟩
      rcases List.mem_map.mp ha_lkE with ⟨f, _, rfl⟩
      have hzw₁ : z₁ ≠ w := fun h => (Finset.mem_sdiff.mp hz₁_a).2 (Finset.mem_singleton.mpr h)
      have hmem : z₁ ∈ ({w, z₂} : Finset (Fin N_pos.n)) := by
        rw [← hEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact absurd rfl hzw₁
      · rfl
    have hSw_card : S_w.card = 2 := by
      rw [← hImg_eq, Finset.card_image_of_injOn hInj_Z₁, hZ₁_card2]
    have hToFin : (C_u.filter (fun s => decide (w ∈ s))).toFinset = S_w := by
      ext s
      simp [S_w]
    rw [← List.toFinset_card_of_nodup (hCu_nodup.filter _), hToFin, hSw_card]

  have hBall_mult2 : ∀ e₂ : Finset (Fin N_pos.n),
      e₂.card = 2 →
      (∃ F ∈ B_all, e₂ ⊆ F) →
      ((pfgsOrientedBdryFaces N_pos).filter
        (fun f => decide (e₂ ⊆ pbtcTriFinset f))).length = 2 := by
    intro e₂ he₂_card ⟨F₀, hF₀_Ball, he₂_F₀⟩
    obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp he₂_card
    have hu_F₀ : u ∈ F₀ := he₂_F₀ (by simp)
    have hw_F₀ : w ∈ F₀ := he₂_F₀ (by simp)
    obtain ⟨_, _, _, hReg_u⟩ := hBall_Cu u ⟨F₀, hF₀_Ball, hu_F₀⟩
    let C_u := (B_all.filter (fun F => decide (u ∈ F))).map (fun F => F \ {u})
    have hw_Cu : F₀ \ {u} ∈ C_u :=
      List.mem_map.mpr ⟨F₀, List.mem_filter.mpr ⟨hF₀_Ball, decide_eq_true hu_F₀⟩, rfl⟩
    have hw_Vu : w ∈ Finset.univ.filter (fun z => ∃ s ∈ C_u, z ∈ s) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ w, F₀ \ {u}, hw_Cu,
        Finset.mem_sdiff.mpr ⟨hw_F₀, fun h => huw.symm (Finset.mem_singleton.mp h)⟩⟩
    have h2 := hReg_u w hw_Vu
    rw [hFilt_map_len, List.filter_filter] at h2
    have hBall_len : (B_all.filter (fun F => decide (({u, w} : Finset (Fin N_pos.n)) ⊆ F))).length = 2 := by
      rw [← h2]
      congr 1
      refine List.filter_congr fun F _ => ?_
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · intro hsub
        exact ⟨⟨hsub (by simp), huw.symm⟩, hsub (by simp)⟩
      · rintro ⟨⟨hwF, _⟩, huF⟩ x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
    dsimp [B_all] at hBall_len
    rwa [hFilt_map_len] at hBall_len

  
  
  
  have hSurf2_comp : ∀ (N : ℕ) (tris : List (Finset (Fin N))),
      IsCompact (surf2Carrier N tris) := by
    intro N tris
    have hSimp_comp : ∀ s : Finset (Fin N), IsCompact (simplexCarrier N s) := by
      intro s
      let Q : Set (Fin N → ℝ) := Set.univ.pi (fun _ : Fin N => Set.Icc (0 : ℝ) 1)
      have hComp_Q : IsCompact Q := isCompact_univ_pi (fun _ => isCompact_Icc)
      have hClosed_s : IsClosed (simplexCarrier N s) := by
        have hEq_s : simplexCarrier N s =
            ((⋂ i : Fin N, {w : Fin N → ℝ | 0 ≤ w i}) ∩
             {w : Fin N → ℝ | (∑ i : Fin N, w i) = 1}) ∩
            (⋂ i : Fin N, ⋂ (_ : i ∉ s), {w : Fin N → ℝ | w i = 0}) := by
          ext w
          simp [simplexCarrier, and_assoc]
        rw [hEq_s]
        exact ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
            continuous_const)).inter
          (isClosed_iInter fun i => isClosed_iInter fun _ =>
            isClosed_eq (continuous_apply i) continuous_const)
      refine IsCompact.of_isClosed_subset hComp_Q hClosed_s ?_
      intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      have hle : w i ≤ ∑ j : Fin N, w j :=
        Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      linarith [hw.2.1]
    have hEq_carr : surf2Carrier N tris = ⋃ f ∈ tris.toFinset, simplexCarrier N f := by
      ext w
      simp [surf2Carrier]
    rw [hEq_carr]
    exact tris.toFinset.finite_toSet.isCompact_biUnion (fun f _ => hSimp_comp f)

  have hSurf2_pre_to_conn : ∀ (N : ℕ) (tris : List (Finset (Fin N))),
      tris ≠ [] →
      (∀ s ∈ tris, s.card = 3) →
      IsPreconnected (surf2Carrier N tris) →
      IsSimpleGraphConn (surf2Verts N tris) tris := by
    intro N tris hNe hCard3 hPre
    refine ⟨?_, ?_⟩
    · obtain ⟨s₀, hs₀⟩ := List.exists_mem_of_ne_nil tris hNe
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by rw [hCard3 s₀ hs₀]; omega)
      exact ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, s₀, hs₀, hu₀⟩⟩
    · intro u₀ hu₀ v₀ hv₀
      by_contra hNotConn
      let adj : Fin N → Fin N → Prop := fun a b => ∃ s ∈ tris, a ∈ s ∧ b ∈ s
      let K : Finset (Fin N) :=
        @Finset.filter (Fin N) (fun x => Relation.ReflTransGen adj u₀ x)
          (Classical.decPred _) (surf2Verts N tris)
      have hmemK : ∀ x : Fin N, x ∈ K ↔ x ∈ surf2Verts N tris ∧ Relation.ReflTransGen adj u₀ x := by
        intro x
        exact @Finset.mem_filter (Fin N) _ (Classical.decPred _) (surf2Verts N tris) x
      have hu₀_K : u₀ ∈ K := (hmemK u₀).mpr ⟨hu₀, Relation.ReflTransGen.refl⟩
      have hv₀_nK : v₀ ∉ K := fun h => hNotConn ((hmemK v₀).mp h).2
      have hTri_dich : ∀ s ∈ tris, s ⊆ K ∨ Disjoint s K := by
        intro s hs
        by_cases hDisj : Disjoint s K
        · exact Or.inr hDisj
        · left
          obtain ⟨a, ha_s, ha_K⟩ := Finset.not_disjoint_iff.mp hDisj
          have ha_rt := ((hmemK a).mp ha_K).2
          intro b hb_s
          have hb_V : b ∈ surf2Verts N tris :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ b, s, hs, hb_s⟩
          exact (hmemK b).mpr ⟨hb_V, ha_rt.tail ⟨s, hs, ha_s, hb_s⟩⟩
      let g : (Fin N → ℝ) → ℝ := fun w => ∑ i ∈ K, w i
      have hCont_g : Continuous g := continuous_finsetSum K (fun i _ => continuous_apply i)
      let O₁ : Set (Fin N → ℝ) := {w | (1 / 2 : ℝ) < g w}
      let O₀ : Set (Fin N → ℝ) := {w | g w < (1 / 2 : ℝ)}
      have hOpen₁ : IsOpen O₁ := isOpen_lt continuous_const hCont_g
      have hOpen₀ : IsOpen O₀ := isOpen_lt hCont_g continuous_const
      have hDisj_O : Disjoint O₁ O₀ := by
        rw [Set.disjoint_left]
        intro w hw₁ hw₀
        dsimp [O₁, O₀] at hw₁ hw₀
        linarith
      have hCov_O : surf2Carrier N tris ⊆ O₁ ∪ O₀ := by
        rintro w ⟨s, hs_tris, hw_s⟩
        rcases hTri_dich s hs_tris with hs_sub | hs_disj
        · left
          change (1 / 2 : ℝ) < ∑ i ∈ K, w i
          have hsum : ∑ i ∈ K, w i = ∑ i : Fin N, w i :=
            Finset.sum_subset (Finset.subset_univ K)
              (fun i _ hiK => hw_s.2.2 i (fun his => hiK (hs_sub his)))
          rw [hsum, hw_s.2.1]
          norm_num
        · right
          change ∑ i ∈ K, w i < (1 / 2 : ℝ)
          have hzero : ∑ i ∈ K, w i = 0 :=
            Finset.sum_eq_zero (fun i hiK => hw_s.2.2 i (Finset.disjoint_right.mp hs_disj hiK))
          rw [hzero]
          norm_num
      have hInter₁ : (surf2Carrier N tris ∩ O₁).Nonempty := by
        rcases (Finset.mem_filter.mp hu₀).2 with ⟨s_u, hs_u, hu₀_su⟩
        refine ⟨Pi.single u₀ (1 : ℝ), ⟨s_u, hs_u, hSingle_mem hu₀_su⟩, ?_⟩
        change (1 / 2 : ℝ) < ∑ i ∈ K, Pi.single u₀ (1 : ℝ) i
        rw [Finset.sum_eq_single u₀ (fun j _ hj => Pi.single_eq_of_ne hj 1)
          (fun h => absurd hu₀_K h), Pi.single_eq_same]
        norm_num
      have hSub_O₁ : surf2Carrier N tris ⊆ O₁ :=
        hPre.subset_left_of_subset_union hOpen₁ hOpen₀ hDisj_O hCov_O hInter₁
      rcases (Finset.mem_filter.mp hv₀).2 with ⟨s_v, hs_v, hv₀_sv⟩
      have hv₀_O₁ : Pi.single v₀ (1 : ℝ) ∈ O₁ := hSub_O₁ ⟨s_v, hs_v, hSingle_mem hv₀_sv⟩
      change (1 / 2 : ℝ) < ∑ i ∈ K, Pi.single v₀ (1 : ℝ) i at hv₀_O₁
      have hzero_v : ∑ i ∈ K, Pi.single v₀ (1 : ℝ) i = 0 :=
        Finset.sum_eq_zero (fun i hiK => Pi.single_eq_of_ne
          (by intro h; subst h; exact hv₀_nK hiK) 1)
      linarith

  have hSubgraphConn : ∀ (N : ℕ) (C E : List (Finset (Fin N))),
      let V_C := Finset.univ.filter (fun w => ∃ s ∈ C, w ∈ s)
      let V_E := Finset.univ.filter (fun w => ∃ s ∈ E, w ∈ s)
      C.Nodup →
      (∀ s ∈ C, s.card = 2) →
      IsSimpleGraphConn V_C C →
      (∀ w ∈ V_C, (C.filter (fun s => decide (w ∈ s))).length = 2) →
      E.Sublist C →
      V_E.Nonempty →
      (V_E.filter (fun w => (E.filter (fun s => decide (w ∈ s))).length = 1)).card ≤ 2 →
      IsSimpleGraphConn V_E E := by
    intro N C E V_C V_E hC_nodup hC_card2 hC_conn hC_reg2 hSub hVE_ne hD1_le2
    have hE_nodup : E.Nodup := hC_nodup.sublist hSub
    let C_set : Finset (Finset (Fin N)) := C.toFinset
    let H_set : Finset (Finset (Fin N)) := E.toFinset
    have hSub_set : H_set ⊆ C_set := by
      intro s hs
      exact List.mem_toFinset.mpr (hSub.subset (List.mem_toFinset.mp hs))
    have hDeg_C : ∀ w : Fin N,
        (C_set.filter (fun s => w ∈ s)).card = (C.filter (fun s => decide (w ∈ s))).length := by
      intro w
      rw [← List.toFinset_card_of_nodup (hC_nodup.filter _)]
      congr 1
      ext s
      simp [C_set]
    have hDeg_H : ∀ w : Fin N,
        (H_set.filter (fun s => w ∈ s)).card = (E.filter (fun s => decide (w ∈ s))).length := by
      intro w
      rw [← List.toFinset_card_of_nodup (hE_nodup.filter _)]
      congr 1
      ext s
      simp [H_set]
    have hVC_eq : Finset.univ.filter (fun v : Fin N => ∃ s ∈ C_set, v ∈ s) = V_C := by
      ext v; simp [C_set, V_C]
    have hVH_eq : Finset.univ.filter (fun v : Fin N => ∃ s ∈ H_set, v ∈ s) = V_E := by
      ext v; simp [H_set, V_E]
    have hVE_sub_VC : V_E ⊆ V_C := by
      intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨s, hsE, hws⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, s, hSub.subset hsE, hws⟩
    set D₁ := V_E.filter (fun w => (E.filter (fun s => decide (w ∈ s))).length = 1)
    have hDeg_VE_12 : ∀ w ∈ V_E,
        (H_set.filter (fun s => w ∈ s)).card + (if w ∈ D₁ then 1 else 0) = 2 := by
      intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨s₀, hs₀E, hw_s₀⟩
      have hpos : 1 ≤ (H_set.filter (fun s => w ∈ s)).card :=
        Finset.card_pos.mpr ⟨s₀, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hs₀E, hw_s₀⟩⟩
      have hle2 : (H_set.filter (fun s => w ∈ s)).card ≤ 2 := by
        have hsub_f : H_set.filter (fun s => w ∈ s) ⊆ C_set.filter (fun s => w ∈ s) :=
          fun s hs => Finset.mem_filter.mpr ⟨hSub_set (Finset.mem_filter.mp hs).1,
            (Finset.mem_filter.mp hs).2⟩
        calc (H_set.filter (fun s => w ∈ s)).card
            ≤ (C_set.filter (fun s => w ∈ s)).card := Finset.card_le_card hsub_f
          _ = (C.filter (fun s => decide (w ∈ s))).length := hDeg_C w
          _ = 2 := hC_reg2 w (hVE_sub_VC hw)
      by_cases hwD : w ∈ D₁
      · have h1 : (E.filter (fun s => decide (w ∈ s))).length = 1 := (Finset.mem_filter.mp hwD).2
        simp only [hwD, ↓reduceIte, hDeg_H w, h1]
      · have hne1 : (E.filter (fun s => decide (w ∈ s))).length ≠ 1 :=
          fun h1 => hwD (Finset.mem_filter.mpr ⟨hw, h1⟩)
        simp only [hwD, ↓reduceIte, add_zero]
        rw [hDeg_H w] at hpos hle2 ⊢
        omega
    have hComp_ge2 : ∀ K : Finset (Fin N),
        K ⊆ V_E →
        K.Nonempty →
        (∃ y_out ∈ V_C, y_out ∉ K) →
        (∀ s ∈ E, ∀ a ∈ s, ∀ b ∈ s, a ∈ K → b ∈ K) →
        2 ≤ (K ∩ D₁).card := by
      intro K hK_sub hK_ne ⟨y_out, hy_out_VC, hy_out_nK⟩ hK_closed
      have hKD_ne0 : (K ∩ D₁).card ≠ 0 := by
        intro h0
        have hEmp : K ∩ D₁ = ∅ := Finset.card_eq_zero.mp h0
        have hStep_K : ∀ a ∈ K, ∀ s ∈ C, a ∈ s → s ∈ E := by
          intro a haK s hsC has
          have ha_nD : a ∉ D₁ := fun haD => by
            have hm : a ∈ K ∩ D₁ := Finset.mem_inter.mpr ⟨haK, haD⟩
            rw [hEmp] at hm; simp at hm
          have hcard_H2 : (H_set.filter (fun s' => a ∈ s')).card = 2 := by
            have h := hDeg_VE_12 a (hK_sub haK)
            simp only [ha_nD, ↓reduceIte, add_zero] at h
            exact h
          have hcard_C2 : (C_set.filter (fun s' => a ∈ s')).card = 2 := by
            rw [hDeg_C a]; exact hC_reg2 a (hVE_sub_VC (hK_sub haK))
          have hsub_a : H_set.filter (fun s' => a ∈ s') ⊆ C_set.filter (fun s' => a ∈ s') :=
            fun s' hs' => Finset.mem_filter.mpr ⟨hSub_set (Finset.mem_filter.mp hs').1,
              (Finset.mem_filter.mp hs').2⟩
          have heq_a : H_set.filter (fun s' => a ∈ s') = C_set.filter (fun s' => a ∈ s') :=
            Finset.eq_of_subset_of_card_le hsub_a (by rw [hcard_C2, hcard_H2])
          have hs_in : s ∈ H_set.filter (fun s' => a ∈ s') := by
            rw [heq_a]
            exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hsC, has⟩
          exact List.mem_toFinset.mp (Finset.mem_filter.mp hs_in).1
        obtain ⟨x₀, hx₀_K⟩ := hK_ne
        have hWalk := hC_conn.2 x₀ (hVE_sub_VC (hK_sub hx₀_K)) y_out hy_out_VC
        have hStay : ∀ z : Fin N,
            Relation.ReflTransGen (fun a b => ∃ s ∈ C, a ∈ s ∧ b ∈ s) x₀ z → z ∈ K := by
          intro z hRT
          induction hRT with
          | refl => exact hx₀_K
          | tail _ hstep ih =>
            rcases hstep with ⟨s, hsC, hbs, hcs⟩
            exact hK_closed s (hStep_K _ ih s hsC hbs) _ hbs _ hcs ih
        exact hy_out_nK (hStay y_out hWalk)
      let E_K := H_set.filter (fun s => s ⊆ K)
      have hHandshake_K : 2 * E_K.card + (K ∩ D₁).card = 2 * K.card := by
        have hLHS : ∑ s ∈ E_K, ∑ w ∈ K, (if w ∈ s then (1 : ℕ) else 0) = 2 * E_K.card := by
          have hEach : ∀ s ∈ E_K, (∑ w ∈ K, (if w ∈ s then (1 : ℕ) else 0)) = 2 := by
            intro s hs
            rcases Finset.mem_filter.mp hs with ⟨hsH, hs_subK⟩
            rw [Finset.sum_boole, Nat.cast_id]
            have hs_eq : K.filter (fun w => w ∈ s) = s := by
              ext w
              simp only [Finset.mem_filter]
              exact ⟨fun h => h.2, fun hws => ⟨hs_subK hws, hws⟩⟩
            rw [hs_eq]
            exact hC_card2 s (hSub.subset (List.mem_toFinset.mp hsH))
          rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, mul_comm]
        have hSwap : ∑ s ∈ E_K, ∑ w ∈ K, (if w ∈ s then (1 : ℕ) else 0) =
            ∑ w ∈ K, (H_set.filter (fun s => w ∈ s)).card := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w hwK => ?_
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1
          ext s
          simp only [Finset.mem_filter, E_K]
          constructor
          · exact fun h => ⟨h.1.1, h.2⟩
          · rintro ⟨hsH, hws⟩
            refine ⟨⟨hsH, ?_⟩, hws⟩
            intro b hbs
            exact hK_closed s (List.mem_toFinset.mp hsH) w hws b hbs hwK
        have hKD_sum : (K ∩ D₁).card = ∑ w ∈ K, (if w ∈ D₁ then (1 : ℕ) else 0) := by
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1
        calc 2 * E_K.card + (K ∩ D₁).card
            = (∑ w ∈ K, (H_set.filter (fun s => w ∈ s)).card) +
              (∑ w ∈ K, (if w ∈ D₁ then (1 : ℕ) else 0)) := by rw [← hLHS, hSwap, ← hKD_sum]
          _ = ∑ w ∈ K, ((H_set.filter (fun s => w ∈ s)).card + (if w ∈ D₁ then 1 else 0)) := by
              rw [← Finset.sum_add_distrib]
          _ = ∑ _w ∈ K, 2 := Finset.sum_congr rfl (fun w hwK => hDeg_VE_12 w (hK_sub hwK))
          _ = 2 * K.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    refine ⟨hVE_ne, ?_⟩
    let adj_E : Fin N → Fin N → Prop := fun a b => ∃ s ∈ E, a ∈ s ∧ b ∈ s
    have hSymm_E : ∀ {x y : Fin N},
        Relation.ReflTransGen adj_E x y → Relation.ReflTransGen adj_E y x := by
      intro x y hRT
      induction hRT with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ⟨s, hsE, hbs, hcs⟩
        exact (Relation.ReflTransGen.single ⟨s, hsE, hcs, hbs⟩).trans ih
    intro u₀ hu₀ v₀ hv₀
    by_contra hNot
    let K₁ : Finset (Fin N) :=
      @Finset.filter (Fin N) (fun z => Relation.ReflTransGen adj_E u₀ z)
        (Classical.decPred _) V_E
    let K₂ : Finset (Fin N) :=
      @Finset.filter (Fin N) (fun z => Relation.ReflTransGen adj_E v₀ z)
        (Classical.decPred _) V_E
    have hmemK₁ : ∀ z : Fin N, z ∈ K₁ ↔ z ∈ V_E ∧ Relation.ReflTransGen adj_E u₀ z :=
      fun z => @Finset.mem_filter (Fin N) _ (Classical.decPred _) V_E z
    have hmemK₂ : ∀ z : Fin N, z ∈ K₂ ↔ z ∈ V_E ∧ Relation.ReflTransGen adj_E v₀ z :=
      fun z => @Finset.mem_filter (Fin N) _ (Classical.decPred _) V_E z
    have hK₁_ge2 : 2 ≤ (K₁ ∩ D₁).card := by
      refine hComp_ge2 K₁ (fun z hz => ((hmemK₁ z).mp hz).1)
        ⟨u₀, (hmemK₁ u₀).mpr ⟨hu₀, Relation.ReflTransGen.refl⟩⟩
        ⟨v₀, hVE_sub_VC hv₀, fun hv => hNot ((hmemK₁ v₀).mp hv).2⟩ ?_
      intro s hsE a has b hbs haK₁
      exact (hmemK₁ b).mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ b, s, hsE, hbs⟩,
        ((hmemK₁ a).mp haK₁).2.tail ⟨s, hsE, has, hbs⟩⟩
    have hK₂_ge2 : 2 ≤ (K₂ ∩ D₁).card := by
      refine hComp_ge2 K₂ (fun z hz => ((hmemK₂ z).mp hz).1)
        ⟨v₀, (hmemK₂ v₀).mpr ⟨hv₀, Relation.ReflTransGen.refl⟩⟩
        ⟨u₀, hVE_sub_VC hu₀, fun hu => hNot (hSymm_E ((hmemK₂ u₀).mp hu).2)⟩ ?_
      intro s hsE a has b hbs haK₂
      exact (hmemK₂ b).mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ b, s, hsE, hbs⟩,
        ((hmemK₂ a).mp haK₂).2.tail ⟨s, hsE, has, hbs⟩⟩
    have hDisj_12 : Disjoint (K₁ ∩ D₁) (K₂ ∩ D₁) := by
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      have h1 := ((hmemK₁ z).mp (Finset.mem_inter.mp hz₁).1).2
      have h2 := ((hmemK₂ z).mp (Finset.mem_inter.mp hz₂).1).2
      exact hNot (h1.trans (hSymm_E h2))
    have hUnion_sub : (K₁ ∩ D₁) ∪ (K₂ ∩ D₁) ⊆ D₁ :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hCard_union : ((K₁ ∩ D₁) ∪ (K₂ ∩ D₁)).card = (K₁ ∩ D₁).card + (K₂ ∩ D₁).card :=
      Finset.card_union_of_disjoint hDisj_12
    have hCard_le : ((K₁ ∩ D₁) ∪ (K₂ ∩ D₁)).card ≤ D₁.card := Finset.card_le_card hUnion_sub
    omega

  
  
  
  refine ⟨hRev, ?_⟩
  intro r₀ r₁ r₂ t_r hBdry ht_r hOri subTris tris
  have hOri_shift : ∀ {a b c : Fin N_raw.n},
      zhTetHasOrientedFace t_r a b c = true → zhTetHasOrientedFace t_r b c a = true := by
    intro a b c h
    have hCyc : ∀ x y z : Fin N_raw.n,
        zhEvenCycle3 x y z a b c = true → zhEvenCycle3 x y z b c a = true := by
      intro x y z hc
      simp only [zhEvenCycle3, decide_eq_true_eq] at hc ⊢
      tauto
    simp only [zhTetHasOrientedFace, Bool.or_eq_true] at h ⊢
    rcases h with ((h1 | h2) | h3) | h4
    · exact Or.inl (Or.inl (Or.inl (hCyc _ _ _ h1)))
    · exact Or.inl (Or.inl (Or.inr (hCyc _ _ _ h2)))
    · exact Or.inl (Or.inr (hCyc _ _ _ h3))
    · exact Or.inr (hCyc _ _ _ h4)

  have hSubTris_eq : ∀ {x₀ x₁ x₂ : Fin N_raw.n},
      ({x₀, x₁, x₂} : Finset (Fin N_raw.n)) = {r₀, r₁, r₂} →
      (pfgsOrientedBdryFaces N_pos).filter (fun f =>
        @decide (∀ x ∈ [f.1, f.2.1, f.2.2],
          π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {x₀, x₁, x₂})
          (Classical.propDecidable _)) = subTris := by
    intro x₀ x₁ x₂ hSet
    dsimp [subTris]
    refine List.filter_congr fun f _ => ?_
    rw [Bool.eq_iff_iff,
      @decide_eq_true_eq _ (Classical.propDecidable _),
      @decide_eq_true_eq _ (Classical.propDecidable _), hSet]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]

  obtain ⟨b_r, c_r, hSet_bc, hOri_bc⟩ :
      ∃ b_r c_r : Fin N_raw.n,
        ({r₀, b_r, c_r} : Finset (Fin N_raw.n)) = {r₀, r₁, r₂} ∧
        zhTetHasOrientedFace t_r r₀ b_r c_r = true := by
    rcases hOri with h1 | h2
    · exact ⟨r₁, r₂, rfl, h1⟩
    · refine ⟨r₂, r₁, ?_, h2⟩
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

  have hImg_carr : π_pos '' (surf2Carrier N_pos.n tris) =
      zhSimplexCarrier N_raw.n {r₀, r₁, r₂} := by
    have hCov_raw := (hSubdiv.2.2.2.1 r₀ b_r c_r t_r (hSet_bc.symm ▸ hBdry) ht_r hOri_bc).1
    rw [hSubTris_eq hSet_bc, hSet_bc] at hCov_raw
    rw [hCov_raw]
    ext z
    dsimp only [surf2Carrier]
    simp only [Set.mem_image, tris, List.mem_map, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨w, ⟨_, ⟨f', hf'_sub, rfl⟩, hw_f'⟩, rfl⟩
      exact ⟨f', hf'_sub, w, hw_f', rfl⟩
    · rintro ⟨f', hf'_sub, w, hw_f', rfl⟩
      exact ⟨w, ⟨pbtcTriFinset f', ⟨f', hf'_sub, rfl⟩, hw_f'⟩, rfl⟩

  have hDirEdge_sub : ∀ {n : ℕ} {f' : Fin n × Fin n × Fin n} {x y : Fin n},
      pbtcTriHasDirEdge f' x y = true →
      ({x, y} : Finset (Fin n)) ⊆ pbtcTriFinset f' := by
    intro n f' x y hdir z hz
    simp only [pbtcTriHasDirEdge, decide_eq_true_eq] at hdir
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton]
    rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hz with rfl | rfl <;> tauto

  have hTri_dir_or_rev : ∀ {n : ℕ} (f' : Fin n × Fin n × Fin n) {x y : Fin n},
      x ≠ y → x ∈ pbtcTriFinset f' → y ∈ pbtcTriFinset f' →
      pbtcTriHasDirEdge f' x y = true ∨ pbtcTriHasDirEdge f' y x = true := by
    intro n f' x y hxy hx hy
    simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx hy
    simp only [pbtcTriHasDirEdge, decide_eq_true_eq]
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact absurd rfl hxy
    · exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact absurd rfl hxy

  have hSub_sub : subTris.Sublist (pfgsOrientedBdryFaces N_pos) := List.filter_sublist
  have hSub_tris : tris.Sublist B_all := List.Sublist.map pbtcTriFinset hSub_sub

  have hVert_in_ev : ∀ (a b : Fin N_raw.n) (v : Fin N_pos.n),
      v ∈ surf2Verts N_pos.n tris →
      π_pos (Pi.single v 1) ∈ zhSimplexCarrier N_raw.n {a, b} →
      v ∈ pfgsEdgeChain N_raw N_pos π_pos a b := by
    intro a b v hv_vert hv_carr
    rcases (Finset.mem_filter.mp hv_vert).2 with ⟨s_v, hs_v_tris, hv_sv⟩
    have hs_v_bdry : N_pos.isBdryFace s_v := (hBall_iff s_v).mp (hSub_tris.subset hs_v_tris)
    unfold pfgsEdgeChain
    rw [(List.mergeSort_perm _ _).mem_iff, List.mem_filter]
    exact ⟨List.mem_finRange v,
      (@decide_eq_true_eq _ (Classical.propDecidable _)).mpr ⟨⟨s_v, hs_v_bdry, hv_sv⟩, hv_carr⟩⟩

  have hEv_mem_carr : ∀ (a b : Fin N_raw.n) (x : Fin N_pos.n),
      x ∈ pfgsEdgeChain N_raw N_pos π_pos a b →
      π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {a, b} := by
    intro a b x hx
    unfold pfgsEdgeChain at hx
    rw [(List.mergeSort_perm _ _).mem_iff, List.mem_filter] at hx
    exact ((@decide_eq_true_eq _ (Classical.propDecidable _)).mp hx.2).2

  have hPosPair : ∀ (x₀ a b : Fin N_raw.n),
      ({x₀, a, b} : Finset (Fin N_raw.n)) = {r₀, r₁, r₂} →
      zhTetHasOrientedFace t_r x₀ a b = true →
      let ev := pfgsEdgeChain N_raw N_pos π_pos a b
      (2 ≤ ev.length ∧
       ev.Nodup ∧
       (∀ h0 : 0 < ev.length, π_pos (Pi.single (ev[0]'h0) 1) = Pi.single a 1) ∧
       (∀ hm : ev.length - 1 < ev.length,
         π_pos (Pi.single (ev[ev.length - 1]'hm) 1) = Pi.single b 1) ∧
       (∀ k : ℕ, ∀ hk : k + 1 < ev.length,
         ({ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk} : Finset (Fin N_pos.n)) ∈
           surf2Edges N_pos.n tris ∧
         ∃! f' : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n,
           f' ∈ subTris ∧
           ({ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk} : Finset (Fin N_pos.n)) ⊆
             pbtcTriFinset f') ∧
       (∀ s ∈ surf2Edges N_pos.n tris,
         (∀ x ∈ s, π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {a, b}) →
         ∃ k : ℕ, ∃ hk : k + 1 < ev.length,
           s = {ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk})) := by
    intro x₀ a b hSet_xab hOri_xab ev
    obtain ⟨hLen2, hNodup, hEnd0, hEndL, _, _, hUniqDir, hDirToIdx⟩ :=
      hSubdiv.2.2.2.2 x₀ a b t_r (hSet_xab.symm ▸ hBdry) ht_r hOri_xab
    rw [hSubTris_eq hSet_xab] at hUniqDir hDirToIdx
    refine ⟨hLen2, hNodup, hEnd0, hEndL, ?_, ?_⟩
    · intro k hk
      let u := ev[k]'(Nat.lt_of_succ_lt hk)
      let v := ev[k + 1]'hk
      have huv : u ≠ v := by
        intro hEq
        have hk_eq := (List.Nodup.getElem_inj_iff hNodup).mp hEq
        omega
      obtain ⟨f', ⟨hf'_sub, hf'_dir⟩, hf'_uniq⟩ := hUniqDir k hk
      have huv_f' : ({u, v} : Finset (Fin N_pos.n)) ⊆ pbtcTriFinset f' := hDirEdge_sub hf'_dir
      have hedge : ({u, v} : Finset (Fin N_pos.n)) ∈ surf2Edges N_pos.n tris :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv,
          pbtcTriFinset f', List.mem_map_of_mem hf'_sub, huv_f'⟩
      refine ⟨hedge, f', ⟨hf'_sub, huv_f'⟩, ?_⟩
      rintro f'' ⟨hf''_sub, huv_f''⟩
      have hu_f'' : u ∈ pbtcTriFinset f'' := huv_f'' (Finset.mem_insert_self _ _)
      have hv_f'' : v ∈ pbtcTriFinset f'' :=
        huv_f'' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rcases hTri_dir_or_rev f'' huv hu_f'' hv_f'' with hdir | hrev
      · exact hf'_uniq f'' ⟨hf''_sub, hdir⟩
      · exfalso
        have hu_ab : π_pos (Pi.single u 1) ∈ zhSimplexCarrier N_raw.n {a, b} :=
          hEv_mem_carr a b u (List.getElem_mem _)
        have hv_ab : π_pos (Pi.single v 1) ∈ zhSimplexCarrier N_raw.n {a, b} :=
          hEv_mem_carr a b v (List.getElem_mem _)
        obtain ⟨m, hm, hvm, hum⟩ := hDirToIdx f'' hf''_sub v u hrev hv_ab hu_ab
        have hkm1 : k + 1 = m := (List.Nodup.getElem_inj_iff hNodup).mp hvm
        have hkm2 : k = m + 1 := (List.Nodup.getElem_inj_iff hNodup).mp hum
        omega
    · intro s hs_edge hs_supp
      rcases (Finset.mem_filter.mp hs_edge).2 with ⟨hs_card2, f_s, hf_s_tris, hs_sub_fs⟩
      rcases List.mem_map.mp hf_s_tris with ⟨f', hf'_sub, rfl⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs_card2
      have hx_ab := hs_supp x (by simp)
      have hy_ab := hs_supp y (by simp)
      rcases hTri_dir_or_rev f' hxy (hs_sub_fs (by simp)) (hs_sub_fs (by simp)) with hdir | hrev
      · obtain ⟨k, hk, rfl, rfl⟩ := hDirToIdx f' hf'_sub x y hdir hx_ab hy_ab
        exact ⟨k, hk, rfl⟩
      · obtain ⟨k, hk, rfl, rfl⟩ := hDirToIdx f' hf'_sub y x hrev hy_ab hx_ab
        exact ⟨k, hk, Finset.pair_comm _ _⟩

  have hPerim_from_pos : ∀ {x₀ a b : Fin N_raw.n},
      ({x₀, a, b} : Finset (Fin N_raw.n)) = {r₀, r₁, r₂} →
      zhTetHasOrientedFace t_r x₀ a b = true →
      let ev := pfgsEdgeChain N_raw N_pos π_pos a b
      2 ≤ ev.length ∧
      ev.Nodup ∧
      (∀ h0 : 0 < ev.length, π_pos (Pi.single (ev[0]'h0) 1) = Pi.single a 1) ∧
      (∀ hm : ev.length - 1 < ev.length,
        π_pos (Pi.single (ev[ev.length - 1]'hm) 1) = Pi.single b 1) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < ev.length,
        ({ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk} : Finset (Fin N_pos.n)) ∈
          surf2Edges N_pos.n tris) ∧
      (∀ s ∈ surf2Edges N_pos.n tris,
        (∀ x ∈ s, π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {a, b}) →
        ∃ k : ℕ, ∃ hk : k + 1 < ev.length,
          s = {ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk}) ∧
      (∀ v ∈ surf2Verts N_pos.n tris,
        π_pos (Pi.single v 1) ∈ zhSimplexCarrier N_raw.n {a, b} → v ∈ ev) := by
    intro x₀ a b hSet hOri_xab
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hPosPair x₀ a b hSet hOri_xab
    exact ⟨h1, h2, h3, h4, fun k hk => (h5 k hk).1, h6, hVert_in_ev a b⟩

  have hPerim_rev_trans : ∀ {a b : Fin N_raw.n}, a ≠ b →
      (let ev := pfgsEdgeChain N_raw N_pos π_pos b a
       2 ≤ ev.length ∧
       ev.Nodup ∧
       (∀ h0 : 0 < ev.length, π_pos (Pi.single (ev[0]'h0) 1) = Pi.single b 1) ∧
       (∀ hm : ev.length - 1 < ev.length,
         π_pos (Pi.single (ev[ev.length - 1]'hm) 1) = Pi.single a 1) ∧
       (∀ k : ℕ, ∀ hk : k + 1 < ev.length,
         ({ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk} : Finset (Fin N_pos.n)) ∈
           surf2Edges N_pos.n tris) ∧
       (∀ s ∈ surf2Edges N_pos.n tris,
         (∀ x ∈ s, π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {b, a}) →
         ∃ k : ℕ, ∃ hk : k + 1 < ev.length,
           s = {ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk}) ∧
       (∀ v ∈ surf2Verts N_pos.n tris,
         π_pos (Pi.single v 1) ∈ zhSimplexCarrier N_raw.n {b, a} → v ∈ ev)) →
      (let ev := pfgsEdgeChain N_raw N_pos π_pos a b
       2 ≤ ev.length ∧
       ev.Nodup ∧
       (∀ h0 : 0 < ev.length, π_pos (Pi.single (ev[0]'h0) 1) = Pi.single a 1) ∧
       (∀ hm : ev.length - 1 < ev.length,
         π_pos (Pi.single (ev[ev.length - 1]'hm) 1) = Pi.single b 1) ∧
       (∀ k : ℕ, ∀ hk : k + 1 < ev.length,
         ({ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk} : Finset (Fin N_pos.n)) ∈
           surf2Edges N_pos.n tris) ∧
       (∀ s ∈ surf2Edges N_pos.n tris,
         (∀ x ∈ s, π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {a, b}) →
         ∃ k : ℕ, ∃ hk : k + 1 < ev.length,
           s = {ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk}) ∧
       (∀ v ∈ surf2Verts N_pos.n tris,
         π_pos (Pi.single v 1) ∈ zhSimplexCarrier N_raw.n {a, b} → v ∈ ev)) := by
    intro a b hab hBA
    set ev_ba := pfgsEdgeChain N_raw N_pos π_pos b a
    obtain ⟨hLen2, hNodup, hEnd0, hEndL, hEdges, hSurj, _⟩ := hBA
    have hEq_rev : pfgsEdgeChain N_raw N_pos π_pos a b = ev_ba.reverse := hRev a b hab
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hVert_in_ev a b⟩
    · rw [hEq_rev, List.length_reverse]; exact hLen2
    · rw [hEq_rev, List.nodup_reverse]; exact hNodup
    · intro h0
      have hget : (pfgsEdgeChain N_raw N_pos π_pos a b)[0]'h0 =
          ev_ba[ev_ba.length - 1]'(by omega) := by
        simp [hEq_rev, List.getElem_reverse]
      rw [hget]
      exact hEndL (by omega)
    · intro hm
      have hget : (pfgsEdgeChain N_raw N_pos π_pos a b)[
          (pfgsEdgeChain N_raw N_pos π_pos a b).length - 1]'hm =
          ev_ba[0]'(by omega) := by
        simp [hEq_rev, List.getElem_reverse]
      rw [hget]
      exact hEnd0 (by omega)
    · intro k hk
      have hk_len : k + 1 < ev_ba.length := by
        rw [hEq_rev, List.length_reverse] at hk; exact hk
      let k' := ev_ba.length - 2 - k
      have hk' : k' + 1 < ev_ba.length := by omega
      have hgk0 : (pfgsEdgeChain N_raw N_pos π_pos a b)[k]'(Nat.lt_of_succ_lt hk) =
          ev_ba[k' + 1]'hk' := by
        simp only [hEq_rev, List.getElem_reverse]
        congr 1; omega
      have hgk1 : (pfgsEdgeChain N_raw N_pos π_pos a b)[k + 1]'hk =
          ev_ba[k']'(Nat.lt_of_succ_lt hk') := by
        simp only [hEq_rev, List.getElem_reverse]
        congr 1; omega
      rw [hgk0, hgk1, Finset.pair_comm]
      exact hEdges k' hk'
    · intro s hs_edge hs_supp
      have hs_supp' : ∀ x ∈ s, π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {b, a} := by
        rw [Finset.pair_comm b a]; exact hs_supp
      obtain ⟨m, hm, hs_eq⟩ := hSurj s hs_edge hs_supp'
      let k := ev_ba.length - 2 - m
      have hk : k + 1 < (pfgsEdgeChain N_raw N_pos π_pos a b).length := by
        rw [hEq_rev, List.length_reverse]; omega
      have hgk0 : (pfgsEdgeChain N_raw N_pos π_pos a b)[k]'(Nat.lt_of_succ_lt hk) =
          ev_ba[m + 1]'hm := by
        simp only [hEq_rev, List.getElem_reverse]
        congr 1; omega
      have hgk1 : (pfgsEdgeChain N_raw N_pos π_pos a b)[k + 1]'hk =
          ev_ba[m]'(Nat.lt_of_succ_lt hm) := by
        simp only [hEq_rev, List.getElem_reverse]
        congr 1; omega
      refine ⟨k, hk, ?_⟩
      rw [hgk0, hgk1, Finset.pair_comm]
      exact hs_eq

  have hPerim : ∀ a b : Fin N_raw.n,
      a ≠ b →
      a ∈ ({r₀, r₁, r₂} : Finset (Fin N_raw.n)) →
      b ∈ ({r₀, r₁, r₂} : Finset (Fin N_raw.n)) →
      let ev := pfgsEdgeChain N_raw N_pos π_pos a b
      2 ≤ ev.length ∧
      ev.Nodup ∧
      (∀ h0 : 0 < ev.length, π_pos (Pi.single (ev[0]'h0) 1) = Pi.single a 1) ∧
      (∀ hm : ev.length - 1 < ev.length,
        π_pos (Pi.single (ev[ev.length - 1]'hm) 1) = Pi.single b 1) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < ev.length,
        ({ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk} : Finset (Fin N_pos.n)) ∈
          surf2Edges N_pos.n tris) ∧
      (∀ s ∈ surf2Edges N_pos.n tris,
        (∀ x ∈ s, π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {a, b}) →
        ∃ k : ℕ, ∃ hk : k + 1 < ev.length,
          s = {ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk}) ∧
      (∀ v ∈ surf2Verts N_pos.n tris,
        π_pos (Pi.single v 1) ∈ zhSimplexCarrier N_raw.n {a, b} → v ∈ ev) := by
    have hSet_cr0 : ({b_r, c_r, r₀} : Finset (Fin N_raw.n)) = {r₀, r₁, r₂} := by
      rw [← hSet_bc]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hSet_0br : ({c_r, r₀, b_r} : Finset (Fin N_raw.n)) = {r₀, r₁, r₂} := by
      rw [← hSet_bc]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hOri_cr0 : zhTetHasOrientedFace t_r b_r c_r r₀ = true := hOri_shift hOri_bc
    have hOri_0br : zhTetHasOrientedFace t_r c_r r₀ b_r = true := hOri_shift hOri_cr0
    intro a b hab ha hb
    rw [← hSet_bc] at ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact hPerim_from_pos hSet_0br hOri_0br
    · exact hPerim_rev_trans hab (hPerim_from_pos hSet_cr0 hOri_cr0)
    · exact hPerim_rev_trans hab (hPerim_from_pos hSet_0br hOri_0br)
    · exact absurd rfl hab
    · exact hPerim_from_pos hSet_bc hOri_bc
    · exact hPerim_from_pos hSet_cr0 hOri_cr0
    · exact hPerim_rev_trans hab (hPerim_from_pos hSet_bc hOri_bc)
    · exact absurd rfl hab

  have hTwoWit : ∀ u ∈ surf2Verts N_pos.n tris,
      ∃ w₁ w₂ : Fin N_pos.n,
        ∀ w : Fin N_pos.n,
          w ≠ u →
          (∃ f₁ ∈ subTris, ({u, w} : Finset (Fin N_pos.n)) ⊆ pbtcTriFinset f₁) →
          (∃ f₂ ∈ pfgsOrientedBdryFaces N_pos,
            f₂ ∉ subTris ∧ ({u, w} : Finset (Fin N_pos.n)) ⊆ pbtcTriFinset f₂) →
          w = w₁ ∨ w = w₂ := by
    intro u hu_vert
    rcases (Finset.mem_filter.mp hu_vert).2 with ⟨s_u0, hs_u0_tris, hu_su0⟩
    rcases List.mem_map.mp hs_u0_tris with ⟨f₀, hf₀_sub, rfl⟩
    have hf₀_dec := (List.mem_filter.mp hf₀_sub).2
    obtain ⟨hf₀_1, hf₀_2, hf₀_3⟩ :=
      (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hf₀_dec
    let z_u : Fin N_raw.n → ℝ := π_pos (Pi.single u 1)
    have hz_u : z_u ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} := by
      simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu_su0
      rcases hu_su0 with rfl | rfl | rfl <;> assumption
    let supp_u : Finset (Fin N_raw.n) :=
      ({r₀, r₁, r₂} : Finset (Fin N_raw.n)).filter (fun r => 0 < z_u r)
    have hStrad_pair : ∀ w : Fin N_pos.n,
        w ≠ u →
        (∃ f₁ ∈ subTris, ({u, w} : Finset (Fin N_pos.n)) ⊆ pbtcTriFinset f₁) →
        (∃ f₂ ∈ pfgsOrientedBdryFaces N_pos,
          f₂ ∉ subTris ∧ ({u, w} : Finset (Fin N_pos.n)) ⊆ pbtcTriFinset f₂) →
        ∃ a b : Fin N_raw.n,
          a ≠ b ∧
          a ∈ ({r₀, r₁, r₂} : Finset (Fin N_raw.n)) ∧
          b ∈ ({r₀, r₁, r₂} : Finset (Fin N_raw.n)) ∧
          supp_u ⊆ {a, b} ∧
          ({u, w} : Finset (Fin N_pos.n)) ∈ surf2Edges N_pos.n tris ∧
          (∀ x ∈ ({u, w} : Finset (Fin N_pos.n)),
            π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {a, b}) := by
      intro w hwu ⟨f₁, hf₁_sub, huw_f₁⟩ ⟨f₂, hf₂_all, hf₂_nsub, huw_f₂⟩
      obtain ⟨F'_r, hF'_bdry, hF'_img⟩ := (hSubdiv.2.2.1 f₂ hf₂_all).exists
      have hF'_ne : F'_r ≠ {r₀, r₁, r₂} := by
        intro hEq
        rw [hEq] at hF'_img
        apply hf₂_nsub
        dsimp [subTris]
        rw [List.mem_filter]
        refine ⟨hf₂_all, (@decide_eq_true_eq _ (Classical.propDecidable _)).mpr ⟨?_, ?_, ?_⟩⟩
        · exact hF'_img ⟨Pi.single f₂.1 1, hSingle_mem (by simp), rfl⟩
        · exact hF'_img ⟨Pi.single f₂.2.1 1, hSingle_mem (by simp), rfl⟩
        · exact hF'_img ⟨Pi.single f₂.2.2 1, hSingle_mem (by simp), rfl⟩
      have hf₁_dec := (List.mem_filter.mp hf₁_sub).2
      obtain ⟨hf₁_1, hf₁_2, hf₁_3⟩ :=
        (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hf₁_dec
      have hz_w_raw : π_pos (Pi.single w 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} := by
        have hw_f₁ : w ∈ pbtcTriFinset f₁ := huw_f₁ (by simp)
        simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hw_f₁
        rcases hw_f₁ with rfl | rfl | rfl <;> assumption
      have hz_u_F' : z_u ∈ zhSimplexCarrier N_raw.n F'_r :=
        hF'_img ⟨Pi.single u 1, hSingle_mem (huw_f₂ (by simp)), rfl⟩
      have hz_w_F' : π_pos (Pi.single w 1) ∈ zhSimplexCarrier N_raw.n F'_r :=
        hF'_img ⟨Pi.single w 1, hSingle_mem (huw_f₂ (by simp)), rfl⟩
      let I_r : Finset (Fin N_raw.n) := {r₀, r₁, r₂} ∩ F'_r
      have hz_u_I : z_u ∈ zhSimplexCarrier N_raw.n I_r := by
        refine ⟨hz_u.1, hz_u.2.1, fun i hi => ?_⟩
        simp only [I_r, Finset.mem_inter, not_and_or] at hi
        rcases hi with hi1 | hi2
        · exact hz_u.2.2 i hi1
        · exact hz_u_F'.2.2 i hi2
      have hz_w_I : π_pos (Pi.single w 1) ∈ zhSimplexCarrier N_raw.n I_r := by
        refine ⟨hz_w_raw.1, hz_w_raw.2.1, fun i hi => ?_⟩
        simp only [I_r, Finset.mem_inter, not_and_or] at hi
        rcases hi with hi1 | hi2
        · exact hz_w_raw.2.2 i hi1
        · exact hz_w_F'.2.2 i hi2
      have hI_le3 : I_r.card ≤ 3 := by
        rw [← hBdry.1]
        exact Finset.card_le_card Finset.inter_subset_left
      have hI_ne3 : I_r.card ≠ 3 := by
        intro h3
        have heq1 : I_r = F'_r :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hF'_bdry.1, h3])
        have heq2 : I_r = {r₀, r₁, r₂} :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hBdry.1, h3])
        exact hF'_ne (heq1.symm.trans heq2)
      have hI_ne0 : I_r.card ≠ 0 := by
        intro h0
        have hEmp : I_r = ∅ := Finset.card_eq_zero.mp h0
        have hsum := hz_u_I.2.1
        have hzero : ∑ i : Fin N_raw.n, z_u i = 0 :=
          Finset.sum_eq_zero (fun i _ => hz_u_I.2.2 i (by simp [hEmp]))
        linarith
      have hI_ne1 : I_r.card ≠ 1 := by
        intro h1
        obtain ⟨r_star, hr_eq⟩ := Finset.card_eq_one.mp h1
        rw [hr_eq] at hz_u_I hz_w_I
        have hu_eq := hSingleton_carr_eq hz_u_I
        have hw_eq := hSingleton_carr_eq hz_w_I
        exact hwu (hSingle_inj (hw_eq.trans hu_eq.symm))
      have hI_card2 : I_r.card = 2 := by omega
      obtain ⟨a, b, hab, hI_ab⟩ := Finset.card_eq_two.mp hI_card2
      have ha_I : a ∈ I_r := by rw [hI_ab]; simp
      have hb_I : b ∈ I_r := by rw [hI_ab]; simp
      rw [hI_ab] at hz_u_I hz_w_I
      refine ⟨a, b, hab, (Finset.mem_inter.mp ha_I).1, (Finset.mem_inter.mp hb_I).1, ?_, ?_, ?_⟩
      · intro r hr
        have hpos : 0 < z_u r := (Finset.mem_filter.mp hr).2
        by_contra hnr
        have hz0 := hz_u_I.2.2 r hnr
        linarith
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hwu.symm,
          pbtcTriFinset f₁, List.mem_map_of_mem hf₁_sub, huw_f₁⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption

    have hSupp_le3 : supp_u.card ≤ 3 := by
      rw [← hBdry.1]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    have hSupp_ne0 : supp_u.card ≠ 0 := by
      intro h0
      have hEmp : supp_u = ∅ := Finset.card_eq_zero.mp h0
      have hzero : ∀ i : Fin N_raw.n, z_u i = 0 := by
        intro i
        by_cases hi : i ∈ ({r₀, r₁, r₂} : Finset (Fin N_raw.n))
        · have hni : i ∉ supp_u := by simp [hEmp]
          have hn0 : ¬ (0 < z_u i) := fun hp => hni (Finset.mem_filter.mpr ⟨hi, hp⟩)
          linarith [hz_u.1 i]
        · exact hz_u.2.2 i hi
      have hsum := hz_u.2.1
      simp [hzero] at hsum
    have hSupp_cases : supp_u.card = 3 ∨ supp_u.card = 2 ∨ supp_u.card = 1 := by omega
    rcases hSupp_cases with hc3 | hc2 | hc1
    · refine ⟨u, u, ?_⟩
      intro w hwu h1 h2
      obtain ⟨a, b, _, _, _, hsub_ab, _, _⟩ := hStrad_pair w hwu h1 h2
      have hle := le_trans (Finset.card_le_card hsub_ab) (hCard2_ub a b)
      omega
    · obtain ⟨a₀, b₀, ha₀b₀, hSupp_eq⟩ := Finset.card_eq_two.mp hc2
      have ha₀_mem : a₀ ∈ ({r₀, r₁, r₂} : Finset (Fin N_raw.n)) :=
        (Finset.mem_filter.mp (by rw [hSupp_eq]; simp : a₀ ∈ supp_u)).1
      have hb₀_mem : b₀ ∈ ({r₀, r₁, r₂} : Finset (Fin N_raw.n)) :=
        (Finset.mem_filter.mp (by rw [hSupp_eq]; simp : b₀ ∈ supp_u)).1
      have hz_u_ab₀ : z_u ∈ zhSimplexCarrier N_raw.n {a₀, b₀} := by
        refine ⟨hz_u.1, hz_u.2.1, fun i hi => ?_⟩
        by_cases hir : i ∈ ({r₀, r₁, r₂} : Finset (Fin N_raw.n))
        · have hni : i ∉ supp_u := by rw [hSupp_eq]; exact hi
          have hn0 : ¬ (0 < z_u i) := fun hp => hni (Finset.mem_filter.mpr ⟨hir, hp⟩)
          linarith [hz_u.1 i]
        · exact hz_u.2.2 i hir
      obtain ⟨_, hNodup₀, _, _, _, hSurj₀, hVert₀⟩ := hPerim a₀ b₀ ha₀b₀ ha₀_mem hb₀_mem
      let ev₀ := pfgsEdgeChain N_raw N_pos π_pos a₀ b₀
      have hu_ev₀ : u ∈ ev₀ := hVert₀ u hu_vert hz_u_ab₀
      obtain ⟨i₀, hi₀, hu_get⟩ := List.mem_iff_getElem.mp hu_ev₀
      let w₁ : Fin N_pos.n := if h1 : i₀ + 1 < ev₀.length then ev₀[i₀ + 1]'h1 else u
      let w₂ : Fin N_pos.n := if h0 : 0 < i₀ then ev₀[i₀ - 1]'(by omega) else u
      refine ⟨w₁, w₂, ?_⟩
      intro w hwu hf1 hf2
      obtain ⟨a, b, _, _, _, hsub_ab, huw_edge, huw_supp⟩ := hStrad_pair w hwu hf1 hf2
      rw [hSupp_eq] at hsub_ab
      have hSet_eq : ({a₀, b₀} : Finset (Fin N_raw.n)) = {a, b} :=
        Finset.eq_of_subset_of_card_le hsub_ab
          (le_trans (hCard2_ub a b) (by rw [Finset.card_pair ha₀b₀]))
      rw [← hSet_eq] at huw_supp
      obtain ⟨j, hj, huw_j⟩ := hSurj₀ {u, w} huw_edge huw_supp
      have hu_in_j : ev₀[i₀]'hi₀ ∈ ({ev₀[j]'(Nat.lt_of_succ_lt hj), ev₀[j + 1]'hj} : Finset _) := by
        rw [hu_get, ← huw_j]; simp
      have hw_in_j : w ∈ ({ev₀[j]'(Nat.lt_of_succ_lt hj), ev₀[j + 1]'hj} : Finset _) := by
        rw [← huw_j]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in_j hw_in_j
      rcases hu_in_j with hij | hij1
      · have hi_eq : i₀ = j := (List.Nodup.getElem_inj_iff hNodup₀).mp hij
        rcases hw_in_j with hwj | hwj1
        · exfalso; exact hwu (hwj.trans (hij.symm.trans hu_get))
        · left
          have h1 : i₀ + 1 < ev₀.length := hi_eq ▸ hj
          dsimp [w₁]
          simp only [h1, ↓reduceDIte]
          rw [hwj1]
          congr 1; omega
      · have hi_eq : i₀ = j + 1 := (List.Nodup.getElem_inj_iff hNodup₀).mp hij1
        rcases hw_in_j with hwj | hwj1
        · right
          have h0 : 0 < i₀ := by omega
          dsimp [w₂]
          simp only [h0, ↓reduceDIte]
          rw [hwj]
          congr 1; omega
        · exfalso; exact hwu (hwj1.trans (hij1.symm.trans hu_get))
    · obtain ⟨a₀, hSupp_eq⟩ := Finset.card_eq_one.mp hc1
      have ha₀_mem : a₀ ∈ ({r₀, r₁, r₂} : Finset (Fin N_raw.n)) :=
        (Finset.mem_filter.mp (by rw [hSupp_eq]; simp : a₀ ∈ supp_u)).1
      have hz_u_a₀ : z_u ∈ zhSimplexCarrier N_raw.n {a₀} := by
        refine ⟨hz_u.1, hz_u.2.1, fun i hi => ?_⟩
        by_cases hir : i ∈ ({r₀, r₁, r₂} : Finset (Fin N_raw.n))
        · have hni : i ∉ supp_u := by rw [hSupp_eq]; exact hi
          have hn0 : ¬ (0 < z_u i) := fun hp => hni (Finset.mem_filter.mpr ⟨hir, hp⟩)
          linarith [hz_u.1 i]
        · exact hz_u.2.2 i hir
      have hzu_single : z_u = Pi.single a₀ 1 := hSingleton_carr_eq hz_u_a₀
      have hRem_card2 : (({r₀, r₁, r₂} : Finset (Fin N_raw.n)) \ {a₀}).card = 2 := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem ha₀_mem, hBdry.1]
      obtain ⟨b₁, b₂, hb₁₂, hRem_eq⟩ := Finset.card_eq_two.mp hRem_card2
      have hb₁_sdiff : b₁ ∈ ({r₀, r₁, r₂} : Finset (Fin N_raw.n)) \ {a₀} := by
        rw [hRem_eq]; simp
      have hb₂_sdiff : b₂ ∈ ({r₀, r₁, r₂} : Finset (Fin N_raw.n)) \ {a₀} := by
        rw [hRem_eq]; simp
      rcases Finset.mem_sdiff.mp hb₁_sdiff with ⟨hb₁_mem, ha₀b₁_s⟩
      rcases Finset.mem_sdiff.mp hb₂_sdiff with ⟨hb₂_mem, ha₀b₂_s⟩
      have ha₀b₁ : a₀ ≠ b₁ := fun h => ha₀b₁_s (Finset.mem_singleton.mpr h.symm)
      have ha₀b₂ : a₀ ≠ b₂ := fun h => ha₀b₂_s (Finset.mem_singleton.mpr h.symm)
      set ev₁ := pfgsEdgeChain N_raw N_pos π_pos a₀ b₁
      set ev₂ := pfgsEdgeChain N_raw N_pos π_pos a₀ b₂
      obtain ⟨hLen₁, hNodup₁, hEnd0₁, _, _, hSurj₁, _⟩ := hPerim a₀ b₁ ha₀b₁ ha₀_mem hb₁_mem
      obtain ⟨hLen₂, hNodup₂, hEnd0₂, _, _, hSurj₂, _⟩ := hPerim a₀ b₂ ha₀b₂ ha₀_mem hb₂_mem
      have hLen₁' : 2 ≤ ev₁.length := hLen₁
      have hLen₂' : 2 ≤ ev₂.length := hLen₂
      have hev₁_0 : ev₁[0]'(by omega) = u :=
        hSingle_inj ((hEnd0₁ (by omega)).trans hzu_single.symm)
      have hev₂_0 : ev₂[0]'(by omega) = u :=
        hSingle_inj ((hEnd0₂ (by omega)).trans hzu_single.symm)
      refine ⟨ev₁[1]'(by omega), ev₂[1]'(by omega), ?_⟩
      intro w hwu hf1 hf2
      obtain ⟨a, b, hab, ha_mem, hb_mem, hsub_ab, huw_edge, huw_supp⟩ := hStrad_pair w hwu hf1 hf2
      have ha₀_in_ab : a₀ ∈ ({a, b} : Finset (Fin N_raw.n)) :=
        hsub_ab (by rw [hSupp_eq]; simp)
      let b' : Fin N_raw.n := if a = a₀ then b else a
      have hb'_pair_and_sdiff :
          ({a, b} : Finset (Fin N_raw.n)) = {a₀, b'} ∧
          b' ∈ ({r₀, r₁, r₂} : Finset (Fin N_raw.n)) \ {a₀} := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha₀_in_ab
        by_cases haa₀ : a = a₀
        · subst haa₀
          have hb'_eq : b' = b := by simp [b']
          rw [hb'_eq]
          exact ⟨rfl, Finset.mem_sdiff.mpr ⟨hb_mem, fun h => hab (Finset.mem_singleton.mp h).symm⟩⟩
        · rcases ha₀_in_ab with rfl | rfl
          · exact absurd rfl haa₀
          · have hb'_eq : b' = a := by simp [b', haa₀]
            rw [hb'_eq]
            exact ⟨Finset.pair_comm _ _,
              Finset.mem_sdiff.mpr ⟨ha_mem, fun h => haa₀ (Finset.mem_singleton.mp h)⟩⟩
      obtain ⟨hPair_eq, hb'_rem⟩ := hb'_pair_and_sdiff
      rw [hRem_eq, Finset.mem_insert, Finset.mem_singleton] at hb'_rem
      rcases hb'_rem with rfl | rfl
      · left
        rw [hPair_eq] at huw_supp
        obtain ⟨j, hj, huw_j⟩ := hSurj₁ {u, w} huw_edge huw_supp
        have hu_in_j : ev₁[0]'(by omega) ∈
            ({ev₁[j]'(Nat.lt_of_succ_lt hj), ev₁[j + 1]'hj} : Finset _) := by
          rw [hev₁_0, ← huw_j]; simp
        have hw_in_j : w ∈ ({ev₁[j]'(Nat.lt_of_succ_lt hj), ev₁[j + 1]'hj} : Finset _) := by
          rw [← huw_j]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in_j hw_in_j
        rcases hu_in_j with h0j | h0j1
        · have hj0 : 0 = j := (List.Nodup.getElem_inj_iff hNodup₁).mp h0j
          subst hj0
          rcases hw_in_j with hw0 | hw1
          · exact absurd (hw0.trans hev₁_0) hwu
          · exact hw1
        · have hj0 : 0 = j + 1 := (List.Nodup.getElem_inj_iff hNodup₁).mp h0j1
          omega
      · right
        rw [hPair_eq] at huw_supp
        obtain ⟨j, hj, huw_j⟩ := hSurj₂ {u, w} huw_edge huw_supp
        have hu_in_j : ev₂[0]'(by omega) ∈
            ({ev₂[j]'(Nat.lt_of_succ_lt hj), ev₂[j + 1]'hj} : Finset _) := by
          rw [hev₂_0, ← huw_j]; simp
        have hw_in_j : w ∈ ({ev₂[j]'(Nat.lt_of_succ_lt hj), ev₂[j + 1]'hj} : Finset _) := by
          rw [← huw_j]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in_j hw_in_j
        rcases hu_in_j with h0j | h0j1
        · have hj0 : 0 = j := (List.Nodup.getElem_inj_iff hNodup₂).mp h0j
          subst hj0
          rcases hw_in_j with hw0 | hw1
          · exact absurd (hw0.trans hev₂_0) hwu
          · exact hw1
        · have hj0 : 0 = j + 1 := (List.Nodup.getElem_inj_iff hNodup₂).mp h0j1
          omega

  
  
  
  set ev_bc := pfgsEdgeChain N_raw N_pos π_pos b_r c_r
  obtain ⟨hLen2_bc, _, _, _, hUniq_bc, _⟩ := hPosPair r₀ b_r c_r hSet_bc hOri_bc
  have hLen2_bc' : 2 ≤ ev_bc.length := hLen2_bc
  let e₀ : Finset (Fin N_pos.n) := {ev_bc[0]'(by omega), ev_bc[1]'(by omega)}
  obtain ⟨he₀_edge, f'₀, ⟨hf'₀_sub, he₀_f'₀⟩, hf'₀_uniq⟩ := hUniq_bc 0 (by omega)

  have hTris_ne : tris ≠ [] := by
    intro hNil
    rcases (Finset.mem_filter.mp he₀_edge).2.2 with ⟨s₀, hs₀, _⟩
    rw [hNil] at hs₀
    simp at hs₀

  have hTris_nodup : tris.Nodup := hBall_nodup.sublist hSub_tris
  have hSubTris_nodup : subTris.Nodup := List.Nodup.of_map pbtcTriFinset hTris_nodup

  have hTris_card3 : ∀ s ∈ tris, s.card = 3 := by
    intro s hs
    exact ((hBall_iff s).mp (hSub_tris.subset hs)).1

  have hTris_mult12 : ∀ e₂ ∈ surf2Edges N_pos.n tris,
      (tris.filter (fun s => decide (e₂ ⊆ s))).length = 1 ∨
      (tris.filter (fun s => decide (e₂ ⊆ s))).length = 2 := by
    intro e₂ he₂
    rcases (Finset.mem_filter.mp he₂).2 with ⟨he₂_card2, s₁, hs₁_tris, he₂_s₁⟩
    have hpos : 1 ≤ (tris.filter (fun s => decide (e₂ ⊆ s))).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨hs₁_tris, decide_eq_true he₂_s₁⟩)
    have hle2 : (tris.filter (fun s => decide (e₂ ⊆ s))).length ≤ 2 := by
      calc (tris.filter (fun s => decide (e₂ ⊆ s))).length
          ≤ (B_all.filter (fun s => decide (e₂ ⊆ s))).length :=
            List.Sublist.length_le (hSub_tris.filter _)
        _ = ((pfgsOrientedBdryFaces N_pos).filter
              (fun f => decide (e₂ ⊆ pbtcTriFinset f))).length := by
            dsimp [B_all]; rw [hFilt_map_len]
        _ = 2 := hBall_mult2 e₂ he₂_card2 ⟨s₁, hSub_tris.subset hs₁_tris, he₂_s₁⟩
    omega

  have hBdryEdges_ne : (surf2BdryEdges N_pos.n tris).Nonempty := by
    refine ⟨e₀, Finset.mem_filter.mpr ⟨he₀_edge, ?_⟩⟩
    dsimp [tris]
    rw [hFilt_map_len, ← List.toFinset_card_of_nodup (hSubTris_nodup.filter _)]
    have hSing : (subTris.filter (fun f => decide (e₀ ⊆ pbtcTriFinset f))).toFinset = {f'₀} := by
      ext f
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_singleton]
      exact ⟨fun hf => hf'₀_uniq f hf, fun h => h ▸ ⟨hf'₀_sub, he₀_f'₀⟩⟩
    rw [hSing, Finset.card_singleton]

  have hLkConn_all : ∀ u ∈ surf2Verts N_pos.n tris,
      let lkEdges := (tris.filter (fun s => decide (u ∈ s))).map (fun s => s \ {u})
      let lkVerts := Finset.univ.filter (fun w => ∃ s ∈ lkEdges, w ∈ s)
      IsSimpleGraphConn lkVerts lkEdges := by
    intro u hu lkEdges lkVerts
    rcases (Finset.mem_filter.mp hu).2 with ⟨s_u, hs_u_tris, hu_su⟩
    obtain ⟨hCu_nodup, hCu_card2, hCu_conn, hCu_reg2⟩ :=
      hBall_Cu u ⟨s_u, hSub_tris.subset hs_u_tris, hu_su⟩
    let C_u := (B_all.filter (fun F => decide (u ∈ F))).map (fun F => F \ {u})
    have hLk_sub : lkEdges.Sublist C_u :=
      List.Sublist.map (fun s => s \ {u}) (hSub_tris.filter _)
    have hLkV_ne : lkVerts.Nonempty := by
      have hcard2 : (s_u \ {u}).card = 2 := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hu_su,
          hTris_card3 s_u hs_u_tris]
      obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < (s_u \ {u}).card)
      refine ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, s_u \ {u}, ?_, hw₀⟩⟩
      exact List.mem_map.mpr ⟨s_u, List.mem_filter.mpr ⟨hs_u_tris, decide_eq_true hu_su⟩, rfl⟩
    obtain ⟨w₁, w₂, hW_two⟩ := hTwoWit u hu
    have hD1_sub : lkVerts.filter (fun w => (lkEdges.filter (fun s => decide (w ∈ s))).length = 1) ⊆
        ({w₁, w₂} : Finset (Fin N_pos.n)) := by
      intro w hw_D1
      rcases Finset.mem_filter.mp hw_D1 with ⟨hw_lkV, hw_len1⟩
      rcases (Finset.mem_filter.mp hw_lkV).2 with ⟨a, ha_lkE, hw_a⟩
      rcases List.mem_map.mp ha_lkE with ⟨s₁, hs₁_filt, rfl⟩
      rcases List.mem_filter.mp hs₁_filt with ⟨hs₁_tris, hu_dec⟩
      have hu_s₁ : u ∈ s₁ := of_decide_eq_true hu_dec
      rcases Finset.mem_sdiff.mp hw_a with ⟨hw_s₁, hwu_s⟩
      have hwu : w ≠ u := fun h => hwu_s (Finset.mem_singleton.mpr h)
      rcases List.mem_map.mp hs₁_tris with ⟨f₁, hf₁_sub, rfl⟩
      have huw_f₁ : ({u, w} : Finset (Fin N_pos.n)) ⊆ pbtcTriFinset f₁ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hSub_len1 : (subTris.filter (fun f =>
          decide (({u, w} : Finset (Fin N_pos.n)) ⊆ pbtcTriFinset f))).length = 1 := by
        have h1 : (lkEdges.filter (fun s => decide (w ∈ s))).length =
            (tris.filter (fun s => decide (({u, w} : Finset (Fin N_pos.n)) ⊆ s))).length := by
          dsimp [lkEdges]
          rw [hFilt_map_len, List.filter_filter]
          congr 1
          refine List.filter_congr fun s _ => ?_
          rw [Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hws, _⟩, hus⟩ x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          · intro hsub
            exact ⟨⟨hsub (by simp), hwu⟩, hsub (by simp)⟩
        rw [h1] at hw_len1
        dsimp [tris] at hw_len1
        rwa [hFilt_map_len] at hw_len1
      let P_sub : (Fin N_pos.n × Fin N_pos.n × Fin N_pos.n) → Bool := fun f =>
        @decide (π_pos (Pi.single f.1 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} ∧
                 π_pos (Pi.single f.2.1 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} ∧
                 π_pos (Pi.single f.2.2 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂})
          (Classical.propDecidable _)
      let L_all := (pfgsOrientedBdryFaces N_pos).filter
        (fun f => decide (({u, w} : Finset (Fin N_pos.n)) ⊆ pbtcTriFinset f))
      have hLall_len2 : L_all.length = 2 :=
        hBall_mult2 {u, w} (Finset.card_pair hwu.symm)
          ⟨pbtcTriFinset f₁, hSub_tris.subset hs₁_tris, huw_f₁⟩
      have hFilt_Lall : (L_all.filter P_sub).length = 1 := by
        have hEq_f : L_all.filter P_sub =
            subTris.filter (fun f => decide (({u, w} : Finset (Fin N_pos.n)) ⊆ pbtcTriFinset f)) := by
          dsimp [L_all, subTris, P_sub]
          rw [List.filter_filter, List.filter_filter]
          refine List.filter_congr fun f _ => Bool.and_comm _ _
        rw [hEq_f, hSub_len1]
      have hex_f₂ : ∃ f₂ ∈ L_all, P_sub f₂ ≠ true := by
        by_contra hNoFalse
        have hAllTrue : ∀ f₂ ∈ L_all, P_sub f₂ = true := by
          intro f₂ hf₂
          by_contra hne
          exact hNoFalse ⟨f₂, hf₂, hne⟩
        have heq_self : L_all.filter P_sub = L_all := List.filter_eq_self.mpr hAllTrue
        rw [heq_self, hLall_len2] at hFilt_Lall
        omega
      obtain ⟨f₂, hf₂_Lall, hf₂_nP⟩ := hex_f₂
      rcases List.mem_filter.mp hf₂_Lall with ⟨hf₂_all, huw_dec₂⟩
      have hf₂_nsub : f₂ ∉ subTris := fun hm => hf₂_nP (List.mem_filter.mp hm).2
      have hw_or := hW_two w hwu ⟨f₁, hf₁_sub, huw_f₁⟩
        ⟨f₂, hf₂_all, hf₂_nsub, of_decide_eq_true huw_dec₂⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hw_or
    have hD1_le2 :
        (lkVerts.filter (fun w => (lkEdges.filter (fun s => decide (w ∈ s))).length = 1)).card ≤ 2 :=
      le_trans (Finset.card_le_card hD1_sub) (hCard2_ub w₁ w₂)
    exact hSubgraphConn N_pos.n C_u lkEdges hCu_nodup hCu_card2 hCu_conn hCu_reg2
      hLk_sub hLkV_ne hD1_le2

  have hSub_carr : surf2Carrier N_pos.n tris ⊆ N_pos.carrier := by
    rintro w ⟨s, hs_tris, hw_s⟩
    have hs_bdry : N_pos.isBdryFace s := (hBall_iff s).mp (hSub_tris.subset hs_tris)
    cases hFilt : N_pos.tets.filter (fun t => decide (s ⊆ zhTetFinset t)) with
    | nil =>
      have hlen := hs_bdry.2
      simp [hFilt] at hlen
    | cons t _ =>
      have hm : t ∈ N_pos.tets.filter (fun t => decide (s ⊆ zhTetFinset t)) := by simp [hFilt]
      rcases List.mem_filter.mp hm with ⟨ht, hs_sub_dec⟩
      have hs_sub : s ⊆ zhTetFinset t := of_decide_eq_true hs_sub_dec
      exact ⟨t, ht, ⟨hw_s.1, hw_s.2.1, fun i hi => hw_s.2.2 i (fun his => hi (hs_sub his))⟩⟩

  exact ⟨hTris_ne, hTris_nodup, hTris_card3, hTris_mult12, hBdryEdges_ne,
    hLkConn_all, hSurf2_comp N_pos.n tris, hSub_carr, hImg_carr,
    hSurf2_pre_to_conn N_pos.n tris hTris_ne hTris_card3, hPerim⟩


theorem pecs_guard_single_sector_half_link_and_spokes : ∀ {N_tot E : ℕ}
      (K_f N_raw N_pos : ZHCombMan3) (u_f : Fin K_f.n → ℝ) (c_b : ℝ)
      (π_raw : (Fin N_raw.n → ℝ) →ₗ[ℝ] (Fin K_f.n → ℝ))
      (π_pos : (Fin N_pos.n → ℝ) →ₗ[ℝ] (Fin N_raw.n → ℝ))
      (cutList : List (Fin K_f.n × Fin K_f.n))
      (hLen : cutList.length = E)
      (secTris : List ((Fin E × Fin E × Fin E) × Bool))
      (inGuard : Fin E → Fin N_tot)
      (inNpos : Fin N_pos.n → Fin N_tot)
      (isInner : Bool)
      (B_comp : Set (Fin N_raw.n → ℝ))
      (e : Fin E),
      IsFC1CombMan3 N_raw →
      IsFC1CombMan3 N_pos →
      Set.InjOn π_pos N_pos.carrier →
      PFGSPosBdrySubdivSpec N_raw N_pos π_pos →
      PFGSFCollarData K_f N_raw N_pos u_f c_b π_raw π_pos
        cutList hLen secTris inGuard inNpos isInner B_comp →
      (∀ (r₀ r₁ r₂ : Fin N_raw.n)
         (t_r : Fin N_raw.n × Fin N_raw.n × Fin N_raw.n × Fin N_raw.n),
        N_raw.isBdryFace {r₀, r₁, r₂} →
        t_r ∈ N_raw.tets →
        (zhTetHasOrientedFace t_r r₀ r₁ r₂ = true ∨
         zhTetHasOrientedFace t_r r₀ r₂ r₁ = true) →
        let subTris := (pfgsOrientedBdryFaces N_pos).filter (fun f =>
          @decide (π_pos (Pi.single f.1 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} ∧
                   π_pos (Pi.single f.2.1 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} ∧
                   π_pos (Pi.single f.2.2 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂})
            (Classical.propDecidable _))
        let tris := subTris.map pbtcTriFinset
        tris.Nodup ∧
        (∀ s ∈ tris, s.card = 3) ∧
        PFGSFHalfLinkDisk N_pos.n tris ∧
        (∀ a b : Fin N_raw.n,
          a ≠ b →
          a ∈ ({r₀, r₁, r₂} : Finset (Fin N_raw.n)) →
          b ∈ ({r₀, r₁, r₂} : Finset (Fin N_raw.n)) →
          let ev := pfgsEdgeChain N_raw N_pos π_pos a b
          2 ≤ ev.length ∧
          ev.Nodup ∧
          (∀ h0 : 0 < ev.length, π_pos (Pi.single (ev[0]'h0) 1) = Pi.single a 1) ∧
          (∀ hm : ev.length - 1 < ev.length,
            π_pos (Pi.single (ev[ev.length - 1]'hm) 1) = Pi.single b 1) ∧
          (∀ k : ℕ, ∀ hk : k + 1 < ev.length,
            ({ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk} : Finset (Fin N_pos.n)) ∈
              surf2Edges N_pos.n tris) ∧
          (∀ s ∈ surf2Edges N_pos.n tris,
            (∀ x ∈ s, π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {a, b}) →
            ∃ k : ℕ, ∃ hk : k + 1 < ev.length,
              s = {ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk}) ∧
          (∀ v ∈ surf2Verts N_pos.n tris,
            π_pos (Pi.single v 1) ∈ zhSimplexCarrier N_raw.n {a, b} → v ∈ ev))) →
      let T_G := @pfgsCollarTets N_tot E K_f N_raw N_pos u_f c_b π_raw π_pos
        cutList hLen secTris inGuard inNpos isInner
      let triSet := fun tp : (Fin E × Fin E × Fin E) × Bool =>
        ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E))
      let trisE := secTris.map triSet
      let lkEdges := (trisE.filter (fun f => decide (e ∈ f))).map (fun f => f \ {e})
      let lkVerts := Finset.univ.filter (fun q => ∃ s ∈ lkEdges, q ∈ s)
      ∃ (c_e : Fin N_tot)
        (V_sp : Fin E → Finset (Fin N_tot))
        (E_sp : Fin E → Finset (Finset (Fin N_tot)))
        (a₁ : Fin E → Fin N_tot)
        (anch : Fin E → Fin N_tot → Fin N_tot)
        (secD : ((Fin E × Fin E × Fin E) × Bool) → List (Finset (Fin N_tot))),
        ((T_G.filter (fun t => decide (inGuard e ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {inGuard e})) = secTris.flatMap secD ∧
        (∀ tp ∈ secTris, e ∉ triSet tp → secD tp = []) ∧
        (∀ tp ∈ secTris, e ∈ triSet tp →
          PFGSFHalfLinkDisk N_tot (secD tp) ∧
          c_e ∈ surf2Verts N_tot (secD tp) ∧
          ∀ q ∈ triSet tp \ {e},
            V_sp q ⊆ surf2Verts N_tot (secD tp) ∧
            E_sp q ⊆ surf2Edges N_tot (secD tp) ∧
            a₁ q ∈ Finset.univ.filter (fun u =>
              ∃ s ∈ ((secD tp).filter (fun f => decide (c_e ∈ f))).map (fun f => f \ {c_e}),
                u ∈ s) ∧
            (∀ w ∈ V_sp q,
              anch q w ∈ Finset.univ.filter (fun u =>
                ∃ s ∈ ((secD tp).filter (fun f => decide (w ∈ f))).map (fun f => f \ {w}),
                  u ∈ s))) ∧
        (∀ q ∈ lkVerts,
          c_e ∉ V_sp q ∧
          (V_sp q).card = (E_sp q).card ∧
          (∀ s ∈ E_sp q, s ⊆ insert c_e (V_sp q))) ∧
        (∀ q₁ ∈ lkVerts, ∀ q₂ ∈ lkVerts, q₁ ≠ q₂ → Disjoint (V_sp q₁) (V_sp q₂)) ∧
        (∀ tp₁ ∈ secTris, ∀ tp₂ ∈ secTris, tp₁ ≠ tp₂ →
          e ∈ triSet tp₁ → e ∈ triSet tp₂ →
          surf2Verts N_tot (secD tp₁) ∩ surf2Verts N_tot (secD tp₂) ⊆
            insert c_e (((triSet tp₁ ∩ triSet tp₂) \ {e}).biUnion V_sp) ∧
          surf2Edges N_tot (secD tp₁) ∩ surf2Edges N_tot (secD tp₂) ⊆
            ((triSet tp₁ ∩ triSet tp₂) \ {e}).biUnion E_sp) :=
by
  intro N_tot E K_f N_raw N_pos u_f c_b π_raw π_pos cutList hLen secTris
    inGuard inNpos isInner B_comp e
    _hFC1_raw _hFC1_pos _hInj_pos hSubdiv hCol hCoarseDisk
    T_G triSet trisE lkEdges lkVerts

  have hWalkSymm : ∀ {n : ℕ} (cells : List (Finset (Fin n))) {x y : Fin n},
      Relation.ReflTransGen (fun a b => ∃ f ∈ cells, a ∈ f ∧ b ∈ f) x y →
      Relation.ReflTransGen (fun a b => ∃ f ∈ cells, a ∈ f ∧ b ∈ f) y x := by
    intro n cells x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨f, hf, ha, hb⟩
      exact Relation.ReflTransGen.head ⟨f, hf, hb, ha⟩ ih

  have hHubConn : ∀ {n : ℕ} (verts : Finset (Fin n)) (cells : List (Finset (Fin n))) (h₀ : Fin n),
      h₀ ∈ verts →
      (∀ u ∈ verts, Relation.ReflTransGen (fun a b => ∃ f ∈ cells, a ∈ f ∧ b ∈ f) h₀ u) →
      IsSimpleGraphConn verts cells := by
    intro n verts cells h₀ hh₀ hall
    refine ⟨⟨h₀, hh₀⟩, fun u hu v hv => ?_⟩
    exact Relation.ReflTransGen.trans (hWalkSymm cells (hall u hu)) (hall v hv)

  have hWalkMono : ∀ {n : ℕ} {cells₁ cells₂ : List (Finset (Fin n))}
      (hsub : ∀ f ∈ cells₁, f ∈ cells₂) {x y : Fin n},
      Relation.ReflTransGen (fun a b => ∃ f ∈ cells₁, a ∈ f ∧ b ∈ f) x y →
      Relation.ReflTransGen (fun a b => ∃ f ∈ cells₂, a ∈ f ∧ b ∈ f) x y := by
    intro n cells₁ cells₂ hsub x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨f, hf, ha, hb⟩
      exact Relation.ReflTransGen.tail ih ⟨f, hsub f hf, ha, hb⟩

  have hChainPairsNodup : ∀ {n : ℕ} (ch : List (Fin n)), ch.Nodup →
      ((List.finRange (ch.length - 1)).map (fun k =>
        ({ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
          ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)} : Finset (Fin n)))).Nodup := by
    intro n ch hc
    refine (List.nodup_finRange (ch.length - 1)).map ?_
    intro i j hij
    dsimp only at hij
    have hi_mem : ch[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) ∈
        ({ch[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)),
          ch[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)} : Finset (Fin n)) := by
      rw [← hij]; simp
    have hi1_mem : ch[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) ∈
        ({ch[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)),
          ch[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)} : Finset (Fin n)) := by
      rw [← hij]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, hc.getElem_inj_iff] at hi_mem hi1_mem
    exact Fin.ext (by omega)

  
  have hPartA : ∀ {M : ℕ} (φ : Fin M → Fin N_tot) (D : List (Finset (Fin M))),
      Function.Injective φ →
      let D' := D.map (Finset.image φ)
      surf2Verts N_tot D' = (surf2Verts M D).image φ ∧
      surf2Edges N_tot D' = (surf2Edges M D).image (Finset.image φ) ∧
      (PFGSFHalfLinkDisk M D → PFGSFHalfLinkDisk N_tot D') := by
    intro M φ D hφ D'
    have hV : surf2Verts N_tot D' = (surf2Verts M D).image φ := by
      ext y
      simp only [surf2Verts, D', Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨f, hf, rfl⟩, hyf⟩
        rcases Finset.mem_image.mp hyf with ⟨x, hxf, rfl⟩
        exact ⟨x, ⟨f, hf, hxf⟩, rfl⟩
      · rintro ⟨x, ⟨f, hf, hxf⟩, rfl⟩
        exact ⟨f.image φ, ⟨f, hf, rfl⟩, Finset.mem_image_of_mem _ hxf⟩
    have hE : surf2Edges N_tot D' = (surf2Edges M D).image (Finset.image φ) := by
      ext s'
      simp only [surf2Edges, D', Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨hs'_card, _, ⟨f, hf, rfl⟩, hs'_sub⟩
        let e₀ : Finset (Fin M) := f.filter (fun x => φ x ∈ s')
        have he₀_sub : e₀ ⊆ f := Finset.filter_subset _ _
        have he₀_img : e₀.image φ = s' := by
          ext y
          simp only [e₀, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨x, ⟨_, hy⟩, rfl⟩; exact hy
          · intro hy
            rcases Finset.mem_image.mp (hs'_sub hy) with ⟨x, hxf, rfl⟩
            exact ⟨x, ⟨hxf, hy⟩, rfl⟩
        have he₀_card : e₀.card = 2 := by
          have hc := Finset.card_image_of_injective e₀ hφ
          rw [he₀_img, hs'_card] at hc
          exact hc.symm
        exact ⟨e₀, ⟨he₀_card, f, hf, he₀_sub⟩, he₀_img⟩
      · rintro ⟨e₀, ⟨he₀_card, f, hf, he₀_sub⟩, rfl⟩
        exact ⟨by rw [Finset.card_image_of_injective _ hφ, he₀_card],
          f.image φ, ⟨f, hf, rfl⟩, Finset.image_subset_image he₀_sub⟩
    refine ⟨hV, hE, ?_⟩
    rintro ⟨⟨⟨u₀, hu₀⟩, hConn⟩, hLk, hChi⟩
    have hWalkPush : ∀ {L : List (Finset (Fin M))} {x y : Fin M},
        Relation.ReflTransGen (fun a b => ∃ f ∈ L, a ∈ f ∧ b ∈ f) x y →
        Relation.ReflTransGen (fun a b => ∃ f' ∈ L.map (Finset.image φ), a ∈ f' ∧ b ∈ f') (φ x) (φ y) := by
      intro L x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ⟨f, hf, ha, hb⟩
        exact Relation.ReflTransGen.tail ih
          ⟨f.image φ, List.mem_map_of_mem hf, Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hV]
      refine ⟨⟨φ u₀, Finset.mem_image_of_mem _ hu₀⟩, ?_⟩
      intro u' hu' v' hv'
      rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
      exact hWalkPush (hConn u hu v hv)
    · intro w' hw'
      rw [hV] at hw'
      rcases Finset.mem_image.mp hw' with ⟨w, hw, rfl⟩
      obtain ⟨⟨z₀, hz₀⟩, hLkConn⟩ := hLk w hw
      let lkE₀ := (D.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
      let lkV₀ := Finset.univ.filter (fun u => ∃ s ∈ lkE₀, u ∈ s)
      let lkE' := (D'.filter (fun f' => decide (φ w ∈ f'))).map (fun f' => f' \ {φ w})
      let lkV' := Finset.univ.filter (fun u' => ∃ s' ∈ lkE', u' ∈ s')
      have hLkE_eq : lkE' = lkE₀.map (Finset.image φ) := by
        dsimp only [lkE', lkE₀, D']
        rw [List.filter_map, List.map_map, List.map_map]
        have hflt : D.filter ((fun f' => decide (φ w ∈ f')) ∘ Finset.image φ) =
            D.filter (fun f => decide (w ∈ f)) := by
          refine List.filter_congr fun f _ => ?_
          simp [hφ.eq_iff]
        rw [hflt]
        refine List.map_congr_left fun f _ => ?_
        ext y
        simp only [Function.comp_apply, Finset.mem_sdiff, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨x, hxf, rfl⟩, hne⟩
          exact ⟨x, ⟨hxf, fun h => hne (congrArg φ h)⟩, rfl⟩
        · rintro ⟨x, ⟨hxf, hne⟩, rfl⟩
          exact ⟨⟨x, hxf, rfl⟩, fun h => hne (hφ h)⟩
      have hLkV_eq : lkV' = lkV₀.image φ := by
        ext y
        simp only [lkV', lkV₀, hLkE_eq, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_map, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨s, hs, rfl⟩, hys⟩
          rcases Finset.mem_image.mp hys with ⟨x, hxs, rfl⟩
          exact ⟨x, ⟨s, hs, hxs⟩, rfl⟩
        · rintro ⟨x, ⟨s, hs, hxs⟩, rfl⟩
          exact ⟨s.image φ, ⟨s, hs, rfl⟩, Finset.mem_image_of_mem _ hxs⟩
      change IsSimpleGraphConn lkV' lkE'
      rw [hLkV_eq, hLkE_eq]
      refine ⟨⟨φ z₀, Finset.mem_image_of_mem _ hz₀⟩, ?_⟩
      intro u' hu' v' hv'
      rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
      exact hWalkPush (hLkConn u hu v hv)
    · rw [hV, hE, Finset.card_image_of_injective _ hφ,
        Finset.card_image_of_injective _ (Finset.image_injective hφ)]
      dsimp only [D']
      rw [List.length_map]
      exact hChi

  
  have hPartB : ∀ (a b c : Fin N_tot),
      a ≠ b → a ≠ c → b ≠ c →
      PFGSFHalfLinkDisk N_tot [{a, b, c}] := by
    intro a b c hab hac hbc
    have hV : surf2Verts N_tot [{a, b, c}] = {a, b, c} := by
      ext x; simp [surf2Verts]
    have hCardV : ({a, b, c} : Finset (Fin N_tot)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
    have hSub2 : ∀ {s : Finset (Fin N_tot)} {x y z : Fin N_tot},
        x ≠ y → x ≠ z → y ≠ z → s.card = 2 → s ⊆ {x, y, z} →
        s = {x, y} ∨ s = {x, z} ∨ s = {y, z} := by
      intro s x y z hxy hxz hyz hsc hsub
      by_cases hx : x ∈ s
      · by_cases hy : y ∈ s
        · left
          exact (Finset.eq_of_subset_of_card_le
            (by intro u hu; simp at hu; rcases hu with rfl | rfl <;> assumption)
            (by rw [hsc, Finset.card_pair hxy])).symm
        · right; left
          refine Finset.eq_of_subset_of_card_le (fun u hu => ?_)
            (by rw [hsc, Finset.card_pair hxz])
          have hu' := hsub hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu' ⊢
          rcases hu' with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hu hy
          · exact Or.inr rfl
      · right; right
        refine Finset.eq_of_subset_of_card_le (fun u hu => ?_)
          (by rw [hsc, Finset.card_pair hyz])
        have hu' := hsub hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu' ⊢
        rcases hu' with rfl | rfl | rfl
        · exact absurd hu hx
        · exact Or.inl rfl
        · exact Or.inr rfl
    have hE : surf2Edges N_tot [{a, b, c}] = {{a, b}, {a, c}, {b, c}} := by
      ext s
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_singleton, exists_eq_left, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hsc, hsub⟩
        exact hSub2 hab hac hbc hsc hsub
      · rintro (rfl | rfl | rfl)
        · exact ⟨Finset.card_pair hab, by intro u hu; simp at hu; rcases hu with rfl | rfl <;> simp⟩
        · exact ⟨Finset.card_pair hac, by intro u hu; simp at hu; rcases hu with rfl | rfl <;> simp⟩
        · exact ⟨Finset.card_pair hbc, by intro u hu; simp at hu; rcases hu with rfl | rfl <;> simp⟩
    have hne_ab_ac : ({a, b} : Finset (Fin N_tot)) ≠ {a, c} := by
      intro h
      have hb : b ∈ ({a, c} : Finset (Fin N_tot)) := by rw [← h]; simp
      simp [hab.symm, hbc] at hb
    have hne_ab_bc : ({a, b} : Finset (Fin N_tot)) ≠ {b, c} := by
      intro h
      have ha : a ∈ ({b, c} : Finset (Fin N_tot)) := by rw [← h]; simp
      simp [hab, hac] at ha
    have hne_ac_bc : ({a, c} : Finset (Fin N_tot)) ≠ {b, c} := by
      intro h
      have ha : a ∈ ({b, c} : Finset (Fin N_tot)) := by rw [← h]; simp
      simp [hab, hac] at ha
    have hCardE : (surf2Edges N_tot [{a, b, c}]).card = 3 := by
      rw [hE, Finset.card_insert_of_notMem (by simp [hne_ab_ac, hne_ab_bc]),
        Finset.card_insert_of_notMem (by simp [hne_ac_bc]), Finset.card_singleton]
    refine ⟨?_, ?_, ?_⟩
    · rw [hV]
      refine hHubConn {a, b, c} [{a, b, c}] a (by simp) fun u hu => ?_
      exact Relation.ReflTransGen.tail Relation.ReflTransGen.refl
        ⟨{a, b, c}, List.mem_singleton.mpr rfl, by simp, hu⟩
    · intro w hw
      rw [hV] at hw
      have hflt : ([{a, b, c}] : List (Finset (Fin N_tot))).filter (fun f => decide (w ∈ f)) =
          [{a, b, c}] := by
        simp [hw]
      let s₀ : Finset (Fin N_tot) := {a, b, c} \ {w}
      have hs₀_card : s₀.card = 2 := by
        dsimp only [s₀]
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hw, hCardV]
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < s₀.card)
      dsimp only
      rw [hflt, List.map_singleton]
      have hlkV : Finset.univ.filter (fun u => ∃ s ∈ ([s₀] : List (Finset (Fin N_tot))), u ∈ s) = s₀ := by
        ext u; simp [s₀]
      rw [hlkV]
      refine hHubConn s₀ [s₀] x₀ hx₀ fun u hu => ?_
      exact Relation.ReflTransGen.tail Relation.ReflTransGen.refl
        ⟨s₀, List.mem_singleton.mpr rfl, hx₀, hu⟩
    · rw [hV, hCardV, hCardE, List.length_singleton]
      norm_num

  
  have hPartC : ∀ (g₀ g₂ : Fin N_tot) (ch : List (Fin N_tot)) (hm : ch.length - 1 < ch.length),
      2 ≤ ch.length →
      ch.Nodup →
      g₀ ≠ g₂ →
      g₀ ∉ ch →
      g₂ ∉ ch →
      let F := [({g₀, g₂, ch[ch.length - 1]'hm} : Finset (Fin N_tot))] ++
        (List.finRange (ch.length - 1)).map (fun k =>
          ({g₀, ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt),
            ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))} : Finset (Fin N_tot)))
      let L_rim := (List.finRange (ch.length - 1)).map (fun k =>
        ({ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
          ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)} : Finset (Fin N_tot)))
      F.length = ch.length ∧
      surf2Verts N_tot F = insert g₀ (insert g₂ ch.toFinset) ∧
      surf2Edges N_tot F =
        insert {g₀, g₂} (ch.toFinset.image (fun x => ({g₀, x} : Finset (Fin N_tot)))) ∪
        insert {g₂, ch[ch.length - 1]'hm} L_rim.toFinset ∧
      PFGSFHalfLinkDisk N_tot F := by
    intro g₀ g₂ ch hm h2 hc hg₀₂ hg₀c hg₂c F L_rim
    have hLenF : F.length = ch.length := by
      dsimp only [F]
      rw [List.length_append, List.length_singleton, List.length_map, List.length_finRange]
      omega
    have hc_in_F : ∀ x ∈ ch, ∃ f ∈ F, x ∈ f := by
      intro x hxc
      rw [List.mem_iff_getElem] at hxc
      rcases hxc with ⟨i, hi, rfl⟩
      by_cases hi0 : i = 0
      · subst hi0
        let k₀ : Fin (ch.length - 1) := ⟨0, by omega⟩
        refine ⟨{g₀, ch[1]'(by omega), ch[0]'hi}, ?_, by simp⟩
        dsimp only [F]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨k₀, List.mem_finRange k₀, rfl⟩)
      · let k₀ : Fin (ch.length - 1) := ⟨i - 1, by omega⟩
        have hk1 : k₀.val + 1 = i := by dsimp [k₀]; omega
        refine ⟨{g₀, ch[k₀.val + 1]'(Nat.add_lt_of_lt_sub k₀.isLt),
          ch[k₀.val]'(Nat.lt_of_lt_of_le k₀.isLt (Nat.sub_le _ _))}, ?_, ?_⟩
        · dsimp only [F]
          exact List.mem_append_right _ (List.mem_map.mpr ⟨k₀, List.mem_finRange k₀, rfl⟩)
        · simp [hk1]
    have hg₀_all : ∀ f ∈ F, g₀ ∈ f := by
      intro f hf
      dsimp only [F] at hf
      rcases List.mem_append.mp hf with hhead | htail
      · rw [List.mem_singleton.mp hhead]; simp
      · rcases List.mem_map.mp htail with ⟨k, _, rfl⟩; simp
    have hVF : surf2Verts N_tot F = insert g₀ (insert g₂ ch.toFinset) := by
      ext v
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, List.mem_toFinset]
      constructor
      · rintro ⟨f, hf, hvf⟩
        dsimp only [F] at hf
        rcases List.mem_append.mp hf with hhead | htail
        · rw [List.mem_singleton] at hhead; subst hhead
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
          rcases hvf with hv | hv | hv
          · exact Or.inl hv
          · exact Or.inr (Or.inl hv)
          · exact Or.inr (Or.inr (hv ▸ List.getElem_mem hm))
        · rcases List.mem_map.mp htail with ⟨k, _, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
          rcases hvf with hv | hv | hv
          · exact Or.inl hv
          · exact Or.inr (Or.inr (hv ▸ List.getElem_mem _))
          · exact Or.inr (Or.inr (hv ▸ List.getElem_mem _))
      · rintro (hv | hv | hvc)
        · rw [hv]
          exact ⟨{g₀, g₂, ch[ch.length - 1]'hm}, List.mem_append_left _ (by simp), by simp⟩
        · rw [hv]
          exact ⟨{g₀, g₂, ch[ch.length - 1]'hm}, List.mem_append_left _ (by simp), by simp⟩
        · exact hc_in_F v hvc
    have hCardVF : (surf2Verts N_tot F).card = ch.length + 2 := by
      rw [hVF, Finset.card_insert_of_notMem (by simp [hg₀₂, hg₀c]),
        Finset.card_insert_of_notMem (by simp [hg₂c]),
        List.toFinset_card_of_nodup hc]
    let E_apex : Finset (Finset (Fin N_tot)) :=
      insert {g₀, g₂} (ch.toFinset.image (fun x => ({g₀, x} : Finset (Fin N_tot))))
    let E_rim : Finset (Finset (Fin N_tot)) :=
      insert {g₂, ch[ch.length - 1]'hm} L_rim.toFinset
    have hEF : surf2Edges N_tot F = E_apex ∪ E_rim := by
      ext s
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨hsc, f, hf, hsub⟩
        by_cases hg₀s : g₀ ∈ s
        · left
          obtain ⟨x, hxs, hne⟩ : ∃ x ∈ s, x ≠ g₀ := by
            rcases Finset.card_eq_two.mp hsc with ⟨u, v, huv, rfl⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hg₀s
            rcases hg₀s with rfl | rfl
            · exact ⟨v, by simp, huv.symm⟩
            · exact ⟨u, by simp, huv⟩
          have hs_eq : s = {g₀, x} :=
            (Finset.eq_of_subset_of_card_le
              (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
              (by rw [hsc, Finset.card_pair hne.symm])).symm
          rw [hs_eq]
          have hxf : x ∈ surf2Verts N_tot F := by
            simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨f, hf, hsub hxs⟩
          rw [hVF] at hxf
          simp only [Finset.mem_insert, List.mem_toFinset] at hxf
          rcases hxf with rfl | rfl | hxc
          · exact absurd rfl hne
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hxc))
        · right
          dsimp only [F] at hf
          rcases List.mem_append.mp hf with hhead | htail
          · rw [List.mem_singleton] at hhead; subst hhead
            have hsub2 : s ⊆ {g₂, ch[ch.length - 1]'hm} := by
              intro z hz
              have hzf := hsub hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hzf ⊢
              rcases hzf with rfl | rfl | rfl
              · exact absurd hz hg₀s
              · exact Or.inl rfl
              · exact Or.inr rfl
            have hne2 : g₂ ≠ ch[ch.length - 1]'hm := fun h => hg₂c (h ▸ List.getElem_mem hm)
            have hs_eq := Finset.eq_of_subset_of_card_le hsub2 (by rw [hsc, Finset.card_pair hne2])
            rw [hs_eq]
            exact Finset.mem_insert_self _ _
          · rcases List.mem_map.mp htail with ⟨k, _, rfl⟩
            have hsub2 : s ⊆ {ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
                ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)} := by
              intro z hz
              have hzf := hsub hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hzf ⊢
              rcases hzf with rfl | rfl | rfl
              · exact absurd hz hg₀s
              · exact Or.inr rfl
              · exact Or.inl rfl
            have hne2 : ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)) ≠
                ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt) := by
              rw [ne_eq, hc.getElem_inj_iff]; omega
            have hs_eq := Finset.eq_of_subset_of_card_le hsub2 (by rw [hsc, Finset.card_pair hne2])
            rw [hs_eq]
            refine Finset.mem_insert_of_mem (List.mem_toFinset.mpr ?_)
            exact List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
      · rintro (hA | hR)
        · simp only [E_apex, Finset.mem_insert, Finset.mem_image, List.mem_toFinset] at hA
          rcases hA with rfl | ⟨x, hxc, rfl⟩
          · exact ⟨Finset.card_pair hg₀₂, {g₀, g₂, ch[ch.length - 1]'hm},
              List.mem_append_left _ (by simp),
              by intro z hz; simp at hz; rcases hz with rfl | rfl <;> simp⟩
          · obtain ⟨f, hf, hxf⟩ := hc_in_F x hxc
            have hne : g₀ ≠ x := fun h => hg₀c (h ▸ hxc)
            exact ⟨Finset.card_pair hne, f, hf,
              by intro z hz; simp at hz; rcases hz with rfl | rfl; exact hg₀_all f hf; exact hxf⟩
        · simp only [E_rim, Finset.mem_insert, List.mem_toFinset, L_rim, List.mem_map,
            List.mem_finRange, true_and] at hR
          rcases hR with rfl | ⟨k, rfl⟩
          · have hne : g₂ ≠ ch[ch.length - 1]'hm := fun h => hg₂c (h ▸ List.getElem_mem hm)
            exact ⟨Finset.card_pair hne, {g₀, g₂, ch[ch.length - 1]'hm},
              List.mem_append_left _ (by simp),
              by intro z hz; simp at hz; rcases hz with rfl | rfl <;> simp⟩
          · have hne : ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)) ≠
                ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt) := by
              rw [ne_eq, hc.getElem_inj_iff]; omega
            exact ⟨Finset.card_pair hne,
              {g₀, ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt),
                ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))},
              List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩),
              by intro z hz; simp at hz; rcases hz with rfl | rfl <;> simp⟩
    have hCardApex : E_apex.card = ch.length + 1 := by
      have hnmem : ({g₀, g₂} : Finset (Fin N_tot)) ∉
          ch.toFinset.image (fun x => ({g₀, x} : Finset (Fin N_tot))) := by
        simp only [Finset.mem_image, List.mem_toFinset]
        rintro ⟨x, hxc, heq⟩
        have hg₂_mem : g₂ ∈ ({g₀, x} : Finset (Fin N_tot)) := by rw [heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg₂_mem
        rcases hg₂_mem with rfl | rfl
        · exact hg₀₂ rfl
        · exact hg₂c hxc
      have hinj : Set.InjOn (fun x => ({g₀, x} : Finset (Fin N_tot))) (ch.toFinset : Set (Fin N_tot)) := by
        intro x hx y hy heq
        dsimp only at heq
        have hx_ne : x ≠ g₀ := fun h => hg₀c (h ▸ List.mem_toFinset.mp hx)
        have hmem : x ∈ ({g₀, y} : Finset (Fin N_tot)) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · exact absurd rfl hx_ne
        · rfl
      dsimp only [E_apex]
      rw [Finset.card_insert_of_notMem hnmem, Finset.card_image_of_injOn hinj,
        List.toFinset_card_of_nodup hc]
    have hCardRim : E_rim.card = ch.length := by
      have hnmem : ({g₂, ch[ch.length - 1]'hm} : Finset (Fin N_tot)) ∉ L_rim.toFinset := by
        rw [List.mem_toFinset]
        dsimp only [L_rim]
        rw [List.mem_map]
        rintro ⟨k, _, heq⟩
        have hg₂_mem : g₂ ∈ ({ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
            ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)} : Finset (Fin N_tot)) := by
          rw [heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg₂_mem
        rcases hg₂_mem with rfl | rfl <;> exact hg₂c (List.getElem_mem _)
      dsimp only [E_rim]
      rw [Finset.card_insert_of_notMem hnmem, List.toFinset_card_of_nodup (hChainPairsNodup ch hc),
        List.length_map, List.length_finRange]
      omega
    have hDisjAR : Disjoint E_apex E_rim := by
      rw [Finset.disjoint_left]
      intro s hsA hsR
      have hg₀s : g₀ ∈ s := by
        simp only [E_apex, Finset.mem_insert, Finset.mem_image] at hsA
        rcases hsA with rfl | ⟨x, _, rfl⟩ <;> simp
      simp only [E_rim, Finset.mem_insert, List.mem_toFinset, L_rim, List.mem_map,
        List.mem_finRange, true_and] at hsR
      rcases hsR with rfl | ⟨k, rfl⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hg₀s
        rcases hg₀s with rfl | heq
        · exact hg₀₂ rfl
        · exact hg₀c (heq ▸ List.getElem_mem hm)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hg₀s
        rcases hg₀s with heq | heq <;> exact hg₀c (heq ▸ List.getElem_mem _)
    have hCardEF : (surf2Edges N_tot F).card = 2 * ch.length + 1 := by
      rw [hEF, Finset.card_union_of_disjoint hDisjAR, hCardApex, hCardRim]
      omega
    refine ⟨hLenF, hVF, hEF, ?_, ?_, ?_⟩
    · refine hHubConn (surf2Verts N_tot F) F g₀ (by rw [hVF]; simp) fun u hu => ?_
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hu with ⟨f, hf, huf⟩
      exact Relation.ReflTransGen.tail Relation.ReflTransGen.refl ⟨f, hf, hg₀_all f hf, huf⟩
    · intro w hw
      let lkE := (F.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
      let lkV := Finset.univ.filter (fun u => ∃ s ∈ lkE, u ∈ s)
      change IsSimpleGraphConn lkV lkE
      by_cases hwg₀ : w = g₀
      · subst w
        have hc0_lt : 0 < ch.length := by omega
        have hc1_lt : 1 < ch.length := by omega
        have hs0_mem : ({g₀, ch[1]'hc1_lt, ch[0]'hc0_lt} \ {g₀} : Finset (Fin N_tot)) ∈ lkE := by
          dsimp only [lkE]
          refine List.mem_map_of_mem (List.mem_filter.mpr ⟨?_, by simp⟩)
          dsimp only [F]
          exact List.mem_append_right _ (List.mem_map.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩)
        have hc0_lkV : ch[0]'hc0_lt ∈ lkV := by
          simp only [lkV, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨_, hs0_mem, ?_⟩
          have hne : ch[0]'hc0_lt ≠ g₀ := fun h => hg₀c (h ▸ List.getElem_mem hc0_lt)
          simp [hne]
        have hChainWalk : ∀ (i : ℕ) (hi : i < ch.length),
            Relation.ReflTransGen (fun a b => ∃ s ∈ lkE, a ∈ s ∧ b ∈ s) (ch[0]'hc0_lt) (ch[i]'hi) := by
          intro i
          induction i with
          | zero => intro _; exact Relation.ReflTransGen.refl
          | succ j ih =>
            intro hj1
            have hj : j < ch.length := Nat.lt_of_succ_lt hj1
            let k : Fin (ch.length - 1) := ⟨j, by omega⟩
            let f_k : Finset (Fin N_tot) := {g₀, ch[j + 1]'hj1, ch[j]'hj}
            have hfk_F : f_k ∈ F :=
              List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
            have hsk_lkE : f_k \ {g₀} ∈ lkE :=
              List.mem_map_of_mem (List.mem_filter.mpr ⟨hfk_F, by simp [f_k]⟩)
            have hnj : ch[j]'hj ≠ g₀ := fun h => hg₀c (h ▸ List.getElem_mem hj)
            have hnj1 : ch[j + 1]'hj1 ≠ g₀ := fun h => hg₀c (h ▸ List.getElem_mem hj1)
            exact Relation.ReflTransGen.tail (ih hj)
              ⟨f_k \ {g₀}, hsk_lkE, by simp [f_k, hnj], by simp [f_k, hnj1]⟩
        refine hHubConn lkV lkE (ch[0]'hc0_lt) hc0_lkV fun u hu => ?_
        simp only [lkV, lkE, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map,
          List.mem_filter] at hu
        rcases hu with ⟨_, ⟨f, ⟨hf_F, _⟩, rfl⟩, hu_s⟩
        have huf : u ∈ f := (Finset.mem_sdiff.mp hu_s).1
        have hu_ne_g₀ : u ≠ g₀ := by
          intro h; subst u; exact (Finset.mem_sdiff.mp hu_s).2 (Finset.mem_singleton_self _)
        have hu_VF : u ∈ surf2Verts N_tot F := by
          simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨f, hf_F, huf⟩
        rw [hVF] at hu_VF
        simp only [Finset.mem_insert, List.mem_toFinset] at hu_VF
        rcases hu_VF with hu_eq | hu_eq | huc
        · exact absurd hu_eq hu_ne_g₀
        · rw [hu_eq]
          let f_top : Finset (Fin N_tot) := {g₀, g₂, ch[ch.length - 1]'hm}
          have hftop_lkE : f_top \ {g₀} ∈ lkE :=
            List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_append_left _ (by simp [f_top]),
              by simp [f_top]⟩)
          have hnc : ch[ch.length - 1]'hm ≠ g₀ := fun h => hg₀c (h ▸ List.getElem_mem hm)
          exact Relation.ReflTransGen.tail (hChainWalk (ch.length - 1) hm)
            ⟨f_top \ {g₀}, hftop_lkE, by simp [f_top, hnc], by simp [f_top, hg₀₂.symm]⟩
        · rw [List.mem_iff_getElem] at huc
          rcases huc with ⟨i, hi, rfl⟩
          exact hChainWalk i hi
      · 
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        rcases hw with ⟨f₀, hf₀_F, hwf₀⟩
        have hs₀_lkE : f₀ \ {w} ∈ lkE :=
          List.mem_map_of_mem (List.mem_filter.mpr ⟨hf₀_F, decide_eq_true hwf₀⟩)
        have hg₀_s₀ : g₀ ∈ f₀ \ {w} :=
          Finset.mem_sdiff.mpr ⟨hg₀_all f₀ hf₀_F, Finset.notMem_singleton.mpr (Ne.symm hwg₀)⟩
        have hg₀_lkV : g₀ ∈ lkV := by
          simp only [lkV, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨f₀ \ {w}, hs₀_lkE, hg₀_s₀⟩
        refine hHubConn lkV lkE g₀ hg₀_lkV fun u hu => ?_
        simp only [lkV, lkE, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map,
          List.mem_filter] at hu
        rcases hu with ⟨_, ⟨f, ⟨hf_F, hwf_dec⟩, rfl⟩, hu_s⟩
        have hg₀_s : g₀ ∈ f \ {w} :=
          Finset.mem_sdiff.mpr ⟨hg₀_all f hf_F, Finset.notMem_singleton.mpr (Ne.symm hwg₀)⟩
        exact Relation.ReflTransGen.tail Relation.ReflTransGen.refl
          ⟨f \ {w}, List.mem_map_of_mem (List.mem_filter.mpr ⟨hf_F, hwf_dec⟩), hg₀_s, hu_s⟩
    · rw [hCardVF, hCardEF, hLenF]
      push_cast
      omega

  
  have hPartD : ∀ (S_sub : List (Finset (Fin N_tot))) (g₁ g₂ : Fin N_tot)
       (ch : List (Fin N_tot)) (hm : ch.length - 1 < ch.length),
      PFGSFHalfLinkDisk N_tot S_sub →
      2 ≤ ch.length →
      ch.Nodup →
      g₁ ≠ g₂ →
      g₁ ∉ surf2Verts N_tot S_sub →
      g₂ ∉ surf2Verts N_tot S_sub →
      (∀ k : Fin (ch.length - 1),
        ({ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
          ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)} : Finset (Fin N_tot)) ∈
          surf2Edges N_tot S_sub) →
      let F := [({g₁, g₂, ch[ch.length - 1]'hm} : Finset (Fin N_tot))] ++
        (List.finRange (ch.length - 1)).map (fun k =>
          ({g₁, ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt),
            ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))} : Finset (Fin N_tot)))
      surf2Verts N_tot (F ++ S_sub) = insert g₁ (insert g₂ (surf2Verts N_tot S_sub)) ∧
      surf2Edges N_tot (F ++ S_sub) =
        insert {g₂, ch[ch.length - 1]'hm}
          (insert {g₁, g₂} (ch.toFinset.image (fun x => ({g₁, x} : Finset (Fin N_tot))))) ∪
        surf2Edges N_tot S_sub ∧
      PFGSFHalfLinkDisk N_tot (F ++ S_sub) := by
    intro S_sub g₁ g₂ ch hm hDiskS h2 hc hg₁₂ hg₁S hg₂S hChainS F
    have hc_sub_S : ch.toFinset ⊆ surf2Verts N_tot S_sub := by
      intro x hx
      rw [List.mem_toFinset, List.mem_iff_getElem] at hx
      rcases hx with ⟨i, hi, rfl⟩
      by_cases hi0 : i = 0
      · subst hi0
        have he0 := hChainS ⟨0, by omega⟩
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he0
        rcases he0 with ⟨_, f, hf, hsub⟩
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨f, hf, hsub (by simp)⟩
      · have he_prev := hChainS ⟨i - 1, by omega⟩
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he_prev
        rcases he_prev with ⟨_, f, hf, hsub⟩
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨f, hf, hsub ?_⟩
        have hidx : (i - 1) + 1 = i := by omega
        simp [hidx]
    have hg₁c : g₁ ∉ ch := fun h => hg₁S (hc_sub_S (List.mem_toFinset.mpr h))
    have hg₂c : g₂ ∉ ch := fun h => hg₂S (hc_sub_S (List.mem_toFinset.mpr h))
    obtain ⟨hLenF, hVF, hEF, hDiskF⟩ := hPartC g₁ g₂ ch hm h2 hc hg₁₂ hg₁c hg₂c
    have hV_union : surf2Verts N_tot (F ++ S_sub) = insert g₁ (insert g₂ (surf2Verts N_tot S_sub)) := by
      have happ : surf2Verts N_tot (F ++ S_sub) = surf2Verts N_tot F ∪ surf2Verts N_tot S_sub := by
        ext v
        simp only [surf2Verts, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_append]
        constructor
        · rintro ⟨f, hf | hf, hv⟩
          · exact Or.inl ⟨f, hf, hv⟩
          · exact Or.inr ⟨f, hf, hv⟩
        · rintro (⟨f, hf, hv⟩ | ⟨f, hf, hv⟩)
          · exact ⟨f, Or.inl hf, hv⟩
          · exact ⟨f, Or.inr hf, hv⟩
      rw [happ, hVF]
      ext v
      simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro ((rfl | rfl | hv) | hvS)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (hc_sub_S hv))
        · exact Or.inr (Or.inr hvS)
      · rintro (rfl | rfl | hvS)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inr hvS
    let E_new : Finset (Finset (Fin N_tot)) :=
      insert {g₂, ch[ch.length - 1]'hm}
        (insert {g₁, g₂} (ch.toFinset.image (fun x => ({g₁, x} : Finset (Fin N_tot)))))
    have hE_union : surf2Edges N_tot (F ++ S_sub) = E_new ∪ surf2Edges N_tot S_sub := by
      have happ : surf2Edges N_tot (F ++ S_sub) = surf2Edges N_tot F ∪ surf2Edges N_tot S_sub := by
        ext s
        simp only [surf2Edges, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_append]
        constructor
        · rintro ⟨hsc, f, hf | hf, hsub⟩
          · exact Or.inl ⟨hsc, f, hf, hsub⟩
          · exact Or.inr ⟨hsc, f, hf, hsub⟩
        · rintro (⟨hsc, f, hf, hsub⟩ | ⟨hsc, f, hf, hsub⟩)
          · exact ⟨hsc, f, Or.inl hf, hsub⟩
          · exact ⟨hsc, f, Or.inr hf, hsub⟩
      rw [happ, hEF]
      ext s
      simp only [E_new, Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_map,
        List.mem_finRange, true_and]
      constructor
      · rintro (((rfl | hsimg) | (rfl | ⟨k, rfl⟩)) | hsS)
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr hsimg))
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (hChainS k)
        · exact Or.inr hsS
      · rintro ((rfl | rfl | hsimg) | hsS)
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inl (Or.inl rfl))
        · exact Or.inl (Or.inl (Or.inr hsimg))
        · exact Or.inr hsS
    have hCardEnew : E_new.card = ch.length + 2 := by
      let E_ap := insert {g₁, g₂} (ch.toFinset.image (fun x => ({g₁, x} : Finset (Fin N_tot))))
      have hn1 : ({g₂, ch[ch.length - 1]'hm} : Finset (Fin N_tot)) ∉ E_ap := by
        intro hmem
        have hg₁_mem : g₁ ∈ ({g₂, ch[ch.length - 1]'hm} : Finset (Fin N_tot)) := by
          simp only [E_ap, Finset.mem_insert, Finset.mem_image] at hmem
          rcases hmem with h1 | ⟨x, _, h2⟩
          · rw [h1]; simp
          · rw [← h2]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg₁_mem
        rcases hg₁_mem with rfl | heq
        · exact hg₁₂ rfl
        · exact hg₁c (heq ▸ List.getElem_mem hm)
      have hn2 : ({g₁, g₂} : Finset (Fin N_tot)) ∉
          ch.toFinset.image (fun x => ({g₁, x} : Finset (Fin N_tot))) := by
        simp only [Finset.mem_image, List.mem_toFinset]
        rintro ⟨x, hxc, heq⟩
        have hg₂_mem : g₂ ∈ ({g₁, x} : Finset (Fin N_tot)) := by rw [heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg₂_mem
        rcases hg₂_mem with rfl | rfl
        · exact hg₁₂ rfl
        · exact hg₂c hxc
      have hinj : Set.InjOn (fun x => ({g₁, x} : Finset (Fin N_tot))) (ch.toFinset : Set (Fin N_tot)) := by
        intro x hx y _ heq
        dsimp only at heq
        have hx_ne : x ≠ g₁ := fun h => hg₁c (h ▸ List.mem_toFinset.mp hx)
        have hmem : x ∈ ({g₁, y} : Finset (Fin N_tot)) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · exact absurd rfl hx_ne
        · rfl
      change (insert {g₂, ch[ch.length - 1]'hm} E_ap).card = ch.length + 2
      rw [Finset.card_insert_of_notMem hn1]
      dsimp only [E_ap]
      rw [Finset.card_insert_of_notMem hn2, Finset.card_image_of_injOn hinj,
        List.toFinset_card_of_nodup hc]
    have hDisjNewS : Disjoint E_new (surf2Edges N_tot S_sub) := by
      rw [Finset.disjoint_left]
      intro s hsN hsS
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at hsS
      rcases hsS with ⟨_, f, hf, hsub⟩
      have hs_subV : ∀ z ∈ s, z ∈ surf2Verts N_tot S_sub := fun z hz => by
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨f, hf, hsub hz⟩
      simp only [E_new, Finset.mem_insert, Finset.mem_image] at hsN
      rcases hsN with rfl | rfl | ⟨x, _, rfl⟩
      · exact hg₂S (hs_subV g₂ (by simp))
      · exact hg₁S (hs_subV g₁ (by simp))
      · exact hg₁S (hs_subV g₁ (by simp))
    refine ⟨hV_union, hE_union, ?_, ?_, ?_⟩
    · 
      have hc0_lt : 0 < ch.length := by omega
      have hc0_F : ch[0]'hc0_lt ∈ surf2Verts N_tot F := by
        rw [hVF]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (List.mem_toFinset.mpr (List.getElem_mem hc0_lt)))
      have hc0_S : ch[0]'hc0_lt ∈ surf2Verts N_tot S_sub :=
        hc_sub_S (List.mem_toFinset.mpr (List.getElem_mem hc0_lt))
      have hc0_FS : ch[0]'hc0_lt ∈ surf2Verts N_tot (F ++ S_sub) := by
        rw [hV_union]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc0_S)
      refine hHubConn (surf2Verts N_tot (F ++ S_sub)) (F ++ S_sub) (ch[0]'hc0_lt) hc0_FS fun u hu => ?_
      rw [hV_union] at hu
      simp only [Finset.mem_insert] at hu
      rcases hu with hu_eq | hu_eq | huS
      · rw [hu_eq]
        exact hWalkMono (fun f hf => List.mem_append_left _ hf)
          (hDiskF.1.2 (ch[0]'hc0_lt) hc0_F g₁ (by rw [hVF]; simp))
      · rw [hu_eq]
        exact hWalkMono (fun f hf => List.mem_append_left _ hf)
          (hDiskF.1.2 (ch[0]'hc0_lt) hc0_F g₂ (by rw [hVF]; simp))
      · exact hWalkMono (fun f hf => List.mem_append_right _ hf)
          (hDiskS.1.2 (ch[0]'hc0_lt) hc0_S u huS)
    · 
      intro w hw
      let lkEF := (F.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
      let lkVF := Finset.univ.filter (fun u => ∃ s ∈ lkEF, u ∈ s)
      let lkES := (S_sub.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
      let lkVS := Finset.univ.filter (fun u => ∃ s ∈ lkES, u ∈ s)
      let lkE := ((F ++ S_sub).filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
      let lkV := Finset.univ.filter (fun u => ∃ s ∈ lkE, u ∈ s)
      change IsSimpleGraphConn lkV lkE
      have hlkE_app : lkE = lkEF ++ lkES := by
        dsimp only [lkE, lkEF, lkES]
        rw [List.filter_append, List.map_append]
      by_cases hwS : w ∈ surf2Verts N_tot S_sub
      · by_cases hwc : w ∈ ch
        · 
          have hwF : w ∈ surf2Verts N_tot F := by
            rw [hVF]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hwc))
          obtain ⟨_, hConnF⟩ := hDiskF.2.1 w hwF
          obtain ⟨_, hConnS⟩ := hDiskS.2.1 w hwS
          have hwc' := hwc
          rw [List.mem_iff_getElem] at hwc'
          rcases hwc' with ⟨i, hi, hci⟩
          let k₀ : Fin (ch.length - 1) := if h : i = 0 then ⟨0, by omega⟩ else ⟨i - 1, by omega⟩
          let y : Fin N_tot :=
            if h : i = 0 then ch[1]'(by omega) else ch[i - 1]'(by omega)
          have hwy_pair : ({ch[k₀.val]'(Nat.lt_of_lt_of_le k₀.isLt (Nat.sub_le _ _)),
              ch[k₀.val + 1]'(Nat.add_lt_of_lt_sub k₀.isLt)} : Finset (Fin N_tot)) = {w, y} ∧
              y ≠ w := by
            by_cases hi0 : i = 0
            · subst hi0
              have hne : ch[1]'(by omega) ≠ ch[0]'hi := by rw [ne_eq, hc.getElem_inj_iff]; omega
              dsimp only [k₀, y]
              simp only [↓reduceDIte]
              exact ⟨by rw [hci], by rwa [← hci]⟩
            · have hk1 : (i - 1) + 1 = i := by omega
              have hne : ch[i - 1]'(by omega) ≠ ch[i]'hi := by rw [ne_eq, hc.getElem_inj_iff]; omega
              dsimp only [k₀, y]
              simp only [hi0, ↓reduceDIte]
              refine ⟨?_, by rwa [← hci]⟩
              ext z
              simp only [Finset.mem_insert, Finset.mem_singleton, hk1, hci]
              tauto
          rcases hwy_pair with ⟨hpair_eq, hy_ne_w⟩
          have hy_lkVF : y ∈ lkVF := by
            let f_F : Finset (Fin N_tot) :=
              {g₁, ch[k₀.val + 1]'(Nat.add_lt_of_lt_sub k₀.isLt),
                ch[k₀.val]'(Nat.lt_of_lt_of_le k₀.isLt (Nat.sub_le _ _))}
            have hfF_mem : f_F ∈ F :=
              List.mem_append_right _ (List.mem_map.mpr ⟨k₀, List.mem_finRange k₀, rfl⟩)
            have hsub : ({w, y} : Finset (Fin N_tot)) ⊆ f_F := by
              rw [← hpair_eq]
              intro z hz; simp at hz; rcases hz with rfl | rfl <;> simp [f_F]
            simp only [lkVF, lkEF, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map,
              List.mem_filter]
            exact ⟨f_F \ {w}, ⟨f_F, ⟨hfF_mem, decide_eq_true (hsub (by simp))⟩, rfl⟩,
              Finset.mem_sdiff.mpr ⟨hsub (by simp), Finset.notMem_singleton.mpr hy_ne_w⟩⟩
          have hy_lkVS : y ∈ lkVS := by
            have he_S := hChainS k₀
            rw [hpair_eq] at he_S
            simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he_S
            rcases he_S with ⟨_, f_S, hfS_mem, hsub⟩
            simp only [lkVS, lkES, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map,
              List.mem_filter]
            exact ⟨f_S \ {w}, ⟨f_S, ⟨hfS_mem, decide_eq_true (hsub (by simp))⟩, rfl⟩,
              Finset.mem_sdiff.mpr ⟨hsub (by simp), Finset.notMem_singleton.mpr hy_ne_w⟩⟩
          have hlkV_union : lkV = lkVF ∪ lkVS := by
            ext u
            simp only [lkV, lkVF, lkVS, hlkE_app, Finset.mem_union, Finset.mem_filter,
              Finset.mem_univ, true_and, List.mem_append]
            constructor
            · rintro ⟨s, hs | hs, hu⟩
              · exact Or.inl ⟨s, hs, hu⟩
              · exact Or.inr ⟨s, hs, hu⟩
            · rintro (⟨s, hs, hu⟩ | ⟨s, hs, hu⟩)
              · exact ⟨s, Or.inl hs, hu⟩
              · exact ⟨s, Or.inr hs, hu⟩
          refine hHubConn lkV lkE y (by rw [hlkV_union]; exact Finset.mem_union_left _ hy_lkVF)
            fun u hu => ?_
          rw [hlkV_union, Finset.mem_union] at hu
          rw [hlkE_app]
          rcases hu with huF | huS
          · exact hWalkMono (fun s hs => List.mem_append_left _ hs) (hConnF y hy_lkVF u huF)
          · exact hWalkMono (fun s hs => List.mem_append_right _ hs) (hConnS y hy_lkVS u huS)
        · 
          have hw_not_F : ∀ f ∈ F, w ∉ f := by
            intro f hf hwf
            have hwVF : w ∈ surf2Verts N_tot F := by
              simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨f, hf, hwf⟩
            rw [hVF] at hwVF
            simp only [Finset.mem_insert, List.mem_toFinset] at hwVF
            rcases hwVF with rfl | rfl | hc_mem
            · exact hg₁S hwS
            · exact hg₂S hwS
            · exact hwc hc_mem
          have hlkEF_nil : lkEF = [] := by
            dsimp only [lkEF]
            rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
            intro f hf
            simp [hw_not_F f hf]
          have hlkE_eq : lkE = lkES := by rw [hlkE_app, hlkEF_nil, List.nil_append]
          have hlkV_eq : lkV = lkVS := by dsimp only [lkV, lkVS]; rw [hlkE_eq]
          rw [hlkV_eq, hlkE_eq]
          exact hDiskS.2.1 w hwS
      · 
        have hwF : w ∈ surf2Verts N_tot F := by
          rw [hV_union] at hw
          rw [hVF]
          simp only [Finset.mem_insert] at hw ⊢
          rcases hw with rfl | rfl | hwS'
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd hwS' hwS
        have hw_not_S : ∀ f ∈ S_sub, w ∉ f := by
          intro f hf hwf
          apply hwS
          simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨f, hf, hwf⟩
        have hlkES_nil : lkES = [] := by
          dsimp only [lkES]
          rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
          intro f hf
          simp [hw_not_S f hf]
        have hlkE_eq : lkE = lkEF := by rw [hlkE_app, hlkES_nil, List.append_nil]
        have hlkV_eq : lkV = lkVF := by dsimp only [lkV, lkVF]; rw [hlkE_eq]
        rw [hlkV_eq, hlkE_eq]
        exact hDiskF.2.1 w hwF
    · 
      have hCardV_FS : (surf2Verts N_tot (F ++ S_sub)).card = (surf2Verts N_tot S_sub).card + 2 := by
        rw [hV_union, Finset.card_insert_of_notMem (by simp [hg₁₂, hg₁S]),
          Finset.card_insert_of_notMem hg₂S]
      have hCardE_FS : (surf2Edges N_tot (F ++ S_sub)).card =
          (ch.length + 2) + (surf2Edges N_tot S_sub).card := by
        rw [hE_union, Finset.card_union_of_disjoint hDisjNewS, hCardEnew]
      have hLen_FS : (F ++ S_sub).length = ch.length + S_sub.length := by
        rw [List.length_append, hLenF]
      have hChiS := hDiskS.2.2
      rw [hCardV_FS, hCardE_FS, hLen_FS]
      push_cast
      linarith

  
  have hListFinRangeVal : ∀ m : ℕ, (List.finRange m).map Fin.val = List.range m :=
    fun m => List.ext_getElem (by simp) (by simp)

  have hRangeFilterMap : ∀ {α : Type} (L : ℕ) (g : ∀ k : ℕ, k + 1 < L → α),
      (List.range (L - 1)).filterMap (fun k => if hk : k + 1 < L then some (g k hk) else none) =
      (List.finRange (L - 1)).map (fun k => g k.val (Nat.add_lt_of_lt_sub k.isLt)) := by
    intro α L g
    rw [← hListFinRangeVal (L - 1), List.filterMap_map]
    have hfn : ((fun k => if hk : k + 1 < L then some (g k hk) else none) ∘ Fin.val) =
        (some ∘ fun k : Fin (L - 1) => g k.val (Nat.add_lt_of_lt_sub k.isLt)) := by
      funext k
      simp [Function.comp_apply, Nat.add_lt_of_lt_sub k.isLt]
    rw [hfn, ← List.filterMap_map, List.filterMap_some]

  have hOrientFixFinset : ∀ (tet : Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) (b : Bool),
      zhTetFinset (kstOrientFix tet b) = zhTetFinset tet := by
    intro tet b
    cases b <;> ext x <;> simp only [kstOrientFix, zhTetFinset, Finset.mem_insert,
      Finset.mem_singleton, Bool.false_eq_true, ↓reduceIte] <;> tauto

  have hMemLkVerts : ∀ (D : List (Finset (Fin N_tot))) (z u : Fin N_tot) (f : Finset (Fin N_tot)),
      f ∈ D → z ∈ f → u ∈ f → u ≠ z →
      u ∈ Finset.univ.filter (fun u =>
        ∃ s ∈ (D.filter (fun f => decide (z ∈ f))).map (fun f => f \ {z}), u ∈ s) := by
    intro D z u f hf hzf huf huz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map, List.mem_filter]
    exact ⟨f \ {z}, ⟨f, ⟨hf, decide_eq_true hzf⟩, rfl⟩,
      Finset.mem_sdiff.mpr ⟨huf, Finset.notMem_singleton.mpr huz⟩⟩

  have hSimpInter : ∀ {n : ℕ} {S₁ S₂ : Finset (Fin n)} {w : Fin n → ℝ},
      w ∈ zhSimplexCarrier n S₁ → w ∈ zhSimplexCarrier n S₂ →
      w ∈ zhSimplexCarrier n (S₁ ∩ S₂) := by
    intro n S₁ S₂ w ⟨h1, h2, h3⟩ ⟨_, _, h3'⟩
    refine ⟨h1, h2, fun i hi => ?_⟩
    rw [Finset.mem_inter, not_and_or] at hi
    rcases hi with hi1 | hi2
    · exact h3 i hi1
    · exact h3' i hi2

  have hSimpMono : ∀ {n : ℕ} {S₁ S₂ : Finset (Fin n)} (hsub : S₁ ⊆ S₂) {w : Fin n → ℝ},
      w ∈ zhSimplexCarrier n S₁ → w ∈ zhSimplexCarrier n S₂ := by
    intro n S₁ S₂ hsub w ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun i hi => h3 i (fun h => hi (hsub h))⟩

  have hSimpSingle : ∀ {n : ℕ} (r : Fin n) {w : Fin n → ℝ},
      w ∈ zhSimplexCarrier n {r} → w = Pi.single r 1 := by
    intro n r w ⟨_, hsum, hzero⟩
    have hzr : ∀ i : Fin n, i ≠ r → w i = 0 :=
      fun i hi => hzero i (Finset.notMem_singleton.mpr hi)
    have hwr : w r = 1 := by
      have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) w (Finset.mem_univ r)
      rw [hsum, Finset.sum_eq_zero (fun i hi => hzr i (Finset.ne_of_mem_erase hi)), add_zero] at h1
      exact h1
    ext i
    by_cases hir : i = r
    · subst hir; simp [hwr]
    · rw [hzr i hir, Pi.single_eq_of_ne hir]

  have hSingleMemSimp : ∀ {n : ℕ} {S : Finset (Fin n)} {r : Fin n},
      r ∈ S → Pi.single r (1 : ℝ) ∈ zhSimplexCarrier n S := by
    intro n S r hr
    refine ⟨fun i => by by_cases h : i = r <;> simp [h], ?_, fun i hi => ?_⟩
    · rw [Finset.sum_eq_single r]
      · simp
      · intro b _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ r) h
    · have hne : i ≠ r := fun h => hi (h ▸ hr)
      simp [hne]

  have hMemEdgeChainSimp : ∀ {a b : Fin N_raw.n} {x : Fin N_pos.n},
      x ∈ pfgsEdgeChain N_raw N_pos π_pos a b →
      π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {a, b} := by
    intro a b x hx
    unfold pfgsEdgeChain at hx
    rw [List.mem_mergeSort, List.mem_filter] at hx
    exact (@of_decide_eq_true _ (Classical.propDecidable _) hx.2).2

  
  obtain ⟨hInjG, hInjN, hDisjGN, hOrd, hNodupE, _, _, _, _, _, _,
    ⟨r_of, hInj_r, hr_anch_raw, hr_sec_raw, _⟩⟩ := hCol

  have hr_anch : ∀ (a : Fin E) (ha : a.val < cutList.length),
      pfgsAnchorVert π_raw (pfgsEdgeCutVec u_f c_b (cutList[a.val]'ha)) = some (r_of a) :=
    fun a _ => (hr_anch_raw a).1

  have hr_sec : ∀ tp ∈ secTris,
      let r₀ := r_of tp.1.1
      let r₁ := r_of tp.1.2.1
      let r₂ := r_of tp.1.2.2
      N_raw.isBdryFace {r₀, r₁, r₂} ∧
      ∃ t_r ∈ N_raw.tets,
        zhTetHasOrientedFace t_r r₀ r₁ r₂ = true ∨
        zhTetHasOrientedFace t_r r₀ r₂ r₁ = true := by
    intro tp htp
    obtain ⟨hbdry, _, t_r, ht_r, hori⟩ := hr_sec_raw tp htp
    refine ⟨hbdry, t_r, ht_r, ?_⟩
    cases hp : (if isInner then tp.2 else !tp.2)
    · simp [hp] at hori; exact Or.inl hori
    · simp [hp] at hori; exact Or.inr hori

  let u_of : Fin N_raw.n → Fin N_pos.n := fun r => Classical.choose (hSubdiv.1 r)
  have hu_eq : ∀ r : Fin N_raw.n, π_pos (Pi.single (u_of r) 1) = Pi.single r 1 :=
    fun r => (Classical.choose_spec (hSubdiv.1 r)).1
  have hu_uniq : ∀ (r : Fin N_raw.n) (u : Fin N_pos.n),
      π_pos (Pi.single u 1) = Pi.single r 1 → u = u_of r :=
    fun r u hu => (Classical.choose_spec (hSubdiv.1 r)).2 u hu
  have hu_anch : ∀ r : Fin N_raw.n, pfgsAnchorVert π_pos (Pi.single r (1 : ℝ)) = some (u_of r) := by
    intro r
    unfold pfgsAnchorVert
    have his : ((List.finRange N_pos.n).find? (fun x =>
        @decide (π_pos (Pi.single x 1) = Pi.single r 1) (Classical.propDecidable _))).isSome := by
      rw [List.find?_isSome]
      exact ⟨u_of r, List.mem_finRange (u_of r),
        @decide_eq_true _ (Classical.propDecidable _) (hu_eq r)⟩
    rcases Option.isSome_iff_exists.mp his with ⟨u', hu'⟩
    rw [hu']
    have hfind := List.find?_some hu'
    exact congrArg some (hu_uniq r u' (@of_decide_eq_true _ (Classical.propDecidable _) hfind))

  
  let c_e : Fin N_tot := inNpos (u_of (r_of e))
  let c_chain : Fin E → List (Fin N_tot) :=
    fun q => (pfgsEdgeChain N_raw N_pos π_pos (r_of e) (r_of q)).map inNpos
  let V_sp : Fin E → Finset (Fin N_tot) :=
    fun q =>
      if q < e then {inGuard q}
      else insert (inGuard q) (c_chain q).tail.toFinset
  let E_sp : Fin E → Finset (Finset (Fin N_tot)) :=
    fun q =>
      if q < e then {{c_e, inGuard q}}
      else
        let cq := c_chain q
        insert ({inNpos (u_of (r_of q)), inGuard q} : Finset (Fin N_tot))
          (((List.finRange (cq.length - 1)).map (fun j =>
            ({cq[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)),
              cq[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)} : Finset (Fin N_tot)))).toFinset)
  let a₁ : Fin E → Fin N_tot :=
    fun q => if q < e then inGuard q else (c_chain q).getD 1 c_e
  let anch : Fin E → Fin N_tot → Fin N_tot :=
    fun q w =>
      if q < e then c_e
      else if w = inGuard q then inNpos (u_of (r_of q))
      else (c_chain q).getD (List.idxOf w (c_chain q) - 1) c_e
  let secD : ((Fin E × Fin E × Fin E) × Bool) → List (Finset (Fin N_tot)) :=
    fun tp =>
      ((@pfgsCollarTets N_tot E K_f N_raw N_pos u_f c_b π_raw π_pos
          cutList hLen [tp] inGuard inNpos isInner).filter
        (fun t => decide (inGuard e ∈ zhTetFinset t))).map
        (fun t => zhTetFinset t \ {inGuard e})

  
  let subTrisOf := fun tp : (Fin E × Fin E × Fin E) × Bool =>
    (pfgsOrientedBdryFaces N_pos).filter (fun f =>
      @decide (π_pos (Pi.single f.1 1) ∈ zhSimplexCarrier N_raw.n {r_of tp.1.1, r_of tp.1.2.1, r_of tp.1.2.2} ∧
               π_pos (Pi.single f.2.1 1) ∈ zhSimplexCarrier N_raw.n {r_of tp.1.1, r_of tp.1.2.1, r_of tp.1.2.2} ∧
               π_pos (Pi.single f.2.2 1) ∈ zhSimplexCarrier N_raw.n {r_of tp.1.1, r_of tp.1.2.1, r_of tp.1.2.2})
        (Classical.propDecidable _))
  let trisOf := fun tp : (Fin E × Fin E × Fin E) × Bool => (subTrisOf tp).map pbtcTriFinset

  have hCoarseTp : ∀ tp ∈ secTris,
      PFGSFHalfLinkDisk N_pos.n (trisOf tp) ∧
      ∀ a ∈ triSet tp, ∀ b ∈ triSet tp, a ≠ b →
        let ev := pfgsEdgeChain N_raw N_pos π_pos (r_of a) (r_of b)
        2 ≤ ev.length ∧
        ev.Nodup ∧
        (∀ h0 : 0 < ev.length, ev[0]'h0 = u_of (r_of a)) ∧
        (∀ hm : ev.length - 1 < ev.length, ev[ev.length - 1]'hm = u_of (r_of b)) ∧
        (∀ k : ℕ, ∀ hk : k + 1 < ev.length,
          ({ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk} : Finset (Fin N_pos.n)) ∈
            surf2Edges N_pos.n (trisOf tp)) ∧
        (∀ s ∈ surf2Edges N_pos.n (trisOf tp),
          (∀ x ∈ s, π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r_of a, r_of b}) →
          ∃ k : ℕ, ∃ hk : k + 1 < ev.length,
            s = {ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk}) ∧
        (∀ v ∈ surf2Verts N_pos.n (trisOf tp),
          π_pos (Pi.single v 1) ∈ zhSimplexCarrier N_raw.n {r_of a, r_of b} → v ∈ ev) := by
    intro tp htp
    obtain ⟨hbdry, t_r, ht_r, hori⟩ := hr_sec tp htp
    obtain ⟨_, _, hDisk, hPerim⟩ :=
      hCoarseDisk (r_of tp.1.1) (r_of tp.1.2.1) (r_of tp.1.2.2) t_r hbdry ht_r hori
    refine ⟨hDisk, ?_⟩
    intro a ha b hb hab
    have hrab : r_of a ≠ r_of b := fun h => hab (hInj_r h)
    have hra : r_of a ∈ ({r_of tp.1.1, r_of tp.1.2.1, r_of tp.1.2.2} : Finset (Fin N_raw.n)) := by
      simp only [triSet, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with rfl | rfl | rfl <;> simp
    have hrb : r_of b ∈ ({r_of tp.1.1, r_of tp.1.2.1, r_of tp.1.2.2} : Finset (Fin N_raw.n)) := by
      simp only [triSet, Finset.mem_insert, Finset.mem_singleton] at hb ⊢
      rcases hb with rfl | rfl | rfl <;> simp
    obtain ⟨h2, hnd, h0, hm, hedge, hconv, hvert⟩ := hPerim (r_of a) (r_of b) hrab hra hrb
    exact ⟨h2, hnd,
      fun hlt => hu_uniq (r_of a) _ (h0 hlt),
      fun hlt => hu_uniq (r_of b) _ (hm hlt),
      hedge, hconv, hvert⟩

  
  have hSingleTets : ∀ tp ∈ secTris,
      let e₀ := tp.1.1; let e₁ := tp.1.2.1; let e₂ := tp.1.2.2
      let effPar := if isInner then tp.2 else !tp.2
      let g₀ := inGuard e₀; let g₁ := inGuard e₁; let g₂ := inGuard e₂
      let ev := pfgsEdgeChain N_raw N_pos π_pos (r_of e₁) (r_of e₂)
      @pfgsCollarTets N_tot E K_f N_raw N_pos u_f c_b π_raw π_pos
          cutList hLen [tp] inGuard inNpos isInner =
        [kstOrientFix (g₀, g₁, g₂, inNpos (u_of (r_of e₂))) effPar] ++
        (List.finRange (ev.length - 1)).map (fun k =>
          kstOrientFix (g₀, g₁,
            inNpos (ev[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)),
            inNpos (ev[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)))) effPar) ++
        (subTrisOf tp).map (fun f => (g₀, inNpos f.1, inNpos f.2.2, inNpos f.2.1)) := by
    rintro ⟨⟨e₀, e₁, e₂⟩, posPar⟩ _htp
    dsimp only [pfgsCollarTets, subTrisOf]
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hr_anch e₀ _, hr_anch e₁ _, hr_anch e₂ _]
    dsimp only
    rw [hu_anch (r_of e₂)]
    dsimp only
    let ev := pfgsEdgeChain N_raw N_pos π_pos (r_of e₁) (r_of e₂)
    let effPar := if isInner then posPar else !posPar
    exact congrArg (fun mid =>
        [kstOrientFix (inGuard e₀, inGuard e₁, inGuard e₂, inNpos (u_of (r_of e₂))) effPar] ++ mid ++
        (subTrisOf ((e₀, e₁, e₂), posPar)).map (fun f => (inGuard e₀, inNpos f.1, inNpos f.2.2, inNpos f.2.1)))
      (hRangeFilterMap ev.length (fun k hk =>
        kstOrientFix (inGuard e₀, inGuard e₁,
          inNpos (ev[k + 1]'hk), inNpos (ev[k]'(Nat.lt_of_succ_lt hk))) effPar))

  
  have hConjA : ((T_G.filter (fun t => decide (inGuard e ∈ zhTetFinset t))).map
      (fun t => zhTetFinset t \ {inGuard e})) = secTris.flatMap secD := by
    dsimp only [T_G, secD, pfgsCollarTets]
    rw [List.filter_flatMap, List.map_flatMap]
    refine List.flatMap_congr fun tp _ => ?_
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]

  
  have hConjB : ∀ tp ∈ secTris, e ∉ triSet tp → secD tp = [] := by
    intro tp htp hne
    dsimp only [secD]
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff, hSingleTets tp htp]
    have he₀ : e ≠ tp.1.1 := fun h => hne (by simp [triSet, h])
    have he₁ : e ≠ tp.1.2.1 := fun h => hne (by simp [triSet, h])
    have he₂ : e ≠ tp.1.2.2 := fun h => hne (by simp [triSet, h])
    intro t ht
    simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_finRange, true_and] at ht
    rcases ht with (rfl | ⟨k, rfl⟩) | ⟨f, _, rfl⟩
    · rw [hOrientFixFinset]
      simp [zhTetFinset, hInjG.eq_iff, he₀, he₁, he₂, hDisjGN e]
    · rw [hOrientFixFinset]
      simp [zhTetFinset, hInjG.eq_iff, he₀, he₁, hDisjGN e]
    · simp [zhTetFinset, hInjG.eq_iff, he₀, hDisjGN e]

  
  have hSlots : ∀ tp ∈ secTris,
      let e₀ := tp.1.1; let e₁ := tp.1.2.1; let e₂ := tp.1.2.2
      let g₀ := inGuard e₀; let g₁ := inGuard e₁; let g₂ := inGuard e₂
      (e = e₂ → secD tp = [{g₀, g₁, c_e}]) ∧
      (e = e₁ →
        ∀ hm : (c_chain e₂).length - 1 < (c_chain e₂).length,
          secD tp = [({g₀, g₂, (c_chain e₂)[(c_chain e₂).length - 1]'hm} : Finset (Fin N_tot))] ++
            (List.finRange ((c_chain e₂).length - 1)).map (fun k =>
              ({g₀, (c_chain e₂)[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt),
                (c_chain e₂)[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))} : Finset (Fin N_tot)))) ∧
      (e = e₀ →
        let ch₁₂ := (pfgsEdgeChain N_raw N_pos π_pos (r_of e₁) (r_of e₂)).map inNpos
        ∀ hm : ch₁₂.length - 1 < ch₁₂.length,
          secD tp = ([({g₁, g₂, ch₁₂[ch₁₂.length - 1]'hm} : Finset (Fin N_tot))] ++
            (List.finRange (ch₁₂.length - 1)).map (fun k =>
              ({g₁, ch₁₂[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt),
                ch₁₂[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))} : Finset (Fin N_tot)))) ++
            (trisOf tp).map (Finset.image inNpos)) := by
    intro tp htp e₀ e₁ e₂ g₀ g₁ g₂
    obtain ⟨he01, he12⟩ := hOrd tp htp
    have he02 : e₀ < e₂ := lt_trans he01 he12
    have hg01 : g₀ ≠ g₁ := fun h => (ne_of_lt he01) (hInjG h)
    have hg02 : g₀ ≠ g₂ := fun h => (ne_of_lt he02) (hInjG h)
    have hg12 : g₁ ≠ g₂ := fun h => (ne_of_lt he12) (hInjG h)
    obtain ⟨_, hPerim⟩ := hCoarseTp tp htp
    obtain ⟨hev12_2, _, _, hev12_last, _, _, _⟩ :=
      hPerim e₁ (by simp [triSet, e₁]) e₂ (by simp [triSet, e₂]) (ne_of_lt he12)
    refine ⟨?_, ?_, ?_⟩
    · 
      intro he_eq
      dsimp only [secD]
      rw [hSingleTets tp htp]
      simp only [List.filter_append, List.map_append]
      let effPar := if isInner then tp.2 else !tp.2
      let ev := pfgsEdgeChain N_raw N_pos π_pos (r_of e₁) (r_of e₂)
      have hflt1 : ([kstOrientFix (g₀, g₁, g₂, inNpos (u_of (r_of e₂))) effPar]).filter
          (fun t => decide (inGuard e ∈ zhTetFinset t)) =
          [kstOrientFix (g₀, g₁, g₂, inNpos (u_of (r_of e₂))) effPar] := by
        rw [List.filter_eq_self]
        intro t ht
        rw [List.mem_singleton.mp ht, hOrientFixFinset, he_eq]
        simp [zhTetFinset, g₂]
      have hflt2 : ((List.finRange (ev.length - 1)).map (fun k =>
          kstOrientFix (g₀, g₁,
            inNpos (ev[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)),
            inNpos (ev[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)))) effPar)).filter
          (fun t => decide (inGuard e ∈ zhTetFinset t)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro t ht
        rcases List.mem_map.mp ht with ⟨k, _, rfl⟩
        rw [hOrientFixFinset, he_eq]
        simp [zhTetFinset, g₀, g₁, g₂, hg02.symm, hg12.symm, hDisjGN e₂]
      have hflt3 : ((subTrisOf tp).map (fun f => (g₀, inNpos f.1, inNpos f.2.2, inNpos f.2.1))).filter
          (fun t => decide (inGuard e ∈ zhTetFinset t)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro t ht
        rcases List.mem_map.mp ht with ⟨f, _, rfl⟩
        rw [he_eq]
        simp [zhTetFinset, g₀, g₂, hg02.symm, hDisjGN e₂]
      rw [hflt1, hflt2, hflt3]
      simp only [List.map_nil, List.append_nil, List.map_singleton, hOrientFixFinset]
      congr 1
      dsimp only [c_e]
      rw [he_eq]
      ext x
      simp only [zhTetFinset, g₀, g₁, g₂, e₂, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hx | hx | hx | hx, hne⟩
        · exact Or.inl hx
        · exact Or.inr (Or.inl hx)
        · exact absurd hx hne
        · exact Or.inr (Or.inr hx)
      · rintro (rfl | rfl | rfl)
        · exact ⟨by simp, hg02⟩
        · exact ⟨by simp, hg12⟩
        · exact ⟨by simp, (hDisjGN tp.1.2.2 _).symm⟩
    · 
      intro he_eq hm
      dsimp only [secD]
      rw [hSingleTets tp htp]
      simp only [List.filter_append, List.map_append]
      let effPar := if isInner then tp.2 else !tp.2
      let ev := pfgsEdgeChain N_raw N_pos π_pos (r_of e₁) (r_of e₂)
      change 2 ≤ ev.length at hev12_2
      change ∀ hm_ev : ev.length - 1 < ev.length, ev[ev.length - 1]'hm_ev = u_of (r_of e₂) at hev12_last
      have hflt1 : ([kstOrientFix (g₀, g₁, g₂, inNpos (u_of (r_of e₂))) effPar]).filter
          (fun t => decide (inGuard e ∈ zhTetFinset t)) =
          [kstOrientFix (g₀, g₁, g₂, inNpos (u_of (r_of e₂))) effPar] := by
        rw [List.filter_eq_self]
        intro t ht
        rw [List.mem_singleton.mp ht, hOrientFixFinset, he_eq]
        simp [zhTetFinset, g₁]
      have hflt2 : ((List.finRange (ev.length - 1)).map (fun k =>
          kstOrientFix (g₀, g₁,
            inNpos (ev[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)),
            inNpos (ev[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)))) effPar)).filter
          (fun t => decide (inGuard e ∈ zhTetFinset t)) =
          (List.finRange (ev.length - 1)).map (fun k =>
            kstOrientFix (g₀, g₁,
              inNpos (ev[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)),
              inNpos (ev[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)))) effPar) := by
        rw [List.filter_eq_self]
        intro t ht
        rcases List.mem_map.mp ht with ⟨k, _, rfl⟩
        rw [hOrientFixFinset, he_eq]
        simp [zhTetFinset, g₁]
      have hflt3 : ((subTrisOf tp).map (fun f => (g₀, inNpos f.1, inNpos f.2.2, inNpos f.2.1))).filter
          (fun t => decide (inGuard e ∈ zhTetFinset t)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro t ht
        rcases List.mem_map.mp ht with ⟨f, _, rfl⟩
        rw [he_eq]
        simp [zhTetFinset, g₀, g₁, hg01.symm, hDisjGN e₁]
      rw [hflt1, hflt2, hflt3]
      simp only [List.map_nil, List.append_nil, List.map_singleton, List.map_map, hOrientFixFinset]
      have hc_eq : c_chain e₂ = ev.map inNpos := by dsimp [c_chain, ev]; rw [he_eq]
      have hlast_eq : (c_chain e₂)[(c_chain e₂).length - 1]'hm = inNpos (u_of (r_of e₂)) := by
        have hm_ev : ev.length - 1 < ev.length := by omega
        simp only [hc_eq, List.length_map, List.getElem_map]
        exact congrArg inNpos (hev12_last hm_ev)
      congr 1
      · congr 1
        rw [hlast_eq, he_eq]
        ext x
        simp only [zhTetFinset, g₀, g₁, g₂, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hx | hx | hx | hx, hne⟩
          · exact Or.inl hx
          · exact absurd hx hne
          · exact Or.inr (Or.inl hx)
          · exact Or.inr (Or.inr hx)
        · rintro (rfl | rfl | rfl)
          · exact ⟨by simp, hg01⟩
          · exact ⟨by simp, hg12.symm⟩
          · exact ⟨by simp, (hDisjGN e₁ _).symm⟩
      · refine List.ext_getElem (by simp [hc_eq]) fun i hi1 hi2 => ?_
        simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, hc_eq]
        rw [hOrientFixFinset]
        dsimp only [Fin.cast]
        have hg_e : inGuard e = g₁ := congrArg inGuard he_eq
        ext x
        simp only [zhTetFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx | hx | hx | hx, hne⟩
          · exact Or.inl hx
          · exact absurd (hx.trans hg_e.symm) hne
          · exact Or.inr (Or.inl hx)
          · exact Or.inr (Or.inr hx)
        · rintro (rfl | rfl | rfl)
          · exact ⟨by simp, fun h => hg01 (h.trans hg_e)⟩
          · exact ⟨by simp, (hDisjGN e _).symm⟩
          · exact ⟨by simp, (hDisjGN e _).symm⟩
    · 
      intro he_eq ch₁₂ hm
      dsimp only [secD]
      rw [hSingleTets tp htp]
      simp only [List.filter_append, List.map_append]
      let effPar := if isInner then tp.2 else !tp.2
      let ev := pfgsEdgeChain N_raw N_pos π_pos (r_of e₁) (r_of e₂)
      change 2 ≤ ev.length at hev12_2
      change ∀ hm_ev : ev.length - 1 < ev.length, ev[ev.length - 1]'hm_ev = u_of (r_of e₂) at hev12_last
      have hflt1 : ([kstOrientFix (g₀, g₁, g₂, inNpos (u_of (r_of e₂))) effPar]).filter
          (fun t => decide (inGuard e ∈ zhTetFinset t)) =
          [kstOrientFix (g₀, g₁, g₂, inNpos (u_of (r_of e₂))) effPar] := by
        rw [List.filter_eq_self]
        intro t ht
        rw [List.mem_singleton.mp ht, hOrientFixFinset, he_eq]
        simp [zhTetFinset, g₀]
      have hflt2 : ((List.finRange (ev.length - 1)).map (fun k =>
          kstOrientFix (g₀, g₁,
            inNpos (ev[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)),
            inNpos (ev[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)))) effPar)).filter
          (fun t => decide (inGuard e ∈ zhTetFinset t)) =
          (List.finRange (ev.length - 1)).map (fun k =>
            kstOrientFix (g₀, g₁,
              inNpos (ev[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)),
              inNpos (ev[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)))) effPar) := by
        rw [List.filter_eq_self]
        intro t ht
        rcases List.mem_map.mp ht with ⟨k, _, rfl⟩
        rw [hOrientFixFinset, he_eq]
        simp [zhTetFinset, g₀]
      have hflt3 : ((subTrisOf tp).map (fun f => (g₀, inNpos f.1, inNpos f.2.2, inNpos f.2.1))).filter
          (fun t => decide (inGuard e ∈ zhTetFinset t)) =
          (subTrisOf tp).map (fun f => (g₀, inNpos f.1, inNpos f.2.2, inNpos f.2.1)) := by
        rw [List.filter_eq_self]
        intro t ht
        rcases List.mem_map.mp ht with ⟨f, _, rfl⟩
        rw [he_eq]
        simp [zhTetFinset, g₀]
      rw [hflt1, hflt2, hflt3]
      simp only [List.map_singleton, List.map_map, hOrientFixFinset]
      have hch_eq : ch₁₂ = ev.map inNpos := rfl
      have hlast_eq : ch₁₂[ch₁₂.length - 1]'hm = inNpos (u_of (r_of e₂)) := by
        have hm_ev : ev.length - 1 < ev.length := by omega
        simp only [hch_eq, List.length_map, List.getElem_map]
        exact congrArg inNpos (hev12_last hm_ev)
      congr 1
      · congr 1
        · congr 1
          rw [hlast_eq, he_eq]
          ext x
          simp only [zhTetFinset, g₀, g₁, g₂, Finset.mem_sdiff, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hx | hx | hx | hx, hne⟩
            · exact absurd hx hne
            · exact Or.inl hx
            · exact Or.inr (Or.inl hx)
            · exact Or.inr (Or.inr hx)
          · rintro (rfl | rfl | rfl)
            · exact ⟨by simp, hg01.symm⟩
            · exact ⟨by simp, hg02.symm⟩
            · exact ⟨by simp, (hDisjGN e₀ _).symm⟩
        · refine List.ext_getElem (by simp [hch_eq]) fun i hi1 hi2 => ?_
          simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, hch_eq]
          rw [hOrientFixFinset]
          dsimp only [Fin.cast]
          have hg_e : inGuard e = g₀ := congrArg inGuard he_eq
          ext x
          simp only [zhTetFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hx | hx | hx | hx, hne⟩
            · exact absurd (hx.trans hg_e.symm) hne
            · exact Or.inl hx
            · exact Or.inr (Or.inl hx)
            · exact Or.inr (Or.inr hx)
          · rintro (rfl | rfl | rfl)
            · exact ⟨by simp, fun h => hg01.symm (h.trans hg_e)⟩
            · exact ⟨by simp, (hDisjGN e _).symm⟩
            · exact ⟨by simp, (hDisjGN e _).symm⟩
      · dsimp only [trisOf]
        rw [List.map_map]
        refine List.map_congr_left fun f _ => ?_
        rw [he_eq]
        ext x
        simp only [Function.comp_apply, zhTetFinset, pbtcTriFinset, g₀, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
        constructor
        · rintro ⟨hx | hx | hx | hx, hne⟩
          · exact absurd hx hne
          · exact ⟨f.1, by simp, hx.symm⟩
          · exact ⟨f.2.2, by simp, hx.symm⟩
          · exact ⟨f.2.1, by simp, hx.symm⟩
        · rintro ⟨u, hu, rfl⟩
          refine ⟨?_, (hDisjGN e₀ u).symm⟩
          rcases hu with rfl | rfl | rfl <;> simp

  
  have hSpokeFromWit : ∀ (D : List (Finset (Fin N_tot))) (q : Fin E),
      q ≠ e →
      (q < e → ∃ f ∈ D, c_e ∈ f ∧ inGuard q ∈ f) →
      (¬ (q < e) →
        let cq := c_chain q
        2 ≤ cq.length ∧
        cq.Nodup ∧
        (∀ h0 : 0 < cq.length, cq[0]'h0 = c_e) ∧
        (∀ hm : cq.length - 1 < cq.length, cq[cq.length - 1]'hm = inNpos (u_of (r_of q))) ∧
        (∃ f_top ∈ D, inNpos (u_of (r_of q)) ∈ f_top ∧ inGuard q ∈ f_top) ∧
        (∀ j : Fin (cq.length - 1),
          ∃ f_j ∈ D,
            cq[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)) ∈ f_j ∧
            cq[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt) ∈ f_j)) →
      V_sp q ⊆ surf2Verts N_tot D ∧
      E_sp q ⊆ surf2Edges N_tot D ∧
      a₁ q ∈ Finset.univ.filter (fun u =>
        ∃ s ∈ (D.filter (fun f => decide (c_e ∈ f))).map (fun f => f \ {c_e}), u ∈ s) ∧
      (∀ w ∈ V_sp q,
        anch q w ∈ Finset.univ.filter (fun u =>
          ∃ s ∈ (D.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w}), u ∈ s)) := by
    intro D q hqe hLt hGe
    by_cases hlt : q < e
    · obtain ⟨f, hf, hce_f, hgq_f⟩ := hLt hlt
      have hne_cg : c_e ≠ inGuard q := (hDisjGN q _).symm
      dsimp only [V_sp, E_sp, a₁, anch]
      simp only [hlt, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro w hw
        rw [Finset.mem_singleton.mp hw]
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨f, hf, hgq_f⟩
      · intro s hs
        rw [Finset.mem_singleton.mp hs]
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Finset.card_pair hne_cg, f, hf,
          by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption⟩
      · exact hMemLkVerts D c_e (inGuard q) f hf hce_f hgq_f hne_cg.symm
      · intro w hw
        rw [Finset.mem_singleton.mp hw]
        exact hMemLkVerts D (inGuard q) c_e f hf hgq_f hce_f hne_cg
    · obtain ⟨h2, hnd, h0, hm, ⟨f_top, hftop, huq_top, hgq_top⟩, hfj⟩ := hGe hlt
      let cq := c_chain q
      change 2 ≤ cq.length at h2
      change cq.Nodup at hnd
      have h0_lt : 0 < cq.length := by omega
      have h1_lt : 1 < cq.length := by omega
      have hcq_ne : cq ≠ [] := List.ne_nil_of_length_pos h0_lt
      have hcons : cq[0]'h0_lt :: cq.tail = cq := by
        rw [← List.head_eq_getElem hcq_ne]
        exact List.cons_head_tail hcq_ne
      have hnd_cons : cq.Nodup := hnd
      rw [← hcons, List.nodup_cons] at hnd_cons
      have hc0_not_tail : cq[0]'h0_lt ∉ cq.tail := hnd_cons.1
      have htail_mem : ∀ w ∈ cq.tail,
          ∃ j : Fin (cq.length - 1),
            w = cq[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt) ∧
            List.idxOf w cq - 1 = j.val := by
        intro w hwt
        have hwc : w ∈ cq := List.mem_of_mem_tail hwt
        have hidx_lt : List.idxOf w cq < cq.length := List.idxOf_lt_length_of_mem hwc
        have hget : cq[List.idxOf w cq]'hidx_lt = w := List.getElem_idxOf hidx_lt
        have hidx_ne0 : List.idxOf w cq ≠ 0 := by
          intro hz0
          have hw0 : cq[0]'h0_lt = w := by simpa [hz0] using hget
          exact hc0_not_tail (hw0 ▸ hwt)
        refine ⟨⟨List.idxOf w cq - 1, by omega⟩, ?_, rfl⟩
        dsimp only
        have hsucc : (List.idxOf w cq - 1) + 1 = List.idxOf w cq := by omega
        simpa [hsucc] using hget.symm
      dsimp only [V_sp, E_sp, a₁, anch]
      simp only [hlt, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro w hw
        simp only [Finset.mem_insert, List.mem_toFinset] at hw
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hw with rfl | hwt
        · exact ⟨f_top, hftop, hgq_top⟩
        · obtain ⟨j, rfl, _⟩ := htail_mem w hwt
          obtain ⟨f_j, hfj_mem, _, h2j⟩ := hfj j
          exact ⟨f_j, hfj_mem, h2j⟩
      · intro s hs
        simp only [Finset.mem_insert, List.mem_toFinset, List.mem_map, List.mem_finRange,
          true_and] at hs
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hs with rfl | ⟨j, rfl⟩
        · exact ⟨Finset.card_pair (hDisjGN q _).symm, f_top, hftop,
            by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption⟩
        · obtain ⟨f_j, hfj_mem, h1j, h2j⟩ := hfj j
          have hne_j : cq[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)) ≠
              cq[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt) := by
            rw [ne_eq, hnd.getElem_inj_iff]; omega
          exact ⟨Finset.card_pair hne_j, f_j, hfj_mem,
            by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption⟩
      · obtain ⟨f_0, hf0_mem, h0_in, h1_in⟩ := hfj ⟨0, by omega⟩
        dsimp only at h0_in h1_in
        rw [h0 h0_lt] at h0_in
        rw [List.getD_eq_getElem cq c_e h1_lt]
        have hne_01 : cq[1]'h1_lt ≠ c_e := by
          rw [← h0 h0_lt, ne_eq, hnd.getElem_inj_iff]; omega
        exact hMemLkVerts D c_e (cq[1]'h1_lt) f_0 hf0_mem h0_in h1_in hne_01
      · intro w hw
        simp only [Finset.mem_insert, List.mem_toFinset] at hw
        by_cases hwg : w = inGuard q
        · subst w
          simp only [↓reduceIte]
          exact hMemLkVerts D (inGuard q) (inNpos (u_of (r_of q))) f_top hftop
            hgq_top huq_top (hDisjGN q _).symm
        · simp only [hwg, ↓reduceIte]
          rcases hw with rfl | hwt
          · exact absurd rfl hwg
          · obtain ⟨j, hw_eq, hidx_eq⟩ := htail_mem w hwt
            obtain ⟨f_j, hfj_mem, h1j, h2j⟩ := hfj j
            have hj_lt : j.val < cq.length := Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)
            rw [hidx_eq, List.getD_eq_getElem cq c_e hj_lt]
            rw [hw_eq]
            have hne_j : cq[j.val]'hj_lt ≠ cq[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt) := by
              rw [ne_eq, hnd.getElem_inj_iff]; omega
            exact hMemLkVerts D _ _ f_j hfj_mem h2j h1j hne_j

  
  have hConjC : ∀ tp ∈ secTris, e ∈ triSet tp →
      PFGSFHalfLinkDisk N_tot (secD tp) ∧
      c_e ∈ surf2Verts N_tot (secD tp) ∧
      ∀ q ∈ triSet tp \ {e},
        V_sp q ⊆ surf2Verts N_tot (secD tp) ∧
        E_sp q ⊆ surf2Edges N_tot (secD tp) ∧
        a₁ q ∈ Finset.univ.filter (fun u =>
          ∃ s ∈ ((secD tp).filter (fun f => decide (c_e ∈ f))).map (fun f => f \ {c_e}),
            u ∈ s) ∧
        (∀ w ∈ V_sp q,
          anch q w ∈ Finset.univ.filter (fun u =>
            ∃ s ∈ ((secD tp).filter (fun f => decide (w ∈ f))).map (fun f => f \ {w}),
              u ∈ s)) := by
    intro tp htp he
    let e₀ := tp.1.1; let e₁ := tp.1.2.1; let e₂ := tp.1.2.2
    let g₀ := inGuard e₀; let g₁ := inGuard e₁; let g₂ := inGuard e₂
    obtain ⟨he01, he12⟩ := hOrd tp htp
    have he02 : e₀ < e₂ := lt_trans he01 he12
    have hg01 : g₀ ≠ g₁ := fun h => (ne_of_lt he01) (hInjG h)
    have hg02 : g₀ ≠ g₂ := fun h => (ne_of_lt he02) (hInjG h)
    have hg12 : g₁ ≠ g₂ := fun h => (ne_of_lt he12) (hInjG h)
    obtain ⟨hSlot2, hSlot1, hSlot0⟩ := hSlots tp htp
    obtain ⟨hDiskCoarse, hPerim⟩ := hCoarseTp tp htp
    have he_cases : e = e₀ ∨ e = e₁ ∨ e = e₂ := by
      simpa [triSet, e₀, e₁, e₂] using he
    rcases he_cases with he_eq | he_eq | he_eq
    · 
      let ev₁₂ := pfgsEdgeChain N_raw N_pos π_pos (r_of e₁) (r_of e₂)
      let ch₁₂ := ev₁₂.map inNpos
      obtain ⟨hev12_2, hev12_nd, hev12_0, hev12_m, hev12_edges, _, _⟩ :=
        hPerim e₁ (by simp [triSet, e₁]) e₂ (by simp [triSet, e₂]) (ne_of_lt he12)
      have hch12_2 : 2 ≤ ch₁₂.length := by simp [ch₁₂]; omega
      have hm12 : ch₁₂.length - 1 < ch₁₂.length := by omega
      have hch12_nd : ch₁₂.Nodup := hev12_nd.map hInjN
      let S_sub := (trisOf tp).map (Finset.image inNpos)
      obtain ⟨hVS_sub, hES_sub, hDiskS_sub⟩ := hPartA inNpos (trisOf tp) hInjN
      have hDiskS : PFGSFHalfLinkDisk N_tot S_sub := hDiskS_sub hDiskCoarse
      have hg1_notS : g₁ ∉ surf2Verts N_tot S_sub := by
        rw [hVS_sub]
        rintro hmem
        rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
        exact hDisjGN e₁ x hx.symm
      have hg2_notS : g₂ ∉ surf2Verts N_tot S_sub := by
        rw [hVS_sub]
        rintro hmem
        rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
        exact hDisjGN e₂ x hx.symm
      have hChain12_S : ∀ k : Fin (ch₁₂.length - 1),
          ({ch₁₂[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
            ch₁₂[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)} : Finset (Fin N_tot)) ∈
            surf2Edges N_tot S_sub := by
        intro k
        have hk_ev : k.val + 1 < ev₁₂.length := by
          have := k.isLt; simp [ch₁₂] at this; omega
        have he_pos := hev12_edges k.val hk_ev
        rw [hES_sub]
        refine Finset.mem_image.mpr ⟨_, he_pos, ?_⟩
        ext z
        simp [ch₁₂, ev₁₂]
      have hsec_eq := hSlot0 he_eq hm12
      obtain ⟨hV_FS, _, hDisk_FS⟩ :=
        hPartD S_sub g₁ g₂ ch₁₂ hm12 hDiskS hch12_2 hch12_nd hg12 hg1_notS hg2_notS hChain12_S
      rw [hsec_eq]
      
      obtain ⟨hev01_2, _, hev01_0, _, hev01_edges, _, _⟩ :=
        hPerim e₀ (by simp [triSet, e₀]) e₁ (by simp [triSet, e₁]) (ne_of_lt he01)
      have hce_in : c_e ∈ surf2Verts N_tot S_sub := by
        have he0 := hev01_edges 0 (by omega)
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he0
        rcases he0 with ⟨_, f₀, hf₀, hsub⟩
        rw [hVS_sub]
        refine Finset.mem_image.mpr ⟨u_of (r_of e), ?_, rfl⟩
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨f₀, hf₀, hsub ?_⟩
        rw [he_eq, ← hev01_0 (by omega)]
        simp
      refine ⟨hDisk_FS, by rw [hV_FS]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hce_in), ?_⟩
      intro q hq
      have hq_mem : q ∈ triSet tp ∧ q ≠ e := by
        simpa [Finset.mem_sdiff, Finset.mem_singleton] using hq
      have hq_cases : q = e₁ ∨ q = e₂ := by
        have h1 : q = e₀ ∨ q = e₁ ∨ q = e₂ := by simpa [triSet, e₀, e₁, e₂] using hq_mem.1
        rcases h1 with rfl | h1 | h1
        · exact absurd he_eq.symm hq_mem.2
        · exact Or.inl h1
        · exact Or.inr h1
      have hnlt_q : ¬ (q < e) := by
        rw [he_eq]
        rcases hq_cases with rfl | rfl
        · exact not_lt_of_gt he01
        · exact not_lt_of_gt he02
      refine hSpokeFromWit _ q hq_mem.2 (fun hlt => absurd hlt hnlt_q) fun _ => ?_
      obtain ⟨hevq_2, hevq_nd, hevq_0, hevq_m, hevq_edges, _, _⟩ :=
        hPerim e (by rw [he_eq]; simp [triSet, e₀]) q hq_mem.1 hq_mem.2.symm
      let cq := c_chain q
      have hcq_2 : 2 ≤ cq.length := by simp [cq, c_chain]; omega
      have hcq_nd : cq.Nodup := hevq_nd.map hInjN
      have hcq_0 : ∀ h0 : 0 < cq.length, cq[0]'h0 = c_e := by
        intro h0
        dsimp only [cq, c_chain, c_e]
        rw [List.getElem_map, hevq_0 (by simp [cq, c_chain] at h0; exact h0)]
      have hcq_m : ∀ hm_q : cq.length - 1 < cq.length, cq[cq.length - 1]'hm_q = inNpos (u_of (r_of q)) := by
        intro hm_q
        have hm_ev : (pfgsEdgeChain N_raw N_pos π_pos (r_of e) (r_of q)).length - 1 <
            (pfgsEdgeChain N_raw N_pos π_pos (r_of e) (r_of q)).length := by
          simp [cq, c_chain] at hm_q; omega
        dsimp only [cq, c_chain]
        rw [List.getElem_map]
        have hlen_sub : ((pfgsEdgeChain N_raw N_pos π_pos (r_of e) (r_of q)).map inNpos).length - 1 =
            (pfgsEdgeChain N_raw N_pos π_pos (r_of e) (r_of q)).length - 1 := by simp
        simp only [hlen_sub]
        exact congrArg inNpos (hevq_m hm_ev)
      refine ⟨hcq_2, hcq_nd, hcq_0, hcq_m, ?_, ?_⟩
      · 
        rcases hq_cases with hq_eq | hq_eq
        · rw [hq_eq]
          let k₀ : Fin (ch₁₂.length - 1) := ⟨0, by omega⟩
          let f_top : Finset (Fin N_tot) :=
            {g₁, ch₁₂[k₀.val + 1]'(Nat.add_lt_of_lt_sub k₀.isLt),
              ch₁₂[k₀.val]'(Nat.lt_of_lt_of_le k₀.isLt (Nat.sub_le _ _))}
          have hch0 : ch₁₂[0]'(Nat.lt_of_lt_of_le k₀.isLt (Nat.sub_le _ _)) = inNpos (u_of (r_of e₁)) := by
            dsimp only [ch₁₂]
            rw [List.getElem_map, hev12_0 (by omega)]
          refine ⟨f_top, List.mem_append_left _ (List.mem_append_right _
            (List.mem_map.mpr ⟨k₀, List.mem_finRange k₀, rfl⟩)), ?_, by simp [f_top, g₁]⟩
          dsimp only [f_top, k₀]
          rw [hch0]
          simp
        · rw [hq_eq]
          let f_top : Finset (Fin N_tot) := {g₁, g₂, ch₁₂[ch₁₂.length - 1]'hm12}
          have hchm : ch₁₂[ch₁₂.length - 1]'hm12 = inNpos (u_of (r_of e₂)) := by
            change 2 ≤ ev₁₂.length at hev12_2
            change ∀ hm_ev : ev₁₂.length - 1 < ev₁₂.length, ev₁₂[ev₁₂.length - 1]'hm_ev = u_of (r_of e₂) at hev12_m
            have hm_ev : ev₁₂.length - 1 < ev₁₂.length := by omega
            dsimp only [ch₁₂]
            simp only [List.length_map, List.getElem_map]
            exact congrArg inNpos (hev12_m hm_ev)
          refine ⟨f_top, List.mem_append_left _ (List.mem_append_left _
            (List.mem_singleton.mpr (by rfl))), ?_, by simp [f_top, g₂]⟩
          simp [f_top, hchm]
      · 
        intro j
        have hj_ev : j.val + 1 < (pfgsEdgeChain N_raw N_pos π_pos (r_of e) (r_of q)).length := by
          have := j.isLt; simp [c_chain] at this; omega
        have he_j := hevq_edges j.val hj_ev
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he_j
        rcases he_j with ⟨_, f₀, hf₀, hsub⟩
        refine ⟨f₀.image inNpos, List.mem_append_right _ (List.mem_map_of_mem hf₀), ?_, ?_⟩
        · dsimp only [cq, c_chain]
          rw [List.getElem_map]
          exact Finset.mem_image_of_mem _ (hsub (by simp))
        · dsimp only [cq, c_chain]
          rw [List.getElem_map]
          exact Finset.mem_image_of_mem _ (hsub (by simp))
    · 
      obtain ⟨hev12_2, hev12_nd, hev12_0, hev12_m, _, _, _⟩ :=
        hPerim e (by rw [he_eq]; simp [triSet, e₁]) e₂ (by simp [triSet, e₂])
          (by rw [he_eq]; exact ne_of_lt he12)
      let cq₂ := c_chain e₂
      have hcq2_2 : 2 ≤ cq₂.length := by simp [cq₂, c_chain]; omega
      have hm2 : cq₂.length - 1 < cq₂.length := by omega
      have hcq2_nd : cq₂.Nodup := hev12_nd.map hInjN
      have hg0_not_cq2 : g₀ ∉ cq₂ := by
        rintro hmem
        rcases List.mem_map.mp hmem with ⟨x, _, hx⟩
        exact hDisjGN e₀ x hx.symm
      have hg2_not_cq2 : g₂ ∉ cq₂ := by
        rintro hmem
        rcases List.mem_map.mp hmem with ⟨x, _, hx⟩
        exact hDisjGN e₂ x hx.symm
      have hcq2_0 : ∀ h0 : 0 < cq₂.length, cq₂[0]'h0 = c_e := by
        intro h0
        dsimp only [cq₂, c_chain, c_e]
        rw [List.getElem_map, hev12_0 (by simp [cq₂, c_chain] at h0; exact h0)]
      have hcq2_m : cq₂[cq₂.length - 1]'hm2 = inNpos (u_of (r_of e₂)) := by
        have hm_ev : (pfgsEdgeChain N_raw N_pos π_pos (r_of e) (r_of e₂)).length - 1 <
            (pfgsEdgeChain N_raw N_pos π_pos (r_of e) (r_of e₂)).length := by
          simp [cq₂, c_chain] at hm2; omega
        dsimp only [cq₂, c_chain]
        rw [List.getElem_map]
        have hidx : ((pfgsEdgeChain N_raw N_pos π_pos (r_of e) (r_of e₂)).map inNpos).length - 1 =
            (pfgsEdgeChain N_raw N_pos π_pos (r_of e) (r_of e₂)).length - 1 := by simp
        simp only [hidx]
        exact congrArg inNpos (hev12_m hm_ev)
      have hsec_eq := hSlot1 he_eq hm2
      obtain ⟨_, hVF, _, hDiskF⟩ := hPartC g₀ g₂ cq₂ hm2 hcq2_2 hcq2_nd hg02 hg0_not_cq2 hg2_not_cq2
      rw [hsec_eq]
      have hce_VF : c_e ∈ insert g₀ (insert g₂ cq₂.toFinset) := by
        refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr ?_))
        rw [← hcq2_0 (by omega)]
        exact List.getElem_mem _
      refine ⟨hDiskF, by rwa [hVF], ?_⟩
      intro q hq
      have hq_mem : q ∈ triSet tp ∧ q ≠ e := by
        simpa [Finset.mem_sdiff, Finset.mem_singleton] using hq
      have hq_cases : q = e₀ ∨ q = e₂ := by
        have h1 : q = e₀ ∨ q = e₁ ∨ q = e₂ := by simpa [triSet, e₀, e₁, e₂] using hq_mem.1
        rcases h1 with h1 | rfl | h1
        · exact Or.inl h1
        · exact absurd he_eq.symm hq_mem.2
        · exact Or.inr h1
      rcases hq_cases with hq_eq | hq_eq
      · 
        have hlt_q : q < e := by rw [hq_eq, he_eq]; exact he01
        refine hSpokeFromWit _ q hq_mem.2 (fun _ => ?_) (fun hnlt => absurd hlt_q hnlt)
        let k₀ : Fin (cq₂.length - 1) := ⟨0, by omega⟩
        let f_0 : Finset (Fin N_tot) :=
          {g₀, cq₂[k₀.val + 1]'(Nat.add_lt_of_lt_sub k₀.isLt),
            cq₂[k₀.val]'(Nat.lt_of_lt_of_le k₀.isLt (Nat.sub_le _ _))}
        refine ⟨f_0, List.mem_append_right _ (List.mem_map.mpr ⟨k₀, List.mem_finRange k₀, rfl⟩),
          ?_, by rw [hq_eq]; simp [f_0, g₀]⟩
        dsimp only [f_0, k₀]
        rw [hcq2_0 (by omega)]
        simp
      · 
        have hnlt_q : ¬ (q < e) := by rw [hq_eq, he_eq]; exact not_lt_of_gt he12
        refine hSpokeFromWit _ q hq_mem.2 (fun hlt => absurd hlt hnlt_q) fun _ => ?_
        subst q
        refine ⟨hcq2_2, hcq2_nd, hcq2_0, fun _ => hcq2_m, ?_, ?_⟩
        · refine ⟨{g₀, g₂, cq₂[cq₂.length - 1]'hm2},
            List.mem_append_left _ (List.mem_singleton.mpr (by rfl)),
            by simp [hcq2_m], by simp [g₂]⟩
        · intro j
          exact ⟨{g₀, cq₂[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt),
            cq₂[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _))},
            List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩),
            by simp [cq₂], by simp [cq₂]⟩
    · 
      have hsec_eq := hSlot2 he_eq
      rw [hsec_eq]
      have hDisk1 : PFGSFHalfLinkDisk N_tot [{g₀, g₁, c_e}] :=
        hPartB g₀ g₁ c_e hg01 (hDisjGN e₀ _) (hDisjGN e₁ _)
      have hce_V : c_e ∈ surf2Verts N_tot [{g₀, g₁, c_e}] := by
        simp [surf2Verts]
      refine ⟨hDisk1, hce_V, ?_⟩
      intro q hq
      have hq_mem : q ∈ triSet tp ∧ q ≠ e := by
        simpa [Finset.mem_sdiff, Finset.mem_singleton] using hq
      have hq_cases : q = e₀ ∨ q = e₁ := by
        have h1 : q = e₀ ∨ q = e₁ ∨ q = e₂ := by simpa [triSet, e₀, e₁, e₂] using hq_mem.1
        rcases h1 with h1 | h1 | rfl
        · exact Or.inl h1
        · exact Or.inr h1
        · exact absurd he_eq.symm hq_mem.2
      have hlt_q : q < e := by
        rw [he_eq]
        rcases hq_cases with rfl | rfl
        · exact he02
        · exact he12
      refine hSpokeFromWit _ q hq_mem.2 (fun _ => ?_) (fun hnlt => absurd hlt_q hnlt)
      refine ⟨{g₀, g₁, c_e}, List.mem_singleton.mpr rfl, by simp, ?_⟩
      rcases hq_cases with rfl | rfl <;> simp [g₀, g₁]

  
  have hLkVertTp : ∀ q ∈ lkVerts, ∃ tp ∈ secTris, e ∈ triSet tp ∧ q ∈ triSet tp \ {e} := by
    intro q hq
    simp only [lkVerts, lkEdges, trisE, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_map, List.mem_filter, decide_eq_true_eq] at hq
    rcases hq with ⟨_, ⟨_, ⟨⟨tp, htp, rfl⟩, he⟩, rfl⟩, hqs⟩
    exact ⟨tp, htp, he, hqs⟩

  
  have hConjD : ∀ q ∈ lkVerts,
      c_e ∉ V_sp q ∧
      (V_sp q).card = (E_sp q).card ∧
      (∀ s ∈ E_sp q, s ⊆ insert c_e (V_sp q)) := by
    intro q hq
    obtain ⟨tp, htp, he_tp, hq_sdiff⟩ := hLkVertTp q hq
    have hq_tp : q ∈ triSet tp := (Finset.mem_sdiff.mp hq_sdiff).1
    have hqe : q ≠ e := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hq_sdiff).2
    by_cases hlt : q < e
    · dsimp only [V_sp, E_sp]
      simp only [hlt, ↓reduceIte, Finset.mem_singleton, Finset.card_singleton]
      refine ⟨(hDisjGN q _).symm, trivial, ?_⟩
      rintro s rfl z hz
      exact hz
    · obtain ⟨_, hPerim⟩ := hCoarseTp tp htp
      obtain ⟨hev_2, hev_nd, hev_0, hev_m, _, _, _⟩ := hPerim e he_tp q hq_tp hqe.symm
      let cq := c_chain q
      have hcq_2 : 2 ≤ cq.length := by simp [cq, c_chain]; omega
      have h0_lt : 0 < cq.length := by omega
      have hm_lt : cq.length - 1 < cq.length := by omega
      have hcq_nd : cq.Nodup := hev_nd.map hInjN
      have hcq_ne : cq ≠ [] := List.ne_nil_of_length_pos h0_lt
      have hcq_0 : cq[0]'h0_lt = c_e := by
        dsimp only [cq, c_chain, c_e]
        rw [List.getElem_map, hev_0 (by simp [cq, c_chain] at h0_lt; exact h0_lt)]
      have hcq_m : cq[cq.length - 1]'hm_lt = inNpos (u_of (r_of q)) := by
        have hm_ev : (pfgsEdgeChain N_raw N_pos π_pos (r_of e) (r_of q)).length - 1 <
            (pfgsEdgeChain N_raw N_pos π_pos (r_of e) (r_of q)).length := by
          simp [cq, c_chain] at hm_lt; omega
        dsimp only [cq, c_chain]
        rw [List.getElem_map]
        have hidx : ((pfgsEdgeChain N_raw N_pos π_pos (r_of e) (r_of q)).map inNpos).length - 1 =
            (pfgsEdgeChain N_raw N_pos π_pos (r_of e) (r_of q)).length - 1 := by simp
        simp only [hidx]
        exact congrArg inNpos (hev_m hm_ev)
      have hcons : c_e :: cq.tail = cq := by
        rw [← hcq_0, ← List.head_eq_getElem hcq_ne]
        exact List.cons_head_tail hcq_ne
      have hnd_cons := hcq_nd
      rw [← hcons, List.nodup_cons] at hnd_cons
      rcases hnd_cons with ⟨hce_not_tail, htail_nd⟩
      have hgq_not_tail : inGuard q ∉ cq.tail.toFinset := by
        rw [List.mem_toFinset]
        intro hmem
        have hc_mem := List.mem_of_mem_tail hmem
        rcases List.mem_map.mp hc_mem with ⟨x, _, hx⟩
        exact hDisjGN q x hx.symm
      dsimp only [V_sp, E_sp]
      simp only [hlt, ↓reduceIte]
      have hce_not_V : c_e ∉ insert (inGuard q) cq.tail.toFinset := by
        simp only [Finset.mem_insert, List.mem_toFinset]
        rintro (heq | hmem)
        · exact hDisjGN q _ heq.symm
        · exact hce_not_tail hmem
      have hCardV : (insert (inGuard q) cq.tail.toFinset).card = cq.length := by
        rw [Finset.card_insert_of_notMem hgq_not_tail, List.toFinset_card_of_nodup htail_nd,
          List.length_tail]
        omega
      let L_cq := (List.finRange (cq.length - 1)).map (fun j =>
        ({cq[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)),
          cq[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)} : Finset (Fin N_tot)))
      have htop_not_L : ({inNpos (u_of (r_of q)), inGuard q} : Finset (Fin N_tot)) ∉ L_cq.toFinset := by
        rw [List.mem_toFinset]
        dsimp only [L_cq]
        rw [List.mem_map]
        rintro ⟨j, _, heq⟩
        have hg_mem : inGuard q ∈ ({cq[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)),
            cq[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)} : Finset (Fin N_tot)) := by
          rw [heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg_mem
        rcases hg_mem with hg_eq | hg_eq
        · rcases List.mem_map.mp (hg_eq ▸ List.getElem_mem _ : inGuard q ∈ cq) with ⟨x, _, hx⟩
          exact hDisjGN q x hx.symm
        · rcases List.mem_map.mp (hg_eq ▸ List.getElem_mem _ : inGuard q ∈ cq) with ⟨x, _, hx⟩
          exact hDisjGN q x hx.symm
      have hCardE : (insert ({inNpos (u_of (r_of q)), inGuard q} : Finset (Fin N_tot))
          L_cq.toFinset).card = cq.length := by
        rw [Finset.card_insert_of_notMem htop_not_L,
          List.toFinset_card_of_nodup (hChainPairsNodup cq hcq_nd),
          List.length_map, List.length_finRange]
        omega
      have hins_eq : insert c_e (insert (inGuard q) cq.tail.toFinset) =
          insert (inGuard q) cq.toFinset := by
        ext z
        simp only [Finset.mem_insert, List.mem_toFinset]
        rw [← hcons, List.mem_cons]
        tauto
      refine ⟨hce_not_V, hCardV.trans hCardE.symm, ?_⟩
      intro s hs
      rw [hins_eq]
      simp only [Finset.mem_insert, List.mem_toFinset, List.mem_map, List.mem_finRange,
        true_and] at hs
      rcases hs with rfl | ⟨j, rfl⟩
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset] at hz ⊢
        rcases hz with rfl | rfl
        · exact Or.inr (hcq_m ▸ List.getElem_mem hm_lt)
        · exact Or.inl rfl
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset] at hz ⊢
        rcases hz with rfl | rfl
        · exact Or.inr (List.getElem_mem _)
        · exact Or.inr (List.getElem_mem _)

  
  have hConjE : ∀ q₁ ∈ lkVerts, ∀ q₂ ∈ lkVerts, q₁ ≠ q₂ → Disjoint (V_sp q₁) (V_sp q₂) := by
    intro q₁ hq₁ q₂ hq₂ hq12
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    obtain ⟨tp₁, htp₁, he₁, hq₁_sdiff⟩ := hLkVertTp q₁ hq₁
    have hq₁_tp : q₁ ∈ triSet tp₁ := (Finset.mem_sdiff.mp hq₁_sdiff).1
    have hq₁e : q₁ ≠ e := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hq₁_sdiff).2
    have hw_not_g₁ : w ≠ inGuard q₁ := by
      rintro rfl
      dsimp only [V_sp] at hw₂
      split_ifs at hw₂ with hlt₂
      · exact hq12 (hInjG (Finset.mem_singleton.mp hw₂))
      · simp only [Finset.mem_insert, List.mem_toFinset] at hw₂
        rcases hw₂ with h12 | htail
        · exact hq12 (hInjG h12)
        · rcases List.mem_map.mp (List.mem_of_mem_tail htail) with ⟨x, _, hx⟩
          exact hDisjGN q₁ x hx.symm
    have hw_not_g₂ : w ≠ inGuard q₂ := by
      rintro rfl
      dsimp only [V_sp] at hw₁
      split_ifs at hw₁ with hlt₁
      · exact hq12 (hInjG (Finset.mem_singleton.mp hw₁)).symm
      · simp only [Finset.mem_insert, List.mem_toFinset] at hw₁
        rcases hw₁ with h21 | htail
        · exact hq12 (hInjG h21).symm
        · rcases List.mem_map.mp (List.mem_of_mem_tail htail) with ⟨x, _, hx⟩
          exact hDisjGN q₂ x hx.symm
    have hnlt₁ : ¬ (q₁ < e) := by
      intro hlt₁
      dsimp only [V_sp] at hw₁
      rw [if_pos hlt₁] at hw₁
      exact hw_not_g₁ (Finset.mem_singleton.mp hw₁)
    have hnlt₂ : ¬ (q₂ < e) := by
      intro hlt₂
      dsimp only [V_sp] at hw₂
      rw [if_pos hlt₂] at hw₂
      exact hw_not_g₂ (Finset.mem_singleton.mp hw₂)
    dsimp only [V_sp] at hw₁ hw₂
    simp only [hnlt₁, hnlt₂, ↓reduceIte, Finset.mem_insert, List.mem_toFinset,
      hw_not_g₁, hw_not_g₂, false_or] at hw₁ hw₂
    have htail_map : ∀ l : List (Fin N_pos.n), (l.map inNpos).tail = l.tail.map inNpos := by
      intro l; cases l <;> rfl
    dsimp only [c_chain] at hw₁ hw₂
    rw [htail_map] at hw₁ hw₂
    rcases List.mem_map.mp hw₁ with ⟨x, hx₁_tail, rfl⟩
    rcases List.mem_map.mp hw₂ with ⟨x₂, hx₂_tail, hx_eq⟩
    have hx₂_eq : x₂ = x := hInjN hx_eq
    subst x₂
    have hsim₁ := hMemEdgeChainSimp (List.mem_of_mem_tail hx₁_tail)
    have hsim₂ := hMemEdgeChainSimp (List.mem_of_mem_tail hx₂_tail)
    have hinter : ({r_of e, r_of q₁} : Finset (Fin N_raw.n)) ∩ {r_of e, r_of q₂} = {r_of e} := by
      ext r
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hr2⟩
        · rfl
        · rcases hr2 with heq | heq
          · exact heq
          · exact absurd (hInj_r heq) hq12
      · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
    have hsim_e := hSimpInter hsim₁ hsim₂
    rw [hinter] at hsim_e
    have hx_ue : x = u_of (r_of e) := hu_uniq (r_of e) x (hSimpSingle (r_of e) hsim_e)
    obtain ⟨_, hPerim₁⟩ := hCoarseTp tp₁ htp₁
    obtain ⟨hev₁_2, hev₁_nd, hev₁_0, _, _, _, _⟩ := hPerim₁ e he₁ q₁ hq₁_tp hq₁e.symm
    let ev₁ := pfgsEdgeChain N_raw N_pos π_pos (r_of e) (r_of q₁)
    change 2 ≤ ev₁.length at hev₁_2
    change ev₁.Nodup at hev₁_nd
    change ∀ h0 : 0 < ev₁.length, ev₁[0]'h0 = u_of (r_of e) at hev₁_0
    have h0_lt : 0 < ev₁.length := by omega
    have hev₁_ne : ev₁ ≠ [] := List.ne_nil_of_length_pos h0_lt
    have hcons : ev₁[0]'h0_lt :: ev₁.tail = ev₁ := by
      rw [← List.head_eq_getElem hev₁_ne]
      exact List.cons_head_tail hev₁_ne
    have hnd_cons : ev₁.Nodup := hev₁_nd
    rw [← hcons, List.nodup_cons] at hnd_cons
    rw [hev₁_0 h0_lt] at hnd_cons
    exact hnd_cons.1 (hx_ue ▸ hx₁_tail)

  
  let A_E : ((Fin E × Fin E × Fin E) × Bool) → Finset (Fin E) :=
    fun tp => (triSet tp).filter (fun a => e ≤ a)

  have hActVert : ∀ tp ∈ secTris, e ∈ triSet tp → ∀ v ∈ surf2Verts N_tot (secD tp),
      (∃ a ∈ triSet tp \ {e}, v = inGuard a) ∨
      (∃ x : Fin N_pos.n,
        v = inNpos x ∧
        π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n ((A_E tp).image r_of) ∧
        (e = tp.1.2.1 → x ∈ pfgsEdgeChain N_raw N_pos π_pos (r_of tp.1.2.1) (r_of tp.1.2.2)) ∧
        (e = tp.1.1 → x ∈ surf2Verts N_pos.n (trisOf tp))) := by
    intro tp htp he v hv
    let e₀ := tp.1.1; let e₁ := tp.1.2.1; let e₂ := tp.1.2.2
    let g₀ := inGuard e₀; let g₁ := inGuard e₁; let g₂ := inGuard e₂
    obtain ⟨he01, he12⟩ := hOrd tp htp
    have he02 : e₀ < e₂ := lt_trans he01 he12
    have hg01 : g₀ ≠ g₁ := fun h => (ne_of_lt he01) (hInjG h)
    have hg02 : g₀ ≠ g₂ := fun h => (ne_of_lt he02) (hInjG h)
    have hg12 : g₁ ≠ g₂ := fun h => (ne_of_lt he12) (hInjG h)
    obtain ⟨hSlot2, hSlot1, hSlot0⟩ := hSlots tp htp
    obtain ⟨hDiskCoarse, hPerim⟩ := hCoarseTp tp htp
    have he_cases : e = e₀ ∨ e = e₁ ∨ e = e₂ := by simpa [triSet, e₀, e₁, e₂] using he
    rcases he_cases with he_eq | he_eq | he_eq
    · 
      let ev₁₂ := pfgsEdgeChain N_raw N_pos π_pos (r_of e₁) (r_of e₂)
      let ch₁₂ := ev₁₂.map inNpos
      obtain ⟨hev12_2, hev12_nd, _, _, hev12_edges, _, _⟩ :=
        hPerim e₁ (by simp [triSet, e₁]) e₂ (by simp [triSet, e₂]) (ne_of_lt he12)
      have hch12_2 : 2 ≤ ch₁₂.length := by simp [ch₁₂]; omega
      have hm12 : ch₁₂.length - 1 < ch₁₂.length := by omega
      have hch12_nd : ch₁₂.Nodup := hev12_nd.map hInjN
      let S_sub := (trisOf tp).map (Finset.image inNpos)
      obtain ⟨hVS_sub, hES_sub, hDiskS_sub⟩ := hPartA inNpos (trisOf tp) hInjN
      have hg1_notS : g₁ ∉ surf2Verts N_tot S_sub := by
        rw [hVS_sub]; rintro h; rcases Finset.mem_image.mp h with ⟨x, _, hx⟩; exact hDisjGN e₁ x hx.symm
      have hg2_notS : g₂ ∉ surf2Verts N_tot S_sub := by
        rw [hVS_sub]; rintro h; rcases Finset.mem_image.mp h with ⟨x, _, hx⟩; exact hDisjGN e₂ x hx.symm
      have hChain12_S : ∀ k : Fin (ch₁₂.length - 1),
          ({ch₁₂[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
            ch₁₂[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)} : Finset (Fin N_tot)) ∈
            surf2Edges N_tot S_sub := by
        intro k
        have hk_ev : k.val + 1 < ev₁₂.length := by have := k.isLt; simp [ch₁₂] at this; omega
        rw [hES_sub]
        refine Finset.mem_image.mpr ⟨_, hev12_edges k.val hk_ev, ?_⟩
        ext z; simp [ch₁₂, ev₁₂]
      obtain ⟨hV_FS, _, _⟩ :=
        hPartD S_sub g₁ g₂ ch₁₂ hm12 (hDiskS_sub hDiskCoarse) hch12_2 hch12_nd hg12 hg1_notS hg2_notS hChain12_S
      rw [hSlot0 he_eq hm12, hV_FS, hVS_sub] at hv
      simp only [Finset.mem_insert, Finset.mem_image] at hv
      rcases hv with rfl | rfl | ⟨x, hxV, rfl⟩
      · left
        exact ⟨e₁, Finset.mem_sdiff.mpr ⟨by simp [triSet, e₁],
          Finset.notMem_singleton.mpr (by rw [he_eq]; exact (ne_of_lt he01).symm)⟩, rfl⟩
      · left
        exact ⟨e₂, Finset.mem_sdiff.mpr ⟨by simp [triSet, e₂],
          Finset.notMem_singleton.mpr (by rw [he_eq]; exact (ne_of_lt he02).symm)⟩, rfl⟩
      · right
        have hAE_eq : (A_E tp).image r_of = {r_of e₀, r_of e₁, r_of e₂} := by
          ext r
          simp only [A_E, triSet, Finset.mem_image, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨a, ⟨rfl | rfl | rfl, _⟩, rfl⟩ <;> simp [e₀, e₁, e₂]
          · rintro (rfl | rfl | rfl)
            · exact ⟨e₀, ⟨by simp [e₀], by rw [he_eq]⟩, rfl⟩
            · exact ⟨e₁, ⟨by simp [e₁], by rw [he_eq]; exact le_of_lt he01⟩, rfl⟩
            · exact ⟨e₂, ⟨by simp [e₂], by rw [he_eq]; exact le_of_lt he02⟩, rfl⟩
        have hx_simp : π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r_of e₀, r_of e₁, r_of e₂} := by
          have hxV' := hxV
          simp only [surf2Verts, trisOf, Finset.mem_filter, Finset.mem_univ, true_and,
            List.mem_map] at hxV'
          rcases hxV' with ⟨_, ⟨f, hf_sub, rfl⟩, hxf⟩
          dsimp only [subTrisOf] at hf_sub
          rw [List.mem_filter] at hf_sub
          have h3 := @of_decide_eq_true _ (Classical.propDecidable _) hf_sub.2
          simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hxf
          rcases hxf with rfl | rfl | rfl
          · exact h3.1
          · exact h3.2.1
          · exact h3.2.2
        refine ⟨x, rfl, by rwa [hAE_eq], ?_, fun _ => hxV⟩
        intro hbad; exfalso; rw [he_eq] at hbad; exact (ne_of_lt he01) hbad
    · 
      obtain ⟨hev12_2, hev12_nd, _, _, _, _, _⟩ :=
        hPerim e (by rw [he_eq]; simp [triSet, e₁]) e₂ (by simp [triSet, e₂])
          (by rw [he_eq]; exact ne_of_lt he12)
      let cq₂ := c_chain e₂
      have hcq2_2 : 2 ≤ cq₂.length := by simp [cq₂, c_chain]; omega
      have hm2 : cq₂.length - 1 < cq₂.length := by omega
      have hcq2_nd : cq₂.Nodup := hev12_nd.map hInjN
      have hg0_not_cq2 : g₀ ∉ cq₂ := by
        rintro h; rcases List.mem_map.mp h with ⟨x, _, hx⟩; exact hDisjGN e₀ x hx.symm
      have hg2_not_cq2 : g₂ ∉ cq₂ := by
        rintro h; rcases List.mem_map.mp h with ⟨x, _, hx⟩; exact hDisjGN e₂ x hx.symm
      obtain ⟨_, hVF, _, _⟩ := hPartC g₀ g₂ cq₂ hm2 hcq2_2 hcq2_nd hg02 hg0_not_cq2 hg2_not_cq2
      rw [hSlot1 he_eq hm2, hVF] at hv
      simp only [Finset.mem_insert, List.mem_toFinset] at hv
      rcases hv with rfl | rfl | hvc
      · left
        exact ⟨e₀, Finset.mem_sdiff.mpr ⟨by simp [triSet, e₀],
          Finset.notMem_singleton.mpr (by rw [he_eq]; exact ne_of_lt he01)⟩, rfl⟩
      · left
        exact ⟨e₂, Finset.mem_sdiff.mpr ⟨by simp [triSet, e₂],
          Finset.notMem_singleton.mpr (by rw [he_eq]; exact (ne_of_lt he12).symm)⟩, rfl⟩
      · right
        dsimp only [cq₂, c_chain] at hvc
        rcases List.mem_map.mp hvc with ⟨x, hx_ev, rfl⟩
        have hAE_eq : (A_E tp).image r_of = {r_of e, r_of e₂} := by
          ext r
          simp only [A_E, triSet, Finset.mem_image, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨a, ⟨rfl | rfl | rfl, hle⟩, rfl⟩
            · exfalso; rw [he_eq] at hle; exact not_lt_of_ge hle he01
            · rw [he_eq]; simp [e₁]
            · simp [e₂]
          · rintro (rfl | rfl)
            · exact ⟨e, ⟨by rw [he_eq]; simp [e₁], le_rfl⟩, rfl⟩
            · exact ⟨e₂, ⟨by simp [e₂], by rw [he_eq]; exact le_of_lt he12⟩, rfl⟩
        refine ⟨x, rfl, by rw [hAE_eq]; exact hMemEdgeChainSimp hx_ev,
          fun _ => by simpa [he_eq, e₁, e₂] using hx_ev, ?_⟩
        intro hbad; exfalso; rw [he_eq] at hbad; exact (ne_of_lt he01).symm hbad
    · 
      rw [hSlot2 he_eq] at hv
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_singleton,
        exists_eq_left, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · left
        exact ⟨e₀, Finset.mem_sdiff.mpr ⟨by simp [triSet, e₀],
          Finset.notMem_singleton.mpr (by rw [he_eq]; exact ne_of_lt he02)⟩, rfl⟩
      · left
        exact ⟨e₁, Finset.mem_sdiff.mpr ⟨by simp [triSet, e₁],
          Finset.notMem_singleton.mpr (by rw [he_eq]; exact ne_of_lt he12)⟩, rfl⟩
      · right
        have hAE_eq : (A_E tp).image r_of = {r_of e} := by
          ext r
          simp only [A_E, triSet, Finset.mem_image, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨a, ⟨rfl | rfl | rfl, hle⟩, rfl⟩
            · exfalso; rw [he_eq] at hle; exact not_lt_of_ge hle he02
            · exfalso; rw [he_eq] at hle; exact not_lt_of_ge hle he12
            · rw [he_eq]
          · rintro rfl
            exact ⟨e, ⟨by rw [he_eq]; simp [e₂], le_rfl⟩, rfl⟩
        refine ⟨u_of (r_of e), rfl, ?_, ?_, ?_⟩
        · rw [hAE_eq, hu_eq (r_of e)]
          exact hSingleMemSimp (Finset.mem_singleton_self _)
        · intro hbad; exfalso; rw [he_eq] at hbad; exact (ne_of_lt he12).symm hbad
        · intro hbad; exfalso; rw [he_eq] at hbad; exact (ne_of_lt he02).symm hbad

  have hConjF : ∀ tp₁ ∈ secTris, ∀ tp₂ ∈ secTris, tp₁ ≠ tp₂ →
      e ∈ triSet tp₁ → e ∈ triSet tp₂ →
      surf2Verts N_tot (secD tp₁) ∩ surf2Verts N_tot (secD tp₂) ⊆
        insert c_e (((triSet tp₁ ∩ triSet tp₂) \ {e}).biUnion V_sp) ∧
      surf2Edges N_tot (secD tp₁) ∩ surf2Edges N_tot (secD tp₂) ⊆
        ((triSet tp₁ ∩ triSet tp₂) \ {e}).biUnion E_sp := by
    intro tp₁ htp₁ tp₂ htp₂ hne12 he₁ he₂
    let Q := (triSet tp₁ ∩ triSet tp₂) \ {e}
    have hCardTri : ∀ tp ∈ secTris, (triSet tp).card = 3 := by
      intro tp htp
      obtain ⟨h01, h12⟩ := hOrd tp htp
      have h02 : tp.1.1 < tp.1.2.2 := lt_trans h01 h12
      dsimp only [triSet]
      rw [Finset.card_insert_of_notMem (by simp [ne_of_lt h01, ne_of_lt h02]),
        Finset.card_insert_of_notMem (by simp [ne_of_lt h12]), Finset.card_singleton]
    have hTriNe : triSet tp₁ ≠ triSet tp₂ := by
      rcases List.mem_iff_getElem.mp htp₁ with ⟨i₁, hi₁, rfl⟩
      rcases List.mem_iff_getElem.mp htp₂ with ⟨i₂, hi₂, rfl⟩
      intro heq
      have hi_ne : i₁ ≠ i₂ := fun h => hne12 (by subst h; rfl)
      have hm_eq : (secTris.map triSet)[i₁]'(by simp [hi₁]) =
          (secTris.map triSet)[i₂]'(by simp [hi₂]) := by
        simpa using heq
      exact hi_ne ((hNodupE.getElem_inj_iff).mp hm_eq)
    have hInterLe2 : (triSet tp₁ ∩ triSet tp₂).card ≤ 2 := by
      by_contra hgt
      have hge3 : 3 ≤ (triSet tp₁ ∩ triSet tp₂).card := by omega
      have heq1 : triSet tp₁ ∩ triSet tp₂ = triSet tp₁ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hCardTri tp₁ htp₁]; exact hge3)
      have heq2 : triSet tp₁ ∩ triSet tp₂ = triSet tp₂ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hCardTri tp₂ htp₂]; exact hge3)
      exact hTriNe (heq1.symm.trans heq2)
    have hQ_le1 : Q.card ≤ 1 := by
      dsimp only [Q]
      rw [Finset.sdiff_singleton_eq_erase,
        Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨he₁, he₂⟩)]
      omega

    
    have hSharedNpos : ∀ x : Fin N_pos.n,
        inNpos x ∈ surf2Verts N_tot (secD tp₁) →
        inNpos x ∈ surf2Verts N_tot (secD tp₂) →
        ((∀ q ∈ Q, ¬ (e < q)) → x = u_of (r_of e)) ∧
        (∀ q ∈ Q, e < q →
          π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r_of e, r_of q} ∧
          x ∈ pfgsEdgeChain N_raw N_pos π_pos (r_of e) (r_of q)) := by
      intro x hx₁ hx₂
      have h1 : π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n ((A_E tp₁).image r_of) ∧
          (e = tp₁.1.2.1 → x ∈ pfgsEdgeChain N_raw N_pos π_pos (r_of tp₁.1.2.1) (r_of tp₁.1.2.2)) ∧
          (e = tp₁.1.1 → x ∈ surf2Verts N_pos.n (trisOf tp₁)) := by
        rcases hActVert tp₁ htp₁ he₁ (inNpos x) hx₁ with ⟨a, _, hbad⟩ | ⟨x', hx', hA, hB, hC⟩
        · exact absurd hbad.symm (hDisjGN a x)
        · have heqx := hInjN hx'; subst heqx; exact ⟨hA, hB, hC⟩
      have h2 : π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n ((A_E tp₂).image r_of) := by
        rcases hActVert tp₂ htp₂ he₂ (inNpos x) hx₂ with ⟨a, _, hbad⟩ | ⟨x', hx', hA, _, _⟩
        · exact absurd hbad.symm (hDisjGN a x)
        · have heqx := hInjN hx'; subst heqx; exact hA
      have hsim_inter := hSimpInter h1.1 h2
      rw [← Finset.image_inter (A_E tp₁) (A_E tp₂) hInj_r] at hsim_inter
      constructor
      · intro hNoGt
        have hAE_inter : A_E tp₁ ∩ A_E tp₂ = {e} := by
          ext a
          simp only [A_E, Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨ha1, hle⟩, ⟨ha2, _⟩⟩
            by_cases hae : a = e
            · exact hae
            · exfalso
              have haQ : a ∈ Q := Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨ha1, ha2⟩,
                Finset.notMem_singleton.mpr hae⟩
              exact hNoGt a haQ (lt_of_le_of_ne hle (Ne.symm hae))
          · rintro rfl; exact ⟨⟨he₁, le_rfl⟩, ⟨he₂, le_rfl⟩⟩
        rw [hAE_inter, Finset.image_singleton] at hsim_inter
        exact hu_uniq (r_of e) x (hSimpSingle (r_of e) hsim_inter)
      · intro q hqQ heq_lt
        have hQ_eq : Q = {q} :=
          (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hqQ)
            (by simpa using hQ_le1)).symm
        have hAE_inter : A_E tp₁ ∩ A_E tp₂ = {e, q} := by
          ext a
          simp only [A_E, Finset.mem_inter, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨⟨ha1, hle⟩, ⟨ha2, _⟩⟩
            by_cases hae : a = e
            · exact Or.inl hae
            · have haQ : a ∈ Q := Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨ha1, ha2⟩,
                Finset.notMem_singleton.mpr hae⟩
              rw [hQ_eq, Finset.mem_singleton] at haQ
              exact Or.inr haQ
          · rintro (rfl | rfl)
            · exact ⟨⟨he₁, le_rfl⟩, ⟨he₂, le_rfl⟩⟩
            · have hq_inter := (Finset.mem_sdiff.mp hqQ).1
              exact ⟨⟨(Finset.mem_inter.mp hq_inter).1, le_of_lt heq_lt⟩,
                ⟨(Finset.mem_inter.mp hq_inter).2, le_of_lt heq_lt⟩⟩
        have himg_eq : (A_E tp₁ ∩ A_E tp₂).image r_of = {r_of e, r_of q} := by
          rw [hAE_inter]; ext r; simp
        rw [himg_eq] at hsim_inter
        refine ⟨hsim_inter, ?_⟩
        obtain ⟨h01, h12⟩ := hOrd tp₁ htp₁
        have hq_tp₁ : q ∈ triSet tp₁ := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hqQ).1).1
        have he_cases₁ : e = tp₁.1.1 ∨ e = tp₁.1.2.1 ∨ e = tp₁.1.2.2 := by
          simpa [triSet] using he₁
        have hq_cases₁ : q = tp₁.1.1 ∨ q = tp₁.1.2.1 ∨ q = tp₁.1.2.2 := by
          simpa [triSet] using hq_tp₁
        rcases he_cases₁ with he_c | he_c | he_c
        · obtain ⟨_, hPerim₁⟩ := hCoarseTp tp₁ htp₁
          obtain ⟨_, _, _, _, _, _, hvert_ev⟩ := hPerim₁ e he₁ q hq_tp₁ (ne_of_lt heq_lt)
          exact hvert_ev x (h1.2.2 he_c) hsim_inter
        · have hq_is2 : q = tp₁.1.2.2 := by
            rcases hq_cases₁ with hq_c | hq_c | hq_c
            · exfalso; rw [he_c, hq_c] at heq_lt; exact not_lt_of_gt heq_lt h01
            · exfalso; rw [he_c, hq_c] at heq_lt; exact lt_irrefl _ heq_lt
            · exact hq_c
          have hx_mem := h1.2.1 he_c
          rwa [← he_c, ← hq_is2] at hx_mem
        · exfalso
          rcases hq_cases₁ with hq_c | hq_c | hq_c
          · rw [he_c, hq_c] at heq_lt; exact not_lt_of_gt heq_lt (lt_trans h01 h12)
          · rw [he_c, hq_c] at heq_lt; exact not_lt_of_gt heq_lt h12
          · rw [he_c, hq_c] at heq_lt; exact lt_irrefl _ heq_lt

    refine ⟨?_, ?_⟩
    · 
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hv₁, hv₂⟩
      rcases hActVert tp₁ htp₁ he₁ v hv₁ with ⟨a, ha₁, rfl⟩ | ⟨x, rfl, _⟩
      · rcases hActVert tp₂ htp₂ he₂ (inGuard a) hv₂ with ⟨a₂, ha₂, ha_eq⟩ | ⟨x, hx_bad, _⟩
        · have ha2_eq : a₂ = a := hInjG ha_eq.symm
          subst a₂
          have haQ : a ∈ Q := Finset.mem_sdiff.mpr
            ⟨Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp ha₁).1, (Finset.mem_sdiff.mp ha₂).1⟩,
             (Finset.mem_sdiff.mp ha₁).2⟩
          refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, haQ, ?_⟩)
          dsimp only [V_sp]; split_ifs <;> simp
        · exact absurd hx_bad (hDisjGN a x)
      · obtain ⟨hSubA, hSubB⟩ := hSharedNpos x hv₁ hv₂
        by_cases hExGt : ∃ q ∈ Q, e < q
        · obtain ⟨q, hqQ, heq_lt⟩ := hExGt
          obtain ⟨_, hx_ev⟩ := hSubB q hqQ heq_lt
          have hq_tp₁ : q ∈ triSet tp₁ := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hqQ).1).1
          obtain ⟨_, hPerim₁⟩ := hCoarseTp tp₁ htp₁
          obtain ⟨hev_2, _, hev_0, _, _, _, _⟩ := hPerim₁ e he₁ q hq_tp₁ (ne_of_lt heq_lt)
          let ev_q := pfgsEdgeChain N_raw N_pos π_pos (r_of e) (r_of q)
          change 2 ≤ ev_q.length at hev_2
          change ∀ h0 : 0 < ev_q.length, ev_q[0]'h0 = u_of (r_of e) at hev_0
          have h0_lt : 0 < ev_q.length := by omega
          have hev_ne : ev_q ≠ [] := List.ne_nil_of_length_pos h0_lt
          have hcons : ev_q[0]'h0_lt :: ev_q.tail = ev_q := by
            rw [← List.head_eq_getElem hev_ne]
            exact List.cons_head_tail hev_ne
          have hx_cons : x ∈ ev_q[0]'h0_lt :: ev_q.tail := by rwa [hcons]
          rcases List.mem_cons.mp hx_cons with hx_head | hx_tail
          · rw [hev_0 h0_lt] at hx_head
            subst hx_head
            exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨q, hqQ, ?_⟩)
            have hnlt : ¬ (q < e) := not_lt_of_gt heq_lt
            dsimp only [V_sp]
            rw [if_neg hnlt]
            refine Finset.mem_insert_of_mem (List.mem_toFinset.mpr ?_)
            have htail_map : ((ev_q).map inNpos).tail = ev_q.tail.map inNpos := by
              cases ev_q <;> rfl
            dsimp only [c_chain]
            rw [htail_map]
            exact List.mem_map_of_mem hx_tail
        · push_neg at hExGt
          rw [hSubA (fun q hq hlt => not_lt_of_ge (hExGt q hq) hlt)]
          exact Finset.mem_insert_self _ _

    · 
      intro s hs
      rcases Finset.mem_inter.mp hs with ⟨hs₁, hs₂⟩
      have hEdgeVerts : ∀ {D : List (Finset (Fin N_tot))}, s ∈ surf2Edges N_tot D →
          s.card = 2 ∧ ∀ z ∈ s, z ∈ surf2Verts N_tot D := by
        intro D hsD
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at hsD
        rcases hsD with ⟨hsc, f, hf, hsub⟩
        refine ⟨hsc, fun z hz => ?_⟩
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨f, hf, hsub hz⟩
      obtain ⟨hsc, hv_s₁⟩ := hEdgeVerts hs₁
      obtain ⟨_, hv_s₂⟩ := hEdgeVerts hs₂
      rcases Finset.card_eq_two.mp hsc with ⟨v₁, v₂, hv12, rfl⟩
      have hv₁_1 : v₁ ∈ surf2Verts N_tot (secD tp₁) := hv_s₁ v₁ (by simp)
      have hv₁_2 : v₁ ∈ surf2Verts N_tot (secD tp₂) := hv_s₂ v₁ (by simp)
      have hv₂_1 : v₂ ∈ surf2Verts N_tot (secD tp₁) := hv_s₁ v₂ (by simp)
      have hv₂_2 : v₂ ∈ surf2Verts N_tot (secD tp₂) := hv_s₂ v₂ (by simp)

      
      have hMixedEdge : ∀ (a : Fin E) (x : Fin N_pos.n),
          inGuard a ∈ surf2Verts N_tot (secD tp₁) →
          inGuard a ∈ surf2Verts N_tot (secD tp₂) →
          inNpos x ∈ surf2Verts N_tot (secD tp₁) →
          inNpos x ∈ surf2Verts N_tot (secD tp₂) →
          ({inGuard a, inNpos x} : Finset (Fin N_tot)) ∈ surf2Edges N_tot (secD tp₁) →
          ({inGuard a, inNpos x} : Finset (Fin N_tot)) ∈ Q.biUnion E_sp := by
        intro a x hga₁ hga₂ hnx₁ hnx₂ hedge₁
        have ha₁ : a ∈ triSet tp₁ \ {e} := by
          rcases hActVert tp₁ htp₁ he₁ (inGuard a) hga₁ with ⟨a', ha', heq⟩ | ⟨y, hbad, _⟩
          · exact hInjG heq ▸ ha'
          · exact absurd hbad (hDisjGN a y)
        have ha₂ : a ∈ triSet tp₂ \ {e} := by
          rcases hActVert tp₂ htp₂ he₂ (inGuard a) hga₂ with ⟨a', ha', heq⟩ | ⟨y, hbad, _⟩
          · exact hInjG heq ▸ ha'
          · exact absurd hbad (hDisjGN a y)
        have haQ : a ∈ Q := Finset.mem_sdiff.mpr
          ⟨Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp ha₁).1, (Finset.mem_sdiff.mp ha₂).1⟩,
           (Finset.mem_sdiff.mp ha₁).2⟩
        have ha_ne_e : a ≠ e := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp ha₁).2
        have hQ_eq : Q = {a} :=
          (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr haQ)
            (by simpa using hQ_le1)).symm
        obtain ⟨hSubA, hSubB⟩ := hSharedNpos x hnx₁ hnx₂
        refine Finset.mem_biUnion.mpr ⟨a, haQ, ?_⟩
        by_cases hlt : a < e
        · have hx_ue : x = u_of (r_of e) := hSubA (by rw [hQ_eq]; intro q hq; rw [Finset.mem_singleton.mp hq]; exact not_lt_of_gt hlt)
          subst hx_ue
          dsimp only [E_sp]
          rw [if_pos hlt, Finset.pair_comm]
          exact Finset.mem_singleton_self _
        · have hea_lt : e < a := lt_of_le_of_ne (le_of_not_gt hlt) ha_ne_e.symm
          obtain ⟨hx_sim_ea, _⟩ := hSubB a haQ hea_lt
          
          let e₀ := tp₁.1.1; let e₁ := tp₁.1.2.1; let e₂ := tp₁.1.2.2
          obtain ⟨he01, he12⟩ := hOrd tp₁ htp₁
          have he02 : e₀ < e₂ := lt_trans he01 he12
          obtain ⟨_, hSlot1, hSlot0⟩ := hSlots tp₁ htp₁
          obtain ⟨_, hPerim₁⟩ := hCoarseTp tp₁ htp₁
          obtain ⟨hev12_2, _, _, _, _, _, _⟩ :=
            hPerim₁ e₁ (by simp [triSet, e₁]) e₂ (by simp [triSet, e₂]) (ne_of_lt he12)
          simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at hedge₁
          rcases hedge₁ with ⟨_, f₁, hf₁, hsub₁⟩
          have hga_f₁ : inGuard a ∈ f₁ := hsub₁ (by simp)
          have hnx_f₁ : inNpos x ∈ f₁ := hsub₁ (by simp)
          have ha_tp₁ : a ∈ triSet tp₁ := (Finset.mem_sdiff.mp ha₁).1
          have he_cases₁ : e = e₀ ∨ e = e₁ ∨ e = e₂ := by simpa [triSet, e₀, e₁, e₂] using he₁
          have ha_cases₁ : a = e₀ ∨ a = e₁ ∨ a = e₂ := by simpa [triSet, e₀, e₁, e₂] using ha_tp₁
          have hx_ua : x = u_of (r_of a) := by
            rcases he_cases₁ with he_c | he_c | he_c
            · 
              let ev₁₂ := pfgsEdgeChain N_raw N_pos π_pos (r_of e₁) (r_of e₂)
              let ch₁₂ := ev₁₂.map inNpos
              change 2 ≤ ev₁₂.length at hev12_2
              have hm12 : ch₁₂.length - 1 < ch₁₂.length := by simp [ch₁₂]; omega
              obtain ⟨_, _, _, hev12_m, _, _, _⟩ :=
                hPerim₁ e₁ (by simp [triSet, e₁]) e₂ (by simp [triSet, e₂]) (ne_of_lt he12)
              change ∀ hm_ev : ev₁₂.length - 1 < ev₁₂.length, ev₁₂[ev₁₂.length - 1]'hm_ev = u_of (r_of e₂) at hev12_m
              have hchm : ch₁₂[ch₁₂.length - 1]'hm12 = inNpos (u_of (r_of e₂)) := by
                have hm_ev : ev₁₂.length - 1 < ev₁₂.length := by omega
                dsimp only [ch₁₂]
                simp only [List.length_map, List.getElem_map]
                exact congrArg inNpos (hev12_m hm_ev)
              rw [hSlot0 he_c hm12] at hf₁
              rcases List.mem_append.mp hf₁ with hfF | hfS
              · rcases ha_cases₁ with ha_c | ha_c | ha_c
                · exfalso; rw [he_c, ha_c] at hea_lt; exact lt_irrefl _ hea_lt
                · 
                  have hx_in_ch : inNpos x ∈ ch₁₂ := by
                    rcases List.mem_append.mp hfF with hhead | htail
                    · rw [List.mem_singleton.mp hhead] at hnx_f₁
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hnx_f₁
                      rcases hnx_f₁ with hbad | hbad | hlast
                      · exact absurd hbad.symm (hDisjGN e₁ x)
                      · exact absurd hbad.symm (hDisjGN e₂ x)
                      · exact hlast ▸ List.getElem_mem hm12
                    · rcases List.mem_map.mp htail with ⟨k, _, rfl⟩
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hnx_f₁
                      rcases hnx_f₁ with hbad | hk1 | hk0
                      · exact absurd hbad.symm (hDisjGN e₁ x)
                      · exact hk1 ▸ List.getElem_mem _
                      · exact hk0 ▸ List.getElem_mem _
                  rcases List.mem_map.mp hx_in_ch with ⟨x', hx'_ev, hx'_eq⟩
                  have hx'_x := hInjN hx'_eq; subst x'
                  have hsim_12 := hMemEdgeChainSimp hx'_ev
                  rw [← ha_c] at hsim_12
                  have hinter_a : ({r_of e, r_of a} : Finset (Fin N_raw.n)) ∩ {r_of a, r_of e₂} = {r_of a} := by
                    ext r
                    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                    constructor
                    · rintro ⟨hr1, rfl | rfl⟩
                      · rfl
                      · rcases hr1 with heq | heq
                        · exfalso; have := hInj_r heq; rw [he_c] at this; exact (ne_of_lt he02) this.symm
                        · exact heq
                    · rintro rfl; exact ⟨Or.inr rfl, Or.inl rfl⟩
                  have hsim_a := hSimpInter hx_sim_ea hsim_12
                  rw [hinter_a] at hsim_a
                  exact hu_uniq (r_of a) x (hSimpSingle (r_of a) hsim_a)
                · 
                  rcases List.mem_append.mp hfF with hhead | htail
                  · rw [List.mem_singleton.mp hhead, hchm] at hnx_f₁
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hnx_f₁
                    rcases hnx_f₁ with hbad | hbad | hlast
                    · exact absurd hbad.symm (hDisjGN e₁ x)
                    · exact absurd hbad.symm (hDisjGN e₂ x)
                    · rw [ha_c]; exact hInjN hlast
                  · exfalso
                    rcases List.mem_map.mp htail with ⟨k, _, rfl⟩
                    rw [ha_c] at hga_f₁
                    simp only [Finset.mem_insert, Finset.mem_singleton, List.getElem_map] at hga_f₁
                    rcases hga_f₁ with h12 | hbad | hbad
                    · exact (ne_of_lt he12) (hInjG h12).symm
                    · exact hDisjGN e₂ _ hbad
                    · exact hDisjGN e₂ _ hbad
              · exfalso
                rcases List.mem_map.mp hfS with ⟨f₀, _, rfl⟩
                rcases Finset.mem_image.mp hga_f₁ with ⟨y, _, hy⟩
                exact hDisjGN a y hy.symm
            · 
              have ha_is2 : a = e₂ := by
                rcases ha_cases₁ with ha_c | ha_c | ha_c
                · exfalso; rw [he_c, ha_c] at hea_lt; exact not_lt_of_gt hea_lt he01
                · exfalso; rw [he_c, ha_c] at hea_lt; exact lt_irrefl _ hea_lt
                · exact ha_c
              let cq₂ := c_chain e₂
              have hm2 : cq₂.length - 1 < cq₂.length := by
                dsimp [cq₂, c_chain]; rw [he_c]; simp; omega
              obtain ⟨_, _, _, hev12_m, _, _, _⟩ :=
                hPerim₁ e₁ (by simp [triSet, e₁]) e₂ (by simp [triSet, e₂]) (ne_of_lt he12)
              have hcq2_m : cq₂[cq₂.length - 1]'hm2 = inNpos (u_of (r_of e₂)) := by
                have hm_ev : (pfgsEdgeChain N_raw N_pos π_pos (r_of e₁) (r_of e₂)).length - 1 <
                    (pfgsEdgeChain N_raw N_pos π_pos (r_of e₁) (r_of e₂)).length := by omega
                dsimp only [cq₂, c_chain]
                simp only [he_c, List.length_map, List.getElem_map]
                exact congrArg inNpos (hev12_m hm_ev)
              rw [hSlot1 he_c hm2] at hf₁
              rcases List.mem_append.mp hf₁ with hhead | htail
              · rw [List.mem_singleton.mp hhead, hcq2_m] at hnx_f₁
                simp only [Finset.mem_insert, Finset.mem_singleton] at hnx_f₁
                rcases hnx_f₁ with hbad | hbad | hlast
                · exact absurd hbad.symm (hDisjGN e₀ x)
                · exact absurd hbad.symm (hDisjGN e₂ x)
                · rw [ha_is2]; exact hInjN hlast
              · exfalso
                rcases List.mem_map.mp htail with ⟨k, _, rfl⟩
                rw [ha_is2] at hga_f₁
                simp only [Finset.mem_insert, Finset.mem_singleton, c_chain, List.getElem_map] at hga_f₁
                rcases hga_f₁ with h02 | hbad | hbad
                · exact (ne_of_lt he02) (hInjG h02).symm
                · exact hDisjGN e₂ _ hbad
                · exact hDisjGN e₂ _ hbad
            · exfalso
              rcases ha_cases₁ with ha_c | ha_c | ha_c
              · rw [he_c, ha_c] at hea_lt; exact not_lt_of_gt hea_lt he02
              · rw [he_c, ha_c] at hea_lt; exact not_lt_of_gt hea_lt he12
              · rw [he_c, ha_c] at hea_lt; exact lt_irrefl _ hea_lt
          subst hx_ua
          dsimp only [E_sp]
          rw [if_neg hlt, Finset.pair_comm]
          exact Finset.mem_insert_self _ _

      
      rcases hActVert tp₁ htp₁ he₁ v₁ hv₁_1 with ⟨a₁', ha₁_tp₁, rfl⟩ | ⟨x₁, rfl, _⟩
      · rcases hActVert tp₁ htp₁ he₁ v₂ hv₂_1 with ⟨a₂', ha₂_tp₁, rfl⟩ | ⟨x₂, rfl, _⟩
        · 
          exfalso
          have ha₁_tp₂ : a₁' ∈ triSet tp₂ \ {e} := by
            rcases hActVert tp₂ htp₂ he₂ (inGuard a₁') hv₁_2 with ⟨b, hb, heq⟩ | ⟨y, hbad, _⟩
            · exact hInjG heq ▸ hb
            · exact absurd hbad (hDisjGN a₁' y)
          have ha₂_tp₂ : a₂' ∈ triSet tp₂ \ {e} := by
            rcases hActVert tp₂ htp₂ he₂ (inGuard a₂') hv₂_2 with ⟨b, hb, heq⟩ | ⟨y, hbad, _⟩
            · exact hInjG heq ▸ hb
            · exact absurd hbad (hDisjGN a₂' y)
          have ha₁Q : a₁' ∈ Q := Finset.mem_sdiff.mpr
            ⟨Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp ha₁_tp₁).1, (Finset.mem_sdiff.mp ha₁_tp₂).1⟩,
             (Finset.mem_sdiff.mp ha₁_tp₁).2⟩
          have ha₂Q : a₂' ∈ Q := Finset.mem_sdiff.mpr
            ⟨Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp ha₂_tp₁).1, (Finset.mem_sdiff.mp ha₂_tp₂).1⟩,
             (Finset.mem_sdiff.mp ha₂_tp₁).2⟩
          have ha12_ne : a₁' ≠ a₂' := fun h => hv12 (congrArg inGuard h)
          have h2_le : 2 ≤ Q.card := by
            rw [← Finset.card_pair ha12_ne]
            exact Finset.card_le_card (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
          omega
        · exact hMixedEdge a₁' x₂ hv₁_1 hv₁_2 hv₂_1 hv₂_2 hs₁
      · rcases hActVert tp₁ htp₁ he₁ v₂ hv₂_1 with ⟨a₂', _, rfl⟩ | ⟨x₂, rfl, _⟩
        · rw [Finset.pair_comm] at hs₁ ⊢
          exact hMixedEdge a₂' x₁ hv₂_1 hv₂_2 hv₁_1 hv₁_2 hs₁
        · 
          have hx12_ne : x₁ ≠ x₂ := fun h => hv12 (congrArg inNpos h)
          obtain ⟨hSubA₁, hSubB₁⟩ := hSharedNpos x₁ hv₁_1 hv₁_2
          obtain ⟨hSubA₂, hSubB₂⟩ := hSharedNpos x₂ hv₂_1 hv₂_2
          have hExGt : ∃ q ∈ Q, e < q := by
            by_contra hNo
            push_neg at hNo
            have h1 := hSubA₁ (fun q hq hlt => not_lt_of_ge (hNo q hq) hlt)
            have h2 := hSubA₂ (fun q hq hlt => not_lt_of_ge (hNo q hq) hlt)
            exact hx12_ne (h1.trans h2.symm)
          obtain ⟨q, hqQ, heq_lt⟩ := hExGt
          obtain ⟨hx₁_sim, _⟩ := hSubB₁ q hqQ heq_lt
          obtain ⟨hx₂_sim, _⟩ := hSubB₂ q hqQ heq_lt
          have hnlt_q : ¬ (q < e) := not_lt_of_gt heq_lt
          refine Finset.mem_biUnion.mpr ⟨q, hqQ, ?_⟩
          dsimp only [E_sp]
          rw [if_neg hnlt_q]
          let e₀ := tp₁.1.1; let e₁ := tp₁.1.2.1; let e₂ := tp₁.1.2.2
          obtain ⟨he01, he12⟩ := hOrd tp₁ htp₁
          have he02 : e₀ < e₂ := lt_trans he01 he12
          have hg02 : inGuard e₀ ≠ inGuard e₂ := fun h => (ne_of_lt he02) (hInjG h)
          have hg12 : inGuard e₁ ≠ inGuard e₂ := fun h => (ne_of_lt he12) (hInjG h)
          obtain ⟨_, hSlot1, hSlot0⟩ := hSlots tp₁ htp₁
          obtain ⟨hDiskCoarse, hPerim₁⟩ := hCoarseTp tp₁ htp₁
          have hq_tp₁ : q ∈ triSet tp₁ := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hqQ).1).1
          have he_cases₁ : e = e₀ ∨ e = e₁ ∨ e = e₂ := by simpa [triSet, e₀, e₁, e₂] using he₁
          have hq_cases₁ : q = e₀ ∨ q = e₁ ∨ q = e₂ := by simpa [triSet, e₀, e₁, e₂] using hq_tp₁
          rcases he_cases₁ with he_c | he_c | he_c
          · 
            let ev₁₂ := pfgsEdgeChain N_raw N_pos π_pos (r_of e₁) (r_of e₂)
            let ch₁₂ := ev₁₂.map inNpos
            obtain ⟨hev12_2, hev12_nd, _, _, hev12_edges, _, _⟩ :=
              hPerim₁ e₁ (by simp [triSet, e₁]) e₂ (by simp [triSet, e₂]) (ne_of_lt he12)
            have hch12_2 : 2 ≤ ch₁₂.length := by simp [ch₁₂]; omega
            have hm12 : ch₁₂.length - 1 < ch₁₂.length := by omega
            have hch12_nd : ch₁₂.Nodup := hev12_nd.map hInjN
            let S_sub := (trisOf tp₁).map (Finset.image inNpos)
            obtain ⟨hVS_sub, hES_sub, hDiskS_sub⟩ := hPartA inNpos (trisOf tp₁) hInjN
            have hg1_notS : inGuard e₁ ∉ surf2Verts N_tot S_sub := by
              rw [hVS_sub]; rintro h; rcases Finset.mem_image.mp h with ⟨y, _, hy⟩; exact hDisjGN e₁ y hy.symm
            have hg2_notS : inGuard e₂ ∉ surf2Verts N_tot S_sub := by
              rw [hVS_sub]; rintro h; rcases Finset.mem_image.mp h with ⟨y, _, hy⟩; exact hDisjGN e₂ y hy.symm
            have hChain12_S : ∀ k : Fin (ch₁₂.length - 1),
                ({ch₁₂[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
                  ch₁₂[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)} : Finset (Fin N_tot)) ∈
                  surf2Edges N_tot S_sub := by
              intro k
              have hk_ev : k.val + 1 < ev₁₂.length := by have := k.isLt; simp [ch₁₂] at this; omega
              rw [hES_sub]
              refine Finset.mem_image.mpr ⟨_, hev12_edges k.val hk_ev, ?_⟩
              ext z; simp [ch₁₂, ev₁₂]
            obtain ⟨_, hE_FS, _⟩ :=
              hPartD S_sub (inGuard e₁) (inGuard e₂) ch₁₂ hm12
                (hDiskS_sub hDiskCoarse) hch12_2 hch12_nd hg12 hg1_notS hg2_notS hChain12_S
            rw [hSlot0 he_c hm12, hE_FS, Finset.mem_union] at hs₁
            have hs_in_S : ({inNpos x₁, inNpos x₂} : Finset (Fin N_tot)) ∈ surf2Edges N_tot S_sub := by
              rcases hs₁ with hs_new | hs_S
              · exfalso
                simp only [Finset.mem_insert, Finset.mem_image] at hs_new
                rcases hs_new with hbad | hbad | ⟨y, _, hbad⟩
                · have hm : inGuard e₂ ∈ ({inNpos x₁, inNpos x₂} : Finset (Fin N_tot)) := by
                    rw [hbad]; simp
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  rcases hm with h1 | h2
                  · exact hDisjGN e₂ _ h1
                  · exact hDisjGN e₂ _ h2
                · have hm : inGuard e₁ ∈ ({inNpos x₁, inNpos x₂} : Finset (Fin N_tot)) := by
                    rw [hbad]; simp
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  rcases hm with h1 | h2
                  · exact hDisjGN e₁ _ h1
                  · exact hDisjGN e₁ _ h2
                · have hm : inGuard e₁ ∈ ({inNpos x₁, inNpos x₂} : Finset (Fin N_tot)) := by
                    rw [← hbad]; simp
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  rcases hm with h1 | h2
                  · exact hDisjGN e₁ _ h1
                  · exact hDisjGN e₁ _ h2
              · exact hs_S
            rw [hES_sub] at hs_in_S
            rcases Finset.mem_image.mp hs_in_S with ⟨s₀, hs₀_edges, hs₀_eq⟩
            have hs₀_pair : s₀ = {x₁, x₂} := by
              refine Finset.image_injective hInjN ?_
              rw [hs₀_eq]; ext z; simp
            rw [hs₀_pair] at hs₀_edges
            obtain ⟨_, _, _, _, _, hconv, _⟩ := hPerim₁ e he₁ q hq_tp₁ (ne_of_lt heq_lt)
            obtain ⟨k, hk, hk_eq⟩ := hconv {x₁, x₂} hs₀_edges (by
              intro y hy; simp at hy; rcases hy with rfl | rfl; exact hx₁_sim; exact hx₂_sim)
            refine Finset.mem_insert_of_mem (List.mem_toFinset.mpr ?_)
            let j : Fin ((c_chain q).length - 1) := ⟨k, by simp [c_chain]; omega⟩
            refine List.mem_map.mpr ⟨j, List.mem_finRange j, ?_⟩
            have himg := congrArg (Finset.image inNpos) hk_eq
            dsimp only [c_chain, j]
            simp only [List.getElem_map]
            ext z
            have hz_iff := Finset.ext_iff.mp himg z
            simpa [Finset.mem_image] using hz_iff.symm
          · 
            have hq_is2 : q = e₂ := by
              rcases hq_cases₁ with hq_c | hq_c | hq_c
              · exfalso; rw [he_c, hq_c] at heq_lt; exact not_lt_of_gt heq_lt he01
              · exfalso; rw [he_c, hq_c] at heq_lt; exact lt_irrefl _ heq_lt
              · exact hq_c
            subst hq_is2
            obtain ⟨hev12_2, hev12_nd, _, _, _, _, _⟩ :=
              hPerim₁ e he₁ e₂ (by simp [triSet, e₂]) (ne_of_lt heq_lt)
            let cq₂ := c_chain e₂
            have hcq2_2 : 2 ≤ cq₂.length := by simp [cq₂, c_chain]; omega
            have hm2 : cq₂.length - 1 < cq₂.length := by omega
            have hcq2_nd : cq₂.Nodup := hev12_nd.map hInjN
            have hg0_not_cq2 : inGuard e₀ ∉ cq₂ := by
              rintro h; rcases List.mem_map.mp h with ⟨y, _, hy⟩; exact hDisjGN e₀ y hy.symm
            have hg2_not_cq2 : inGuard e₂ ∉ cq₂ := by
              rintro h; rcases List.mem_map.mp h with ⟨y, _, hy⟩; exact hDisjGN e₂ y hy.symm
            obtain ⟨_, _, hEF, _⟩ :=
              hPartC (inGuard e₀) (inGuard e₂) cq₂ hm2 hcq2_2 hcq2_nd hg02 hg0_not_cq2 hg2_not_cq2
            rw [hSlot1 he_c hm2, hEF, Finset.mem_union] at hs₁
            rcases hs₁ with hsA | hsR
            · exfalso
              simp only [Finset.mem_insert, Finset.mem_image] at hsA
              rcases hsA with hbad | ⟨y, _, hbad⟩
              · have hm : inGuard e₀ ∈ ({inNpos x₁, inNpos x₂} : Finset (Fin N_tot)) := by
                  rw [hbad]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with h1 | h2
                · exact hDisjGN e₀ _ h1
                · exact hDisjGN e₀ _ h2
              · have hm : inGuard e₀ ∈ ({inNpos x₁, inNpos x₂} : Finset (Fin N_tot)) := by
                  rw [← hbad]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with h1 | h2
                · exact hDisjGN e₀ _ h1
                · exact hDisjGN e₀ _ h2
            · simp only [Finset.mem_insert] at hsR
              rcases hsR with hbad | hs_chain
              · exfalso
                have hm : inGuard e₂ ∈ ({inNpos x₁, inNpos x₂} : Finset (Fin N_tot)) := by
                  rw [hbad]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with h1 | h2
                · exact hDisjGN e₂ _ h1
                · exact hDisjGN e₂ _ h2
              · exact Finset.mem_insert_of_mem hs_chain
          · exfalso
            rcases hq_cases₁ with hq_c | hq_c | hq_c
            · rw [he_c, hq_c] at heq_lt; exact not_lt_of_gt heq_lt he02
            · rw [he_c, hq_c] at heq_lt; exact not_lt_of_gt heq_lt he12
            · rw [he_c, hq_c] at heq_lt; exact lt_irrefl _ heq_lt

  exact ⟨c_e, V_sp, E_sp, a₁, anch, secD, hConjA, hConjB, hConjC, hConjD, hConjE, hConjF⟩


theorem pecs_guard_wheel_sectors_half_link_euler_one : ∀ {N_tot E : ℕ}
      (secTris : List ((Fin E × Fin E × Fin E) × Bool))
      (e : Fin E)
      (c_e : Fin N_tot)
      (V_sp : Fin E → Finset (Fin N_tot))
      (E_sp : Fin E → Finset (Finset (Fin N_tot)))
      (a₁ : Fin E → Fin N_tot)
      (anch : Fin E → Fin N_tot → Fin N_tot)
      (secD : ((Fin E × Fin E × Fin E) × Bool) → List (Finset (Fin N_tot))),
      let triSet := fun tp : (Fin E × Fin E × Fin E) × Bool =>
        ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E))
      let trisE := secTris.map triSet
      let lkEdges := (trisE.filter (fun f => decide (e ∈ f))).map (fun f => f \ {e})
      let lkVerts := Finset.univ.filter (fun q => ∃ s ∈ lkEdges, q ∈ s)
      (∀ tp ∈ secTris, tp.1.1 < tp.1.2.1 ∧ tp.1.2.1 < tp.1.2.2) →
      trisE.Nodup →
      (∃ tp ∈ secTris, e ∈ triSet tp) →
      (∀ s₂ ∈ surf2Edges E trisE,
        (secTris.filter (fun tp => decide (s₂ ⊆ triSet tp))).length = 2) →
      IsSimpleGraphConn lkVerts lkEdges →
      (∀ tp ∈ secTris, e ∉ triSet tp → secD tp = []) →
      (∀ tp ∈ secTris, e ∈ triSet tp →
        PFGSFHalfLinkDisk N_tot (secD tp) ∧
        c_e ∈ surf2Verts N_tot (secD tp) ∧
        ∀ q ∈ triSet tp \ {e},
          V_sp q ⊆ surf2Verts N_tot (secD tp) ∧
          E_sp q ⊆ surf2Edges N_tot (secD tp) ∧
          a₁ q ∈ Finset.univ.filter (fun u =>
            ∃ s ∈ ((secD tp).filter (fun f => decide (c_e ∈ f))).map (fun f => f \ {c_e}),
              u ∈ s) ∧
          (∀ w ∈ V_sp q,
            anch q w ∈ Finset.univ.filter (fun u =>
              ∃ s ∈ ((secD tp).filter (fun f => decide (w ∈ f))).map (fun f => f \ {w}),
                u ∈ s))) →
      (∀ q ∈ lkVerts,
        c_e ∉ V_sp q ∧
        (V_sp q).card = (E_sp q).card ∧
        (∀ s ∈ E_sp q, s ⊆ insert c_e (V_sp q))) →
      (∀ q₁ ∈ lkVerts, ∀ q₂ ∈ lkVerts, q₁ ≠ q₂ → Disjoint (V_sp q₁) (V_sp q₂)) →
      (∀ tp₁ ∈ secTris, ∀ tp₂ ∈ secTris, tp₁ ≠ tp₂ →
        e ∈ triSet tp₁ → e ∈ triSet tp₂ →
        surf2Verts N_tot (secD tp₁) ∩ surf2Verts N_tot (secD tp₂) ⊆
          insert c_e (((triSet tp₁ ∩ triSet tp₂) \ {e}).biUnion V_sp) ∧
        surf2Edges N_tot (secD tp₁) ∩ surf2Edges N_tot (secD tp₂) ⊆
          ((triSet tp₁ ∩ triSet tp₂) \ {e}).biUnion E_sp) →
      PFGSFHalfLinkDisk N_tot (secTris.flatMap secD) :=
by
  intro N_tot E secTris e c_e V_sp E_sp a₁ anch secD
    triSet trisE lkEdges lkVerts
    hOrd hNodupE hEx hMult2 hLkConn hEmpty hActive hSpokeCard hSpokeDisj hInter
  have hBiUnionMult2 :
      ∀ {ι κ α : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
        (S : Finset ι) (K : Finset κ) (inc : ι → κ → Bool)
        (F : ι → Finset α) (P : κ → Finset α),
        (∀ q₁ ∈ K, ∀ q₂ ∈ K, q₁ ≠ q₂ → Disjoint (P q₁) (P q₂)) →
        (∀ q ∈ K, (S.filter (fun i => inc i q = true)).card = 2) →
        (∀ i ∈ S, ∀ q ∈ K, inc i q = true → P q ⊆ F i) →
        (∀ i₁ ∈ S, ∀ i₂ ∈ S, i₁ ≠ i₂ →
          F i₁ ∩ F i₂ ⊆ (K.filter (fun q => inc i₁ q = true ∧ inc i₂ q = true)).biUnion P) →
        ∑ i ∈ S, (F i).card = (S.biUnion F).card + ∑ q ∈ K, (P q).card := by
    intro ι κ α _ _ _ S K inc F P hDisjP hMultP hSubP hInterP
    let U : Finset α := S.biUnion F
    let W : Finset α := K.biUnion P
    have hSwap : ∑ i ∈ S, (F i).card = ∑ x ∈ U, (S.filter (fun i => x ∈ F i)).card := by
      have hCardF : ∀ i ∈ S, (F i).card = ∑ x ∈ U, if x ∈ F i then (1 : ℕ) else 0 := by
        intro i hi
        have hFiltEq : U.filter (fun x => x ∈ F i) = F i := by
          ext x
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun hx => ⟨Finset.mem_biUnion.mpr ⟨i, hi, hx⟩, hx⟩⟩
        simp only [Finset.sum_boole, Nat.cast_id, hFiltEq]
      calc ∑ i ∈ S, (F i).card
          = ∑ i ∈ S, ∑ x ∈ U, if x ∈ F i then (1 : ℕ) else 0 :=
            Finset.sum_congr rfl hCardF
        _ = ∑ x ∈ U, ∑ i ∈ S, if x ∈ F i then (1 : ℕ) else 0 := Finset.sum_comm
        _ = ∑ x ∈ U, (S.filter (fun i => x ∈ F i)).card :=
            Finset.sum_congr rfl (fun x _ => by simp only [Finset.sum_boole, Nat.cast_id])
    have hW_sub_U : W ⊆ U := by
      intro x hxW
      rcases Finset.mem_biUnion.mp hxW with ⟨q, hq, hxP⟩
      have hPos : 0 < (S.filter (fun i => inc i q = true)).card := by
        rw [hMultP q hq]; omega
      rcases Finset.card_pos.mp hPos with ⟨i₀, hi₀_filt⟩
      rcases Finset.mem_filter.mp hi₀_filt with ⟨hi₀S, hinc₀⟩
      exact Finset.mem_biUnion.mpr ⟨i₀, hi₀S, hSubP i₀ hi₀S q hq hinc₀ hxP⟩
    have hPointwise : ∀ x ∈ U,
        (S.filter (fun i => x ∈ F i)).card = 1 + (if x ∈ W then 1 else 0) := by
      intro x hxU
      by_cases hxW : x ∈ W
      · rcases Finset.mem_biUnion.mp hxW with ⟨q, hq, hxP⟩
        have hFilt_eq : S.filter (fun i => x ∈ F i) = S.filter (fun i => inc i q = true) := by
          ext i
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hiS, hxi⟩
            refine ⟨hiS, ?_⟩
            by_contra h_ninc
            have hPos : 0 < (S.filter (fun j => inc j q = true)).card := by
              rw [hMultP q hq]; omega
            rcases Finset.card_pos.mp hPos with ⟨j, hj_filt⟩
            rcases Finset.mem_filter.mp hj_filt with ⟨hjS, hinc_j⟩
            have hji_ne : j ≠ i := by
              intro hEq; subst hEq; exact h_ninc hinc_j
            have hxj : x ∈ F j := hSubP j hjS q hq hinc_j hxP
            have hx_inter : x ∈ F j ∩ F i := Finset.mem_inter.mpr ⟨hxj, hxi⟩
            have hx_bi := hInterP j hjS i hiS hji_ne hx_inter
            rcases Finset.mem_biUnion.mp hx_bi with ⟨q', hq'_filt, hxPq'⟩
            rcases Finset.mem_filter.mp hq'_filt with ⟨hq'K, _, hinc_iq'⟩
            by_cases hqq' : q = q'
            · subst hqq'; exact h_ninc hinc_iq'
            · exact Finset.disjoint_left.mp (hDisjP q hq q' hq'K hqq') hxP hxPq'
          · rintro ⟨hiS, hinc_i⟩
            exact ⟨hiS, hSubP i hiS q hq hinc_i hxP⟩
        simp only [hFilt_eq, hMultP q hq, hxW, ↓reduceIte]
      · rcases Finset.mem_biUnion.mp hxU with ⟨i₀, hi₀S, hxi₀⟩
        have hFilt_eq : S.filter (fun i => x ∈ F i) = {i₀} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hiS, hxi⟩
            by_contra hii₀
            have hx_inter : x ∈ F i ∩ F i₀ := Finset.mem_inter.mpr ⟨hxi, hxi₀⟩
            have hx_bi := hInterP i hiS i₀ hi₀S hii₀ hx_inter
            rcases Finset.mem_biUnion.mp hx_bi with ⟨q, hq_filt, hxPq⟩
            have hqK : q ∈ K := (Finset.mem_filter.mp hq_filt).1
            exact hxW (Finset.mem_biUnion.mpr ⟨q, hqK, hxPq⟩)
          · rintro rfl
            exact ⟨hi₀S, hxi₀⟩
        simp only [hFilt_eq, Finset.card_singleton, hxW, ↓reduceIte, add_zero]
    have hUW_filt : U.filter (fun x => x ∈ W) = W := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun hx => ⟨hW_sub_U hx, hx⟩⟩
    calc ∑ i ∈ S, (F i).card
        = ∑ x ∈ U, (S.filter (fun i => x ∈ F i)).card := hSwap
      _ = ∑ x ∈ U, (1 + (if x ∈ W then (1 : ℕ) else 0)) :=
          Finset.sum_congr rfl hPointwise
      _ = (∑ _x ∈ U, (1 : ℕ)) + ∑ x ∈ U, (if x ∈ W then (1 : ℕ) else 0) :=
          Finset.sum_add_distrib
      _ = U.card + (U.filter (fun x => x ∈ W)).card := by
          simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_boole, Nat.cast_id]
      _ = U.card + W.card := by rw [hUW_filt]
      _ = (S.biUnion F).card + ∑ q ∈ K, (P q).card := by
          rw [Finset.card_biUnion hDisjP]

  let D₂ : List (Finset (Fin N_tot)) := secTris.flatMap secD
  let S_e := secTris.toFinset.filter (fun tp => e ∈ triSet tp)
  have hNodup_sec : secTris.Nodup := List.Nodup.of_map triSet hNodupE
  have hLkVerts_iff : ∀ q : Fin E,
      q ∈ lkVerts ↔ ∃ tp ∈ secTris, e ∈ triSet tp ∧ q ∈ triSet tp \ {e} := by
    intro q
    simp only [lkVerts, lkEdges, trisE, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨s, ⟨f, ⟨⟨tp, htp, rfl⟩, he⟩, rfl⟩, hqs⟩
      exact ⟨tp, htp, he, hqs⟩
    · rintro ⟨tp, htp, he, hqs⟩
      exact ⟨triSet tp \ {e}, ⟨triSet tp, ⟨⟨tp, htp, rfl⟩, he⟩, rfl⟩, hqs⟩
  have hLkVert_ne_e : ∀ q ∈ lkVerts, q ≠ e := by
    intro q hq
    rcases (hLkVerts_iff q).mp hq with ⟨_, _, _, hqs⟩
    exact Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hqs).2
  have hNbrs : ∀ tp ∈ secTris, e ∈ triSet tp →
      (triSet tp \ {e}).Nonempty ∧ triSet tp \ {e} ⊆ lkVerts := by
    intro tp htp he
    refine ⟨?_, fun q hq => (hLkVerts_iff q).mpr ⟨tp, htp, he, hq⟩⟩
    have hlt := (hOrd tp htp).1
    by_cases h1 : tp.1.1 = e
    · refine ⟨tp.1.2.1, Finset.mem_sdiff.mpr ⟨?_, Finset.mem_singleton.not.mpr (by omega)⟩⟩
      simp only [triSet, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
    · refine ⟨tp.1.1, Finset.mem_sdiff.mpr ⟨?_, Finset.mem_singleton.not.mpr h1⟩⟩
      simp only [triSet, Finset.mem_insert, Finset.mem_singleton, true_or]
  have hMultS : ∀ q ∈ lkVerts,
      (S_e.filter (fun tp => decide (q ∈ triSet tp) = true)).card = 2 := by
    intro q hq
    rcases (hLkVerts_iff q).mp hq with ⟨tp₀, htp₀, he₀, hq₀_sdiff⟩
    rcases Finset.mem_sdiff.mp hq₀_sdiff with ⟨hq₀, hq_ne_sng⟩
    have he_ne_q : e ≠ q := fun h => hq_ne_sng (Finset.mem_singleton.mpr h.symm)
    let s₂ : Finset (Fin E) := {e, q}
    have hs₂_edges : s₂ ∈ surf2Edges E trisE := by
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨Finset.card_pair he_ne_q, triSet tp₀, List.mem_map_of_mem htp₀, ?_⟩
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨he₀, hq₀⟩
    let L_eq := secTris.filter (fun tp => decide (s₂ ⊆ triSet tp))
    have hL_len : L_eq.length = 2 := hMult2 s₂ hs₂_edges
    have hL_nodup : L_eq.Nodup := hNodup_sec.filter _
    have hL_card : L_eq.toFinset.card = 2 := by
      rw [List.toFinset_card_of_nodup hL_nodup, hL_len]
    have hFilt_eq : S_e.filter (fun tp => decide (q ∈ triSet tp) = true) = L_eq.toFinset := by
      ext tp
      simp only [S_e, L_eq, s₂, Finset.mem_filter, List.mem_toFinset, List.mem_filter,
        decide_eq_true_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      tauto
    rw [hFilt_eq, hL_card]
  have hEsp_disj : ∀ q₁ ∈ lkVerts, ∀ q₂ ∈ lkVerts, q₁ ≠ q₂ → Disjoint (E_sp q₁) (E_sp q₂) := by
    intro q₁ hq₁ q₂ hq₂ hne
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    rcases (hLkVerts_iff q₁).mp hq₁ with ⟨tp₁, htp₁, he₁, hq₁_tp⟩
    have hs_edges : s ∈ surf2Edges N_tot (secD tp₁) :=
      ((hActive tp₁ htp₁ he₁).2.2 q₁ hq₁_tp).2.1 hs₁
    have hs_card : s.card = 2 := (Finset.mem_filter.mp hs_edges).2.1
    have hs_sub₁ : s ⊆ insert c_e (V_sp q₁) := (hSpokeCard q₁ hq₁).2.2 s hs₁
    have hs_sub₂ : s ⊆ insert c_e (V_sp q₂) := (hSpokeCard q₂ hq₂).2.2 s hs₂
    have hs_sub_c : s ⊆ ({c_e} : Finset (Fin N_tot)) := by
      intro x hx
      have hx1 := Finset.mem_insert.mp (hs_sub₁ hx)
      have hx2 := Finset.mem_insert.mp (hs_sub₂ hx)
      rcases hx1 with hxc | hxv1
      · exact Finset.mem_singleton.mpr hxc
      · rcases hx2 with hxc | hxv2
        · exact Finset.mem_singleton.mpr hxc
        · exact False.elim (Finset.disjoint_left.mp (hSpokeDisj q₁ hq₁ q₂ hq₂ hne) hxv1 hxv2)
    have hle := Finset.card_le_card hs_sub_c
    rw [hs_card, Finset.card_singleton] at hle
    omega
  have hVerts_eq : surf2Verts N_tot D₂ = S_e.biUnion (fun tp => surf2Verts N_tot (secD tp)) := by
    ext v
    simp only [surf2Verts, D₂, S_e, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, List.mem_flatMap, List.mem_toFinset]
    constructor
    · rintro ⟨f, ⟨tp, htp, hf⟩, hvf⟩
      by_cases he : e ∈ triSet tp
      · exact ⟨tp, ⟨htp, he⟩, f, hf, hvf⟩
      · rw [hEmpty tp htp he] at hf
        cases hf
    · rintro ⟨tp, ⟨htp, _⟩, f, hf, hvf⟩
      exact ⟨f, ⟨tp, htp, hf⟩, hvf⟩
  have hEdges_eq : surf2Edges N_tot D₂ = S_e.biUnion (fun tp => surf2Edges N_tot (secD tp)) := by
    ext s
    simp only [surf2Edges, D₂, S_e, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, List.mem_flatMap, List.mem_toFinset]
    constructor
    · rintro ⟨hsc, f, ⟨tp, htp, hf⟩, hsf⟩
      by_cases he : e ∈ triSet tp
      · exact ⟨tp, ⟨htp, he⟩, hsc, f, hf, hsf⟩
      · rw [hEmpty tp htp he] at hf
        cases hf
    · rintro ⟨tp, ⟨htp, _⟩, hsc, f, hf, hsf⟩
      exact ⟨hsc, f, ⟨tp, htp, hf⟩, hsf⟩
  have hLen_eq : D₂.length = ∑ tp ∈ S_e, (secD tp).length := by
    dsimp only [D₂]
    rw [List.length_flatMap, ← List.sum_toFinset _ hNodup_sec]
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro tp htp_fin htp_not_S
    have htp : tp ∈ secTris := List.mem_toFinset.mp htp_fin
    have he : e ∉ triSet tp := fun he => htp_not_S (Finset.mem_filter.mpr ⟨htp_fin, he⟩)
    rw [hEmpty tp htp he]
    rfl

  have hce_D₂ : c_e ∈ surf2Verts N_tot D₂ := by
    rcases hEx with ⟨tp₀, htp₀, he₀⟩
    rw [hVerts_eq]
    exact Finset.mem_biUnion.mpr
      ⟨tp₀, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr htp₀, he₀⟩,
        (hActive tp₀ htp₀ he₀).2.1⟩
  have hMono_D₂ : ∀ tp ∈ secTris, ∀ x y : Fin N_tot,
      Relation.ReflTransGen (fun a b => ∃ f ∈ secD tp, a ∈ f ∧ b ∈ f) x y →
      Relation.ReflTransGen (fun a b => ∃ f ∈ D₂, a ∈ f ∧ b ∈ f) x y := by
    intro tp htp x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih =>
        rcases hab with ⟨f, hf, ha, hb⟩
        exact ih.tail ⟨f, List.mem_flatMap.mpr ⟨tp, htp, hf⟩, ha, hb⟩
  have hGlobConn : IsSimpleGraphConn (surf2Verts N_tot D₂) D₂ := by
    refine ⟨⟨c_e, hce_D₂⟩, ?_⟩
    intro u hu v hv
    rw [hVerts_eq] at hu hv
    rcases Finset.mem_biUnion.mp hu with ⟨tp_u, htp_u_S, hu_tp⟩
    rcases Finset.mem_filter.mp htp_u_S with ⟨htp_u_fin, he_u⟩
    have htp_u : tp_u ∈ secTris := List.mem_toFinset.mp htp_u_fin
    rcases Finset.mem_biUnion.mp hv with ⟨tp_v, htp_v_S, hv_tp⟩
    rcases Finset.mem_filter.mp htp_v_S with ⟨htp_v_fin, he_v⟩
    have htp_v : tp_v ∈ secTris := List.mem_toFinset.mp htp_v_fin
    have h_uce := hMono_D₂ tp_u htp_u u c_e
      ((hActive tp_u htp_u he_u).1.1.2 u hu_tp c_e (hActive tp_u htp_u he_u).2.1)
    have h_cev := hMono_D₂ tp_v htp_v c_e v
      ((hActive tp_v htp_v he_v).1.1.2 c_e (hActive tp_v htp_v he_v).2.1 v hv_tp)
    exact h_uce.trans h_cev

  have hSub_lkE : ∀ (w : Fin N_tot) (tp : (Fin E × Fin E × Fin E) × Bool), tp ∈ secTris →
      ∀ s ∈ ((secD tp).filter (fun f => decide (w ∈ f))).map (fun f => f \ {w}),
        s ∈ (D₂.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w}) := by
    intro w tp htp s hs
    rcases List.mem_map.mp hs with ⟨f, hf_filt, rfl⟩
    rcases List.mem_filter.mp hf_filt with ⟨hf, hwf⟩
    exact List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨tp, htp, hf⟩, hwf⟩, rfl⟩
  have hMono_lk : ∀ (w : Fin N_tot) (tp : (Fin E × Fin E × Fin E) × Bool), tp ∈ secTris →
      ∀ x y : Fin N_tot,
        Relation.ReflTransGen
          (fun a b => ∃ s ∈ ((secD tp).filter (fun f => decide (w ∈ f))).map (fun f => f \ {w}),
            a ∈ s ∧ b ∈ s) x y →
        Relation.ReflTransGen
          (fun a b => ∃ s ∈ (D₂.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w}),
            a ∈ s ∧ b ∈ s) x y := by
    intro w tp htp x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih =>
        rcases hab with ⟨s, hs, ha, hb⟩
        exact ih.tail ⟨s, hSub_lkE w tp htp s hs, ha, hb⟩
  have hSecLkPath : ∀ (w : Fin N_tot) (tp : (Fin E × Fin E × Fin E) × Bool),
      tp ∈ secTris → e ∈ triSet tp → w ∈ surf2Verts N_tot (secD tp) →
      ∀ u v : Fin N_tot,
        (∃ s ∈ ((secD tp).filter (fun f => decide (w ∈ f))).map (fun f => f \ {w}), u ∈ s) →
        (∃ s ∈ ((secD tp).filter (fun f => decide (w ∈ f))).map (fun f => f \ {w}), v ∈ s) →
        Relation.ReflTransGen
          (fun a b => ∃ s ∈ (D₂.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w}),
            a ∈ s ∧ b ∈ s) u v := by
    intro w tp htp he_tp hw_tp u v hu hv
    have hconn := ((hActive tp htp he_tp).1.2.1 w hw_tp).2
    refine hMono_lk w tp htp u v (hconn u ?_ v ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hu
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hv
  have hAnchorStep : ∀ a b : Fin E, (∃ s₀ ∈ lkEdges, a ∈ s₀ ∧ b ∈ s₀) →
      Relation.ReflTransGen
        (fun x y => ∃ s ∈ (D₂.filter (fun f => decide (c_e ∈ f))).map (fun f => f \ {c_e}),
          x ∈ s ∧ y ∈ s) (a₁ a) (a₁ b) := by
    rintro a b ⟨s₀, hs₀, ha_s₀, hb_s₀⟩
    rcases List.mem_map.mp hs₀ with ⟨f, hf_filt, rfl⟩
    rcases List.mem_filter.mp hf_filt with ⟨hf_tris, he_f_dec⟩
    rcases List.mem_map.mp hf_tris with ⟨tp, htp, rfl⟩
    have he_tp : e ∈ triSet tp := of_decide_eq_true he_f_dec
    have hact := hActive tp htp he_tp
    have ha₁_a := (hact.2.2 a ha_s₀).2.2.1
    have ha₁_b := (hact.2.2 b hb_s₀).2.2.1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁_a ha₁_b
    exact hSecLkPath c_e tp htp he_tp hact.2.1 (a₁ a) (a₁ b) ha₁_a ha₁_b
  have hAnchorFromPath : ∀ {q₁ q₂ : Fin E},
      Relation.ReflTransGen (fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s) q₁ q₂ →
      Relation.ReflTransGen
        (fun x y => ∃ s ∈ (D₂.filter (fun f => decide (c_e ∈ f))).map (fun f => f \ {c_e}),
          x ∈ s ∧ y ∈ s) (a₁ q₁) (a₁ q₂) := by
    intro q₁ q₂ hpath
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.trans (hAnchorStep _ _ hbc)

  have hAllLkConn : ∀ w ∈ surf2Verts N_tot D₂,
      let lkE := (D₂.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
      let lkV := Finset.univ.filter (fun u => ∃ s ∈ lkE, u ∈ s)
      IsSimpleGraphConn lkV lkE := by
    intro w hw lkE lkV
    have hUnpack_lkV : ∀ u ∈ lkV,
        ∃ tp ∈ secTris, e ∈ triSet tp ∧ w ∈ surf2Verts N_tot (secD tp) ∧
          ∃ s ∈ ((secD tp).filter (fun f => decide (w ∈ f))).map (fun f => f \ {w}), u ∈ s := by
      intro u hu
      simp only [lkV, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hu with ⟨s, hs, hus⟩
      rcases List.mem_map.mp hs with ⟨f, hf_filt, rfl⟩
      rcases List.mem_filter.mp hf_filt with ⟨hf_D₂, hwf_dec⟩
      rcases List.mem_flatMap.mp hf_D₂ with ⟨tp, htp, hf_tp⟩
      have he_tp : e ∈ triSet tp := by
        by_contra hne
        rw [hEmpty tp htp hne] at hf_tp
        cases hf_tp
      have hwf : w ∈ f := of_decide_eq_true hwf_dec
      have hw_tp : w ∈ surf2Verts N_tot (secD tp) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, f, hf_tp, hwf⟩
      exact ⟨tp, htp, he_tp, hw_tp, f \ {w},
        List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf_tp, hwf_dec⟩, rfl⟩, hus⟩
    have hNonempty_lkV : lkV.Nonempty := by
      rw [hVerts_eq] at hw
      rcases Finset.mem_biUnion.mp hw with ⟨tp_w, htp_w_S, hw_tp⟩
      rcases Finset.mem_filter.mp htp_w_S with ⟨htp_w_fin, he_w⟩
      have htp_w : tp_w ∈ secTris := List.mem_toFinset.mp htp_w_fin
      rcases ((hActive tp_w htp_w he_w).1.2.1 w hw_tp).1 with ⟨u₀, hu₀⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₀
      rcases hu₀ with ⟨s₀, hs₀, hu₀_s₀⟩
      refine ⟨u₀, ?_⟩
      simp only [lkV, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨s₀, hSub_lkE w tp_w htp_w s₀ hs₀, hu₀_s₀⟩
    refine ⟨hNonempty_lkV, ?_⟩
    intro x hx y hy
    rcases hUnpack_lkV x hx with ⟨tp_x, htp_x, he_x, hw_x, hx_tp⟩
    rcases hUnpack_lkV y hy with ⟨tp_y, htp_y, he_y, hw_y, hy_tp⟩
    by_cases h_eq : tp_x = tp_y
    · subst h_eq
      exact hSecLkPath w tp_x htp_x he_x hw_x x y hx_tp hy_tp
    · have hw_inter : w ∈ surf2Verts N_tot (secD tp_x) ∩ surf2Verts N_tot (secD tp_y) :=
        Finset.mem_inter.mpr ⟨hw_x, hw_y⟩
      have hw_conf := (hInter tp_x htp_x tp_y htp_y h_eq he_x he_y).1 hw_inter
      rcases Finset.mem_insert.mp hw_conf with rfl | hw_sp_bi
      · rcases (hNbrs tp_x htp_x he_x).1 with ⟨q_x, hqx_sdiff⟩
        rcases (hNbrs tp_y htp_y he_y).1 with ⟨q_y, hqy_sdiff⟩
        have hqx_lk : q_x ∈ lkVerts := (hNbrs tp_x htp_x he_x).2 hqx_sdiff
        have hqy_lk : q_y ∈ lkVerts := (hNbrs tp_y htp_y he_y).2 hqy_sdiff
        have ha₁_qx := ((hActive tp_x htp_x he_x).2.2 q_x hqx_sdiff).2.2.1
        have ha₁_qy := ((hActive tp_y htp_y he_y).2.2 q_y hqy_sdiff).2.2.1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁_qx ha₁_qy
        have h_xa := hSecLkPath w tp_x htp_x he_x hw_x x (a₁ q_x) hx_tp ha₁_qx
        have h_aa := hAnchorFromPath (hLkConn.2 q_x hqx_lk q_y hqy_lk)
        have h_ay := hSecLkPath w tp_y htp_y he_y hw_y (a₁ q_y) y ha₁_qy hy_tp
        exact (h_xa.trans h_aa).trans h_ay
      · rcases Finset.mem_biUnion.mp hw_sp_bi with ⟨q, hq_sdiff, hw_sp⟩
        rcases Finset.mem_sdiff.mp hq_sdiff with ⟨hq_inter, hq_ne_sng⟩
        rcases Finset.mem_inter.mp hq_inter with ⟨hq_tpx, hq_tpy⟩
        have hq_sdiff_x : q ∈ triSet tp_x \ {e} := Finset.mem_sdiff.mpr ⟨hq_tpx, hq_ne_sng⟩
        have hq_sdiff_y : q ∈ triSet tp_y \ {e} := Finset.mem_sdiff.mpr ⟨hq_tpy, hq_ne_sng⟩
        have hanch_x := ((hActive tp_x htp_x he_x).2.2 q hq_sdiff_x).2.2.2 w hw_sp
        have hanch_y := ((hActive tp_y htp_y he_y).2.2 q hq_sdiff_y).2.2.2 w hw_sp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hanch_x hanch_y
        have h_xa := hSecLkPath w tp_x htp_x he_x hw_x x (anch q w) hx_tp hanch_x
        have h_ay := hSecLkPath w tp_y htp_y he_y hw_y (anch q w) y hanch_y hy_tp
        exact h_xa.trans h_ay

  have hShared_sub : ∀ tp₁ ∈ S_e, ∀ tp₂ ∈ S_e,
      (triSet tp₁ ∩ triSet tp₂) \ {e} ⊆
        lkVerts.filter (fun q => decide (q ∈ triSet tp₁) = true ∧ decide (q ∈ triSet tp₂) = true) := by
    intro tp₁ htp₁_S tp₂ _ q hq
    rcases Finset.mem_filter.mp htp₁_S with ⟨htp₁_fin, he₁⟩
    have htp₁ : tp₁ ∈ secTris := List.mem_toFinset.mp htp₁_fin
    rcases Finset.mem_sdiff.mp hq with ⟨hq_inter, hq_ne⟩
    rcases Finset.mem_inter.mp hq_inter with ⟨hq₁, hq₂⟩
    have hq_lk : q ∈ lkVerts := (hNbrs tp₁ htp₁ he₁).2 (Finset.mem_sdiff.mpr ⟨hq₁, hq_ne⟩)
    exact Finset.mem_filter.mpr ⟨hq_lk, decide_eq_true hq₁, decide_eq_true hq₂⟩

  let F_V : ((Fin E × Fin E × Fin E) × Bool) → Finset (Fin N_tot) :=
    fun tp => (surf2Verts N_tot (secD tp)).erase c_e
  have hSum_FV : ∑ tp ∈ S_e, (F_V tp).card =
      (S_e.biUnion F_V).card + ∑ q ∈ lkVerts, (V_sp q).card := by
    refine hBiUnionMult2 S_e lkVerts (fun tp q => decide (q ∈ triSet tp)) F_V V_sp
      hSpokeDisj hMultS ?_ ?_
    · intro tp htp_S q hq_lk hinc x hx_sp
      rcases Finset.mem_filter.mp htp_S with ⟨htp_fin, he_tp⟩
      have htp : tp ∈ secTris := List.mem_toFinset.mp htp_fin
      have hq_tp : q ∈ triSet tp := of_decide_eq_true hinc
      have hq_sdiff : q ∈ triSet tp \ {e} :=
        Finset.mem_sdiff.mpr ⟨hq_tp, Finset.mem_singleton.not.mpr (hLkVert_ne_e q hq_lk)⟩
      have hx_verts : x ∈ surf2Verts N_tot (secD tp) :=
        ((hActive tp htp he_tp).2.2 q hq_sdiff).1 hx_sp
      have hx_ne : x ≠ c_e := fun hEq => (hSpokeCard q hq_lk).1 (hEq ▸ hx_sp)
      exact Finset.mem_erase.mpr ⟨hx_ne, hx_verts⟩
    · intro tp₁ htp₁_S tp₂ htp₂_S hne x hx_inter
      rcases Finset.mem_filter.mp htp₁_S with ⟨htp₁_fin, he₁⟩
      rcases Finset.mem_filter.mp htp₂_S with ⟨htp₂_fin, he₂⟩
      have htp₁ : tp₁ ∈ secTris := List.mem_toFinset.mp htp₁_fin
      have htp₂ : tp₂ ∈ secTris := List.mem_toFinset.mp htp₂_fin
      rcases Finset.mem_inter.mp hx_inter with ⟨hx₁, hx₂⟩
      rcases Finset.mem_erase.mp hx₁ with ⟨hx_ne, hx_v₁⟩
      have hx_v₂ : x ∈ surf2Verts N_tot (secD tp₂) := (Finset.mem_erase.mp hx₂).2
      have hx_conf := (hInter tp₁ htp₁ tp₂ htp₂ hne he₁ he₂).1 (Finset.mem_inter.mpr ⟨hx_v₁, hx_v₂⟩)
      rcases Finset.mem_insert.mp hx_conf with hEq | hx_bi
      · exact False.elim (hx_ne hEq)
      · rcases Finset.mem_biUnion.mp hx_bi with ⟨q, hq_sh, hxq⟩
        exact Finset.mem_biUnion.mpr ⟨q, hShared_sub tp₁ htp₁_S tp₂ htp₂_S hq_sh, hxq⟩

  have hBi_FV : S_e.biUnion F_V = (surf2Verts N_tot D₂).erase c_e := by
    ext x
    simp only [F_V, hVerts_eq, Finset.mem_biUnion, Finset.mem_erase]
    exact ⟨fun ⟨tp, htp, hne, hxv⟩ => ⟨hne, tp, htp, hxv⟩,
      fun ⟨hne, tp, htp, hxv⟩ => ⟨tp, htp, hne, hxv⟩⟩

  have hSum_V_nat :
      (∑ tp ∈ S_e, (surf2Verts N_tot (secD tp)).card) + 1 =
        (surf2Verts N_tot D₂).card + (∑ q ∈ lkVerts, (V_sp q).card) + S_e.card := by
    have hV_each : ∀ tp ∈ S_e, (surf2Verts N_tot (secD tp)).card = (F_V tp).card + 1 := by
      intro tp htp_S
      rcases Finset.mem_filter.mp htp_S with ⟨htp_fin, he_tp⟩
      have htp : tp ∈ secTris := List.mem_toFinset.mp htp_fin
      exact (Finset.card_erase_add_one (hActive tp htp he_tp).2.1).symm
    have hSum_each : ∑ tp ∈ S_e, (surf2Verts N_tot (secD tp)).card =
        (∑ tp ∈ S_e, (F_V tp).card) + S_e.card := by
      calc ∑ tp ∈ S_e, (surf2Verts N_tot (secD tp)).card
          = ∑ tp ∈ S_e, ((F_V tp).card + 1) := Finset.sum_congr rfl hV_each
        _ = (∑ tp ∈ S_e, (F_V tp).card) + ∑ _tp ∈ S_e, 1 := Finset.sum_add_distrib
        _ = (∑ tp ∈ S_e, (F_V tp).card) + S_e.card := by
            rw [Finset.sum_const, smul_eq_mul, mul_one]
    have hD₂_erase : ((surf2Verts N_tot D₂).erase c_e).card + 1 = (surf2Verts N_tot D₂).card :=
      Finset.card_erase_add_one hce_D₂
    rw [hSum_each, hSum_FV, hBi_FV]
    omega

  let F_E : ((Fin E × Fin E × Fin E) × Bool) → Finset (Finset (Fin N_tot)) :=
    fun tp => surf2Edges N_tot (secD tp)
  have hSum_E_nat : ∑ tp ∈ S_e, (surf2Edges N_tot (secD tp)).card =
      (surf2Edges N_tot D₂).card + ∑ q ∈ lkVerts, (E_sp q).card := by
    rw [hEdges_eq]
    refine hBiUnionMult2 S_e lkVerts (fun tp q => decide (q ∈ triSet tp)) F_E E_sp
      hEsp_disj hMultS ?_ ?_
    · intro tp htp_S q hq_lk hinc s hs_sp
      rcases Finset.mem_filter.mp htp_S with ⟨htp_fin, he_tp⟩
      have htp : tp ∈ secTris := List.mem_toFinset.mp htp_fin
      have hq_tp : q ∈ triSet tp := of_decide_eq_true hinc
      have hq_sdiff : q ∈ triSet tp \ {e} :=
        Finset.mem_sdiff.mpr ⟨hq_tp, Finset.mem_singleton.not.mpr (hLkVert_ne_e q hq_lk)⟩
      exact ((hActive tp htp he_tp).2.2 q hq_sdiff).2.1 hs_sp
    · intro tp₁ htp₁_S tp₂ htp₂_S hne s hs_inter
      rcases Finset.mem_filter.mp htp₁_S with ⟨htp₁_fin, he₁⟩
      rcases Finset.mem_filter.mp htp₂_S with ⟨htp₂_fin, he₂⟩
      have htp₁ : tp₁ ∈ secTris := List.mem_toFinset.mp htp₁_fin
      have htp₂ : tp₂ ∈ secTris := List.mem_toFinset.mp htp₂_fin
      have hs_conf := (hInter tp₁ htp₁ tp₂ htp₂ hne he₁ he₂).2 hs_inter
      rcases Finset.mem_biUnion.mp hs_conf with ⟨q, hq_sh, hsq⟩
      exact Finset.mem_biUnion.mpr ⟨q, hShared_sub tp₁ htp₁_S tp₂ htp₂_S hq_sh, hsq⟩

  have hSpokeSum : ∑ q ∈ lkVerts, (V_sp q).card = ∑ q ∈ lkVerts, (E_sp q).card :=
    Finset.sum_congr rfl (fun q hq => (hSpokeCard q hq).2.1)

  have hSum_Euler_sec :
      (∑ tp ∈ S_e, ((surf2Verts N_tot (secD tp)).card : ℤ)) -
        (∑ tp ∈ S_e, ((surf2Edges N_tot (secD tp)).card : ℤ)) +
        (∑ tp ∈ S_e, ((secD tp).length : ℤ)) = (S_e.card : ℤ) := by
    have hSec1 : ∀ tp ∈ S_e,
        ((surf2Verts N_tot (secD tp)).card : ℤ) -
          ((surf2Edges N_tot (secD tp)).card : ℤ) +
          ((secD tp).length : ℤ) = 1 := by
      intro tp htp_S
      rcases Finset.mem_filter.mp htp_S with ⟨htp_fin, he_tp⟩
      exact (hActive tp (List.mem_toFinset.mp htp_fin) he_tp).1.2.2
    calc (∑ tp ∈ S_e, ((surf2Verts N_tot (secD tp)).card : ℤ)) -
          (∑ tp ∈ S_e, ((surf2Edges N_tot (secD tp)).card : ℤ)) +
          (∑ tp ∈ S_e, ((secD tp).length : ℤ))
        = ∑ tp ∈ S_e, (((surf2Verts N_tot (secD tp)).card : ℤ) -
            ((surf2Edges N_tot (secD tp)).card : ℤ) + ((secD tp).length : ℤ)) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      _ = ∑ _tp ∈ S_e, (1 : ℤ) := Finset.sum_congr rfl hSec1
      _ = (S_e.card : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

  have hV_int :
      (∑ tp ∈ S_e, ((surf2Verts N_tot (secD tp)).card : ℤ)) + 1 =
        ((surf2Verts N_tot D₂).card : ℤ) +
          (∑ q ∈ lkVerts, ((V_sp q).card : ℤ)) + (S_e.card : ℤ) := by
    exact_mod_cast hSum_V_nat
  have hE_int :
      ∑ tp ∈ S_e, ((surf2Edges N_tot (secD tp)).card : ℤ) =
        ((surf2Edges N_tot D₂).card : ℤ) + ∑ q ∈ lkVerts, ((V_sp q).card : ℤ) := by
    rw [← hSpokeSum] at hSum_E_nat
    exact_mod_cast hSum_E_nat
  have hF_int : (D₂.length : ℤ) = ∑ tp ∈ S_e, ((secD tp).length : ℤ) := by
    exact_mod_cast hLen_eq
  have hEuler_D₂ :
      ((surf2Verts N_tot D₂).card : ℤ) - ((surf2Edges N_tot D₂).card : ℤ) + (D₂.length : ℤ) = 1 := by
    linarith [hSum_Euler_sec, hV_int, hE_int, hF_int]

  exact ⟨hGlobConn, hAllLkConn, hEuler_D₂⟩


theorem pecs_collar_guard_vert_half_link_euler_one : ∀ {N_tot E : ℕ}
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
      π_pos '' N_pos.carrier = N_raw.carrier →
      π_pos '' N_pos.bdryCarrier = N_raw.bdryCarrier →
      (∀ t' ∈ N_pos.tets, ∃ t_r ∈ N_raw.tets, pecsTetRefinesPos π_pos t' t_r) →
      PFGSPosBdrySubdivSpec N_raw N_pos π_pos →
      PFGSFCollarData K_f N_raw N_pos u_f c_b π_raw π_pos
        cutList hLen secTris inGuard inNpos isInner B_comp →
      let T_G := @pfgsCollarTets N_tot E K_f N_raw N_pos u_f c_b π_raw π_pos
        cutList hLen secTris inGuard inNpos isInner
      ∀ e : Fin E,
        PFGSFHalfLinkDisk N_tot
          ((T_G.filter (fun t => decide (inGuard e ∈ zhTetFinset t))).map
            (fun t => zhTetFinset t \ {inGuard e})) :=
by
  intro N_tot E K_f N_raw N_pos u_f c_b π_raw π_pos cutList hLen secTris inGuard inNpos isInner
    B_comp hFC1_raw hFC1_pos hInj_pos _hImg_pos _hBdry_pos _hRef_pos hSubdiv hCol T_G e
  have hCoarseDisk :
      ∀ (r₀ r₁ r₂ : Fin N_raw.n)
        (t_r : Fin N_raw.n × Fin N_raw.n × Fin N_raw.n × Fin N_raw.n),
        N_raw.isBdryFace {r₀, r₁, r₂} →
        t_r ∈ N_raw.tets →
        (zhTetHasOrientedFace t_r r₀ r₁ r₂ = true ∨
         zhTetHasOrientedFace t_r r₀ r₂ r₁ = true) →
        let subTris := (pfgsOrientedBdryFaces N_pos).filter (fun f =>
          @decide (π_pos (Pi.single f.1 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} ∧
                   π_pos (Pi.single f.2.1 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} ∧
                   π_pos (Pi.single f.2.2 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂})
            (Classical.propDecidable _))
        let tris := subTris.map pbtcTriFinset
        tris.Nodup ∧
        (∀ s ∈ tris, s.card = 3) ∧
        PFGSFHalfLinkDisk N_pos.n tris ∧
        (∀ a b : Fin N_raw.n,
          a ≠ b →
          a ∈ ({r₀, r₁, r₂} : Finset (Fin N_raw.n)) →
          b ∈ ({r₀, r₁, r₂} : Finset (Fin N_raw.n)) →
          let ev := pfgsEdgeChain N_raw N_pos π_pos a b
          2 ≤ ev.length ∧
          ev.Nodup ∧
          (∀ h0 : 0 < ev.length, π_pos (Pi.single (ev[0]'h0) 1) = Pi.single a 1) ∧
          (∀ hm : ev.length - 1 < ev.length,
            π_pos (Pi.single (ev[ev.length - 1]'hm) 1) = Pi.single b 1) ∧
          (∀ k : ℕ, ∀ hk : k + 1 < ev.length,
            ({ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk} : Finset (Fin N_pos.n)) ∈
              surf2Edges N_pos.n tris) ∧
          (∀ s ∈ surf2Edges N_pos.n tris,
            (∀ x ∈ s, π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {a, b}) →
            ∃ k : ℕ, ∃ hk : k + 1 < ev.length,
              s = {ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk}) ∧
          (∀ v ∈ surf2Verts N_pos.n tris,
            π_pos (Pi.single v 1) ∈ zhSimplexCarrier N_raw.n {a, b} → v ∈ ev)) := by
    intro r₀ r₁ r₂ t_r hBdry ht_r hOri subTris tris
    obtain ⟨hNe, hNodup, hCard3, hMult, hBdryNe, hLkConn, hComp, hSubCarr, hImg,
      hPreToConn, hPerim⟩ :=
      (pecs_guard_coarse_face_subdiv_comb_and_edge_chain N_raw N_pos π_pos
        hFC1_raw hFC1_pos hInj_pos hSubdiv).2 r₀ r₁ r₂ t_r hBdry ht_r hOri
    have hInj_sub : Set.InjOn π_pos (surf2Carrier N_pos.n tris) :=
      fun x hx y hy hxy => hInj_pos (hSubCarr hx) (hSubCarr hy) hxy
    obtain ⟨hPre, hCapHomeo⟩ :=
      @pecs_guard_cap_simplex_compact_homeo N_pos.n N_raw.n (surf2Carrier N_pos.n tris)
        π_pos r₀ r₁ r₂ hBdry.1 hComp hInj_sub hImg
    have hGlobConn : IsSimpleGraphConn (surf2Verts N_pos.n tris) tris :=
      hPreToConn hPre
    have hEuler1 :
        ((surf2Verts N_pos.n tris).card : ℤ) - ((surf2Edges N_pos.n tris).card : ℤ) +
          (tris.length : ℤ) = 1 :=
      (fc1_surf2_sphere_or_cap_homeo_euler N_pos.n tris
        hNe hNodup hCard3 hMult hLkConn hGlobConn).2 hBdryNe hCapHomeo
    exact ⟨hNodup, hCard3, ⟨hGlobConn, hLkConn, hEuler1⟩, hPerim⟩
  obtain ⟨c_e, V_sp, E_sp, a₁, anch, secD, hD₂_eq, hEmpty, hActive, hSpokeCard, hSpokeDisj,
    hInter⟩ :=
    @pecs_guard_single_sector_half_link_and_spokes N_tot E K_f N_raw N_pos u_f c_b
      π_raw π_pos cutList hLen secTris inGuard inNpos isInner B_comp e
      hFC1_raw hFC1_pos hInj_pos hSubdiv hCol hCoarseDisk
  obtain ⟨_, _, _, hOrd, hNodupE, hCovE_all, hMultE, _, hLkSig_all, _, _, _⟩ := hCol
  rw [show ((T_G.filter (fun t => decide (inGuard e ∈ zhTetFinset t))).map
      (fun t => zhTetFinset t \ {inGuard e})) = secTris.flatMap secD from hD₂_eq]
  exact @pecs_guard_wheel_sectors_half_link_euler_one N_tot E secTris e c_e V_sp E_sp a₁ anch
    secD hOrd hNodupE (hCovE_all e) hMultE (hLkSig_all e).1 hEmpty hActive hSpokeCard
    hSpokeDisj hInter


theorem pecs_cbvh_two_reg_cycle_arc_and_cone_disk : (∀ {M : ℕ} (C : Finset (Finset (Fin M))),
      let V_C := Finset.univ.filter (fun v : Fin M => ∃ s ∈ C, v ∈ s)
      C.Nonempty →
      (∀ s ∈ C, s.card = 2) →
      (∀ x ∈ V_C, ∀ y ∈ V_C,
        Relation.ReflTransGen (fun a b => ∃ s ∈ C, a ∈ s ∧ b ∈ s) x y) →
      (∀ v ∈ V_C, (C.filter (fun s => v ∈ s)).card = 2) →
      V_C.card = C.card ∧
      ∀ (H : Finset (Finset (Fin M))) (x₁ x₂ : Fin M),
        let V_H := Finset.univ.filter (fun v : Fin M => ∃ s ∈ H, v ∈ s)
        H ⊆ C →
        x₁ ∈ V_H →
        x₂ ∈ V_H →
        x₁ ≠ x₂ →
        (∀ v ∈ V_H,
          (H.filter (fun s => v ∈ s)).card = if v = x₁ ∨ v = x₂ then 1 else 2) →
        (∀ a ∈ V_H, ∀ b ∈ V_H,
          Relation.ReflTransGen (fun p q => ∃ s ∈ H, p ∈ s ∧ q ∈ s) a b) ∧
        V_H.card = H.card + 1) ∧
    (∀ {N : ℕ} (D₂ : List (Finset (Fin N))) (C : Finset (Finset (Fin N))) (g₀ : Fin N),
      let V_C := Finset.univ.filter (fun v : Fin N => ∃ s ∈ C, v ∈ s)
      D₂.Nodup →
      C.Nonempty →
      (∀ s ∈ C, s.card = 2) →
      (∀ x ∈ V_C, ∀ y ∈ V_C,
        Relation.ReflTransGen (fun a b => ∃ s ∈ C, a ∈ s ∧ b ∈ s) x y) →
      (∀ v ∈ V_C, (C.filter (fun s => v ∈ s)).card = 2) →
      g₀ ∉ V_C →
      (∀ f : Finset (Fin N), f ∈ D₂ ↔ ∃ s ∈ C, f = insert g₀ s) →
      PFGSFHalfLinkDisk N D₂) :=
by
  have hRTG_symm : ∀ {α : Type} {R : α → α → Prop},
      (∀ x y : α, R x y → R y x) →
      ∀ {a b : α}, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
    intro α R hSymm a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail p q _ hstep ih =>
        exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (hSymm p q hstep)) ih
  have hHandshake : ∀ {m : ℕ} (K : Finset (Fin m)) (E_K : Finset (Finset (Fin m))),
      (∀ s ∈ E_K, s.card = 2) →
      (∀ s ∈ E_K, s ⊆ K) →
      (∑ v ∈ K, (E_K.filter (fun s => v ∈ s)).card) = 2 * E_K.card := by
    intro m K E_K h2 hSub
    calc
      (∑ v ∈ K, (E_K.filter (fun s => v ∈ s)).card)
          = ∑ v ∈ K, ∑ s ∈ E_K, if v ∈ s then (1 : ℕ) else 0 := by
              refine Finset.sum_congr rfl ?_
              intro v _
              exact Finset.card_filter (fun s => v ∈ s) E_K
      _ = ∑ s ∈ E_K, ∑ v ∈ K, if v ∈ s then (1 : ℕ) else 0 := Finset.sum_comm
      _ = ∑ s ∈ E_K, 2 := by
            refine Finset.sum_congr rfl ?_
            intro s hs
            have hCard : (K.filter (fun v => v ∈ s)).card =
                ∑ v ∈ K, if v ∈ s then (1 : ℕ) else 0 :=
              Finset.card_filter (fun v => v ∈ s) K
            rw [← hCard]
            have hFilterEq : K.filter (fun v => v ∈ s) = s := by
              ext v
              simp only [Finset.mem_filter]
              exact ⟨fun h => h.2, fun hv => ⟨hSub s hs hv, hv⟩⟩
            rw [hFilterEq, h2 s hs]
      _ = 2 * E_K.card := by
            rw [Finset.sum_const, smul_eq_mul]
            omega
  have hCycleCard : ∀ {m : ℕ} (C : Finset (Finset (Fin m))),
      let V_C := Finset.univ.filter (fun v : Fin m => ∃ s ∈ C, v ∈ s)
      (∀ s ∈ C, s.card = 2) →
      (∀ v ∈ V_C, (C.filter (fun s => v ∈ s)).card = 2) →
      V_C.card = C.card := by
    intro m C V_C hC_card2 hC_reg2
    have hSub_VC : ∀ s ∈ C, s ⊆ V_C := by
      intro s hs v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, s, hs, hv⟩
    have hSum1 : (∑ v ∈ V_C, (C.filter (fun s => v ∈ s)).card) = 2 * C.card :=
      hHandshake V_C C hC_card2 hSub_VC
    have hSum2 : (∑ v ∈ V_C, (C.filter (fun s => v ∈ s)).card) = V_C.card * 2 := by
      calc
        (∑ v ∈ V_C, (C.filter (fun s => v ∈ s)).card)
            = ∑ _v ∈ V_C, 2 := Finset.sum_congr rfl (fun v hv => hC_reg2 v hv)
        _ = V_C.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
    omega
  constructor
  · intro M C V_C hC_ne hC_card2 hC_conn hC_reg2
    refine ⟨hCycleCard C hC_card2 hC_reg2, ?_⟩
    intro H x₁ x₂ V_H hH_sub hx₁ hx₂ hx₁₂ hDeg_H
    have hH_card2 : ∀ s ∈ H, s.card = 2 := fun s hs => hC_card2 s (hH_sub hs)
    have hSub_VH : ∀ s ∈ H, s ⊆ V_H := by
      intro s hs v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, s, hs, hv⟩
    have hVH_sub_VC : V_H ⊆ V_C := by
      intro v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨s, hs, hv_s⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, s, hH_sub hs, hv_s⟩
    have hDeficit : ∀ (K : Finset (Fin M)), K ⊆ V_H →
        (∑ v ∈ K, (H.filter (fun s => v ∈ s)).card) +
          (K.filter (fun v => v = x₁ ∨ v = x₂)).card = 2 * K.card := by
      intro K hK
      rw [Finset.card_filter (fun v => v = x₁ ∨ v = x₂) K, ← Finset.sum_add_distrib]
      calc
        (∑ v ∈ K, ((H.filter (fun s => v ∈ s)).card + if v = x₁ ∨ v = x₂ then 1 else 0))
            = ∑ _v ∈ K, 2 := by
                refine Finset.sum_congr rfl ?_
                intro v hv
                rw [hDeg_H v (hK hv)]
                split_ifs <;> rfl
        _ = 2 * K.card := by
              rw [Finset.sum_const, smul_eq_mul]
              omega
    have hVH_card : V_H.card = H.card + 1 := by
      have hSumH : (∑ v ∈ V_H, (H.filter (fun s => v ∈ s)).card) = 2 * H.card :=
        hHandshake V_H H hH_card2 hSub_VH
      have hEndsEq : V_H.filter (fun v => v = x₁ ∨ v = x₂) = ({x₁, x₂} : Finset (Fin M)) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (hv1 | hv2)
          · rw [hv1]; exact ⟨hx₁, Or.inl rfl⟩
          · rw [hv2]; exact ⟨hx₂, Or.inr rfl⟩
      have hDefVH := hDeficit V_H Finset.Subset.rfl
      rw [hSumH, hEndsEq, Finset.card_pair hx₁₂] at hDefVH
      omega
    let R_H : Fin M → Fin M → Prop := fun p q => ∃ s ∈ H, p ∈ s ∧ q ∈ s
    have hRH_symm : ∀ p q : Fin M, R_H p q → R_H q p := by
      rintro p q ⟨s, hs, hp, hq⟩
      exact ⟨s, hs, hq, hp⟩
    have hReach_x₁ : ∀ z ∈ V_H, Relation.ReflTransGen R_H z x₁ := by
      intro z hz
      have : DecidablePred (fun w => Relation.ReflTransGen R_H z w) := Classical.decPred _
      let K_z : Finset (Fin M) := V_H.filter (fun w => Relation.ReflTransGen R_H z w)
      have hKz_sub : K_z ⊆ V_H := Finset.filter_subset _ V_H
      have hz_Kz : z ∈ K_z := Finset.mem_filter.mpr ⟨hz, Relation.ReflTransGen.refl⟩
      have hEdgeClosed : ∀ s ∈ H, ∀ v ∈ K_z, v ∈ s → s ⊆ K_z := by
        intro s hs v hv hv_s w hw_s
        have hzv : Relation.ReflTransGen R_H z v := (Finset.mem_filter.mp hv).2
        have hvw : R_H v w := ⟨s, hs, hv_s, hw_s⟩
        exact Finset.mem_filter.mpr ⟨hSub_VH s hs hw_s, Relation.ReflTransGen.tail hzv hvw⟩
      let E_z : Finset (Finset (Fin M)) := H.filter (fun s => s ⊆ K_z)
      let O_z : Finset (Fin M) := K_z.filter (fun v => v = x₁ ∨ v = x₂)
      have hEz_card2 : ∀ s ∈ E_z, s.card = 2 :=
        fun s hs => hH_card2 s (Finset.mem_filter.mp hs).1
      have hEz_sub : ∀ s ∈ E_z, s ⊆ K_z :=
        fun s hs => (Finset.mem_filter.mp hs).2
      have hDegEq_Kz : ∀ v ∈ K_z,
          (H.filter (fun s => v ∈ s)).card = (E_z.filter (fun s => v ∈ s)).card := by
        intro v hv
        congr 1
        ext s
        simp only [E_z, Finset.mem_filter]
        exact ⟨fun ⟨hsH, hvs⟩ => ⟨⟨hsH, hEdgeClosed s hsH v hv hvs⟩, hvs⟩,
               fun ⟨⟨hsH, _⟩, hvs⟩ => ⟨hsH, hvs⟩⟩
      have hSumKz : (∑ v ∈ K_z, (H.filter (fun s => v ∈ s)).card) = 2 * E_z.card := by
        calc
          (∑ v ∈ K_z, (H.filter (fun s => v ∈ s)).card)
              = ∑ v ∈ K_z, (E_z.filter (fun s => v ∈ s)).card :=
                  Finset.sum_congr rfl (fun v hv => hDegEq_Kz v hv)
          _ = 2 * E_z.card := hHandshake K_z E_z hEz_card2 hEz_sub
      have hParityKz : 2 * E_z.card + O_z.card = 2 * K_z.card := by
        have hDef := hDeficit K_z hKz_sub
        dsimp only [O_z]
        rw [← hSumKz]
        exact hDef
      have hOz_sub : O_z ⊆ ({x₁, x₂} : Finset (Fin M)) := by
        intro v hv
        rcases (Finset.mem_filter.mp hv).2 with hv1 | hv2
        · rw [hv1]; exact Finset.mem_insert_self x₁ {x₂}
        · rw [hv2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂)
      have hOz_le : O_z.card ≤ 2 := by
        calc
          O_z.card ≤ ({x₁, x₂} : Finset (Fin M)).card := Finset.card_le_card hOz_sub
          _ = 2 := Finset.card_pair hx₁₂
      have hOz_cases : O_z.card = 0 ∨ O_z.card = 2 := by omega
      rcases hOz_cases with hOz0 | hOz2
      · exfalso
        have hOz_empty : O_z = ∅ := Finset.card_eq_zero.mp hOz0
        have hSat : ∀ v ∈ K_z, H.filter (fun s => v ∈ s) = C.filter (fun s => v ∈ s) := by
          intro v hv
          have hv_not_end : ¬ (v = x₁ ∨ v = x₂) := by
            intro hEnd
            have hv_Oz : v ∈ O_z := Finset.mem_filter.mpr ⟨hv, hEnd⟩
            rw [hOz_empty] at hv_Oz
            simp at hv_Oz
          have hDegH2 : (H.filter (fun s => v ∈ s)).card = 2 := by
            have hd := hDeg_H v (hKz_sub hv)
            simp only [hv_not_end, ↓reduceIte] at hd
            exact hd
          have hDegC2 : (C.filter (fun s => v ∈ s)).card = 2 :=
            hC_reg2 v (hVH_sub_VC (hKz_sub hv))
          exact Finset.eq_of_subset_of_card_le
            (Finset.filter_subset_filter _ hH_sub) (by omega)
        have hC_closed : ∀ {w : Fin M},
            Relation.ReflTransGen (fun a b => ∃ s ∈ C, a ∈ s ∧ b ∈ s) z w → w ∈ K_z := by
          intro w hWalk
          induction hWalk with
          | refl => exact hz_Kz
          | @tail p q _ hstep ih =>
              rcases hstep with ⟨s, hsC, hp_s, hq_s⟩
              have hs_filtC : s ∈ C.filter (fun s' => p ∈ s') :=
                Finset.mem_filter.mpr ⟨hsC, hp_s⟩
              rw [← hSat p ih] at hs_filtC
              exact hEdgeClosed s (Finset.mem_filter.mp hs_filtC).1 p ih hp_s hq_s
        have hx₁_Kz : x₁ ∈ K_z :=
          hC_closed (hC_conn z (hVH_sub_VC hz) x₁ (hVH_sub_VC hx₁))
        have hx₁_Oz : x₁ ∈ O_z := Finset.mem_filter.mpr ⟨hx₁_Kz, Or.inl rfl⟩
        rw [hOz_empty] at hx₁_Oz
        simp at hx₁_Oz
      · have hOz_eq : O_z = ({x₁, x₂} : Finset (Fin M)) := by
          refine Finset.eq_of_subset_of_card_le hOz_sub ?_
          rw [Finset.card_pair hx₁₂, hOz2]
        have hx₁_Oz : x₁ ∈ O_z := by
          rw [hOz_eq]
          exact Finset.mem_insert_self x₁ {x₂}
        have hx₁_Kz : x₁ ∈ K_z := (Finset.mem_filter.mp hx₁_Oz).1
        exact (Finset.mem_filter.mp hx₁_Kz).2
    refine ⟨?_, hVH_card⟩
    intro a ha b hb
    exact Relation.ReflTransGen.trans (hReach_x₁ a ha) (hRTG_symm hRH_symm (hReach_x₁ b hb))
  · intro N D₂ C g₀ V_C hNodup hC_ne hC_card2 hC_conn hC_reg2 hg₀ hD₂_mem
    have hVC_card : V_C.card = C.card := hCycleCard C hC_card2 hC_reg2
    have hg₀_not_s : ∀ {s : Finset (Fin N)}, s ∈ C → g₀ ∉ s := by
      intro s hs hg₀_s
      exact hg₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ g₀, s, hs, hg₀_s⟩)
    have hv_ne_g₀ : ∀ {v : Fin N}, v ∈ V_C → v ≠ g₀ := by
      intro v hv hEq
      exact hg₀ (hEq ▸ hv)
    rcases hC_ne with ⟨s₀, hs₀⟩
    have hs₀_pos : 0 < s₀.card := by
      have := hC_card2 s₀ hs₀
      omega
    rcases Finset.card_pos.mp hs₀_pos with ⟨v₀, hv₀_s₀⟩
    have hVC_ne : V_C.Nonempty :=
      ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, s₀, hs₀, hv₀_s₀⟩⟩
    have hVerts_eq : surf2Verts N D₂ = insert g₀ V_C := by
      ext v
      simp only [surf2Verts, V_C, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, hD₂_mem]
      constructor
      · rintro ⟨f, ⟨s, hs, rfl⟩, hv_f⟩
        rcases Finset.mem_insert.mp hv_f with hvg | hv_s
        · exact Or.inl hvg
        · exact Or.inr ⟨s, hs, hv_s⟩
      · rintro (hvg | ⟨s, hs, hv_s⟩)
        · rw [hvg]
          exact ⟨insert g₀ s₀, ⟨s₀, hs₀, rfl⟩, Finset.mem_insert_self g₀ s₀⟩
        · exact ⟨insert g₀ s, ⟨s, hs, rfl⟩, Finset.mem_insert_of_mem hv_s⟩
    have hVerts_card : (surf2Verts N D₂).card = C.card + 1 := by
      rw [hVerts_eq, Finset.card_insert_of_notMem hg₀, hVC_card]
    have hToFinset_eq : D₂.toFinset = C.image (insert g₀) := by
      ext f
      simp only [List.mem_toFinset, Finset.mem_image, hD₂_mem, eq_comm]
    have hInjOn_ins : Set.InjOn (insert g₀) (C : Set (Finset (Fin N))) := by
      intro s₁ hs₁ s₂ hs₂ hEq
      have h1 : (insert g₀ s₁).erase g₀ = s₁ := Finset.erase_insert (hg₀_not_s hs₁)
      have h2 : (insert g₀ s₂).erase g₀ = s₂ := Finset.erase_insert (hg₀_not_s hs₂)
      rw [← h1, hEq, h2]
    have hLen_eq : D₂.length = C.card := by
      rw [← List.toFinset_card_of_nodup hNodup, hToFinset_eq,
        Finset.card_image_of_injOn hInjOn_ins]
    let E_spoke : Finset (Finset (Fin N)) :=
      V_C.image (fun v => ({g₀, v} : Finset (Fin N)))
    have hEdges_eq : surf2Edges N D₂ = C ∪ E_spoke := by
      ext e
      simp only [surf2Edges, E_spoke, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_image, hD₂_mem]
      constructor
      · rintro ⟨he2, f, ⟨s, hs, rfl⟩, he_sub⟩
        by_cases hg₀_e : g₀ ∈ e
        · right
          have hCard1 : (e.erase g₀).card = 1 := by
            rw [Finset.card_erase_of_mem hg₀_e, he2]
          rcases Finset.card_eq_one.mp hCard1 with ⟨v, hv_er⟩
          have hv_mem_er : v ∈ e.erase g₀ := by
            rw [hv_er]
            exact Finset.mem_singleton_self v
          have hv_ne : v ≠ g₀ := (Finset.mem_erase.mp hv_mem_er).1
          have hv_e : v ∈ e := (Finset.mem_erase.mp hv_mem_er).2
          have hv_s : v ∈ s := by
            rcases Finset.mem_insert.mp (he_sub hv_e) with hEq | hIn
            · exact False.elim (hv_ne hEq)
            · exact hIn
          have hv_VC : v ∈ V_C := Finset.mem_filter.mpr ⟨Finset.mem_univ v, s, hs, hv_s⟩
          refine ⟨v, hv_VC, ?_⟩
          have hInsEr : insert g₀ (e.erase g₀) = e := Finset.insert_erase hg₀_e
          rw [hv_er] at hInsEr
          exact hInsEr
        · left
          have he_sub_s : e ⊆ s := by
            intro x hx
            rcases Finset.mem_insert.mp (he_sub hx) with hxg | hx_s
            · exact False.elim (hg₀_e (hxg ▸ hx))
            · exact hx_s
          have he_eq_s : e = s :=
            Finset.eq_of_subset_of_card_le he_sub_s (by rw [he2, hC_card2 s hs])
          exact he_eq_s ▸ hs
      · rintro (he_C | ⟨v, hv_VC, rfl⟩)
        · exact ⟨hC_card2 e he_C, insert g₀ e, ⟨e, he_C, rfl⟩, Finset.subset_insert g₀ e⟩
        · rcases (Finset.mem_filter.mp hv_VC).2 with ⟨s, hs, hv_s⟩
          refine ⟨Finset.card_pair (hv_ne_g₀ hv_VC).symm, insert g₀ s, ⟨s, hs, rfl⟩, ?_⟩
          exact Finset.insert_subset_insert g₀ (Finset.singleton_subset_iff.mpr hv_s)
    have hDisj_edges : Disjoint C E_spoke := by
      refine Finset.disjoint_left.mpr ?_
      intro s hs_C hs_sp
      rcases Finset.mem_image.mp hs_sp with ⟨v, _, rfl⟩
      exact hg₀_not_s hs_C (Finset.mem_insert_self g₀ {v})
    have hSpoke_inj : Function.Injective (fun v : Fin N => ({g₀, v} : Finset (Fin N))) := by
      intro v₁ v₂ hEq
      dsimp only at hEq
      have h1 : v₁ ∈ ({g₀, v₂} : Finset (Fin N)) := by
        rw [← hEq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
      have h2 : v₂ ∈ ({g₀, v₁} : Finset (Fin N)) := by
        rw [hEq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂)
      rcases Finset.mem_insert.mp h1 with hv1g | hv12
      · rcases Finset.mem_insert.mp h2 with hv2g | hv21
        · exact hv1g.trans hv2g.symm
        · exact (Finset.mem_singleton.mp hv21).symm
      · exact Finset.mem_singleton.mp hv12
    have hEdges_card : (surf2Edges N D₂).card = 2 * C.card := by
      rw [hEdges_eq, Finset.card_union_of_disjoint hDisj_edges,
        Finset.card_image_of_injective V_C hSpoke_inj, hVC_card]
      omega
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨⟨g₀, by rw [hVerts_eq]; exact Finset.mem_insert_self g₀ V_C⟩, ?_⟩
      let R_D : Fin N → Fin N → Prop := fun a b => ∃ f ∈ D₂, a ∈ f ∧ b ∈ f
      have hRD_symm : ∀ a b : Fin N, R_D a b → R_D b a := by
        rintro a b ⟨f, hf, ha, hb⟩
        exact ⟨f, hf, hb, ha⟩
      have hFrom_g₀ : ∀ u ∈ surf2Verts N D₂, Relation.ReflTransGen R_D g₀ u := by
        intro u hu
        rw [hVerts_eq, Finset.mem_insert] at hu
        rcases hu with hug | hu_VC
        · rw [hug]
        · rcases (Finset.mem_filter.mp hu_VC).2 with ⟨s, hs, hu_s⟩
          have hf_mem : insert g₀ s ∈ D₂ := (hD₂_mem (insert g₀ s)).mpr ⟨s, hs, rfl⟩
          exact Relation.ReflTransGen.single
            ⟨insert g₀ s, hf_mem, Finset.mem_insert_self g₀ s, Finset.mem_insert_of_mem hu_s⟩
      intro u hu v hv
      exact Relation.ReflTransGen.trans (hRTG_symm hRD_symm (hFrom_g₀ u hu)) (hFrom_g₀ v hv)
    · intro w hw
      rw [hVerts_eq, Finset.mem_insert] at hw
      rcases hw with hwg | hw_VC
      · rw [hwg]
        intro lkE lkV
        have hLkE_g₀ : ∀ s' : Finset (Fin N), s' ∈ lkE ↔ s' ∈ C := by
          intro s'
          dsimp only [lkE]
          simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, hD₂_mem]
          constructor
          · rintro ⟨f, ⟨⟨s, hs, rfl⟩, _⟩, rfl⟩
            rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert (hg₀_not_s hs)]
            exact hs
          · intro hs
            refine ⟨insert g₀ s', ⟨⟨s', hs, rfl⟩, Finset.mem_insert_self g₀ s'⟩, ?_⟩
            rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert (hg₀_not_s hs)]
        have hLkV_eq : lkV = V_C := by
          ext u
          simp only [lkV, V_C, Finset.mem_filter, Finset.mem_univ, true_and]
          exact exists_congr fun s => and_congr_left fun _ => hLkE_g₀ s
        refine ⟨hLkV_eq ▸ hVC_ne, ?_⟩
        intro u hu v hv
        have hPush : ∀ {x y : Fin N},
            Relation.ReflTransGen (fun a b => ∃ s ∈ C, a ∈ s ∧ b ∈ s) x y →
            Relation.ReflTransGen (fun a b => ∃ s ∈ lkE, a ∈ s ∧ b ∈ s) x y := by
          intro x y hWalk
          induction hWalk with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hstep ih =>
              rcases hstep with ⟨s, hsC, ha_s, hb_s⟩
              exact Relation.ReflTransGen.tail ih ⟨s, (hLkE_g₀ s).mpr hsC, ha_s, hb_s⟩
        exact hPush (hC_conn u (hLkV_eq ▸ hu) v (hLkV_eq ▸ hv))
      · intro lkE lkV
        have hw_ne_g₀ : w ≠ g₀ := hv_ne_g₀ hw_VC
        have hHub : ∀ s' ∈ lkE, g₀ ∈ s' := by
          intro s' hs'
          dsimp only [lkE] at hs'
          rcases List.mem_map.mp hs' with ⟨f, hf_filt, rfl⟩
          have hf_D₂ : f ∈ D₂ := (List.mem_filter.mp hf_filt).1
          rcases (hD₂_mem f).mp hf_D₂ with ⟨s, _, rfl⟩
          exact Finset.mem_sdiff.mpr
            ⟨Finset.mem_insert_self g₀ s, Finset.notMem_singleton.mpr hw_ne_g₀.symm⟩
        rcases (Finset.mem_filter.mp hw_VC).2 with ⟨s₁, hs₁_C, hw_s₁⟩
        have hf₁_D₂ : insert g₀ s₁ ∈ D₂ := (hD₂_mem (insert g₀ s₁)).mpr ⟨s₁, hs₁_C, rfl⟩
        have hf₁_filt : insert g₀ s₁ ∈ D₂.filter (fun f => decide (w ∈ f)) :=
          List.mem_filter.mpr ⟨hf₁_D₂, decide_eq_true (Finset.mem_insert_of_mem hw_s₁)⟩
        have hs₁'_lkE : (insert g₀ s₁) \ {w} ∈ lkE :=
          List.mem_map.mpr ⟨insert g₀ s₁, hf₁_filt, rfl⟩
        have hg₀_lkV : g₀ ∈ lkV :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ g₀, (insert g₀ s₁) \ {w}, hs₁'_lkE,
            hHub _ hs₁'_lkE⟩
        let R_lk : Fin N → Fin N → Prop := fun a b => ∃ s ∈ lkE, a ∈ s ∧ b ∈ s
        have hRlk_symm : ∀ a b : Fin N, R_lk a b → R_lk b a := by
          rintro a b ⟨s, hs, ha, hb⟩
          exact ⟨s, hs, hb, ha⟩
        have hFrom_hub : ∀ u ∈ lkV, Relation.ReflTransGen R_lk g₀ u := by
          intro u hu
          rcases (Finset.mem_filter.mp hu).2 with ⟨s', hs'_lkE, hu_s'⟩
          exact Relation.ReflTransGen.single ⟨s', hs'_lkE, hHub s' hs'_lkE, hu_s'⟩
        refine ⟨⟨g₀, hg₀_lkV⟩, ?_⟩
        intro u hu v hv
        exact Relation.ReflTransGen.trans (hRTG_symm hRlk_symm (hFrom_hub u hu)) (hFrom_hub v hv)
    · rw [hVerts_card, hEdges_card, hLen_eq]
      omega


theorem pecs_cbvh_pos_bdry_cycle_and_edge_chain_unord : ∀ (N_raw N_pos : ZHCombMan3)
      (π_pos : (Fin N_pos.n → ℝ) →ₗ[ℝ] (Fin N_raw.n → ℝ)),
      IsFC1CombMan3 N_raw →
      IsFC1CombMan3 N_pos →
      Set.InjOn π_pos N_pos.carrier →
      PFGSPosBdrySubdivSpec N_raw N_pos π_pos →
      (((pfgsOrientedBdryFaces N_pos).map pbtcTriFinset).Nodup ∧
       ∀ F : Finset (Fin N_pos.n),
         N_pos.isBdryFace F ↔
           ∃ f' ∈ pfgsOrientedBdryFaces N_pos, pbtcTriFinset f' = F) ∧
      (∀ u : Fin N_pos.n,
        (∃ f_N : Finset (Fin N_pos.n), N_pos.isBdryFace f_N ∧ u ∈ f_N) →
        let lk_N := (N_pos.tets.filter (fun t => decide (u ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {u})
        let C_u := surf2BdryEdges N_pos.n lk_N
        let V_Cu := Finset.univ.filter (fun x : Fin N_pos.n => ∃ e_c ∈ C_u, x ∈ e_c)
        C_u.Nonempty ∧
        (∀ e_c : Finset (Fin N_pos.n),
          e_c ∈ C_u ↔ (e_c.card = 2 ∧ u ∉ e_c ∧ N_pos.isBdryFace (insert u e_c))) ∧
        (∀ x ∈ V_Cu, ∀ y ∈ V_Cu,
          Relation.ReflTransGen (fun a b => ∃ e_c ∈ C_u, a ∈ e_c ∧ b ∈ e_c) x y) ∧
        (∀ x ∈ V_Cu, (C_u.filter (fun e_c => x ∈ e_c)).card = 2)) ∧
      (∀ r₁ r₂ : Fin N_raw.n, r₁ ≠ r₂ →
        pfgsEdgeChain N_raw N_pos π_pos r₁ r₂ =
          (pfgsEdgeChain N_raw N_pos π_pos r₂ r₁).reverse) ∧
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
                {ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk})) :=
by
  intro N_raw N_pos π_pos hFC1_raw hFC1_pos hInj_pos hSubdiv
  
  have hCardLe3 : ∀ {m : ℕ} (a b c : Fin m), ({a, b, c} : Finset (Fin m)).card ≤ 3 := by
    intro m a b c
    have h1 := Finset.card_insert_le a ({b, c} : Finset (Fin m))
    have h2 := Finset.card_insert_le b ({c} : Finset (Fin m))
    have h3 : ({c} : Finset (Fin m)).card = 1 := Finset.card_singleton c
    omega
  
  have hTetFaces : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m),
      (zhTetFinset t).card = 4 →
      (((pfgsTetOrientedFaces t).map pbtcTriFinset).Nodup ∧
       ∀ F : Finset (Fin m), F ⊆ zhTetFinset t → F.card = 3 →
         ∃ f' ∈ pfgsTetOrientedFaces t, pbtcTriFinset f' = F) := by
    rintro m ⟨v₀, v₁, v₂, v₃⟩ hcard₀
    have hcard : ({v₀, v₁, v₂, v₃} : Finset (Fin m)).card = 4 := hcard₀
    have hv01 : v₀ ≠ v₁ := by
      rintro rfl
      have heq : ({v₀, v₀, v₂, v₃} : Finset (Fin m)) = {v₀, v₂, v₃} := by ext x; simp
      rw [heq] at hcard
      have := hCardLe3 v₀ v₂ v₃; omega
    have hv02 : v₀ ≠ v₂ := by
      rintro rfl
      have heq : ({v₀, v₁, v₀, v₃} : Finset (Fin m)) = {v₀, v₁, v₃} := by ext x; simp; tauto
      rw [heq] at hcard
      have := hCardLe3 v₀ v₁ v₃; omega
    have hv03 : v₀ ≠ v₃ := by
      rintro rfl
      have heq : ({v₀, v₁, v₂, v₀} : Finset (Fin m)) = {v₀, v₁, v₂} := by ext x; simp; tauto
      rw [heq] at hcard
      have := hCardLe3 v₀ v₁ v₂; omega
    have hv12 : v₁ ≠ v₂ := by
      rintro rfl
      have heq : ({v₀, v₁, v₁, v₃} : Finset (Fin m)) = {v₀, v₁, v₃} := by ext x; simp
      rw [heq] at hcard
      have := hCardLe3 v₀ v₁ v₃; omega
    have hv13 : v₁ ≠ v₃ := by
      rintro rfl
      have heq : ({v₀, v₁, v₂, v₁} : Finset (Fin m)) = {v₀, v₁, v₂} := by ext x; simp; tauto
      rw [heq] at hcard
      have := hCardLe3 v₀ v₁ v₂; omega
    have hv23 : v₂ ≠ v₃ := by
      rintro rfl
      have heq : ({v₀, v₁, v₂, v₂} : Finset (Fin m)) = {v₀, v₁, v₂} := by ext x; simp
      rw [heq] at hcard
      have := hCardLe3 v₀ v₁ v₂; omega
    constructor
    · dsimp only [pfgsTetOrientedFaces, List.map, pbtcTriFinset]
      rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
      simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or, List.nodup_singleton, and_true]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · intro h
        have hm : v₀ ∈ ({v₀, v₃, v₂} : Finset (Fin m)) := by simp
        rw [← h] at hm; simp [hv01, hv02, hv03] at hm
      · intro h
        have hm : v₀ ∈ ({v₀, v₁, v₃} : Finset (Fin m)) := by simp
        rw [← h] at hm; simp [hv01, hv02, hv03] at hm
      · intro h
        have hm : v₀ ∈ ({v₀, v₂, v₁} : Finset (Fin m)) := by simp
        rw [← h] at hm; simp [hv01, hv02, hv03] at hm
      · intro h
        have hm : v₁ ∈ ({v₀, v₁, v₃} : Finset (Fin m)) := by simp
        rw [← h] at hm; simp [hv01.symm, hv13, hv12] at hm
      · intro h
        have hm : v₁ ∈ ({v₀, v₂, v₁} : Finset (Fin m)) := by simp
        rw [← h] at hm; simp [hv01.symm, hv13, hv12] at hm
      · intro h
        have hm : v₂ ∈ ({v₀, v₂, v₁} : Finset (Fin m)) := by simp
        rw [← h] at hm; simp [hv02.symm, hv12.symm, hv23] at hm
    · intro F hF_sub hF_card
      have hsdiff_card : (zhTetFinset (v₀, v₁, v₂, v₃) \ F).card = 1 := by
        have hadd := Finset.card_sdiff_add_card_eq_card hF_sub
        omega
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hsdiff_card
      have hw_mem : w ∈ zhTetFinset (v₀, v₁, v₂, v₃) \ F := by
        rw [hw_eq]; exact Finset.mem_singleton_self w
      rcases Finset.mem_sdiff.mp hw_mem with ⟨hw_tet, hw_notF⟩
      have hF_iff : ∀ x : Fin m, x ∈ F ↔ (x ∈ zhTetFinset (v₀, v₁, v₂, v₃) ∧ x ≠ w) := by
        intro x; constructor
        · intro hx; exact ⟨hF_sub hx, fun hxw => hw_notF (hxw ▸ hx)⟩
        · rintro ⟨hx_tet, hxw⟩
          by_contra hx_notF
          have hx_sd : x ∈ zhTetFinset (v₀, v₁, v₂, v₃) \ F :=
            Finset.mem_sdiff.mpr ⟨hx_tet, hx_notF⟩
          rw [hw_eq, Finset.mem_singleton] at hx_sd
          exact hxw hx_sd
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hw_tet hF_iff
      rcases hw_tet with rfl | rfl | rfl | rfl
      · refine ⟨(v₁, v₂, v₃), by simp [pfgsTetOrientedFaces], ?_⟩
        ext x; rw [hF_iff x]
        simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact ⟨by tauto, hv01.symm⟩
          · exact ⟨by tauto, hv02.symm⟩
          · exact ⟨by tauto, hv03.symm⟩
        · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
          · exact absurd rfl hne
          · tauto
          · tauto
          · tauto
      · refine ⟨(v₀, v₃, v₂), by simp [pfgsTetOrientedFaces], ?_⟩
        ext x; rw [hF_iff x]
        simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact ⟨by tauto, hv01⟩
          · exact ⟨by tauto, hv13.symm⟩
          · exact ⟨by tauto, hv12.symm⟩
        · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
          · tauto
          · exact absurd rfl hne
          · tauto
          · tauto
      · refine ⟨(v₀, v₁, v₃), by simp [pfgsTetOrientedFaces], ?_⟩
        ext x; rw [hF_iff x]
        simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact ⟨by tauto, hv02⟩
          · exact ⟨by tauto, hv12⟩
          · exact ⟨by tauto, hv23.symm⟩
        · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
          · tauto
          · tauto
          · exact absurd rfl hne
          · tauto
      · refine ⟨(v₀, v₂, v₁), by simp [pfgsTetOrientedFaces], ?_⟩
        ext x; rw [hF_iff x]
        simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact ⟨by tauto, hv03⟩
          · exact ⟨by tauto, hv23⟩
          · exact ⟨by tauto, hv13⟩
        · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
          · tauto
          · tauto
          · tauto
          · exact absurd rfl hne
  
  have hBaryPair : ∀ {r_a r_b : Fin N_raw.n} (hab : r_a ≠ r_b) (w : Fin N_raw.n → ℝ),
      w ∈ zhSimplexCarrier N_raw.n {r_a, r_b} → w r_a + w r_b = 1 := by
    intro r_a r_b hab w hw
    rcases hw with ⟨_, hsum, hsupp⟩
    have hsub : ∑ i ∈ ({r_a, r_b} : Finset (Fin N_raw.n)), w i = ∑ i : Fin N_raw.n, w i :=
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hsupp i hi)
    rw [Finset.sum_pair hab] at hsub
    linarith
  
  have hConj1 : ((pfgsOrientedBdryFaces N_pos).map pbtcTriFinset).Nodup ∧
      ∀ F : Finset (Fin N_pos.n),
        N_pos.isBdryFace F ↔
          ∃ f' ∈ pfgsOrientedBdryFaces N_pos, pbtcTriFinset f' = F := by
    let p_bdry : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n → Bool :=
      fun f => @decide (N_pos.isBdryFace {f.1, f.2.1, f.2.2}) (Classical.propDecidable _)
    have hFaceSub : ∀ (t : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n × Fin N_pos.n)
        (f' : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n),
        f' ∈ pfgsTetOrientedFaces t → pbtcTriFinset f' ⊆ zhTetFinset t := by
      intro t f' hf'
      simp only [pfgsTetOrientedFaces, List.mem_cons, List.mem_nil_iff, or_false] at hf'
      rcases hf' with rfl | rfl | rfl | rfl <;>
        intro x hx <;>
        (simp only [pbtcTriFinset, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
    constructor
    · change (((N_pos.tets.flatMap pfgsTetOrientedFaces).filter p_bdry).map pbtcTriFinset).Nodup
      rw [List.filter_flatMap, List.map_flatMap]
      refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
      · intro t ht
        exact ((hTetFaces t (hFC1_pos.2.2.1 t ht)).1).sublist
          (List.Sublist.map pbtcTriFinset List.filter_sublist)
      · have hTetsNodup : N_pos.tets.Nodup := List.Nodup.of_map zhTetFinset hFC1_pos.2.1
        refine hTetsNodup.pairwise_of_forall_ne ?_
        intro t₁ ht₁ t₂ ht₂ ht_ne F hF₁ hF₂
        obtain ⟨f₁, hf₁_filt, rfl⟩ := List.mem_map.mp hF₁
        obtain ⟨f₂, hf₂_filt, hF_eq⟩ := List.mem_map.mp hF₂
        obtain ⟨hf₁_tet, hf₁_bdry⟩ := List.mem_filter.mp hf₁_filt
        obtain ⟨hf₂_tet, _⟩ := List.mem_filter.mp hf₂_filt
        have hBdryF : N_pos.isBdryFace (pbtcTriFinset f₁) :=
          @of_decide_eq_true _ (Classical.propDecidable _) hf₁_bdry
        have hSub₁ : pbtcTriFinset f₁ ⊆ zhTetFinset t₁ := hFaceSub t₁ f₁ hf₁_tet
        have hSub₂ : pbtcTriFinset f₁ ⊆ zhTetFinset t₂ := hF_eq ▸ hFaceSub t₂ f₂ hf₂_tet
        obtain ⟨t₀, ht₀_eq⟩ := List.length_eq_one_iff.mp hBdryF.2
        have ht₁_mem : t₁ ∈ N_pos.tets.filter (fun t => decide (pbtcTriFinset f₁ ⊆ zhTetFinset t)) :=
          List.mem_filter.mpr ⟨ht₁, decide_eq_true hSub₁⟩
        have ht₂_mem : t₂ ∈ N_pos.tets.filter (fun t => decide (pbtcTriFinset f₁ ⊆ zhTetFinset t)) :=
          List.mem_filter.mpr ⟨ht₂, decide_eq_true hSub₂⟩
        rw [ht₀_eq, List.mem_singleton] at ht₁_mem ht₂_mem
        exact ht_ne (ht₁_mem.trans ht₂_mem.symm)
    · intro F
      constructor
      · intro hBdryF
        obtain ⟨t₀, ht₀_eq⟩ := List.length_eq_one_iff.mp hBdryF.2
        have ht₀_mem : t₀ ∈ N_pos.tets.filter (fun t => decide (F ⊆ zhTetFinset t)) := by
          rw [ht₀_eq]; exact List.mem_singleton.mpr rfl
        obtain ⟨ht₀_in, ht₀_sub⟩ := List.mem_filter.mp ht₀_mem
        have hF_sub : F ⊆ zhTetFinset t₀ := of_decide_eq_true ht₀_sub
        obtain ⟨f', hf'_tet, hf'_eq⟩ :=
          (hTetFaces t₀ (hFC1_pos.2.2.1 t₀ ht₀_in)).2 F hF_sub hBdryF.1
        refine ⟨f', ?_, hf'_eq⟩
        change f' ∈ (N_pos.tets.flatMap pfgsTetOrientedFaces).filter p_bdry
        have hBdry_f' : N_pos.isBdryFace {f'.1, f'.2.1, f'.2.2} := by
          change N_pos.isBdryFace (pbtcTriFinset f')
          rwa [hf'_eq]
        refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨t₀, ht₀_in, hf'_tet⟩, ?_⟩
        exact @decide_eq_true _ (Classical.propDecidable _) hBdry_f'
      · rintro ⟨f', hf'_mem, rfl⟩
        obtain ⟨_, hf'_bdry⟩ := List.mem_filter.mp hf'_mem
        exact @of_decide_eq_true _ (Classical.propDecidable _) hf'_bdry
  
  have hConj2 : ∀ u : Fin N_pos.n,
      (∃ f_N : Finset (Fin N_pos.n), N_pos.isBdryFace f_N ∧ u ∈ f_N) →
      let lk_N := (N_pos.tets.filter (fun t => decide (u ∈ zhTetFinset t))).map
        (fun t => zhTetFinset t \ {u})
      let C_u := surf2BdryEdges N_pos.n lk_N
      let V_Cu := Finset.univ.filter (fun x : Fin N_pos.n => ∃ e_c ∈ C_u, x ∈ e_c)
      C_u.Nonempty ∧
      (∀ e_c : Finset (Fin N_pos.n),
        e_c ∈ C_u ↔ (e_c.card = 2 ∧ u ∉ e_c ∧ N_pos.isBdryFace (insert u e_c))) ∧
      (∀ x ∈ V_Cu, ∀ y ∈ V_Cu,
        Relation.ReflTransGen (fun a b => ∃ e_c ∈ C_u, a ∈ e_c ∧ b ∈ e_c) x y) ∧
      (∀ x ∈ V_Cu, (C_u.filter (fun e_c => x ∈ e_c)).card = 2) := by
    intro u hu_bdry
    dsimp only
    let lk_N := (N_pos.tets.filter (fun t => decide (u ∈ zhTetFinset t))).map
      (fun t => zhTetFinset t \ {u})
    let C_u := surf2BdryEdges N_pos.n lk_N
    let V_Cu := Finset.univ.filter (fun x : Fin N_pos.n => ∃ e_c ∈ C_u, x ∈ e_c)
    obtain ⟨hDisk, hBdryE_iff, _⟩ := (hFC1_pos.2.2.2.2.2.2 u).2 hu_bdry
    refine ⟨hDisk.2.2.2.2.2.2.1, hBdryE_iff, ?_, ?_⟩
    · intro x hx y hy
      have hx' : ∃ e_c ∈ C_u, x ∈ e_c := (Finset.mem_filter.mp hx).2
      have hy' : ∃ e_c ∈ C_u, y ∈ e_c := (Finset.mem_filter.mp hy).2
      exact hDisk.2.2.2.2.2.2.2.1 x hx' y hy'
    · intro x hx
      obtain ⟨e₀, he₀_Cu, hx_e₀⟩ := (Finset.mem_filter.mp hx).2
      have he₀_edges : e₀ ∈ surf2Edges N_pos.n lk_N := (Finset.mem_filter.mp he₀_Cu).1
      obtain ⟨_, f₀, hf₀_lk, he₀_sub⟩ := (Finset.mem_filter.mp he₀_edges).2
      have hx_verts : x ∈ surf2Verts N_pos.n lk_N :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, f₀, hf₀_lk, he₀_sub hx_e₀⟩
      let lkEdges_x := (lk_N.filter (fun f => decide (x ∈ f))).map (fun f => f \ {x})
      let lkVerts_x := Finset.univ.filter (fun y : Fin N_pos.n => ∃ s ∈ lkEdges_x, y ∈ s)
      let D₁_x := lkVerts_x.filter
        (fun y => (lkEdges_x.filter (fun s => decide (y ∈ s))).length = 1)
      have hD₁_card : D₁_x.card = 2 :=
        ((hDisk.2.2.2.2.1 x hx_verts).2.1 ⟨e₀, he₀_Cu, hx_e₀⟩).1
      have hLenEq : ∀ y : Fin N_pos.n, y ≠ x →
          (lkEdges_x.filter (fun s => decide (y ∈ s))).length =
            (lk_N.filter (fun f => decide ({x, y} ⊆ f))).length := by
        intro y hyx
        dsimp only [lkEdges_x]
        rw [List.filter_map, List.length_map, List.filter_filter]
        congr 1
        refine List.filter_congr ?_
        intro f _
        apply Bool.eq_iff_iff.mpr
        simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
          Finset.mem_sdiff, Finset.mem_singleton, Finset.insert_subset_iff,
          Finset.singleton_subset_iff]
        exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, hyx⟩, h.1⟩⟩
      have hD₁_iff : ∀ y : Fin N_pos.n, y ∈ D₁_x ↔ (y ≠ x ∧ ({x, y} : Finset (Fin N_pos.n)) ∈ C_u) := by
        intro y
        constructor
        · intro hyD
          obtain ⟨hy_lkV, hy_len1⟩ := Finset.mem_filter.mp hyD
          obtain ⟨s, hs_lkE, hy_s⟩ := (Finset.mem_filter.mp hy_lkV).2
          obtain ⟨f, hf_filt, rfl⟩ := List.mem_map.mp hs_lkE
          obtain ⟨hf_lk, hx_f_dec⟩ := List.mem_filter.mp hf_filt
          have hx_f : x ∈ f := of_decide_eq_true hx_f_dec
          obtain ⟨hy_f, hy_not_x⟩ := Finset.mem_sdiff.mp hy_s
          have hyx : y ≠ x := fun h => hy_not_x (Finset.mem_singleton.mpr h)
          have hxy : x ≠ y := hyx.symm
          have hpair_sub : ({x, y} : Finset (Fin N_pos.n)) ⊆ f :=
            Finset.insert_subset_iff.mpr ⟨hx_f, Finset.singleton_subset_iff.mpr hy_f⟩
          have hpair_edges : ({x, y} : Finset (Fin N_pos.n)) ∈ surf2Edges N_pos.n lk_N :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hxy, f, hf_lk, hpair_sub⟩
          have hpair_len1 : (lk_N.filter (fun f => decide ({x, y} ⊆ f))).length = 1 := by
            rw [← hLenEq y hyx]; exact hy_len1
          exact ⟨hyx, Finset.mem_filter.mpr ⟨hpair_edges, hpair_len1⟩⟩
        · rintro ⟨hyx, hpair_Cu⟩
          obtain ⟨hpair_edges, hpair_len1⟩ := Finset.mem_filter.mp hpair_Cu
          obtain ⟨_, f, hf_lk, hpair_sub⟩ := (Finset.mem_filter.mp hpair_edges).2
          have hx_f : x ∈ f := hpair_sub (Finset.mem_insert_self x {y})
          have hy_f : y ∈ f := hpair_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
          have hs_lkE : f \ {x} ∈ lkEdges_x :=
            List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf_lk, decide_eq_true hx_f⟩, rfl⟩
          have hy_s : y ∈ f \ {x} :=
            Finset.mem_sdiff.mpr ⟨hy_f, Finset.mem_singleton.not.mpr hyx⟩
          have hy_lkV : y ∈ lkVerts_x :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ y, f \ {x}, hs_lkE, hy_s⟩
          refine Finset.mem_filter.mpr ⟨hy_lkV, ?_⟩
          rw [hLenEq y hyx]; exact hpair_len1
      have hImgEq : C_u.filter (fun e_c => x ∈ e_c) =
          D₁_x.image (fun y => ({x, y} : Finset (Fin N_pos.n))) := by
        ext e_c
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨he_Cu, hx_ec⟩
          have he_card2 : e_c.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he_Cu).1).2.1
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he_card2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx_ec
          rcases hx_ec with rfl | rfl
          · exact ⟨b, (hD₁_iff b).mpr ⟨hab.symm, he_Cu⟩, rfl⟩
          · rw [Finset.pair_comm a x] at he_Cu ⊢
            exact ⟨a, (hD₁_iff a).mpr ⟨hab, he_Cu⟩, rfl⟩
        · rintro ⟨y, hyD, rfl⟩
          exact ⟨((hD₁_iff y).mp hyD).2, Finset.mem_insert_self x {y}⟩
      have hInjPair : Set.InjOn (fun y : Fin N_pos.n => ({x, y} : Finset (Fin N_pos.n))) D₁_x := by
        intro y₁ hy₁ y₂ _ hEq
        dsimp only at hEq
        have hy₁_ne : y₁ ≠ x := ((hD₁_iff y₁).mp hy₁).1
        have hmem : y₁ ∈ ({x, y₁} : Finset (Fin N_pos.n)) :=
          Finset.mem_insert_of_mem (Finset.mem_singleton_self y₁)
        rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · exact absurd rfl hy₁_ne
        · rfl
      rw [hImgEq, Finset.card_image_of_injOn hInjPair, hD₁_card]
  
  have hConj3 : ∀ r₁ r₂ : Fin N_raw.n, r₁ ≠ r₂ →
      pfgsEdgeChain N_raw N_pos π_pos r₁ r₂ =
        (pfgsEdgeChain N_raw N_pos π_pos r₂ r₁).reverse := by
    intro r₁ r₂ hr₁₂
    let p₁₂ : Fin N_pos.n → Bool := fun x =>
      @decide ((∃ f : Finset (Fin N_pos.n), N_pos.isBdryFace f ∧ x ∈ f) ∧
        π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂})
        (Classical.propDecidable _)
    let p₂₁ : Fin N_pos.n → Bool := fun x =>
      @decide ((∃ f : Finset (Fin N_pos.n), N_pos.isBdryFace f ∧ x ∈ f) ∧
        π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₂, r₁})
        (Classical.propDecidable _)
    let L := (List.finRange N_pos.n).filter p₁₂
    have hL_eq : (List.finRange N_pos.n).filter p₂₁ = L := by
      refine List.filter_congr ?_
      intro x _
      dsimp only [p₁₂, p₂₁]
      apply decide_eq_decide.mpr
      rw [Finset.pair_comm r₂ r₁]
    let le₂ : Fin N_pos.n → Fin N_pos.n → Bool := fun x y =>
      @decide ((π_pos (Pi.single x 1)) r₂ ≤ (π_pos (Pi.single y 1)) r₂)
        (Classical.propDecidable _)
    let le₁ : Fin N_pos.n → Fin N_pos.n → Bool := fun x y =>
      @decide ((π_pos (Pi.single x 1)) r₁ ≤ (π_pos (Pi.single y 1)) r₁)
        (Classical.propDecidable _)
    change L.mergeSort le₂ = (((List.finRange N_pos.n).filter p₂₁).mergeSort le₁).reverse
    rw [hL_eq]
    have hMemL : ∀ z ∈ L,
        Pi.single z (1 : ℝ) ∈ N_pos.carrier ∧
        (π_pos (Pi.single z 1)) r₁ + (π_pos (Pi.single z 1)) r₂ = 1 ∧
        (∀ i : Fin N_raw.n, i ∉ ({r₁, r₂} : Finset (Fin N_raw.n)) →
          (π_pos (Pi.single z 1)) i = 0) := by
      intro z hz
      obtain ⟨_, hz_p⟩ := List.mem_filter.mp hz
      obtain ⟨⟨f, hf_bdry, hz_f⟩, hz_carr⟩ :=
        @of_decide_eq_true _ (Classical.propDecidable _) hz_p
      obtain ⟨t, ht_eq⟩ := List.length_eq_one_iff.mp hf_bdry.2
      have ht_mem : t ∈ N_pos.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
        rw [ht_eq]; exact List.mem_singleton.mpr rfl
      obtain ⟨ht_in, ht_sub_dec⟩ := List.mem_filter.mp ht_mem
      have hz_tet : z ∈ zhTetFinset t := (of_decide_eq_true ht_sub_dec) hz_f
      have hz_Npos : Pi.single z (1 : ℝ) ∈ N_pos.carrier := by
        refine ⟨t, ht_in, ?_, ?_, ?_⟩
        · intro j
          by_cases hjz : j = z
          · subst hjz; rw [Pi.single_eq_same]; norm_num
          · rw [Pi.single_eq_of_ne hjz]
        · exact Fintype.sum_pi_single' z (1 : ℝ)
        · intro j hj_not
          have hjz : j ≠ z := fun h => hj_not (h ▸ hz_tet)
          exact Pi.single_eq_of_ne hjz 1
      exact ⟨hz_Npos, hBaryPair hr₁₂ _ hz_carr, hz_carr.2.2⟩
    let R : Fin N_pos.n → Fin N_pos.n → Prop :=
      fun x y => (π_pos (Pi.single x 1)) r₂ ≤ (π_pos (Pi.single y 1)) r₂
    have hPerm₁₂ : (L.mergeSort le₂).Perm L := List.mergeSort_perm L le₂
    have hPerm₂₁ : (L.mergeSort le₁).Perm L := List.mergeSort_perm L le₁
    have hPermBoth : (L.mergeSort le₂).Perm (L.mergeSort le₁).reverse :=
      hPerm₁₂.trans (hPerm₂₁.symm.trans (List.reverse_perm _).symm)
    have hPair₁₂ : List.Pairwise R (L.mergeSort le₂) := by
      have hp := @List.pairwise_mergeSort (Fin N_pos.n) le₂
        (fun a b c hab hbc =>
          @decide_eq_true _ (Classical.propDecidable _)
            (le_trans (@of_decide_eq_true _ (Classical.propDecidable _) hab)
                      (@of_decide_eq_true _ (Classical.propDecidable _) hbc)))
        (fun a b => by
          rcases le_total ((π_pos (Pi.single a 1)) r₂) ((π_pos (Pi.single b 1)) r₂) with h | h
          · rw [show le₂ a b = true from @decide_eq_true _ (Classical.propDecidable _) h]; rfl
          · rw [show le₂ b a = true from @decide_eq_true _ (Classical.propDecidable _) h,
                Bool.or_true])
        L
      exact hp.imp (fun h => @of_decide_eq_true _ (Classical.propDecidable _) h)
    have hPair₂₁_rev : List.Pairwise R (L.mergeSort le₁).reverse := by
      have hp₁ := @List.pairwise_mergeSort (Fin N_pos.n) le₁
        (fun a b c hab hbc =>
          @decide_eq_true _ (Classical.propDecidable _)
            (le_trans (@of_decide_eq_true _ (Classical.propDecidable _) hab)
                      (@of_decide_eq_true _ (Classical.propDecidable _) hbc)))
        (fun a b => by
          rcases le_total ((π_pos (Pi.single a 1)) r₁) ((π_pos (Pi.single b 1)) r₁) with h | h
          · rw [show le₁ a b = true from @decide_eq_true _ (Classical.propDecidable _) h]; rfl
          · rw [show le₁ b a = true from @decide_eq_true _ (Classical.propDecidable _) h,
                Bool.or_true])
        L
      have hp₁_rev : List.Pairwise (fun a b => le₁ b a = true) (L.mergeSort le₁).reverse :=
        List.pairwise_reverse.mpr hp₁
      refine List.Pairwise.imp_of_mem ?_ hp₁_rev
      intro a b ha hb hba
      have haL : a ∈ L := hPerm₂₁.mem_iff.mp (List.mem_reverse.mp ha)
      have hbL : b ∈ L := hPerm₂₁.mem_iff.mp (List.mem_reverse.mp hb)
      have hba' : (π_pos (Pi.single b 1)) r₁ ≤ (π_pos (Pi.single a 1)) r₁ :=
        @of_decide_eq_true _ (Classical.propDecidable _) hba
      have hsum_a := (hMemL a haL).2.1
      have hsum_b := (hMemL b hbL).2.1
      dsimp only [R]
      linarith
    refine List.Perm.eq_of_pairwise ?_ hPair₁₂ hPair₂₁_rev hPermBoth
    intro a b ha hb hab hba
    have haL : a ∈ L := hPerm₁₂.mem_iff.mp ha
    have hbL : b ∈ L := hPerm₂₁.mem_iff.mp (List.mem_reverse.mp hb)
    obtain ⟨ha_carr, ha_sum, ha_zero⟩ := hMemL a haL
    obtain ⟨hb_carr, hb_sum, hb_zero⟩ := hMemL b hbL
    have hr₂_eq : (π_pos (Pi.single a 1)) r₂ = (π_pos (Pi.single b 1)) r₂ :=
      le_antisymm hab hba
    have hr₁_eq : (π_pos (Pi.single a 1)) r₁ = (π_pos (Pi.single b 1)) r₁ := by linarith
    have hw_eq : π_pos (Pi.single a (1 : ℝ)) = π_pos (Pi.single b (1 : ℝ)) := by
      funext i
      by_cases hi₁ : i = r₁
      · subst hi₁; exact hr₁_eq
      · by_cases hi₂ : i = r₂
        · subst hi₂; exact hr₂_eq
        · have hi_not : i ∉ ({r₁, r₂} : Finset (Fin N_raw.n)) := by
            simp [hi₁, hi₂]
          exact (ha_zero i hi_not).trans (hb_zero i hi_not).symm
    have hsingle_eq := hInj_pos ha_carr hb_carr hw_eq
    by_contra hab_ne
    have heval := congrFun hsingle_eq a
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hab_ne] at heval
    exact one_ne_zero heval
  
  have hConj4 : ∀ (F_r : Finset (Fin N_raw.n)) (r_p r_q : Fin N_raw.n),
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
              {ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk}) := by
    have hPosCase : ∀ (F_r : Finset (Fin N_raw.n)) (r_s r_a r_b : Fin N_raw.n)
        (t_r : Fin N_raw.n × Fin N_raw.n × Fin N_raw.n × Fin N_raw.n),
        F_r = {r_s, r_a, r_b} →
        N_raw.isBdryFace F_r →
        t_r ∈ N_raw.tets →
        zhTetHasOrientedFace t_r r_s r_a r_b = true →
        let ev := pfgsEdgeChain N_raw N_pos π_pos r_a r_b
        2 ≤ ev.length ∧
        ev.Nodup ∧
        (∀ h0 : 0 < ev.length, π_pos (Pi.single (ev[0]'h0) 1) = Pi.single r_a 1) ∧
        (∀ hm : ev.length - 1 < ev.length,
          π_pos (Pi.single (ev[ev.length - 1]'hm) 1) = Pi.single r_b 1) ∧
        (∀ k : ℕ, ∀ hk : k + 1 < ev.length,
          (π_pos (Pi.single (ev[k]'(Nat.lt_of_succ_lt hk)) 1)) r_b <
            (π_pos (Pi.single (ev[k + 1]'hk) 1)) r_b) ∧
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
            π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r_a, r_b} →
            π_pos (Pi.single y 1) ∈ zhSimplexCarrier N_raw.n {r_a, r_b} →
            ∃ k : ℕ, ∃ hk : k + 1 < ev.length,
              ({x, y} : Finset (Fin N_pos.n)) =
                {ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk}) := by
      intro F_r r_s r_a r_b t_r hFr_eq hBdry_Fr ht_r hOri
      dsimp only
      obtain ⟨hc1, hc2, hc3, hc4, hc5, _, hc7, hc8⟩ :=
        hSubdiv.2.2.2.2 r_s r_a r_b t_r (hFr_eq ▸ hBdry_Fr) ht_r hOri
      refine ⟨hc1, hc2, hc3, hc4, hc5, ?_, ?_⟩
      · intro k hk
        obtain ⟨f', ⟨hf'_filt, hDir⟩, _⟩ := hc7 k hk
        obtain ⟨hf'_mem, hf'_supp_dec⟩ := List.mem_filter.mp hf'_filt
        have hf'_supp := @of_decide_eq_true _ (Classical.propDecidable _) hf'_supp_dec
        refine ⟨f', hf'_mem, hFr_eq.symm ▸ hf'_supp, ?_⟩
        have hDir' := of_decide_eq_true hDir
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton]
        rcases hDir' with ⟨he₀, he₁⟩ | ⟨he₀, he₁⟩ | ⟨he₀, he₁⟩ <;>
          rcases hz with rfl | rfl
        · left; exact he₀
        · right; left; exact he₁
        · right; left; exact he₀
        · right; right; exact he₁
        · right; right; exact he₀
        · left; exact he₁
      · intro f' hf'_mem hf'_supp x hx y hy hxy hx_ab hy_ab
        have hf'_filt : f' ∈ (pfgsOrientedBdryFaces N_pos).filter (fun f =>
            @decide (∀ z ∈ [f.1, f.2.1, f.2.2],
              π_pos (Pi.single z 1) ∈ zhSimplexCarrier N_raw.n {r_s, r_a, r_b})
              (Classical.propDecidable _)) :=
          List.mem_filter.mpr ⟨hf'_mem,
            @decide_eq_true _ (Classical.propDecidable _) (hFr_eq ▸ hf'_supp)⟩
        have hDirSymm : pbtcTriHasDirEdge f' x y = true ∨ pbtcTriHasDirEdge f' y x = true := by
          simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact absurd rfl hxy
          · left; simp [pbtcTriHasDirEdge]
          · right; simp [pbtcTriHasDirEdge]
          · right; simp [pbtcTriHasDirEdge]
          · exact absurd rfl hxy
          · left; simp [pbtcTriHasDirEdge]
          · left; simp [pbtcTriHasDirEdge]
          · right; simp [pbtcTriHasDirEdge]
          · exact absurd rfl hxy
        rcases hDirSymm with hXY | hYX
        · obtain ⟨k, hk, rfl, rfl⟩ := hc8 f' hf'_filt x y hXY hx_ab hy_ab
          exact ⟨k, hk, rfl⟩
        · obtain ⟨k, hk, rfl, rfl⟩ := hc8 f' hf'_filt y x hYX hy_ab hx_ab
          exact ⟨k, hk, Finset.pair_comm _ _⟩
    have getElem_of_eq : ∀ {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂) (i : ℕ)
        (hi : i < l₁.length), l₁[i]'hi = l₂[i]'(h ▸ hi) := by
      rintro _ _ _ rfl _ _; rfl
    have getElem_of_idx : ∀ {α : Type} (l : List α) {i j : ℕ} (h : i = j)
        (hi : i < l.length), l[i]'hi = l[j]'(h ▸ hi) := by
      rintro _ _ _ _ rfl _; rfl
    intro F_r r_p r_q hBdry_Fr hrp hrq hpq
    dsimp only
    have hpq_sub : ({r_p, r_q} : Finset (Fin N_raw.n)) ⊆ F_r :=
      Finset.insert_subset_iff.mpr ⟨hrp, Finset.singleton_subset_iff.mpr hrq⟩
    have hpq_card : ({r_p, r_q} : Finset (Fin N_raw.n)).card = 2 := Finset.card_pair hpq
    have hsdiff_card : (F_r \ {r_p, r_q}).card = 1 := by
      have hadd := Finset.card_sdiff_add_card_eq_card hpq_sub
      have hFr3 := hBdry_Fr.1
      omega
    obtain ⟨r_s, hrs_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have hrs_mem : r_s ∈ F_r \ {r_p, r_q} := by
      rw [hrs_eq]; exact Finset.mem_singleton_self r_s
    obtain ⟨hrs, hrs_not⟩ := Finset.mem_sdiff.mp hrs_mem
    have hsp : r_s ≠ r_p := by rintro rfl; exact hrs_not (by simp)
    have hsq : r_s ≠ r_q := by rintro rfl; exact hrs_not (by simp)
    have hFr_spq : F_r = {r_s, r_p, r_q} := by
      rw [← Finset.sdiff_union_of_subset hpq_sub, hrs_eq]
      ext x; simp; tauto
    have hFr_sqp : F_r = {r_s, r_q, r_p} := by
      rw [hFr_spq]; ext x; simp; tauto
    obtain ⟨t_r, ht_r_eq⟩ := List.length_eq_one_iff.mp hBdry_Fr.2
    have ht_r_mem : t_r ∈ N_raw.tets.filter (fun t => decide (F_r ⊆ zhTetFinset t)) := by
      rw [ht_r_eq]; exact List.mem_singleton.mpr rfl
    obtain ⟨ht_r, ht_r_sub_dec⟩ := List.mem_filter.mp ht_r_mem
    have hFr_sub_tr : F_r ⊆ zhTetFinset t_r := of_decide_eq_true ht_r_sub_dec
    obtain ⟨f_face, hf_face_mem, hf_face_eq⟩ :=
      (hTetFaces t_r (hFC1_raw.2.2.1 t_r ht_r)).2 F_r hFr_sub_tr hBdry_Fr.1
    have hCycle3 : ∀ (a b c : Fin N_raw.n),
        ({a, b, c} : Finset (Fin N_raw.n)) = F_r →
        zhEvenCycle3 a b c r_s r_p r_q = true ∨ zhEvenCycle3 a b c r_s r_q r_p = true := by
      intro a b c hEq
      have hs' : r_s = a ∨ r_s = b ∨ r_s = c := by
        have : r_s ∈ ({a, b, c} : Finset (Fin N_raw.n)) := hEq.symm ▸ hrs
        simpa using this
      have hp' : r_p = a ∨ r_p = b ∨ r_p = c := by
        have : r_p ∈ ({a, b, c} : Finset (Fin N_raw.n)) := hEq.symm ▸ hrp
        simpa using this
      have hq' : r_q = a ∨ r_q = b ∨ r_q = c := by
        have : r_q ∈ ({a, b, c} : Finset (Fin N_raw.n)) := hEq.symm ▸ hrq
        simpa using this
      rcases hs' with rfl | rfl | rfl <;>
        rcases hp' with rfl | rfl | rfl <;>
        rcases hq' with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hsp
        | exact absurd rfl hsq
        | exact absurd rfl hpq
        | simp [zhEvenCycle3]
    have hOriDichot : zhTetHasOrientedFace t_r r_s r_p r_q = true ∨
        zhTetHasOrientedFace t_r r_s r_q r_p = true := by
      simp only [pfgsTetOrientedFaces, List.mem_cons, List.mem_nil_iff, or_false] at hf_face_mem
      rcases hf_face_mem with rfl | rfl | rfl | rfl
      · rcases hCycle3 t_r.2.1 t_r.2.2.1 t_r.2.2.2 hf_face_eq with h | h
        · left; simp [zhTetHasOrientedFace, h]
        · right; simp [zhTetHasOrientedFace, h]
      · rcases hCycle3 t_r.1 t_r.2.2.2 t_r.2.2.1 hf_face_eq with h | h
        · left; simp [zhTetHasOrientedFace, h]
        · right; simp [zhTetHasOrientedFace, h]
      · rcases hCycle3 t_r.1 t_r.2.1 t_r.2.2.2 hf_face_eq with h | h
        · left; simp [zhTetHasOrientedFace, h]
        · right; simp [zhTetHasOrientedFace, h]
      · rcases hCycle3 t_r.1 t_r.2.2.1 t_r.2.1 hf_face_eq with h | h
        · left; simp [zhTetHasOrientedFace, h]
        · right; simp [zhTetHasOrientedFace, h]
    rcases hOriDichot with hOriPos | hOriNeg
    · exact hPosCase F_r r_s r_p r_q t_r hFr_spq hBdry_Fr ht_r hOriPos
    · have hPosRev := hPosCase F_r r_s r_q r_p t_r hFr_sqp hBdry_Fr ht_r hOriNeg
      set ev := pfgsEdgeChain N_raw N_pos π_pos r_p r_q with hev_def
      set ev' := pfgsEdgeChain N_raw N_pos π_pos r_q r_p with hev'_def
      obtain ⟨h1', h2', h3', h4', h5', h6', h7'⟩ := hPosRev
      have hEv_eq : ev = ev'.reverse := hConj3 r_p r_q hpq
      have hLen_eq : ev.length = ev'.length := by rw [hEv_eq, List.length_reverse]
      have hGetRev : ∀ (i : ℕ) (hi : i < ev.length) (hi' : ev'.length - 1 - i < ev'.length),
          ev[i]'hi = ev'[ev'.length - 1 - i]'hi' := by
        intro i hi hi'
        have hstep1 := getElem_of_eq hEv_eq i hi
        have hstep2 := List.getElem_reverse (hEv_eq ▸ hi)
        exact hstep1.trans hstep2
      have hMemEv'_sum : ∀ z ∈ ev',
          (π_pos (Pi.single z 1)) r_q + (π_pos (Pi.single z 1)) r_p = 1 := by
        intro z hz
        rw [hev'_def] at hz
        have hz_filt : z ∈ (List.finRange N_pos.n).filter (fun x =>
            @decide ((∃ f : Finset (Fin N_pos.n), N_pos.isBdryFace f ∧ x ∈ f) ∧
              π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r_q, r_p})
              (Classical.propDecidable _)) :=
          (List.mergeSort_perm _ _).mem_iff.mp hz
        obtain ⟨_, hz_dec⟩ := List.mem_filter.mp hz_filt
        have hz_carr := (@of_decide_eq_true _ (Classical.propDecidable _) hz_dec).2
        exact hBaryPair hpq.symm _ hz_carr
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · omega
      · rw [hEv_eq, List.nodup_reverse]
        exact h2'
      · intro h0
        have hm' : ev'.length - 1 < ev'.length := by omega
        have hidx : ev'.length - 1 - 0 = ev'.length - 1 := by omega
        have helem : ev[0]'h0 = ev'[ev'.length - 1]'hm' :=
          (hGetRev 0 h0 (by omega)).trans (getElem_of_idx ev' hidx (by omega))
        rw [helem]
        exact h4' hm'
      · intro hm
        have h0' : 0 < ev'.length := by omega
        have hidx : ev'.length - 1 - (ev.length - 1) = 0 := by omega
        have helem : ev[ev.length - 1]'hm = ev'[0]'h0' :=
          (hGetRev (ev.length - 1) hm (by omega)).trans (getElem_of_idx ev' hidx (by omega))
        rw [helem]
        exact h3' h0'
      · intro k hk
        set k' : ℕ := ev'.length - 2 - k with hk'_def
        have hk' : k' + 1 < ev'.length := by omega
        have hidx₀ : ev'.length - 1 - k = k' + 1 := by omega
        have hidx₁ : ev'.length - 1 - (k + 1) = k' := by omega
        have helem₀ : ev[k]'(Nat.lt_of_succ_lt hk) = ev'[k' + 1]'hk' :=
          (hGetRev k (Nat.lt_of_succ_lt hk) (by omega)).trans
            (getElem_of_idx ev' hidx₀ (by omega))
        have helem₁ : ev[k + 1]'hk = ev'[k']'(Nat.lt_of_succ_lt hk') :=
          (hGetRev (k + 1) hk (by omega)).trans
            (getElem_of_idx ev' hidx₁ (by omega))
        rw [helem₀, helem₁]
        have hlt_rp := h5' k' hk'
        have hsum₀ := hMemEv'_sum (ev'[k']'(Nat.lt_of_succ_lt hk')) (List.getElem_mem _)
        have hsum₁ := hMemEv'_sum (ev'[k' + 1]'hk') (List.getElem_mem _)
        linarith
      · intro k hk
        set k' : ℕ := ev'.length - 2 - k with hk'_def
        have hk' : k' + 1 < ev'.length := by omega
        have hidx₀ : ev'.length - 1 - k = k' + 1 := by omega
        have hidx₁ : ev'.length - 1 - (k + 1) = k' := by omega
        have helem₀ : ev[k]'(Nat.lt_of_succ_lt hk) = ev'[k' + 1]'hk' :=
          (hGetRev k (Nat.lt_of_succ_lt hk) (by omega)).trans
            (getElem_of_idx ev' hidx₀ (by omega))
        have helem₁ : ev[k + 1]'hk = ev'[k']'(Nat.lt_of_succ_lt hk') :=
          (hGetRev (k + 1) hk (by omega)).trans
            (getElem_of_idx ev' hidx₁ (by omega))
        obtain ⟨f', hf'_mem, hf'_supp, hf'_sub⟩ := h6' k' hk'
        refine ⟨f', hf'_mem, hf'_supp, ?_⟩
        rw [helem₀, helem₁, Finset.pair_comm]
        exact hf'_sub
      · intro f' hf'_mem hf'_supp x hx y hy hxy hx_pq hy_pq
        have hx_qp : π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r_q, r_p} := by
          rwa [Finset.pair_comm r_q r_p]
        have hy_qp : π_pos (Pi.single y 1) ∈ zhSimplexCarrier N_raw.n {r_q, r_p} := by
          rwa [Finset.pair_comm r_q r_p]
        obtain ⟨k', hk', hpair_eq⟩ := h7' f' hf'_mem hf'_supp x hx y hy hxy hx_qp hy_qp
        set k : ℕ := ev'.length - 2 - k' with hk_def
        have hk : k + 1 < ev.length := by omega
        have hidx₀ : ev'.length - 1 - k = k' + 1 := by omega
        have hidx₁ : ev'.length - 1 - (k + 1) = k' := by omega
        have helem₀ : ev[k]'(Nat.lt_of_succ_lt hk) = ev'[k' + 1]'hk' :=
          (hGetRev k (Nat.lt_of_succ_lt hk) (by omega)).trans
            (getElem_of_idx ev' hidx₀ (by omega))
        have helem₁ : ev[k + 1]'hk = ev'[k']'(Nat.lt_of_succ_lt hk') :=
          (hGetRev (k + 1) hk (by omega)).trans
            (getElem_of_idx ev' hidx₁ (by omega))
        refine ⟨k, hk, ?_⟩
        rw [helem₀, helem₁, Finset.pair_comm (ev'[k' + 1]'hk')]
        exact hpair_eq
  exact ⟨hConj1, hConj2, hConj3, hConj4⟩

