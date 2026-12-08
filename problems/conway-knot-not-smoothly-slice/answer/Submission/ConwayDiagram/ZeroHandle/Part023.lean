import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part021
import Submission.ConwayDiagram.ZeroHandle.Part022

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem zh_unordered_edge_wall_fan_strips : WindingEngineSpec →
    ∀ (N_base : ℕ) (O_B : Set (Fin N_base → ℝ)) (K K₁ : ZHLoopMan3 N_base)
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
      ∃ (wallTris : Fin K₁.n → Bool → List (R3 × R3 × R3))
        (Ψ_wall : Fin K₁.n → Bool → R3 → (Fin K₁.n → ℝ))
        (rimSegs : Fin K₁.n → Bool →
          List ((ℝ × ℝ) × (ℝ × ℝ) × Finset (Fin K₁.n) × Finset (Fin K₁.n))),
        ZHValidWallFanFamily K₁ DVerts qPos dTris g₁ sideOfTet dStarVerts
          wallTris Ψ_wall rimSegs :=
by
  intro _hWind N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁ sideOfTet dStarVerts puncData hConf hSide
  classical

  have hTetCard4 : ∀ t₁ ∈ K₁.tets, (tetFinset t₁).card = 4 :=
    hConf.2.2.2.2.2.2.2.1
  have hSqTri : IsSquareTri2 (dTris.map (fun τ => (qPos τ.1, qPos τ.2.1, qPos τ.2.2))) :=
    hConf.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hDVertsIff : ∀ u : Fin K₁.n, u ∈ DVerts ↔ ∃ τ ∈ dTris, u ∈ dTriFinset τ :=
    hConf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdTriG1 : ∀ τ ∈ dTris, K₁.isSimplexOf (dTriFinset τ) ∧ ¬ K₁.isBdryFace (dTriFinset τ) ∧
      ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
        g₁ (α • qPos τ.1 + β • qPos τ.2.1 + γ • qPos τ.2.2) =
          α • simpBarycenter K₁.n {τ.1} + β • simpBarycenter K₁.n {τ.2.1} +
            γ • simpBarycenter K₁.n {τ.2.2} :=
    hConf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hFull1D : ∀ u ∈ DVerts, ∀ v ∈ DVerts, u ≠ v → K₁.isSimplexOf {u, v} →
      ∃ τ ∈ dTris, ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ :=
    hConf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hVertBdryIff : ∀ u ∈ DVerts,
      (∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ u ∈ f) ↔
        max (|(qPos u).1|) (|(qPos u).2|) = 1 :=
    hConf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

  have hdStar := hSide.2.1
  have hChains : ZHValidEdgeHalfChainSpec K₁ DVerts dTris sideOfTet :=
    zh_unordered_disk_edge_barycentric_half_chains
      N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁ sideOfTet dStarVerts puncData hConf hSide
  have hSector :=
    zh_star_sector_subdiv_polygon_pos_oriented_simple
      N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁ sideOfTet dStarVerts puncData hConf hSide
  clear hConf hSide _hWind

  have hHeadDEq : ∀ {α : Type} (L : List α) (d : α) (h0 : 0 < L.length), L.headD d = L[0]'h0 := by
    intro α L d h0
    cases L with
    | nil => simp at h0
    | cons _ _ => rfl

  
  have hFlattenPair : ∀ {α : Type} (P : α → α → Prop) (blocks : List (List α)),
      (∀ x y, P x y → P y x) →
      (∀ r : Fin blocks.length, ∀ i j : Fin (blocks[r.val]'r.isLt).length, i ≠ j →
        P ((blocks[r.val]'r.isLt)[i.val]'i.isLt) ((blocks[r.val]'r.isLt)[j.val]'j.isLt)) →
      (∀ r₁ r₂ : Fin blocks.length, r₁ ≠ r₂ →
        ∀ x ∈ blocks[r₁.val]'r₁.isLt, ∀ y ∈ blocks[r₂.val]'r₂.isLt, P x y) →
      ∀ i j : Fin blocks.flatten.length, i ≠ j →
        P (blocks.flatten[i.val]'i.isLt) (blocks.flatten[j.val]'j.isLt) := by
    intro α P blocks hSymm
    induction blocks with
    | nil =>
        intro _ _ i
        exact Fin.elim0 i
    | cons B bs ih =>
        intro hIn hCross i j hij
        have hi_app : i.val < B.length + bs.flatten.length := by
          simpa only [List.flatten_cons, List.length_append] using i.isLt
        have hj_app : j.val < B.length + bs.flatten.length := by
          simpa only [List.flatten_cons, List.length_append] using j.isLt
        change P ((B ++ bs.flatten)[i.val]'i.isLt) ((B ++ bs.flatten)[j.val]'j.isLt)
        by_cases hiB : i.val < B.length
        · rw [List.getElem_append_left hiB]
          by_cases hjB : j.val < B.length
          · rw [List.getElem_append_left hjB]
            refine hIn ⟨0, by simp⟩ ⟨i.val, hiB⟩ ⟨j.val, hjB⟩ ?_
            intro hEq
            have hv := congrArg (@Fin.val _) hEq
            exact hij (Fin.ext hv)
          · have hj_ge : B.length ≤ j.val := Nat.le_of_not_lt hjB
            rw [List.getElem_append_right hj_ge]
            have hy_mem : bs.flatten[j.val - B.length]'(by omega) ∈ bs.flatten :=
              List.getElem_mem _
            obtain ⟨B₂, hB₂_mem, hy_B₂⟩ := List.mem_flatten.mp hy_mem
            obtain ⟨r₂, hr₂, rfl⟩ := List.mem_iff_getElem.mp hB₂_mem
            exact hCross ⟨0, by simp⟩ ⟨r₂ + 1, by simp [hr₂]⟩
              (by intro hEq; have hv := congrArg (@Fin.val _) hEq; dsimp at hv; omega)
              _ (List.getElem_mem _) _ hy_B₂
        · have hi_ge : B.length ≤ i.val := Nat.le_of_not_lt hiB
          rw [List.getElem_append_right hi_ge]
          by_cases hjB : j.val < B.length
          · rw [List.getElem_append_left hjB]
            have hx_mem : bs.flatten[i.val - B.length]'(by omega) ∈ bs.flatten :=
              List.getElem_mem _
            obtain ⟨B₁, hB₁_mem, hx_B₁⟩ := List.mem_flatten.mp hx_mem
            obtain ⟨r₁, hr₁, rfl⟩ := List.mem_iff_getElem.mp hB₁_mem
            exact hSymm _ _ (hCross ⟨0, by simp⟩ ⟨r₁ + 1, by simp [hr₁]⟩
              (by intro hEq; have hv := congrArg (@Fin.val _) hEq; dsimp at hv; omega)
              _ (List.getElem_mem _) _ hx_B₁)
          · have hj_ge : B.length ≤ j.val := Nat.le_of_not_lt hjB
            rw [List.getElem_append_right hj_ge]
            refine ih
              (fun r i' j' hne => hIn ⟨r.val + 1, by simp [r.isLt]⟩ i' j' hne)
              (fun r₁ r₂ hne => hCross ⟨r₁.val + 1, by simp [r₁.isLt]⟩
                ⟨r₂.val + 1, by simp [r₂.isLt]⟩
                (fun hEq => hne (Fin.ext (by
                  have hv := congrArg (@Fin.val _) hEq; dsimp at hv; omega))))
              ⟨i.val - B.length, by omega⟩
              ⟨j.val - B.length, by omega⟩ ?_
            intro hEq
            have hv := congrArg (@Fin.val _) hEq
            dsimp at hv
            exact hij (Fin.ext (by omega))

  have hFlattenChain : ∀ {α : Type} (Adj : α → α → Prop) (blocks : List (List α)),
      (∀ B ∈ blocks, B ≠ []) →
      (∀ B ∈ blocks, ∀ k : ℕ, ∀ hk : k + 1 < B.length,
        Adj (B[k]'(Nat.lt_of_succ_lt hk)) (B[k + 1]'hk)) →
      (∀ r : ℕ, ∀ hr : r + 1 < blocks.length,
        let B₀ := blocks[r]'(Nat.lt_of_succ_lt hr)
        let B₁ := blocks[r + 1]'hr
        ∀ h0 : 0 < B₀.length, ∀ h1 : 0 < B₁.length,
          Adj (B₀[B₀.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one)) (B₁[0]'h1)) →
      (blocks ≠ [] → blocks.flatten ≠ []) ∧
      (∀ hb : 0 < blocks.length, ∀ h0 : 0 < (blocks[0]'hb).length,
        ∀ hf : 0 < blocks.flatten.length,
        blocks.flatten[0]'hf = (blocks[0]'hb)[0]'h0) ∧
      (∀ hb : 0 < blocks.length,
        let BL := blocks[blocks.length - 1]'(Nat.sub_lt hb Nat.zero_lt_one)
        ∀ hL : 0 < BL.length, ∀ hf : 0 < blocks.flatten.length,
        blocks.flatten[blocks.flatten.length - 1]'(Nat.sub_lt hf Nat.zero_lt_one) =
          BL[BL.length - 1]'(Nat.sub_lt hL Nat.zero_lt_one)) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < blocks.flatten.length,
        Adj (blocks.flatten[k]'(Nat.lt_of_succ_lt hk)) (blocks.flatten[k + 1]'hk)) := by
    intro α Adj blocks
    induction blocks with
    | nil =>
        intro _ _ _
        refine ⟨fun h => absurd rfl h, fun hb => by simp at hb, fun hb => by simp at hb,
          fun _ hk => by simp at hk⟩
    | cons B₀ rest ih =>
        intro hNe hIn hLink
        have hB₀_ne : B₀ ≠ [] := hNe B₀ (by simp)
        have hB₀_pos : 0 < B₀.length := List.length_pos_of_ne_nil hB₀_ne
        cases rest with
        | nil =>
            simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
            refine ⟨fun _ => hB₀_ne, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
            intro k hk
            exact hIn B₀ (by simp) k hk
        | cons B₁ rs =>
            have hSub := ih
              (fun B hB => hNe B (List.mem_cons_of_mem _ hB))
              (fun B hB => hIn B (List.mem_cons_of_mem _ hB))
              (fun r hr => hLink (r + 1) (by simp at hr ⊢; omega))
            have hTail_ne : (B₁ :: rs).flatten ≠ [] := hSub.1 (by simp)
            have hTail_pos : 0 < (B₁ :: rs).flatten.length := List.length_pos_of_ne_nil hTail_ne
            have hB₁_pos : 0 < B₁.length := List.length_pos_of_ne_nil (hNe B₁ (by simp))
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro _
              rw [List.flatten_cons]
              exact List.append_ne_nil_of_left_ne_nil hB₀_ne _
            · intro _ _ hf
              change (B₀ ++ (B₁ :: rs).flatten)[0]'hf = B₀[0]'hB₀_pos
              exact List.getElem_append_left hB₀_pos
            · intro hb
              dsimp only
              intro hL hf
              have htot : (B₀ :: B₁ :: rs).flatten.length = B₀.length + (B₁ :: rs).flatten.length := by
                simp only [List.flatten_cons, List.length_append]
              change (B₀ ++ (B₁ :: rs).flatten)[(B₀ :: B₁ :: rs).flatten.length - 1]'_ = _
              rw [List.getElem_append_right (by omega)]
              have hidx : (B₀ :: B₁ :: rs).flatten.length - 1 - B₀.length =
                  (B₁ :: rs).flatten.length - 1 := by omega
              have hLastTail := hSub.2.2.1 (by simp) hL hTail_pos
              have hBL_eq : (B₀ :: B₁ :: rs)[(B₀ :: B₁ :: rs).length - 1]'(Nat.sub_lt hb Nat.zero_lt_one) =
                  (B₁ :: rs)[(B₁ :: rs).length - 1]'(by simp) := by simp
              simpa only [hidx, hBL_eq] using hLastTail
            · intro k hk
              have hk_app : k + 1 < B₀.length + (B₁ :: rs).flatten.length := by
                simpa only [List.flatten_cons, List.length_append] using hk
              change Adj ((B₀ ++ (B₁ :: rs).flatten)[k]'_) ((B₀ ++ (B₁ :: rs).flatten)[k + 1]'_)
              by_cases hk1 : k + 1 < B₀.length
              · rw [List.getElem_append_left (Nat.lt_of_succ_lt hk1),
                    List.getElem_append_left hk1]
                exact hIn B₀ (by simp) k hk1
              · by_cases hk0 : k < B₀.length
                · have hk_eq : k = B₀.length - 1 := by omega
                  have hk1_sub : k + 1 - B₀.length = 0 := by omega
                  rw [List.getElem_append_left hk0,
                      List.getElem_append_right (by omega : B₀.length ≤ k + 1)]
                  have hHeadTail : (B₁ :: rs).flatten[0]'hTail_pos = B₁[0]'hB₁_pos :=
                    hSub.2.1 (by simp) hB₁_pos hTail_pos
                  have hLink0 : Adj (B₀[B₀.length - 1]'(Nat.sub_lt hB₀_pos Nat.zero_lt_one))
                      (B₁[0]'hB₁_pos) := hLink 0 (by simp) hB₀_pos hB₁_pos
                  have h1_eq : B₀[k]'hk0 = B₀[B₀.length - 1]'(Nat.sub_lt hB₀_pos Nat.zero_lt_one) := by
                    congr 1
                  have h2_eq : (B₁ :: rs).flatten[k + 1 - B₀.length]'(by omega) = B₁[0]'hB₁_pos := by
                    rw [← hHeadTail]; congr 1
                  rw [h1_eq, h2_eq]
                  exact hLink0
                · have hk_ge : B₀.length ≤ k := Nat.le_of_not_lt hk0
                  rw [List.getElem_append_right hk_ge,
                      List.getElem_append_right (by omega : B₀.length ≤ k + 1)]
                  have hsh : k + 1 - B₀.length = (k - B₀.length) + 1 := by omega
                  have hStepTail := hSub.2.2.2 (k - B₀.length) (by omega)
                  simpa only [hsh] using hStepTail

  have hFlattenExistsUnique : ∀ {α : Type} (Q : α → Prop) (blocks : List (List α)),
      (∃ r₀ : Fin blocks.length,
        (∃! j : Fin (blocks[r₀.val]'r₀.isLt).length,
          Q ((blocks[r₀.val]'r₀.isLt)[j.val]'j.isLt)) ∧
        (∀ r : Fin blocks.length, r ≠ r₀ →
          ∀ x ∈ blocks[r.val]'r.isLt, ¬ Q x)) →
      ∃! k : Fin blocks.flatten.length, Q (blocks.flatten[k.val]'k.isLt) := by
    intro α Q blocks
    induction blocks with
    | nil =>
        rintro ⟨r₀, _⟩
        exact Fin.elim0 r₀
    | cons B bs ih =>
        rintro ⟨r₀, hUnique, hOther⟩
        have htot_len : (B :: bs).flatten.length = B.length + bs.flatten.length := by
          simp only [List.flatten_cons, List.length_append]
        rcases Nat.eq_zero_or_pos r₀.val with hr0 | hr_pos
        · have hr₀_eq : r₀ = ⟨0, by simp⟩ := Fin.ext hr0
          subst hr₀_eq
          dsimp at hUnique
          obtain ⟨j₀, hj₀, hj_uniq⟩ := hUnique
          have hj₀_lt : j₀.val < (B :: bs).flatten.length := by
            rw [htot_len]; exact Nat.lt_of_lt_of_le j₀.isLt (Nat.le_add_right _ _)
          refine ⟨⟨j₀.val, hj₀_lt⟩, ?_, ?_⟩
          · change Q ((B ++ bs.flatten)[j₀.val]'hj₀_lt)
            rw [List.getElem_append_left j₀.isLt]
            exact hj₀
          · intro k hkQ
            change Q ((B ++ bs.flatten)[k.val]'k.isLt) at hkQ
            by_cases hkB : k.val < B.length
            · rw [List.getElem_append_left hkB] at hkQ
              have hkeq := hj_uniq ⟨k.val, hkB⟩ hkQ
              have hv := congrArg (@Fin.val _) hkeq
              exact Fin.ext hv
            · exfalso
              have hk_ge : B.length ≤ k.val := Nat.le_of_not_lt hkB
              rw [List.getElem_append_right hk_ge] at hkQ
              have hx_mem : bs.flatten[k.val - B.length]'(by have := k.isLt; omega) ∈
                  bs.flatten := List.getElem_mem _
              obtain ⟨B', hB'_mem, hx_B'⟩ := List.mem_flatten.mp hx_mem
              obtain ⟨r', hr', rfl⟩ := List.mem_iff_getElem.mp hB'_mem
              exact hOther ⟨r' + 1, by simp [hr']⟩
                (by intro hEq; have hv := congrArg (@Fin.val _) hEq; dsimp at hv; omega)
                _ hx_B' hkQ
        · obtain ⟨m₀, hm₀_eq⟩ : ∃ m₀ : ℕ, r₀.val = m₀ + 1 := ⟨r₀.val - 1, by omega⟩
          have hm₀_lt : m₀ < bs.length := by have := r₀.isLt; simp at this; omega
          let r₀' : Fin bs.length := ⟨m₀, hm₀_lt⟩
          have hr₀_eq : r₀ = ⟨m₀ + 1, by simp [hm₀_lt]⟩ := Fin.ext hm₀_eq
          subst hr₀_eq
          have hSub : ∃! k' : Fin bs.flatten.length, Q (bs.flatten[k'.val]'k'.isLt) := by
            refine ih ⟨r₀', ?_, ?_⟩
            · simpa [r₀'] using hUnique
            · intro r' hr' x hx
              exact hOther ⟨r'.val + 1, by simp [r'.isLt]⟩
                (by intro hEq; apply hr'; apply Fin.ext
                    have hv := congrArg (@Fin.val _) hEq
                    dsimp [r₀'] at hv ⊢; omega) x hx
          obtain ⟨k₀, hk₀, hk_uniq⟩ := hSub
          have hk₀_lt : B.length + k₀.val < (B :: bs).flatten.length := by
            rw [htot_len]; exact Nat.add_lt_add_left k₀.isLt _
          refine ⟨⟨B.length + k₀.val, hk₀_lt⟩, ?_, ?_⟩
          · change Q ((B ++ bs.flatten)[B.length + k₀.val]'hk₀_lt)
            rw [List.getElem_append_right (Nat.le_add_right _ _)]
            simpa using hk₀
          · intro k hkQ
            change Q ((B ++ bs.flatten)[k.val]'k.isLt) at hkQ
            by_cases hkB : k.val < B.length
            · exfalso
              rw [List.getElem_append_left hkB] at hkQ
              exact hOther ⟨0, by simp⟩
                (by intro hEq; have hv := congrArg (@Fin.val _) hEq; dsimp at hv; omega)
                _ (List.getElem_mem _) hkQ
            · have hk_ge : B.length ≤ k.val := Nat.le_of_not_lt hkB
              rw [List.getElem_append_right hk_ge] at hkQ
              have hkeq := hk_uniq ⟨k.val - B.length, by have := k.isLt; omega⟩ hkQ
              have hv := congrArg (@Fin.val _) hkeq
              dsimp at hv
              exact Fin.ext (show k.val = B.length + k₀.val by omega)

  have hRange2Flatten : ∀ {α : Type} (M : ℕ) (blk : ℕ → List α),
      ((List.range (2 * M)).map blk).flatten =
        (List.range M).flatMap (fun r => blk (2 * r) ++ blk (2 * r + 1)) := by
    intro α M blk
    induction M with
    | zero => rfl
    | succ m ih =>
        have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [h2, List.range_succ, List.range_succ, List.map_append, List.map_append,
            List.flatten_append, List.flatten_append, ih, List.range_succ, List.flatMap_append]
        simp [List.append_assoc]

  
  have hClosed_tri : ∀ F : R3 × R3 × R3, IsClosed (surfTriHull F) := by
    intro F
    have hFin : (surfTriVerts F).Finite :=
      ((Set.finite_singleton F.2.2).insert F.2.1).insert F.1
    exact (hFin.isCompact_convexHull ℝ).isClosed

  have hClosed_list : ∀ L : List (R3 × R3 × R3), IsClosed (⋃ F ∈ L, surfTriHull F) := by
    intro L
    induction L with
    | nil => simp
    | cons F Fs ih =>
        simp only [List.mem_cons, Set.iUnion_iUnion_eq_or_left]
        exact (hClosed_tri F).union ih

  have hContUnionList : ∀ {β : Type} [TopologicalSpace β] (f : R3 → β) (sets : List (Set R3)),
      (∀ S ∈ sets, IsClosed S ∧ ContinuousOn f S) →
      IsClosed (⋃ S ∈ sets, S) ∧ ContinuousOn f (⋃ S ∈ sets, S) := by
    intro β _ f sets
    induction sets with
    | nil =>
        intro _
        simp [continuousOn_empty]
    | cons S Ss ih =>
        intro hAll
        have hS := hAll S (by simp)
        have hSs := ih (fun T hT => hAll T (List.mem_cons_of_mem _ hT))
        simp only [List.mem_cons, Set.iUnion_iUnion_eq_or_left]
        exact ⟨hS.1.union hSs.1, hS.2.union_of_isClosed hSs.2 hS.1 hSs.1⟩

  have hMkR3 : ∀ x y z : ℝ,
      (BraidClosure.mkR3 x y z) 0 = x ∧
      (BraidClosure.mkR3 x y z) 1 = y ∧
      (BraidClosure.mkR3 x y z) 2 = z := by
    intro x y z
    simp [BraidClosure.mkR3]

  have hR3Ext : ∀ {x y : R3}, (x 0, x 1) = (y 0, y 1) → x 2 = y 2 → x = y := by
    intro x y h01 h2
    have h0 : x 0 = y 0 := congrArg Prod.fst h01
    have h1 : x 1 = y 1 := congrArg Prod.snd h01
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hzCondIff : ∀ (b : Bool) (z : ℝ),
      (if (0 : ℝ) < (if b then 1 else -1) then 0 ≤ z ∧ z ≤ 1 else -1 ≤ z ∧ z ≤ 0) ↔
      (if b then 0 ≤ z ∧ z ≤ 1 else -1 ≤ z ∧ z ≤ 0) := by
    intro b z
    cases b <;> norm_num

  have hCentPair : ∀ {a b₀ : Fin K₁.n}, a ≠ b₀ →
      zhFinsetCentroid2D qPos {a, b₀} = (1 / 2 : ℝ) • qPos a + (1 / 2 : ℝ) • qPos b₀ := by
    intro a b₀ hab
    unfold zhFinsetCentroid2D
    rw [Finset.card_pair hab, Finset.sum_pair hab]
    ext <;> dsimp <;> ring

  have hdTriDistinct : ∀ τ ∈ dTris,
      τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.1 ≠ τ.2.2 ∧
      (dTriFinset τ).card = 3 ∧ dTriFinset τ ⊆ DVerts := by
    intro τ hτ
    have hDet : 0 < det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) :=
      hSqTri.1 (qPos τ.1, qPos τ.2.1, qPos τ.2.2) (List.mem_map_of_mem hτ)
    have h12 : τ.1 ≠ τ.2.1 := by
      intro hEq; rw [hEq] at hDet; unfold det2D at hDet; norm_num at hDet
    have h23 : τ.2.1 ≠ τ.2.2 := by
      intro hEq; rw [hEq] at hDet; unfold det2D at hDet; linarith
    have h13 : τ.1 ≠ τ.2.2 := by
      intro hEq; rw [← hEq] at hDet; unfold det2D at hDet; norm_num at hDet
    have hCard : (dTriFinset τ).card = 3 := by
      unfold dTriFinset
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
    have hSubD : dTriFinset τ ⊆ DVerts := by
      intro x hx
      exact (hDVertsIff x).mpr ⟨τ, hτ, hx⟩
    exact ⟨h12, h23, h13, hCard, hSubD⟩

  have hCentTri : ∀ τ ∈ dTris,
      zhFinsetCentroid2D qPos (dTriFinset τ) = dTriCentroid2D qPos τ := by
    intro τ hτ
    obtain ⟨h12, h23, h13, hCard, _⟩ := hdTriDistinct τ hτ
    unfold zhFinsetCentroid2D dTriCentroid2D
    rw [hCard]
    unfold dTriFinset
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
    ext <;> dsimp <;> ring

  have hG1MedSeg : ∀ (τ : Fin K₁.n × Fin K₁.n × Fin K₁.n), τ ∈ dTris →
      ∀ w₀ ∈ dTriFinset τ, ∀ w' ∈ dTriFinset τ \ {w₀},
      ∀ (lam : ℝ), lam ∈ Set.Icc (0 : ℝ) 1 →
      g₁ ((1 - lam) • ((1 / 2 : ℝ) • qPos w₀ + (1 / 2 : ℝ) • qPos w') +
          lam • dTriCentroid2D qPos τ) =
        (1 - lam) • simpBarycenter K₁.n {w₀, w'} +
          lam • simpBarycenter K₁.n (dTriFinset τ) := by
    intro τ hτ w₀ hw₀_τ w' hw' lam hlam
    have hww' : w₀ ≠ w' := fun h => (Finset.mem_sdiff.mp hw').2 (by simp [h])
    have hw'_τ : w' ∈ dTriFinset τ := (Finset.mem_sdiff.mp hw').1
    obtain ⟨h12, h23, h13, hdCard, _⟩ := hdTriDistinct τ hτ
    let wu : ℝ := (1 - lam) / 2 + lam / 3
    let wother : ℝ := lam / 3
    let c_i : Fin K₁.n → ℝ := fun i =>
      if i ∈ ({w₀, w'} : Finset (Fin K₁.n)) then wu else wother
    have hc_nonneg : ∀ i, 0 ≤ c_i i := by
      intro i; dsimp [c_i, wu, wother]; split_ifs <;> linarith [hlam.1, hlam.2]
    have hex_z : ∃ z ∈ dTriFinset τ, z ∉ ({w₀, w'} : Finset (Fin K₁.n)) := by
      apply Finset.exists_of_ssubset
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption,
        fun hEq => by have hc := congrArg Finset.card hEq; rw [Finset.card_pair hww', hdCard] at hc; omega⟩
    obtain ⟨z, hz_τ, hz_not⟩ := hex_z
    have hd_eq : dTriFinset τ = insert z {w₀, w'} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> assumption
      · rw [hdCard, Finset.card_insert_of_notMem hz_not, Finset.card_pair hww']
    have hzw₀ : z ≠ w₀ := fun h => hz_not (by simp [h])
    have hzw' : z ≠ w' := fun h => hz_not (by simp [h])
    have hc_z : c_i z = wother := by dsimp [c_i]; simp [hz_not]
    have hc_w₀ : c_i w₀ = wu := by dsimp [c_i]; simp
    have hc_w' : c_i w' = wu := by dsimp [c_i]; simp
    have hc_sum : c_i τ.1 + c_i τ.2.1 + c_i τ.2.2 = 1 := by
      have hsum_set : ∑ i ∈ dTriFinset τ, c_i i = c_i τ.1 + c_i τ.2.1 + c_i τ.2.2 := by
        unfold dTriFinset
        rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, add_assoc]
      rw [← hsum_set, hd_eq, Finset.sum_insert hz_not, Finset.sum_pair hww', hc_z, hc_w₀, hc_w']
      dsimp [wu, wother]; ring
    have hp_comb : c_i τ.1 • qPos τ.1 + c_i τ.2.1 • qPos τ.2.1 + c_i τ.2.2 • qPos τ.2.2 =
        (1 - lam) • ((1 / 2 : ℝ) • qPos w₀ + (1 / 2 : ℝ) • qPos w') + lam • dTriCentroid2D qPos τ := by
      unfold dTriCentroid2D
      have hsum1 : ∑ i ∈ dTriFinset τ, c_i i • qPos i =
          c_i τ.1 • qPos τ.1 + c_i τ.2.1 • qPos τ.2.1 + c_i τ.2.2 • qPos τ.2.2 := by
        unfold dTriFinset
        rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, add_assoc]
      have hsum2 : ∑ i ∈ dTriFinset τ, (1 / 3 : ℝ) • qPos i =
          (1 / 3 : ℝ) • qPos τ.1 + (1 / 3 : ℝ) • qPos τ.2.1 + (1 / 3 : ℝ) • qPos τ.2.2 := by
        unfold dTriFinset
        rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, add_assoc]
      rw [← hsum1, ← hsum2, hd_eq, Finset.sum_insert hz_not, Finset.sum_pair hww',
          Finset.sum_insert hz_not, Finset.sum_pair hww', hc_z, hc_w₀, hc_w']
      dsimp [wu, wother]
      ext <;> dsimp <;> ring
    have hg1_val := (hdTriG1 τ hτ).2.2 (c_i τ.1) (c_i τ.2.1) (c_i τ.2.2)
      (hc_nonneg _) (hc_nonneg _) (hc_nonneg _) hc_sum
    rw [hp_comb] at hg1_val
    rw [hg1_val]
    have hsum_b : ∑ j ∈ dTriFinset τ, c_i j • simpBarycenter K₁.n {j} =
        c_i τ.1 • simpBarycenter K₁.n {τ.1} + c_i τ.2.1 • simpBarycenter K₁.n {τ.2.1} +
          c_i τ.2.2 • simpBarycenter K₁.n {τ.2.2} := by
      unfold dTriFinset
      rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, add_assoc]
    rw [← hsum_b, hd_eq, Finset.sum_insert hz_not, Finset.sum_pair hww', hc_z, hc_w₀, hc_w']
    have hCard3 : (insert z ({w₀, w'} : Finset (Fin K₁.n))).card = 3 := by
      rw [← hd_eq, hdCard]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
      Finset.card_pair hww', hCard3, Finset.card_singleton, Nat.cast_ofNat, Nat.cast_one, div_one]
    by_cases hiz : i = z
    · subst hiz
      simp [hz_not, hzw₀, hzw', wu, wother]; ring
    · by_cases hiw₀ : i = w₀
      · subst hiw₀
        simp [hiz, hww', wu, wother]; ring
      · by_cases hiw' : i = w'
        · subst hiw'
          simp [hiz, hiw₀, wu, wother]; ring
        · simp [hiz, hiw₀, hiw']

  have hqPosInSq : ∀ u ∈ DVerts, max (|(qPos u).1|) (|(qPos u).2|) ≤ 1 := by
    intro u hu
    obtain ⟨τ, hτ, hu_τ⟩ := (hDVertsIff u).mp hu
    have hq_hull : qPos u ∈ triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2) := by
      apply subset_convexHull ℝ
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu_τ
      rcases hu_τ with rfl | rfl | rfl <;> simp
    have hq_sq : qPos u ∈ closedSquare2 1 := by
      rw [hSqTri.2.2]
      exact ⟨(qPos τ.1, qPos τ.2.1, qPos τ.2.2), List.mem_map_of_mem hτ, hq_hull⟩
    exact max_le hq_sq.1 hq_sq.2

  have hWalkHead : ∀ (e : Finset (Fin K₁.n)) (fuel : ℕ) (f_prev : Finset (Fin K₁.n))
      (t_cur : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      ∃ rest, zhWalkEdgeLink K₁ DVerts e fuel f_prev t_cur = tetFinset t_cur :: rest := by
    intro e fuel f_prev t_cur
    cases fuel with
    | zero => exact ⟨[], rfl⟩
    | succ fl =>
        unfold zhWalkEdgeLink
        dsimp only
        split_ifs
        · exact ⟨[], rfl⟩
        · cases K₁.tets.filter _ with
          | nil => exact ⟨[e ∪ (tetFinset t_cur \ f_prev)], rfl⟩
          | cons t_next _ =>
              exact ⟨(e ∪ (tetFinset t_cur \ f_prev)) ::
                zhWalkEdgeLink K₁ DVerts e fl (e ∪ (tetFinset t_cur \ f_prev)) t_next, rfl⟩

  have hChainLastEq : ∀ (e₁ e₂ dTriSet : Finset (Fin K₁.n)) (b : Bool)
      (h₁ : 0 < (zhEdgeHalfChain K₁ DVerts sideOfTet e₁ dTriSet b).length)
      (h₂ : 0 < (zhEdgeHalfChain K₁ DVerts sideOfTet e₂ dTriSet b).length),
      (zhEdgeHalfChain K₁ DVerts sideOfTet e₁ dTriSet b)[
        (zhEdgeHalfChain K₁ DVerts sideOfTet e₁ dTriSet b).length - 1]'(
          Nat.sub_lt h₁ Nat.zero_lt_one) =
      (zhEdgeHalfChain K₁ DVerts sideOfTet e₂ dTriSet b)[
        (zhEdgeHalfChain K₁ DVerts sideOfTet e₂ dTriSet b).length - 1]'(
          Nat.sub_lt h₂ Nat.zero_lt_one) := by
    intro e₁ e₂ dTriSet b h₁ h₂
    have hLastSingle : ∀ (e : Finset (Fin K₁.n)) (t_seed : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
        (L : List (Finset (Fin K₁.n)))
        (hL_def : L = (let raw := zhWalkEdgeLink K₁ DVerts e K₁.tets.length dTriSet t_seed
          if raw.length % 2 = 1 then (raw.take ((raw.length + 1) / 2)).reverse else raw.reverse))
        (hpos : 0 < L.length),
        L[L.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) = tetFinset t_seed := by
      intro e t_seed L hL_def hpos
      obtain ⟨rest, hRaw⟩ := hWalkHead e K₁.tets.length dTriSet t_seed
      subst hL_def
      dsimp only
      split_ifs with hodd
      · simp only [hRaw]
        rw [List.getElem_reverse]
        simp
      · simp only [hRaw]
        rw [List.getElem_reverse]
        simp
    revert h₁ h₂
    unfold zhEdgeHalfChain
    cases K₁.tets.filter (fun t => decide (dTriSet ⊆ tetFinset t) && (sideOfTet t == b)) with
    | nil => intro h₁; simp at h₁
    | cons t_seed _ =>
        intro h₁ h₂
        rw [hLastSingle e₁ t_seed _ rfl h₁, hLastSingle e₂ t_seed _ rfl h₂]

  
  have hRectSpec : ∀ u ∈ DVerts, ∀ τ ∈ dTris, u ∈ dTriFinset τ → ∀ v ∈ dTriFinset τ \ {u},
      ∀ b : Bool,
      let z_b : ℝ := if b then 1 else -1
      let O_u : R3 := BraidClosure.mkR3 (qPos u).1 (qPos u).2 0
      let m_e := zhFinsetCentroid2D qPos {u, v}
      let c_τ := zhFinsetCentroid2D qPos (dTriFinset τ)
      let e : Finset (Fin K₁.n) := {u, v}
      let W := zhEdgeHalfChain K₁ DVerts sideOfTet e (dTriFinset τ) b
      let N := W.length - 1
      let R_rect : Set R3 := {y : R3 | (y 0, y 1) ∈ segment ℝ m_e c_τ ∧
        (if 0 < z_b then 0 ≤ y 2 ∧ y 2 ≤ 1 else -1 ≤ y 2 ∧ y 2 ≤ 0)}
      let tris := zhRectWallFanTris O_u m_e c_τ z_b N
      let Φ := zhRectWallFanEval K₁.n m_e c_τ z_b e (dTriFinset τ) W
      R_rect = (⋃ F ∈ tris, surfTriHull F) ∧
      Continuous Φ ∧
      (∀ F ∈ tris,
        0 < tetDet (O_u, F.1, F.2.1, F.2.2) ∧
        (∀ x ∈ interior (polyCellSet (tetCell (O_u, F.1, F.2.1, F.2.2))),
          ∃ μ₀ μ₁ μ₂ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
            0 < μ₀ ∧ 0 < μ₁ ∧ 0 < μ₂ ∧
            (x 0, x 1) = μ₀ • qPos u + μ₁ • m_e + μ₂ • c_τ ∧
            |x 2| < μ₁ + μ₂) ∧
        (∃ A : R3 →ᵃ[ℝ] (Fin K₁.n → ℝ), Set.EqOn Φ A (surfTriHull F)) ∧
        (∃ s₂ s₃ : Finset (Fin K₁.n),
          ((s₂ = dTriFinset τ ∧ s₃ = W.getD N ∅) ∨
           ∃ k : ℕ, ∃ hk : k + 1 < W.length,
             (s₂ = W[k]'(Nat.lt_of_succ_lt hk) ∧ s₃ = W[k + 1]'hk) ∨
             (s₂ = W[k + 1]'hk ∧ s₃ = W[k]'(Nat.lt_of_succ_lt hk))) ∧
          e ⊂ s₂ ∧ s₂ ⊂ s₃ ∧
          Φ '' (surfTriHull F) ⊆
            convexHull ℝ ({simpBarycenter K₁.n e, simpBarycenter K₁.n s₂,
              simpBarycenter K₁.n s₃} : Set (Fin K₁.n → ℝ)))) ∧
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
          Φ y = (1 - lam) • simpBarycenter K₁.n e +
            (lam - t) • simpBarycenter K₁.n (dTriFinset τ) +
            t • simpBarycenter K₁.n (W.getD N ∅)) ∨
         (∃ k : ℕ, ∃ hk : k + 1 < W.length,
           (k : ℝ) * t ≤ (N : ℝ) * lam ∧ (N : ℝ) * lam ≤ ((k + 1 : ℕ) : ℝ) * t ∧
           Φ y = (1 - t) • simpBarycenter K₁.n e +
             (((k + 1 : ℕ) : ℝ) * t - (N : ℝ) * lam) •
               simpBarycenter K₁.n (W[k]'(Nat.lt_of_succ_lt hk)) +
             ((N : ℝ) * lam - (k : ℝ) * t) • simpBarycenter K₁.n (W[k + 1]'hk)))) ∧
      (∀ lam ∈ Set.Icc (0 : ℝ) 1,
        let p := (1 - lam) • m_e + lam • c_τ
        Φ (BraidClosure.mkR3 p.1 p.2 0) =
          (1 - lam) • simpBarycenter K₁.n e + lam • simpBarycenter K₁.n (dTriFinset τ)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        Φ (BraidClosure.mkR3 m_e.1 m_e.2 (t * z_b)) =
          (1 - t) • simpBarycenter K₁.n e + t • simpBarycenter K₁.n (W.headD ∅) ∧
        Φ (BraidClosure.mkR3 c_τ.1 c_τ.2 (t * z_b)) =
          (1 - t) • simpBarycenter K₁.n (dTriFinset τ) + t • simpBarycenter K₁.n (W.getD N ∅)) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < W.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        let p := (1 - α) • zhWallFanPt2D m_e c_τ N k + α • zhWallFanPt2D m_e c_τ N (k + 1)
        Φ (BraidClosure.mkR3 p.1 p.2 z_b) =
          (1 - α) • simpBarycenter K₁.n (W[k]'(Nat.lt_of_succ_lt hk)) +
            α • simpBarycenter K₁.n (W[k + 1]'hk)) := by
    intro u hu τ hτ hu_τ v hv b
    have hv_τ : v ∈ dTriFinset τ := (Finset.mem_sdiff.mp hv).1
    have hvu : v ≠ u := by
      have hv_not := (Finset.mem_sdiff.mp hv).2
      simpa using hv_not
    have huv : u ≠ v := hvu.symm
    obtain ⟨_, _, _, hdCard, hdSubD⟩ := hdTriDistinct τ hτ
    have hv_D : v ∈ DVerts := hdSubD hv_τ
    have he_sub : ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hCh := hChains u hu v hv_D huv τ hτ he_sub b
    have hDet0 : det2D (zhFinsetCentroid2D qPos {u, v} - qPos u)
        (zhFinsetCentroid2D qPos (dTriFinset τ) - qPos u) ≠ 0 := by
      rw [hCentPair huv, hCentTri τ hτ]
      exact ((hSector u hu).1 τ hτ hu_τ v hv).1
    have hzb : (if b then (1 : ℝ) else -1) = 1 ∨ (if b then (1 : ℝ) else -1) = -1 := by
      cases b <;> simp
    have he_card : ({u, v} : Finset (Fin K₁.n)).card = 2 := Finset.card_pair huv
    have he_ssub : ({u, v} : Finset (Fin K₁.n)) ⊂ dTriFinset τ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨he_sub, fun hEq => ?_⟩
      have hc := congrArg Finset.card hEq
      omega
    refine zh_vertical_wall_fan_rect_geometry_and_bary_eval
      K₁.n (qPos u) (zhFinsetCentroid2D qPos {u, v}) (zhFinsetCentroid2D qPos (dTriFinset τ))
      (if b then 1 else -1) {u, v} (dTriFinset τ)
      (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b)
      hDet0 hzb he_card hdCard hCh.1 hCh.2.1 ?_ ?_ he_ssub ?_
    · intro s hs
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hs
      have hLen2 := hCh.1
      have hCard34 :
          ((zhEdgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b)[idx]'hidx).card = 3 ∨
          ((zhEdgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b)[idx]'hidx).card = 4 := by
        by_cases h1 : idx + 1 < (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b).length
        · rcases (hCh.2.2.2.1 idx h1).1 with ⟨hc, _, _⟩ | ⟨hc, _, _⟩
          · exact Or.inl hc
          · exact Or.inr hc
        · have hidx_pos : 0 < idx := by omega
          rcases (hCh.2.2.2.1 (idx - 1) (by omega)).1 with ⟨_, hc, _⟩ | ⟨_, hc, _⟩
          · exact Or.inr (by simpa [Nat.sub_add_cancel hidx_pos] using hc)
          · exact Or.inl (by simpa [Nat.sub_add_cancel hidx_pos] using hc)
      refine ⟨?_, ?_⟩
      · intro hEq
        have hc := congrArg Finset.card hEq
        rcases hCard34 with h3 | h4 <;> omega
      · intro hEq
        rcases hCard34 with h3 | h4
        · obtain ⟨w, hw_notD, hw_eq⟩ := (hCh.2.2.2.2.1 ⟨idx, hidx⟩).1 h3
          have hw_in : w ∈ dTriFinset τ := by
            rw [← hEq, hw_eq]
            simp
          exact hw_notD (hdSubD hw_in)
        · have hc := congrArg Finset.card hEq
          omega
    · intro k hk
      have hAdj := hCh.2.2.2.1 k hk
      rcases hAdj.1 with ⟨hc3, hc4, hss⟩ | ⟨hc4, hc3, hss⟩
      · left
        obtain ⟨w, _, hw_eq⟩ := (hCh.2.2.2.2.1 ⟨k, Nat.lt_of_succ_lt hk⟩).1 hc3
        have he_ss : ({u, v} : Finset (Fin K₁.n)) ⊂
            (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b)[k]'(Nat.lt_of_succ_lt hk) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, fun hEq => by have hc := congrArg Finset.card hEq; omega⟩
          rw [hw_eq]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl <;> simp
        exact ⟨hc3, hc4, he_ss, hss⟩
      · right
        obtain ⟨w, _, hw_eq⟩ := (hCh.2.2.2.2.1 ⟨k + 1, hk⟩).1 hc3
        have he_ss : ({u, v} : Finset (Fin K₁.n)) ⊂
            (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b)[k + 1]'hk := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, fun hEq => by have hc := congrArg Finset.card hEq; omega⟩
          rw [hw_eq]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl <;> simp
        exact ⟨hc4, hc3, he_ss, hss⟩
    · intro hlast
      obtain ⟨t_s, ht_s, hsub_s, _, hWlast, _, _⟩ := hCh.2.2.1 hlast
      have hc4 : ((zhEdgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b)[
          (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b).length - 1]'hlast).card = 4 := by
        rw [hWlast]
        exact hTetCard4 t_s ht_s
      refine ⟨?_, hc4⟩
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨by rwa [hWlast], fun hEq => ?_⟩
      have hc := congrArg Finset.card hEq
      omega

  
  have hWallBlk_ex : ∃ wb : Fin K₁.n → Bool → ℕ → List (R3 × R3 × R3),
      ∀ u b q, wb u b q =
        let zs := dStarVerts u
        let r := q / 2
        if hr : r < zs.length ∧ (r + 1) % zs.length < zs.length then
          let O_u : R3 := BraidClosure.mkR3 (qPos u).1 (qPos u).2 0
          let z_b : ℝ := if b then 1 else -1
          let w₁ := zs[r]'hr.1
          let w₂ := zs[(r + 1) % zs.length]'hr.2
          let τ_s : Finset (Fin K₁.n) := {u, w₁, w₂}
          let c_τ := zhFinsetCentroid2D qPos τ_s
          let w_cur := if q % 2 = 0 then w₁ else w₂
          let m_cur := zhFinsetCentroid2D qPos {u, w_cur}
          let W_cur := zhEdgeHalfChain K₁ DVerts sideOfTet {u, w_cur} τ_s b
          zhRectWallFanTris O_u m_cur c_τ z_b (W_cur.length - 1)
        else [] := ⟨_, fun _ _ _ => rfl⟩
  rcases hWallBlk_ex with ⟨wallBlk, hWallBlk_def⟩

  have hRimBlk_ex : ∃ rb : Fin K₁.n → Bool → ℕ →
      List ((ℝ × ℝ) × (ℝ × ℝ) × Finset (Fin K₁.n) × Finset (Fin K₁.n)),
      rb = fun u b q =>
        let zs := dStarVerts u
        let r := q / 2
        if hr : r < zs.length ∧ (r + 1) % zs.length < zs.length then
          let w₁ := zs[r]'hr.1
          let w₂ := zs[(r + 1) % zs.length]'hr.2
          let τ_s : Finset (Fin K₁.n) := {u, w₁, w₂}
          let c_τ := zhFinsetCentroid2D qPos τ_s
          if q % 2 = 0 then
            let m₁ := zhFinsetCentroid2D qPos {u, w₁}
            let W₁ := zhEdgeHalfChain K₁ DVerts sideOfTet {u, w₁} τ_s b
            let N₁ := W₁.length - 1
            (List.range N₁).map (fun k =>
              if hk : k + 1 < W₁.length then
                (zhWallFanPt2D m₁ c_τ N₁ k, zhWallFanPt2D m₁ c_τ N₁ (k + 1),
                  W₁[k]'(Nat.lt_of_succ_lt hk), W₁[k + 1]'hk)
              else ((0, 0), (0, 0), ∅, ∅))
          else
            let m₂ := zhFinsetCentroid2D qPos {u, w₂}
            let W₂ := zhEdgeHalfChain K₁ DVerts sideOfTet {u, w₂} τ_s b
            let N₂ := W₂.length - 1
            (List.range N₂).reverse.map (fun k =>
              if hk : k + 1 < W₂.length then
                (zhWallFanPt2D m₂ c_τ N₂ (k + 1), zhWallFanPt2D m₂ c_τ N₂ k,
                  W₂[k + 1]'hk, W₂[k]'(Nat.lt_of_succ_lt hk))
              else ((0, 0), (0, 0), ∅, ∅))
        else [] := ⟨_, rfl⟩
  rcases hRimBlk_ex with ⟨rimBlk, hRimBlk_def⟩

  let numSecOf : Fin K₁.n → ℕ := fun u =>
    if max (|(qPos u).1|) (|(qPos u).2|) < 1 then (dStarVerts u).length
    else (dStarVerts u).length - 1

  have hWallTris_ex : ∃ wt : Fin K₁.n → Bool → List (R3 × R3 × R3),
      ∀ u b, wt u b =
        if u ∈ DVerts then
          ((List.range (2 * numSecOf u)).map (wallBlk u b)).flatten
        else [] := ⟨_, fun _ _ => rfl⟩
  rcases hWallTris_ex with ⟨wallTris, hWallTris_def⟩

  have hRimSegs_ex : ∃ rs : Fin K₁.n → Bool →
      List ((ℝ × ℝ) × (ℝ × ℝ) × Finset (Fin K₁.n) × Finset (Fin K₁.n)),
      ∀ u b, rs u b =
        if u ∈ DVerts then
          ((List.range (2 * numSecOf u)).map (rimBlk u b)).flatten
        else [] := ⟨_, fun _ _ => rfl⟩
  rcases hRimSegs_ex with ⟨rimSegs, hRimSegs_def⟩

  have hΨ_wall_ex : ∃ pw : Fin K₁.n → Bool → R3 → (Fin K₁.n → ℝ),
      ∀ u b y, pw u b y =
        if h : u ∈ DVerts ∧ ∃ τ ∈ dTris, u ∈ dTriFinset τ ∧ ∃ v ∈ dTriFinset τ \ {u},
            (y 0, y 1) ∈ segment ℝ (zhFinsetCentroid2D qPos {u, v})
              (zhFinsetCentroid2D qPos (dTriFinset τ)) then
          let τ₀ := Classical.choose h.2
          let hτ₀ := Classical.choose_spec h.2
          let v₀ := Classical.choose hτ₀.2.2
          zhRectWallFanEval K₁.n
            (zhFinsetCentroid2D qPos {u, v₀})
            (zhFinsetCentroid2D qPos (dTriFinset τ₀))
            (if b then (1 : ℝ) else -1)
            {u, v₀} (dTriFinset τ₀)
            (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v₀} (dTriFinset τ₀) b) y
        else 0 := ⟨_, fun _ _ _ => rfl⟩
  rcases hΨ_wall_ex with ⟨Ψ_wall, hΨ_wall_def⟩

  
  have hEqOnRect : ∀ u ∈ DVerts, ∀ b : Bool,
      ∀ τ ∈ dTris, u ∈ dTriFinset τ → ∀ v ∈ dTriFinset τ \ {u},
      ∀ y : R3,
        (y 0, y 1) ∈ segment ℝ (zhFinsetCentroid2D qPos {u, v})
          (zhFinsetCentroid2D qPos (dTriFinset τ)) →
        (if b then 0 ≤ y 2 ∧ y 2 ≤ 1 else -1 ≤ y 2 ∧ y 2 ≤ 0) →
        Ψ_wall u b y = zhRectWallFanEval K₁.n
          (zhFinsetCentroid2D qPos {u, v})
          (zhFinsetCentroid2D qPos (dTriFinset τ))
          (if b then (1 : ℝ) else -1)
          {u, v} (dTriFinset τ)
          (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b) y := by
    intro u hu b τ hτ hu_τ v hv y hy_seg hy_z
    have hex : u ∈ DVerts ∧ ∃ τ' ∈ dTris, u ∈ dTriFinset τ' ∧ ∃ v' ∈ dTriFinset τ' \ {u},
        (y 0, y 1) ∈ segment ℝ (zhFinsetCentroid2D qPos {u, v'})
          (zhFinsetCentroid2D qPos (dTriFinset τ')) :=
      ⟨hu, τ, hτ, hu_τ, v, hv, hy_seg⟩
    rw [hΨ_wall_def, dif_pos hex]
    dsimp only
    set τ₀ := Classical.choose hex.2
    have hτ₀_spec := Classical.choose_spec hex.2
    set v₀ := Classical.choose hτ₀_spec.2.2
    have hv₀_spec := Classical.choose_spec hτ₀_spec.2.2
    have hτ₀ : τ₀ ∈ dTris := hτ₀_spec.1
    have hu_τ₀ : u ∈ dTriFinset τ₀ := hτ₀_spec.2.1
    have hv₀ : v₀ ∈ dTriFinset τ₀ \ {u} := hv₀_spec.1
    have hy_seg₀ : (y 0, y 1) ∈ segment ℝ (zhFinsetCentroid2D qPos {u, v₀})
        (zhFinsetCentroid2D qPos (dTriFinset τ₀)) := hv₀_spec.2
    by_cases hSame : v₀ = v ∧ dTriFinset τ₀ = dTriFinset τ
    · rw [hSame.1, hSame.2]
    · have hDiff : v₀ ≠ v ∨ dTriFinset τ₀ ≠ dTriFinset τ := by
        by_cases hv_eq : v₀ = v
        · exact Or.inr (fun hd => hSame ⟨hv_eq, hd⟩)
        · exact Or.inl hv_eq
      have huv₀ : u ≠ v₀ := fun hEq => (Finset.mem_sdiff.mp hv₀).2 (by simp [hEq])
      have huv : u ≠ v := fun hEq => (Finset.mem_sdiff.mp hv).2 (by simp [hEq])
      have hy_seg₀' : (y 0, y 1) ∈
          segment ℝ ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₀) (dTriCentroid2D qPos τ₀) := by
        rwa [← hCentPair huv₀, ← hCentTri τ₀ hτ₀]
      have hy_seg' : (y 0, y 1) ∈
          segment ℝ ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v) (dTriCentroid2D qPos τ) := by
        rwa [← hCentPair huv, ← hCentTri τ hτ]
      have hInter := ((hSector u hu).2.1 τ₀ hτ₀ hu_τ₀ v₀ hv₀ τ hτ hu_τ v hv hDiff).2
        (y 0, y 1) ⟨hy_seg₀', hy_seg'⟩
      set z_b : ℝ := if b then 1 else -1
      have hy_z' : if 0 < z_b then 0 ≤ y 2 ∧ y 2 ≤ 1 else -1 ≤ y 2 ∧ y 2 ≤ 0 :=
        (hzCondIff b (y 2)).mpr hy_z
      have hR₀ := hRectSpec u hu τ₀ hτ₀ hu_τ₀ v₀ hv₀ b
      have hR := hRectSpec u hu τ hτ hu_τ v hv b
      have ht_mem : z_b * y 2 ∈ Set.Icc (0 : ℝ) 1 := by
        have hVal := hR.2.2.2.2.1 y ⟨hy_seg, hy_z'⟩
        exact ⟨hVal.2.2.1, hVal.2.2.2.1⟩
      have hy2_eq : y 2 = (z_b * y 2) * z_b :=
        (hR.2.2.2.2.1 y ⟨hy_seg, hy_z'⟩).2.2.2.2.2.1
      rcases hInter with ⟨hdEq, hpEq⟩ | ⟨hvEq, hpEq⟩
      · have hy_c₀ : y = BraidClosure.mkR3
            (zhFinsetCentroid2D qPos (dTriFinset τ₀)).1
            (zhFinsetCentroid2D qPos (dTriFinset τ₀)).2 ((z_b * y 2) * z_b) := by
          apply hR3Ext
          · rw [(hMkR3 _ _ _).1, (hMkR3 _ _ _).2.1, hCentTri τ₀ hτ₀]
            exact hpEq
          · rw [(hMkR3 _ _ _).2.2]
            exact hy2_eq
        have hy_c : y = BraidClosure.mkR3
            (zhFinsetCentroid2D qPos (dTriFinset τ)).1
            (zhFinsetCentroid2D qPos (dTriFinset τ)).2 ((z_b * y 2) * z_b) := by
          rw [← hdEq]
          exact hy_c₀
        have hTr₀ := (hR₀.2.2.2.2.2.2.1 (z_b * y 2) ht_mem).2
        have hTr := (hR.2.2.2.2.2.2.1 (z_b * y 2) ht_mem).2
        rw [← hy_c₀] at hTr₀
        rw [← hy_c] at hTr
        rw [hTr₀, hTr, hdEq]
        obtain ⟨_, _, _, _, hdSubD⟩ := hdTriDistinct τ hτ
        have hv₀_D : v₀ ∈ DVerts := (hdTriDistinct τ₀ hτ₀).2.2.2.2 (Finset.mem_sdiff.mp hv₀).1
        have hv_D : v ∈ DVerts := hdSubD (Finset.mem_sdiff.mp hv).1
        have hLen₀ : 2 ≤ (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v₀} (dTriFinset τ) b).length := by
          rw [← hdEq]
          exact (hChains u hu v₀ hv₀_D huv₀ τ₀ hτ₀ (by
            intro x hx; simp at hx; rcases hx with rfl | rfl
            · exact hu_τ₀
            · exact (Finset.mem_sdiff.mp hv₀).1) b).1
        have hLen : 2 ≤ (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b).length :=
          (hChains u hu v hv_D huv τ hτ (by
            intro x hx; simp at hx; rcases hx with rfl | rfl
            · exact hu_τ
            · exact (Finset.mem_sdiff.mp hv).1) b).1
        have hLast₀ : (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v₀} (dTriFinset τ) b).getD
            ((zhEdgeHalfChain K₁ DVerts sideOfTet {u, v₀} (dTriFinset τ) b).length - 1) ∅ =
            (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v₀} (dTriFinset τ) b)[
              (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v₀} (dTriFinset τ) b).length - 1]'(by omega) := by
          simp [List.getD, show (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v₀} (dTriFinset τ) b).length - 1 <
            (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v₀} (dTriFinset τ) b).length by omega]
        have hLast : (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b).getD
            ((zhEdgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b).length - 1) ∅ =
            (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b)[
              (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b).length - 1]'(by omega) := by
          simp [List.getD, show (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b).length - 1 <
            (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b).length by omega]
        rw [hLast₀, hLast, hChainLastEq {u, v₀} {u, v} (dTriFinset τ) b (by omega) (by omega)]
      · subst hvEq
        have hdNe : dTriFinset τ₀ ≠ dTriFinset τ := fun hd => hSame ⟨rfl, hd⟩
        have hv₀_D : v₀ ∈ DVerts := (hdTriDistinct τ₀ hτ₀).2.2.2.2 (Finset.mem_sdiff.mp hv₀).1
        have he_sub₀ : ({u, v₀} : Finset (Fin K₁.n)) ⊆ dTriFinset τ₀ := by
          intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact hu_τ₀
          · exact (Finset.mem_sdiff.mp hv₀).1
        have he_sub : ({u, v₀} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
          intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact hu_τ
          · exact (Finset.mem_sdiff.mp hv).1
        have hCh₀ := hChains u hu v₀ hv₀_D huv₀ τ₀ hτ₀ he_sub₀ b
        have hNotBdry : ¬ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ ({u, v₀} : Finset (Fin K₁.n)) ⊆ f := by
          intro hBdry
          exact hdNe ((hCh₀.2.2.2.2.2.2 hBdry).1 τ hτ he_sub).symm
        obtain ⟨_, τ', _, _, _, hTwo, hLen', hHeadEq, _, _⟩ := hCh₀.2.2.2.2.2.1 hNotBdry
        have hdτ_eq : dTriFinset τ = dTriFinset τ' := by
          rcases hTwo τ hτ he_sub with h1 | h2
          · exact absurd h1.symm hdNe
          · exact h2
        have hy_m : y = BraidClosure.mkR3
            (zhFinsetCentroid2D qPos {u, v₀}).1
            (zhFinsetCentroid2D qPos {u, v₀}).2 ((z_b * y 2) * z_b) := by
          apply hR3Ext
          · rw [(hMkR3 _ _ _).1, (hMkR3 _ _ _).2.1, hCentPair huv₀]
            exact hpEq
          · rw [(hMkR3 _ _ _).2.2]
            exact hy2_eq
        have hTr₀ := (hR₀.2.2.2.2.2.2.1 (z_b * y 2) ht_mem).1
        have hTr := (hR.2.2.2.2.2.2.1 (z_b * y 2) ht_mem).1
        rw [← hy_m] at hTr₀ hTr
        have hLen₀_raw : 2 ≤ (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v₀} (dTriFinset τ₀) b).length :=
          hCh₀.1
        have hLen'_raw : 2 ≤ (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v₀} (dTriFinset τ') b).length :=
          hLen'
        rw [hTr₀, hTr, hdτ_eq,
            hHeadDEq (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v₀} (dTriFinset τ₀) b) ∅ (by omega),
            hHeadDEq (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v₀} (dTriFinset τ') b) ∅ (by omega),
            hHeadEq (by omega) (by omega)]

  
  have hCanonFlag : ∀ u ∈ DVerts, ∀ b : Bool,
      ∀ τ ∈ dTris, u ∈ dTriFinset τ → ∀ v ∈ dTriFinset τ \ {u},
      ∀ y : R3,
        (y 0, y 1) ∈ segment ℝ (zhFinsetCentroid2D qPos {u, v})
          (zhFinsetCentroid2D qPos (dTriFinset τ)) →
        (if b then 0 ≤ y 2 ∧ y 2 ≤ 1 else -1 ≤ y 2 ∧ y 2 ≤ 0) →
        let z_b : ℝ := if b then 1 else -1
        let m_e := zhFinsetCentroid2D qPos {u, v}
        let c_τ := zhFinsetCentroid2D qPos (dTriFinset τ)
        let W := zhEdgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b
        let N := W.length - 1
        let lam := zhSegCoord2D m_e c_τ (y 0, y 1)
        let t := z_b * (y 2)
        u ≠ v ∧ v ∈ DVerts ∧ 2 ≤ W.length ∧
        0 ≤ lam ∧ lam ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
        (y 0, y 1) = (1 - lam) • m_e + lam • c_τ ∧
        y 2 = t * z_b ∧
        ∃ (s₂ s₃ : Finset (Fin K₁.n)) (α₁ α₂ α₃ : ℝ),
          s₂.card = 3 ∧ s₃.card = 4 ∧
          ({u, v} : Finset (Fin K₁.n)) ⊂ s₂ ∧ s₂ ⊂ s₃ ∧
          0 ≤ α₁ ∧ 0 ≤ α₂ ∧ 0 ≤ α₃ ∧ α₁ + α₂ + α₃ = 1 ∧
          Ψ_wall u b y = α₁ • simpBarycenter K₁.n {u, v} +
            α₂ • simpBarycenter K₁.n s₂ + α₃ • simpBarycenter K₁.n s₃ ∧
          ((t ≤ lam ∧ α₁ = 1 - lam ∧ α₂ = lam - t ∧ α₃ = t ∧
            s₂ = dTriFinset τ ∧
            ∀ hlast : N < W.length, s₃ = W[N]'hlast) ∨
           (∃ k : ℕ, ∃ hk : k + 1 < W.length,
             (k : ℝ) * t ≤ (N : ℝ) * lam ∧ (N : ℝ) * lam ≤ ((k + 1 : ℕ) : ℝ) * t ∧
             α₁ = 1 - t ∧ α₂ + α₃ = t ∧
             (((W[k]'(Nat.lt_of_succ_lt hk)).card = 3 ∧ (W[k + 1]'hk).card = 4 ∧
               s₂ = W[k]'(Nat.lt_of_succ_lt hk) ∧ s₃ = W[k + 1]'hk ∧
               α₂ = ((k + 1 : ℕ) : ℝ) * t - (N : ℝ) * lam ∧
               α₃ = (N : ℝ) * lam - (k : ℝ) * t) ∨
              ((W[k]'(Nat.lt_of_succ_lt hk)).card = 4 ∧ (W[k + 1]'hk).card = 3 ∧
               s₃ = W[k]'(Nat.lt_of_succ_lt hk) ∧ s₂ = W[k + 1]'hk ∧
               α₃ = ((k + 1 : ℕ) : ℝ) * t - (N : ℝ) * lam ∧
               α₂ = (N : ℝ) * lam - (k : ℝ) * t)))) := by
    intro u hu b τ hτ hu_τ v hv y hy_seg hy_z
    have huv : u ≠ v := fun hEq => (Finset.mem_sdiff.mp hv).2 (by simp [hEq])
    obtain ⟨_, _, _, hdCard, hdSubD⟩ := hdTriDistinct τ hτ
    have hv_D : v ∈ DVerts := hdSubD (Finset.mem_sdiff.mp hv).1
    have he_sub : ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
      intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact hu_τ
      · exact (Finset.mem_sdiff.mp hv).1
    have hCh := hChains u hu v hv_D huv τ hτ he_sub b
    have hR := hRectSpec u hu τ hτ hu_τ v hv b
    set z_b : ℝ := if b then 1 else -1
    have hy_z' : if 0 < z_b then 0 ≤ y 2 ∧ y 2 ≤ 1 else -1 ≤ y 2 ∧ y 2 ≤ 0 :=
      (hzCondIff b (y 2)).mpr hy_z
    obtain ⟨hlam0, hlam1, ht0, ht1, hy01, hy2, hBranches⟩ := hR.2.2.2.2.1 y ⟨hy_seg, hy_z'⟩
    have hEqΨ := hEqOnRect u hu b τ hτ hu_τ v hv y hy_seg hy_z
    set W := zhEdgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b
    have hWlen : 2 ≤ W.length := hCh.1
    refine ⟨huv, hv_D, hWlen, hlam0, hlam1, ht0, ht1, hy01, hy2, ?_⟩
    rcases hBranches with ⟨ht_le, hΦ_eq⟩ | ⟨k, hk, hlo, hhi, hΦ_eq⟩
    · have hlast : W.length - 1 < W.length := by omega
      obtain ⟨t_s, ht_s, hsub_s, _, hWlast, _, _⟩ := hCh.2.2.1 hlast
      have hgetD : W.getD (W.length - 1) ∅ = W[W.length - 1]'hlast := by
        simp [List.getD, hlast]
      have hs3_card : (W[W.length - 1]'hlast).card = 4 := by
        rw [hWlast]; exact hTetCard4 t_s ht_s
      have he_ss : ({u, v} : Finset (Fin K₁.n)) ⊂ dTriFinset τ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨he_sub, fun hEq => by have hc := congrArg Finset.card hEq; have := Finset.card_pair huv; omega⟩
      have hs2_ss : dTriFinset τ ⊂ W[W.length - 1]'hlast := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨by rwa [hWlast], fun hEq => by have hc := congrArg Finset.card hEq; omega⟩
      refine ⟨dTriFinset τ, W[W.length - 1]'hlast,
        1 - zhSegCoord2D (zhFinsetCentroid2D qPos {u, v}) (zhFinsetCentroid2D qPos (dTriFinset τ)) (y 0, y 1),
        zhSegCoord2D (zhFinsetCentroid2D qPos {u, v}) (zhFinsetCentroid2D qPos (dTriFinset τ)) (y 0, y 1) - z_b * y 2,
        z_b * y 2,
        hdCard, hs3_card, he_ss, hs2_ss,
        by linarith, by linarith, ht0, by ring, ?_,
        Or.inl ⟨ht_le, rfl, rfl, rfl, rfl, fun _ => rfl⟩⟩
      rw [hEqΨ, hΦ_eq, hgetD]
    · rcases (hCh.2.2.2.1 k hk).1 with ⟨hc3, hc4, hss⟩ | ⟨hc4, hc3, hss⟩
      · obtain ⟨w, _, hw_eq⟩ := (hCh.2.2.2.2.1 ⟨k, Nat.lt_of_succ_lt hk⟩).1 hc3
        have he_ss : ({u, v} : Finset (Fin K₁.n)) ⊂ W[k]'(Nat.lt_of_succ_lt hk) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨by rw [hw_eq]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp,
            fun hEq => by
              have hc : ({u, v} : Finset (Fin K₁.n)).card = (W[k]'(Nat.lt_of_succ_lt hk)).card :=
                congrArg Finset.card hEq
              dsimp only [W] at hc
              rw [Finset.card_pair huv, hc3] at hc
              omega⟩
        refine ⟨W[k]'(Nat.lt_of_succ_lt hk), W[k + 1]'hk,
          1 - z_b * y 2,
          ((k + 1 : ℕ) : ℝ) * (z_b * y 2) - ((W.length - 1 : ℕ) : ℝ) *
            zhSegCoord2D (zhFinsetCentroid2D qPos {u, v}) (zhFinsetCentroid2D qPos (dTriFinset τ)) (y 0, y 1),
          ((W.length - 1 : ℕ) : ℝ) *
            zhSegCoord2D (zhFinsetCentroid2D qPos {u, v}) (zhFinsetCentroid2D qPos (dTriFinset τ)) (y 0, y 1) -
            (k : ℝ) * (z_b * y 2),
          hc3, hc4, he_ss, hss,
          by linarith, by linarith, by linarith,
          by push_cast; ring,
          by rw [hEqΨ, hΦ_eq],
          Or.inr ⟨k, hk, hlo, hhi, rfl, by push_cast; ring, Or.inl ⟨hc3, hc4, rfl, rfl, rfl, rfl⟩⟩⟩
      · obtain ⟨w, _, hw_eq⟩ := (hCh.2.2.2.2.1 ⟨k + 1, hk⟩).1 hc3
        have he_ss : ({u, v} : Finset (Fin K₁.n)) ⊂ W[k + 1]'hk := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨by rw [hw_eq]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp,
            fun hEq => by
              have hc : ({u, v} : Finset (Fin K₁.n)).card = (W[k + 1]'hk).card :=
                congrArg Finset.card hEq
              dsimp only [W] at hc
              rw [Finset.card_pair huv, hc3] at hc
              omega⟩
        refine ⟨W[k + 1]'hk, W[k]'(Nat.lt_of_succ_lt hk),
          1 - z_b * y 2,
          ((W.length - 1 : ℕ) : ℝ) *
            zhSegCoord2D (zhFinsetCentroid2D qPos {u, v}) (zhFinsetCentroid2D qPos (dTriFinset τ)) (y 0, y 1) -
            (k : ℝ) * (z_b * y 2),
          ((k + 1 : ℕ) : ℝ) * (z_b * y 2) - ((W.length - 1 : ℕ) : ℝ) *
            zhSegCoord2D (zhFinsetCentroid2D qPos {u, v}) (zhFinsetCentroid2D qPos (dTriFinset τ)) (y 0, y 1),
          hc3, hc4, he_ss, hss,
          by linarith, by linarith, by linarith,
          by push_cast; ring, ?_,
          Or.inr ⟨k, hk, hlo, hhi, rfl, by push_cast; ring, Or.inr ⟨hc4, hc3, rfl, rfl, rfl, rfl⟩⟩⟩
        rw [hEqΨ, hΦ_eq]
        abel

  have hNonSeedInter : ∀ u ∈ DVerts, ∀ v ∈ DVerts, u ≠ v →
      ∀ τ ∈ dTris, ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ → ∀ b : Bool,
      let W := zhEdgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b
      ∀ j : ℕ, ∀ hj1 : j + 1 < W.length,
        (W[j]'(Nat.lt_of_succ_lt hj1)) ∩ DVerts = {u, v} := by
    intro u hu v hv huv τ hτ he_sub b W j hj1
    have hCh := hChains u hu v hv huv τ hτ he_sub b
    rcases (hCh.2.2.2.1 j hj1).1 with ⟨hc3, _, _⟩ | ⟨hc4, _, _⟩
    · obtain ⟨w, hw_notD, hw_eq⟩ := (hCh.2.2.2.2.1 ⟨j, Nat.lt_of_succ_lt hj1⟩).1 hc3
      rw [hw_eq]
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hxD⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hxD hw_notD
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hu⟩
        · exact ⟨Or.inr (Or.inl rfl), hv⟩
    · exact ((hCh.2.2.2.2.1 ⟨j, Nat.lt_of_succ_lt hj1⟩).2 hc4).2 hj1

  have hChainIdxMatch : ∀ u ∈ DVerts, ∀ b : Bool,
      ∀ τ₁ ∈ dTris, u ∈ dTriFinset τ₁ → ∀ v₁ ∈ dTriFinset τ₁ \ {u},
      ∀ τ₂ ∈ dTris, u ∈ dTriFinset τ₂ → ∀ v₂ ∈ dTriFinset τ₂ \ {u},
      let W₁ := zhEdgeHalfChain K₁ DVerts sideOfTet {u, v₁} (dTriFinset τ₁) b
      let W₂ := zhEdgeHalfChain K₁ DVerts sideOfTet {u, v₂} (dTriFinset τ₂) b
      ∀ j₁ : ℕ, ∀ hj₁ : j₁ + 1 < W₁.length,
      ∀ j₂ : ℕ, ∀ hj₂ : j₂ + 1 < W₂.length,
        W₁[j₁]'(Nat.lt_of_succ_lt hj₁) = W₂[j₂]'(Nat.lt_of_succ_lt hj₂) →
        v₁ = v₂ ∧ ((dTriFinset τ₁ = dTriFinset τ₂ ∧ j₁ = j₂) ∨ (j₁ = 0 ∧ j₂ = 0)) := by
    intro u hu b τ₁ hτ₁ hu_τ₁ v₁ hv₁ τ₂ hτ₂ hu_τ₂ v₂ hv₂ W₁ W₂ j₁ hj₁ j₂ hj₂ hEqS
    have huv₁ : u ≠ v₁ := fun h => (Finset.mem_sdiff.mp hv₁).2 (by simp [h])
    have huv₂ : u ≠ v₂ := fun h => (Finset.mem_sdiff.mp hv₂).2 (by simp [h])
    have hv₁_D : v₁ ∈ DVerts := (hdTriDistinct τ₁ hτ₁).2.2.2.2 (Finset.mem_sdiff.mp hv₁).1
    have hv₂_D : v₂ ∈ DVerts := (hdTriDistinct τ₂ hτ₂).2.2.2.2 (Finset.mem_sdiff.mp hv₂).1
    have he₁ : ({u, v₁} : Finset (Fin K₁.n)) ⊆ dTriFinset τ₁ := by
      intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact hu_τ₁
      · exact (Finset.mem_sdiff.mp hv₁).1
    have he₂ : ({u, v₂} : Finset (Fin K₁.n)) ⊆ dTriFinset τ₂ := by
      intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact hu_τ₂
      · exact (Finset.mem_sdiff.mp hv₂).1
    have hInt₁ := hNonSeedInter u hu v₁ hv₁_D huv₁ τ₁ hτ₁ he₁ b j₁ hj₁
    have hInt₂ := hNonSeedInter u hu v₂ hv₂_D huv₂ τ₂ hτ₂ he₂ b j₂ hj₂
    have hPairEq : ({u, v₁} : Finset (Fin K₁.n)) = {u, v₂} := by
      rw [← hInt₁, ← hInt₂, hEqS]
    have hv_eq : v₁ = v₂ := by
      have hv₁_mem : v₁ ∈ ({u, v₂} : Finset (Fin K₁.n)) := by rw [← hPairEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv₁_mem
      rcases hv₁_mem with rfl | h
      · exact absurd rfl huv₁
      · exact h
    subst hv_eq
    refine ⟨rfl, ?_⟩
    have hCh₁ := hChains u hu v₁ hv₁_D huv₁ τ₁ hτ₁ he₁ b
    by_cases hdEq : dTriFinset τ₁ = dTriFinset τ₂
    · left
      refine ⟨hdEq, ?_⟩
      have hW_eq : W₁ = W₂ := by dsimp [W₁, W₂]; rw [hdEq]
      have hEqS' : W₁[j₁]'(Nat.lt_of_succ_lt hj₁) =
          W₁[j₂]'(by rw [hW_eq]; exact Nat.lt_of_succ_lt hj₂) := by
        simpa [hW_eq] using hEqS
      exact (hCh₁.2.1.getElem_inj_iff).mp hEqS'
    · right
      have hNotBdry : ¬ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ ({u, v₁} : Finset (Fin K₁.n)) ⊆ f := by
        intro hBdry
        exact hdEq ((hCh₁.2.2.2.2.2.2 hBdry).1 τ₂ hτ₂ he₂).symm
      obtain ⟨_, τ', _, _, _, hTwo, hLen', hHeadEq, hDisjDrop, _⟩ := hCh₁.2.2.2.2.2.1 hNotBdry
      have hd₂_eq : dTriFinset τ₂ = dTriFinset τ' := by
        rcases hTwo τ₂ hτ₂ he₂ with h1 | h2
        · exact absurd h1.symm hdEq
        · exact h2
      have hW₂_eq : W₂ = zhEdgeHalfChain K₁ DVerts sideOfTet {u, v₁} (dTriFinset τ') b := by
        dsimp [W₂]; rw [hd₂_eq]
      have hLen₁_raw : 2 ≤ W₁.length := hCh₁.1
      have hLen'_raw : 2 ≤ (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v₁} (dTriFinset τ') b).length := hLen'
      have hLen₂_raw : 2 ≤ W₂.length := by rw [hW₂_eq]; exact hLen'_raw
      have hCh₂ := hChains u hu v₁ hv₁_D huv₁ τ₂ hτ₂ he₂ b
      have hMemDrop : ∀ (L : List (Finset (Fin K₁.n))) (j : ℕ) (h0 : 0 < j) (hj : j < L.length),
          L[j]'hj ∈ L.drop 1 := by
        intro L j h0 hj
        cases L with
        | nil => simp at hj
        | cons _ xs => rcases j with _ | j' <;> [omega; simp]
      rcases Nat.eq_zero_or_pos j₁ with rfl | hj₁_pos
      · refine ⟨rfl, ?_⟩
        by_contra hj₂_ne
        have hj₂_pos : 0 < j₂ := Nat.pos_of_ne_zero hj₂_ne
        have hHead : W₁[0]'(Nat.lt_of_succ_lt hj₁) = W₂[0]'(by omega) := by
          simpa [hW₂_eq] using hHeadEq (by omega) (by omega)
        rw [hHead] at hEqS
        exact hj₂_ne ((hCh₂.2.1.getElem_inj_iff).mp hEqS).symm
      · exfalso
        rcases Nat.eq_zero_or_pos j₂ with rfl | hj₂_pos
        · have hHead : W₁[0]'(by omega) = W₂[0]'(Nat.lt_of_succ_lt hj₂) := by
            simpa [hW₂_eq] using hHeadEq (by omega) (by omega)
          rw [← hHead] at hEqS
          exact (Nat.ne_of_gt hj₁_pos) ((hCh₁.2.1.getElem_inj_iff).mp hEqS)
        · have hm₁ : W₁[j₁]'(Nat.lt_of_succ_lt hj₁) ∈ W₁.drop 1 :=
            hMemDrop W₁ j₁ hj₁_pos (Nat.lt_of_succ_lt hj₁)
          have hm₂ : W₁[j₁]'(Nat.lt_of_succ_lt hj₁) ∈
              (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v₁} (dTriFinset τ') b).drop 1 := by
            rw [hEqS, ← hW₂_eq]
            exact hMemDrop W₂ j₂ hj₂_pos (Nat.lt_of_succ_lt hj₂)
          exact hDisjDrop _ hm₁ hm₂

  
  refine ⟨wallTris, Ψ_wall, rimSegs, ?_⟩
  intro u hu b
  dsimp only
  set O_u : R3 := BraidClosure.mkR3 (qPos u).1 (qPos u).2 0
  set z_b : ℝ := if b then (1 : ℝ) else -1
  set zs := dStarVerts u
  have hzs_eq : dStarVerts u = zs := rfl
  have hdStar_u :
      zs.Nodup ∧ u ∉ zs ∧ (∀ w ∈ zs, w ∈ DVerts) ∧
      (max (|(qPos u).1|) (|(qPos u).2|) < 1 →
        3 ≤ zs.length ∧
        (∀ w ∈ DVerts, w ≠ u → (w ∈ zs ↔ ∃ τ ∈ dTris, ({u, w} : Finset (Fin K₁.n)) ⊆ dTriFinset τ)) ∧
        (∀ k : Fin zs.length,
          let w₁ := zs[k.val]'k.isLt
          let w₂ := zs[(k.val + 1) % zs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
          0 < det2D (qPos w₁ - qPos u) (qPos w₂ - qPos u) ∧
          ∃ τ ∈ dTris, dTriFinset τ = {u, w₁, w₂})) ∧
      (max (|(qPos u).1|) (|(qPos u).2|) = 1 →
        2 ≤ zs.length ∧
        (∀ w ∈ DVerts, w ≠ u → (w ∈ zs ↔ ∃ τ ∈ dTris, ({u, w} : Finset (Fin K₁.n)) ⊆ dTriFinset τ)) ∧
        (∀ k : ℕ, ∀ hk : k + 1 < zs.length,
          let w₁ := zs[k]'(Nat.lt_of_succ_lt hk)
          let w₂ := zs[k + 1]'hk
          0 < det2D (qPos w₁ - qPos u) (qPos w₂ - qPos u) ∧
          ∃ τ ∈ dTris, dTriFinset τ = {u, w₁, w₂}) ∧
        (∀ k : Fin zs.length,
          (∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ ({u, zs[k.val]'k.isLt} : Finset (Fin K₁.n)) ⊆ f) ↔
            (k.val = 0 ∨ k.val + 1 = zs.length))) := hdStar u hu
  obtain ⟨hzs_nodup, hu_not_zs, hzs_in_D, hzs_int, hzs_bdry⟩ := hdStar_u
  set num_sec := numSecOf u
  have hNumSec_def : num_sec =
      if max (|(qPos u).1|) (|(qPos u).2|) < 1 then zs.length else zs.length - 1 := rfl

  have hWallTris_eq : wallTris u b = ((List.range (2 * num_sec)).map (wallBlk u b)).flatten := by
    rw [hWallTris_def, if_pos hu]
  have hRimSegs_eq : rimSegs u b = ((List.range (2 * num_sec)).map (rimBlk u b)).flatten := by
    rw [hRimSegs_def, if_pos hu]

  have hMaxLe : max (|(qPos u).1|) (|(qPos u).2|) ≤ 1 := hqPosInSq u hu
  have hMaxCases : max (|(qPos u).1|) (|(qPos u).2|) < 1 ∨
      max (|(qPos u).1|) (|(qPos u).2|) = 1 := lt_or_eq_of_le hMaxLe
  have hzs_len2 : 2 ≤ zs.length := by
    rcases hMaxCases with hlt | heq
    · have h3 := (hzs_int hlt).1; omega
    · exact (hzs_bdry heq).1
  have hNumSec_pos : 1 ≤ num_sec := by
    rw [hNumSec_def]
    rcases hMaxCases with hlt | heq
    · simp [hlt]; omega
    · simp [show ¬ max (|(qPos u).1|) (|(qPos u).2|) < 1 by linarith]; omega

  have hSecData : ∀ r : ℕ, r < num_sec →
      ∃ hr : r < zs.length ∧ (r + 1) % zs.length < zs.length,
        let w₁ := zs[r]'hr.1
        let w₂ := zs[(r + 1) % zs.length]'hr.2
        w₁ ∈ DVerts ∧ w₂ ∈ DVerts ∧ w₁ ≠ u ∧ w₂ ≠ u ∧ w₁ ≠ w₂ ∧
        ∃ τ ∈ dTris, dTriFinset τ = {u, w₁, w₂} := by
    intro r hr_sec
    have hr1 : r < zs.length := by
      rw [hNumSec_def] at hr_sec
      split_ifs at hr_sec <;> omega
    have hr2 : (r + 1) % zs.length < zs.length := Nat.mod_lt _ (by omega)
    refine ⟨⟨hr1, hr2⟩, ?_⟩
    dsimp only
    have hw₁_D : zs[r]'hr1 ∈ DVerts := hzs_in_D _ (List.getElem_mem _)
    have hw₂_D : zs[(r + 1) % zs.length]'hr2 ∈ DVerts := hzs_in_D _ (List.getElem_mem _)
    have hw₁_ne_u : zs[r]'hr1 ≠ u := by
      intro hEq; apply hu_not_zs; rw [← hEq]; exact List.getElem_mem _
    have hw₂_ne_u : zs[(r + 1) % zs.length]'hr2 ≠ u := by
      intro hEq; apply hu_not_zs; rw [← hEq]; exact List.getElem_mem _
    have hr_idx_ne : r ≠ (r + 1) % zs.length := by
      by_cases hlt : r + 1 < zs.length
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have heq : r + 1 = zs.length := by omega
        rw [heq, Nat.mod_self]; omega
    have hw₁_ne_w₂ : zs[r]'hr1 ≠ zs[(r + 1) % zs.length]'hr2 :=
      fun hEq => hr_idx_ne ((hzs_nodup.getElem_inj_iff).mp hEq)
    refine ⟨hw₁_D, hw₂_D, hw₁_ne_u, hw₂_ne_u, hw₁_ne_w₂, ?_⟩
    rcases hMaxCases with hlt_m | heq_m
    · exact ((hzs_int hlt_m).2.2 ⟨r, hr1⟩).2
    · have hr_lt1 : r + 1 < zs.length := by
        rw [hNumSec_def] at hr_sec
        simp only [show ¬ max (|(qPos u).1|) (|(qPos u).2|) < 1 by linarith, ↓reduceIte] at hr_sec
        omega
      obtain ⟨_, τ, hτ, hdτ⟩ := (hzs_bdry heq_m).2.2.1 r hr_lt1
      refine ⟨τ, hτ, ?_⟩
      simpa [Nat.mod_eq_of_lt hr_lt1] using hdτ

  have hSecTriNe : ∀ r₁ r₂ : ℕ, r₁ < num_sec → r₂ < num_sec → r₁ ≠ r₂ →
      ∀ (hr₁ : r₁ < zs.length ∧ (r₁ + 1) % zs.length < zs.length)
        (hr₂ : r₂ < zs.length ∧ (r₂ + 1) % zs.length < zs.length),
      ({u, zs[r₁]'hr₁.1, zs[(r₁ + 1) % zs.length]'hr₁.2} : Finset (Fin K₁.n)) ≠
      ({u, zs[r₂]'hr₂.1, zs[(r₂ + 1) % zs.length]'hr₂.2} : Finset (Fin K₁.n)) := by
    intro r₁ r₂ hr₁_s hr₂_s hne hr₁ hr₂ hEq
    have hPair : ({zs[r₁]'hr₁.1, zs[(r₁ + 1) % zs.length]'hr₁.2} : Finset (Fin K₁.n)) =
        {zs[r₂]'hr₂.1, zs[(r₂ + 1) % zs.length]'hr₂.2} := by
      ext x
      constructor
      · intro hx
        have hx' : x ∈ ({u, zs[r₂]'hr₂.1, zs[(r₂ + 1) % zs.length]'hr₂.2} : Finset (Fin K₁.n)) := by
          rw [← hEq]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          exact Or.inr hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx' ⊢
        rcases hx' with hxu | h2 | h3
        · exfalso
          rcases hx with h1 | h1
          · exact hu_not_zs (by rw [← hxu, h1]; exact List.getElem_mem _)
          · exact hu_not_zs (by rw [← hxu, h1]; exact List.getElem_mem _)
        · exact Or.inl h2
        · exact Or.inr h3
      · intro hx
        have hx' : x ∈ ({u, zs[r₁]'hr₁.1, zs[(r₁ + 1) % zs.length]'hr₁.2} : Finset (Fin K₁.n)) := by
          rw [hEq]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          exact Or.inr hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx' ⊢
        rcases hx' with hxu | h2 | h3
        · exfalso
          rcases hx with h1 | h1
          · exact hu_not_zs (by rw [← hxu, h1]; exact List.getElem_mem _)
          · exact hu_not_zs (by rw [← hxu, h1]; exact List.getElem_mem _)
        · exact Or.inl h2
        · exact Or.inr h3
    have hm1 : zs[r₁]'hr₁.1 ∈ ({zs[r₂]'hr₂.1, zs[(r₂ + 1) % zs.length]'hr₂.2} : Finset (Fin K₁.n)) := by
      rw [← hPair]; simp
    have hm2 : zs[r₂]'hr₂.1 ∈ ({zs[r₁]'hr₁.1, zs[(r₁ + 1) % zs.length]'hr₁.2} : Finset (Fin K₁.n)) := by
      rw [hPair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    have hr1_eq : r₁ = (r₂ + 1) % zs.length := by
      rcases hm1 with h | h
      · exact absurd ((hzs_nodup.getElem_inj_iff).mp h) hne
      · exact (hzs_nodup.getElem_inj_iff).mp h
    have hr2_eq : r₂ = (r₁ + 1) % zs.length := by
      rcases hm2 with h | h
      · exact absurd ((hzs_nodup.getElem_inj_iff).mp h).symm hne
      · exact (hzs_nodup.getElem_inj_iff).mp h
    rcases hMaxCases with hlt_m | heq_m
    · have h3 : 3 ≤ zs.length := (hzs_int hlt_m).1
      by_cases h1 : r₂ + 1 < zs.length
      · rw [Nat.mod_eq_of_lt h1] at hr1_eq
        by_cases h2 : r₁ + 1 < zs.length
        · rw [Nat.mod_eq_of_lt h2] at hr2_eq; omega
        · have heq1 : r₁ + 1 = zs.length := by omega
          rw [heq1, Nat.mod_self] at hr2_eq; omega
      · have heq2 : r₂ + 1 = zs.length := by omega
        rw [heq2, Nat.mod_self] at hr1_eq
        rw [hr1_eq, Nat.mod_eq_of_lt (by omega : 1 < zs.length)] at hr2_eq
        omega
    · have hlt1 : r₁ + 1 < zs.length := by
        rw [hNumSec_def] at hr₁_s
        simp only [show ¬ max (|(qPos u).1|) (|(qPos u).2|) < 1 by linarith, ↓reduceIte] at hr₁_s
        omega
      have hlt2 : r₂ + 1 < zs.length := by
        rw [hNumSec_def] at hr₂_s
        simp only [show ¬ max (|(qPos u).1|) (|(qPos u).2|) < 1 by linarith, ↓reduceIte] at hr₂_s
        omega
      rw [Nat.mod_eq_of_lt hlt2] at hr1_eq
      rw [Nat.mod_eq_of_lt hlt1] at hr2_eq
      omega

  have hBlkInfo : ∀ q : ℕ, q < 2 * num_sec →
      let r := q / 2
      ∃ (hr : r < zs.length ∧ (r + 1) % zs.length < zs.length) (τ : Fin K₁.n × Fin K₁.n × Fin K₁.n),
        let w_cur := if q % 2 = 0 then zs[r]'hr.1 else zs[(r + 1) % zs.length]'hr.2
        τ ∈ dTris ∧
        dTriFinset τ = {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} ∧
        u ∈ dTriFinset τ ∧ w_cur ∈ dTriFinset τ \ {u} ∧
        wallBlk u b q = zhRectWallFanTris O_u
          (zhFinsetCentroid2D qPos {u, w_cur})
          (zhFinsetCentroid2D qPos (dTriFinset τ)) z_b
          ((zhEdgeHalfChain K₁ DVerts sideOfTet {u, w_cur} (dTriFinset τ) b).length - 1) := by
    intro q hq
    obtain ⟨hr, hw₁_D, hw₂_D, hw₁_u, hw₂_u, _, τ, hτ, hdτ⟩ := hSecData (q / 2) (by omega)
    refine ⟨hr, τ, hτ, hdτ, ?_, ?_, ?_⟩
    · rw [hdτ]; simp
    · rw [hdτ, Finset.mem_sdiff]
      split_ifs
      · exact ⟨by simp, by simpa using hw₁_u⟩
      · exact ⟨by simp, by simpa using hw₂_u⟩
    · rw [hWallBlk_def]; dsimp only [O_u, z_b]; simp only [hzs_eq]
      simp [hr, hdτ]

  have hWallBlkPair : ∀ r : ℕ, r < num_sec →
      ∃ (hr : r < zs.length ∧ (r + 1) % zs.length < zs.length) (τ : Fin K₁.n × Fin K₁.n × Fin K₁.n),
        let w₁ := zs[r]'hr.1
        let w₂ := zs[(r + 1) % zs.length]'hr.2
        τ ∈ dTris ∧
        dTriFinset τ = {u, w₁, w₂} ∧
        u ∈ dTriFinset τ ∧ w₁ ∈ dTriFinset τ \ {u} ∧ w₂ ∈ dTriFinset τ \ {u} ∧
        wallBlk u b (2 * r) = zhRectWallFanTris O_u
          (zhFinsetCentroid2D qPos {u, w₁})
          (zhFinsetCentroid2D qPos (dTriFinset τ)) z_b
          ((zhEdgeHalfChain K₁ DVerts sideOfTet {u, w₁} (dTriFinset τ) b).length - 1) ∧
        wallBlk u b (2 * r + 1) = zhRectWallFanTris O_u
          (zhFinsetCentroid2D qPos {u, w₂})
          (zhFinsetCentroid2D qPos (dTriFinset τ)) z_b
          ((zhEdgeHalfChain K₁ DVerts sideOfTet {u, w₂} (dTriFinset τ) b).length - 1) := by
    intro r hr_sec
    obtain ⟨hr, _, _, hw₁_u, hw₂_u, _, τ, hτ, hdτ⟩ := hSecData r hr_sec
    refine ⟨hr, τ, hτ, hdτ, by rw [hdτ]; simp,
      by rw [hdτ, Finset.mem_sdiff]; exact ⟨by simp, by simpa using hw₁_u⟩,
      by rw [hdτ, Finset.mem_sdiff]; exact ⟨by simp, by simpa using hw₂_u⟩, ?_, ?_⟩
    · have hd2 : (2 * r) / 2 = r := by omega
      have hm2 : (2 * r) % 2 = 0 := by omega
      rw [hWallBlk_def]; dsimp only [O_u, z_b]; simp only [hzs_eq]
      simp [hd2, hm2, hr, hdτ]
    · have hd2 : (2 * r + 1) / 2 = r := by omega
      have hm2 : (2 * r + 1) % 2 = 1 := by omega
      rw [hWallBlk_def]; dsimp only [O_u, z_b]; simp only [hzs_eq]
      simp [hd2, hm2, hr, hdτ]

  have hCarrier : dualWall3D qPos dTris u b = ⋃ F ∈ wallTris u b, surfTriHull F := by
    let segs1 : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
      (List.range num_sec).flatMap (fun r =>
        if hr : r < zs.length ∧ (r + 1) % zs.length < zs.length then
          let w₁ := zs[r]'hr.1
          let w₂ := zs[(r + 1) % zs.length]'hr.2
          let τ_s : Finset (Fin K₁.n) := {u, w₁, w₂}
          let m₁ := zhFinsetCentroid2D qPos {u, w₁}
          let m₂ := zhFinsetCentroid2D qPos {u, w₂}
          let c_τ := zhFinsetCentroid2D qPos τ_s
          ((List.range 1).map (fun k =>
            (zhWallFanPt2D m₁ c_τ 1 k, zhWallFanPt2D m₁ c_τ 1 (k + 1)))) ++
          ((List.range 1).reverse.map (fun k =>
            (zhWallFanPt2D m₂ c_τ 1 (k + 1), zhWallFanPt2D m₂ c_τ 1 k)))
        else [])
    have hGamEq : dualGammaInt2D qPos dTris u = ⋃ seg ∈ segs1, segment ℝ seg.1 seg.2 :=
      ((hSector u hu).2.2 (fun _ _ => 1) (fun _ _ => le_rfl)).2.1
    simp only [hWallTris_eq, hRange2Flatten]
    ext y
    simp only [dualWall3D, Set.mem_iUnion, List.mem_flatMap, List.mem_range, List.mem_append]
    change ((y 0, y 1) ∈ dualGammaInt2D qPos dTris u ∧
        (if b then 0 ≤ y 2 ∧ y 2 ≤ 1 else -1 ≤ y 2 ∧ y 2 ≤ 0)) ↔ _
    constructor
    · rintro ⟨hy_gam, hy_z⟩
      rw [hGamEq] at hy_gam
      dsimp only [segs1] at hy_gam
      simp only [Set.mem_iUnion, List.mem_flatMap, List.mem_range] at hy_gam
      obtain ⟨seg, ⟨r, hr_sec, hseg_r⟩, hy_seg⟩ := hy_gam
      obtain ⟨hr, τ, hτ, hdτ, hu_τ, hw₁_sdiff, hw₂_sdiff, hBlk0, hBlk1⟩ := hWallBlkPair r hr_sec
      simp only [hr] at hseg_r
      change seg ∈
        [(zhWallFanPt2D (zhFinsetCentroid2D qPos {u, zs[r]'hr.1})
            (zhFinsetCentroid2D qPos {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2}) 1 0,
          zhWallFanPt2D (zhFinsetCentroid2D qPos {u, zs[r]'hr.1})
            (zhFinsetCentroid2D qPos {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2}) 1 1),
         (zhWallFanPt2D (zhFinsetCentroid2D qPos {u, zs[(r + 1) % zs.length]'hr.2})
            (zhFinsetCentroid2D qPos {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2}) 1 1,
          zhWallFanPt2D (zhFinsetCentroid2D qPos {u, zs[(r + 1) % zs.length]'hr.2})
            (zhFinsetCentroid2D qPos {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2}) 1 0)] at hseg_r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hseg_r
      have hm1_pt0 : zhWallFanPt2D (zhFinsetCentroid2D qPos {u, zs[r]'hr.1})
          (zhFinsetCentroid2D qPos {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2}) 1 0 =
          zhFinsetCentroid2D qPos {u, zs[r]'hr.1} := by
        unfold zhWallFanPt2D; ext <;> dsimp <;> ring
      have hm1_pt1 : zhWallFanPt2D (zhFinsetCentroid2D qPos {u, zs[r]'hr.1})
          (zhFinsetCentroid2D qPos {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2}) 1 1 =
          zhFinsetCentroid2D qPos {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} := by
        unfold zhWallFanPt2D; ext <;> dsimp <;> ring
      have hm2_pt0 : zhWallFanPt2D (zhFinsetCentroid2D qPos {u, zs[(r + 1) % zs.length]'hr.2})
          (zhFinsetCentroid2D qPos {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2}) 1 0 =
          zhFinsetCentroid2D qPos {u, zs[(r + 1) % zs.length]'hr.2} := by
        unfold zhWallFanPt2D; ext <;> dsimp <;> ring
      have hm2_pt1 : zhWallFanPt2D (zhFinsetCentroid2D qPos {u, zs[(r + 1) % zs.length]'hr.2})
          (zhFinsetCentroid2D qPos {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2}) 1 1 =
          zhFinsetCentroid2D qPos {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} := by
        unfold zhWallFanPt2D; ext <;> dsimp <;> ring
      have hy_z' : if 0 < z_b then 0 ≤ y 2 ∧ y 2 ≤ 1 else -1 ≤ y 2 ∧ y 2 ≤ 0 :=
        (hzCondIff b (y 2)).mpr hy_z
      rcases hseg_r with rfl | rfl
      · dsimp only at hy_seg
        rw [hm1_pt0, hm1_pt1, ← hdτ] at hy_seg
        have hy_R := (hRectSpec u hu τ hτ hu_τ _ hw₁_sdiff b).1
        have hy_in : y ∈ ⋃ F ∈ wallBlk u b (2 * r), surfTriHull F := by
          rw [hBlk0, ← hy_R]
          exact ⟨hy_seg, hy_z'⟩
        obtain ⟨F, hF, hyF⟩ := Set.mem_iUnion₂.mp hy_in
        exact ⟨F, ⟨r, hr_sec, Or.inl hF⟩, hyF⟩
      · dsimp only at hy_seg
        rw [hm2_pt0, hm2_pt1, segment_symm, ← hdτ] at hy_seg
        have hy_R := (hRectSpec u hu τ hτ hu_τ _ hw₂_sdiff b).1
        have hy_in : y ∈ ⋃ F ∈ wallBlk u b (2 * r + 1), surfTriHull F := by
          rw [hBlk1, ← hy_R]
          exact ⟨hy_seg, hy_z'⟩
        obtain ⟨F, hF, hyF⟩ := Set.mem_iUnion₂.mp hy_in
        exact ⟨F, ⟨r, hr_sec, Or.inr hF⟩, hyF⟩
    · rintro ⟨F, ⟨r, hr_sec, hF_in | hF_in⟩, hyF⟩
      · obtain ⟨hr, τ, hτ, _, hu_τ, hw₁_sdiff, _, hBlk0, _⟩ := hWallBlkPair r hr_sec
        have hy_R : y ∈ {y : R3 | (y 0, y 1) ∈ segment ℝ
            (zhFinsetCentroid2D qPos {u, zs[r]'hr.1})
            (zhFinsetCentroid2D qPos (dTriFinset τ)) ∧
            (if 0 < z_b then 0 ≤ y 2 ∧ y 2 ≤ 1 else -1 ≤ y 2 ∧ y 2 ≤ 0)} := by
          rw [(hRectSpec u hu τ hτ hu_τ _ hw₁_sdiff b).1, ← hBlk0]
          exact Set.mem_iUnion₂.mpr ⟨F, hF_in, hyF⟩
        have hw_ne : u ≠ zs[r]'hr.1 := fun h => (Finset.mem_sdiff.mp hw₁_sdiff).2 (by simp [h])
        refine ⟨⟨τ, hτ, hu_τ, _, hw₁_sdiff, ?_⟩, (hzCondIff b (y 2)).mp hy_R.2⟩
        rw [← hCentPair hw_ne, ← hCentTri τ hτ]
        exact hy_R.1
      · obtain ⟨hr, τ, hτ, _, hu_τ, _, hw₂_sdiff, _, hBlk1⟩ := hWallBlkPair r hr_sec
        have hy_R : y ∈ {y : R3 | (y 0, y 1) ∈ segment ℝ
            (zhFinsetCentroid2D qPos {u, zs[(r + 1) % zs.length]'hr.2})
            (zhFinsetCentroid2D qPos (dTriFinset τ)) ∧
            (if 0 < z_b then 0 ≤ y 2 ∧ y 2 ≤ 1 else -1 ≤ y 2 ∧ y 2 ≤ 0)} := by
          rw [(hRectSpec u hu τ hτ hu_τ _ hw₂_sdiff b).1, ← hBlk1]
          exact Set.mem_iUnion₂.mpr ⟨F, hF_in, hyF⟩
        have hw_ne : u ≠ zs[(r + 1) % zs.length]'hr.2 :=
          fun h => (Finset.mem_sdiff.mp hw₂_sdiff).2 (by simp [h])
        refine ⟨⟨τ, hτ, hu_τ, _, hw₂_sdiff, ?_⟩, (hzCondIff b (y 2)).mp hy_R.2⟩
        rw [← hCentPair hw_ne, ← hCentTri τ hτ]
        exact hy_R.1

  refine ⟨hCarrier, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩

  · 
    intro F hF
    rw [hWallTris_eq, List.mem_flatten] at hF
    obtain ⟨B, hB_mem, hF_B⟩ := hF
    rw [List.mem_map] at hB_mem
    obtain ⟨q, hq_mem, rfl⟩ := hB_mem
    have hq : q < 2 * num_sec := List.mem_range.mp hq_mem
    obtain ⟨hr, τ, hτ, _, hu_τ, hw_τ, hBlk⟩ := hBlkInfo q hq
    rw [hBlk] at hF_B
    have hSpecF := (hRectSpec u hu τ hτ hu_τ _ hw_τ b).2.2.1 F hF_B
    have hw_ne : u ≠ (if q % 2 = 0 then zs[q / 2]'hr.1 else zs[(q / 2 + 1) % zs.length]'hr.2) :=
      fun h => (Finset.mem_sdiff.mp hw_τ).2 (by simp [h])
    refine ⟨hSpecF.1, ?_⟩
    intro x hx
    obtain ⟨μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hsum, _, _, _, hxy, hz_lt⟩ := hSpecF.2.1 x hx
    rw [hCentPair hw_ne, hCentTri τ hτ] at hxy
    exact ⟨τ, hτ, hu_τ, _, hw_τ, μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hsum, hxy, hz_lt⟩

  · 
    intro i j hij
    have hConeInt_ex : ∃ ci : (R3 × R3 × R3) → Set R3,
        ∀ F : R3 × R3 × R3, ci F = interior (polyCellSet (tetCell (O_u, F.1, F.2.1, F.2.2))) :=
      ⟨_, fun _ => rfl⟩
    rcases hConeInt_ex with ⟨coneInt, hConeInt⟩
    rw [← hConeInt ((wallTris u b)[i.val]'i.isLt), ← hConeInt ((wallTris u b)[j.val]'j.isLt)]
    have hi_f : i.val < (((List.range (2 * num_sec)).map (wallBlk u b)).flatten).length := by
      rw [← hWallTris_eq]; exact i.isLt
    have hj_f : j.val < (((List.range (2 * num_sec)).map (wallBlk u b)).flatten).length := by
      rw [← hWallTris_eq]; exact j.isLt
    have hFi : (wallTris u b)[i.val]'i.isLt =
        (((List.range (2 * num_sec)).map (wallBlk u b)).flatten)[i.val]'hi_f := by
      simp only [hWallTris_eq]
    have hFj : (wallTris u b)[j.val]'j.isLt =
        (((List.range (2 * num_sec)).map (wallBlk u b)).flatten)[j.val]'hj_f := by
      simp only [hWallTris_eq]
    rw [hFi, hFj]
    refine hFlattenPair
      (fun (F₁ F₂ : R3 × R3 × R3) => Disjoint (coneInt F₁) (coneInt F₂))
      ((List.range (2 * num_sec)).map (wallBlk u b))
      (fun _ _ h => Disjoint.symm h)
      ?_ ?_ ⟨i.val, hi_f⟩ ⟨j.val, hj_f⟩
      (fun hEq => hij (Fin.ext (by have hv := congrArg Fin.val hEq; exact hv)))
    · intro q i' j' hne
      simp only [hConeInt]
      have hq : q.val < 2 * num_sec := by simpa using q.isLt
      obtain ⟨_, τ, hτ, _, hu_τ, hw_τ, hBlk⟩ := hBlkInfo q.val hq
      have hGet : (((List.range (2 * num_sec)).map (wallBlk u b))[q.val]'q.isLt) = wallBlk u b q.val := by
        simp
      have hi'' := i'.isLt
      simp only [hGet, hBlk] at hi''
      have hj'' := j'.isLt
      simp only [hGet, hBlk] at hj''
      have hDisj := (hRectSpec u hu τ hτ hu_τ _ hw_τ b).2.2.2.1 ⟨i'.val, hi''⟩ ⟨j'.val, hj''⟩
        (fun hEq => hne (Fin.ext (by have hv := congrArg Fin.val hEq; exact hv)))
      simpa [hGet, hBlk] using hDisj
    · intro q₁ q₂ hne F₁ hF₁ F₂ hF₂
      simp only [hConeInt]
      have hq₁ : q₁.val < 2 * num_sec := by simpa using q₁.isLt
      have hq₂ : q₂.val < 2 * num_sec := by simpa using q₂.isLt
      simp only [List.getElem_map, List.getElem_range] at hF₁ hF₂
      obtain ⟨hr₁, τ₁, hτ₁, hdτ₁, hu_τ₁, hw_τ₁, hBlk₁⟩ := hBlkInfo q₁.val hq₁
      obtain ⟨hr₂, τ₂, hτ₂, hdτ₂, hu_τ₂, hw_τ₂, hBlk₂⟩ := hBlkInfo q₂.val hq₂
      rw [hBlk₁] at hF₁
      rw [hBlk₂] at hF₂
      have hDiff : (if q₁.val % 2 = 0 then zs[q₁.val / 2]'hr₁.1 else zs[(q₁.val / 2 + 1) % zs.length]'hr₁.2) ≠
          (if q₂.val % 2 = 0 then zs[q₂.val / 2]'hr₂.1 else zs[(q₂.val / 2 + 1) % zs.length]'hr₂.2) ∨
          dTriFinset τ₁ ≠ dTriFinset τ₂ := by
        by_cases hrEq : q₁.val / 2 = q₂.val / 2
        · left
          have hpar : (q₁.val % 2 = 0) ≠ (q₂.val % 2 = 0) := by
            intro hp
            apply hne
            apply Fin.ext
            by_cases hp1 : q₁.val % 2 = 0
            · have hp2 : q₂.val % 2 = 0 := hp ▸ hp1; omega
            · have hp2 : q₂.val % 2 ≠ 0 := fun h2 => hp1 (hp.symm ▸ h2); omega
          obtain ⟨_, _, _, _, _, hw12_ne, _⟩ := hSecData (q₁.val / 2) (by omega)
          by_cases hp1 : q₁.val % 2 = 0
          · have hp2 : q₂.val % 2 ≠ 0 := fun h2 => hpar (by simp [hp1, h2])
            simp only [hp1, hp2, ↓reduceIte]
            simpa [hrEq] using hw12_ne
          · have hp2 : q₂.val % 2 = 0 := by
              by_contra h2; exact hpar (by simp [hp1, h2])
            simp only [hp1, hp2, ↓reduceIte]
            simpa [hrEq] using hw12_ne.symm
        · right
          rw [hdτ₁, hdτ₂]
          exact hSecTriNe (q₁.val / 2) (q₂.val / 2) (by omega) (by omega) hrEq hr₁ hr₂
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨μ₀, μ₁, μ₂, _, _, _, hsum₁, hμ₀_pos, hμ₁_pos, hμ₂_pos, hxy₁, _⟩ :=
        ((hRectSpec u hu τ₁ hτ₁ hu_τ₁ _ hw_τ₁ b).2.2.1 F₁ hF₁).2.1 x hx₁
      obtain ⟨ν₀, ν₁, ν₂, _, _, _, hsum₂, hν₀_pos, hν₁_pos, hν₂_pos, hxy₂, _⟩ :=
        ((hRectSpec u hu τ₂ hτ₂ hu_τ₂ _ hw_τ₂ b).2.2.1 F₂ hF₂).2.1 x hx₂
      have hw₁_ne : u ≠ (if q₁.val % 2 = 0 then zs[q₁.val / 2]'hr₁.1 else zs[(q₁.val / 2 + 1) % zs.length]'hr₁.2) :=
        fun h => (Finset.mem_sdiff.mp hw_τ₁).2 (by simp [h])
      have hw₂_ne : u ≠ (if q₂.val % 2 = 0 then zs[q₂.val / 2]'hr₂.1 else zs[(q₂.val / 2 + 1) % zs.length]'hr₂.2) :=
        fun h => (Finset.mem_sdiff.mp hw_τ₂).2 (by simp [h])
      rw [hCentPair hw₁_ne, hCentTri τ₁ hτ₁] at hxy₁
      rw [hCentPair hw₂_ne, hCentTri τ₂ hτ₂] at hxy₂
      exact ((hSector u hu).2.1 τ₁ hτ₁ hu_τ₁ _ hw_τ₁ τ₂ hτ₂ hu_τ₂ _ hw_τ₂ hDiff).1
        (x 0, x 1) ⟨μ₀, μ₁, μ₂, hμ₀_pos, hμ₁_pos, hμ₂_pos, hsum₁, hxy₁⟩
        ⟨ν₀, ν₁, ν₂, hν₀_pos, hν₁_pos, hν₂_pos, hsum₂, hxy₂⟩

  · 
    let rectSets : List (Set R3) :=
      (List.range (2 * num_sec)).map (fun q => ⋃ F ∈ wallBlk u b q, surfTriHull F)
    have hUnionEq : dualWall3D qPos dTris u b = ⋃ S ∈ rectSets, S := by
      rw [hCarrier]
      ext y
      simp only [hWallTris_eq, rectSets, Set.mem_iUnion, List.mem_flatten, List.mem_map]
      constructor
      · rintro ⟨F, ⟨B, ⟨q, hq, rfl⟩, hF_B⟩, hyF⟩
        exact ⟨_, ⟨q, hq, rfl⟩, Set.mem_iUnion₂.mpr ⟨F, hF_B, hyF⟩⟩
      · rintro ⟨_, ⟨q, hq, rfl⟩, hyS⟩
        obtain ⟨F, hF_B, hyF⟩ := Set.mem_iUnion₂.mp hyS
        exact ⟨F, ⟨_, ⟨q, hq, rfl⟩, hF_B⟩, hyF⟩
    rw [hUnionEq]
    refine (hContUnionList (Ψ_wall u b) rectSets ?_).2
    intro S hS
    rw [List.mem_map] at hS
    obtain ⟨q, hq_mem, rfl⟩ := hS
    have hq : q < 2 * num_sec := List.mem_range.mp hq_mem
    refine ⟨hClosed_list (wallBlk u b q), ?_⟩
    obtain ⟨hr, τ, hτ, _, hu_τ, hw_τ, hBlk⟩ := hBlkInfo q hq
    have hR := hRectSpec u hu τ hτ hu_τ _ hw_τ b
    have hContΦ : ContinuousOn
        (zhRectWallFanEval K₁.n
          (zhFinsetCentroid2D qPos {u, if q % 2 = 0 then zs[q / 2]'hr.1 else zs[(q / 2 + 1) % zs.length]'hr.2})
          (zhFinsetCentroid2D qPos (dTriFinset τ)) z_b
          {u, if q % 2 = 0 then zs[q / 2]'hr.1 else zs[(q / 2 + 1) % zs.length]'hr.2}
          (dTriFinset τ)
          (zhEdgeHalfChain K₁ DVerts sideOfTet
            {u, if q % 2 = 0 then zs[q / 2]'hr.1 else zs[(q / 2 + 1) % zs.length]'hr.2}
            (dTriFinset τ) b))
        (⋃ F ∈ wallBlk u b q, surfTriHull F) :=
      hR.2.1.continuousOn
    refine hContΦ.congr (fun y hy => ?_)
    rw [hBlk, ← hR.1] at hy
    exact hEqOnRect u hu b τ hτ hu_τ _ hw_τ y hy.1 ((hzCondIff b (y 2)).mp hy.2)

  · 
    clear hWallBlk_def hWallTris_def hWallTris_eq hRimBlk_def hRimSegs_def hRimSegs_eq
      hBlkInfo hWallBlkPair hCarrier hRectSpec hEqOnRect hSector hClosed_tri hClosed_list
      hContUnionList hG1MedSeg
    intro y₁ hy₁ y₂ hy₂ hEqΨ
    obtain ⟨τ₁, hτ₁, hu_τ₁, v₁, hv₁, hy₁_seg0⟩ := hy₁.1
    obtain ⟨τ₂, hτ₂, hu_τ₂, v₂, hv₂, hy₂_seg0⟩ := hy₂.1
    have huv₁0 : u ≠ v₁ := fun h => (Finset.mem_sdiff.mp hv₁).2 (by simp [h])
    have huv₂0 : u ≠ v₂ := fun h => (Finset.mem_sdiff.mp hv₂).2 (by simp [h])
    have hy₁_seg : (y₁ 0, y₁ 1) ∈ segment ℝ (zhFinsetCentroid2D qPos {u, v₁})
        (zhFinsetCentroid2D qPos (dTriFinset τ₁)) := by
      rwa [hCentPair huv₁0, hCentTri τ₁ hτ₁]
    have hy₂_seg : (y₂ 0, y₂ 1) ∈ segment ℝ (zhFinsetCentroid2D qPos {u, v₂})
        (zhFinsetCentroid2D qPos (dTriFinset τ₂)) := by
      rwa [hCentPair huv₂0, hCentTri τ₂ hτ₂]
    obtain ⟨huv₁, hv₁_D, hW₁_len, hlam₁0, hlam₁1, ht₁0, ht₁1, hy₁_xy, hy₁_z,
      s₂, s₃, α₁, α₂, α₃, hs₂_c, hs₃_c, he₁_s2, hs2_s3, hα₁0, hα₂0, hα₃0, hα_sum,
      hΨ₁_eq, hCase₁⟩ := hCanonFlag u hu b τ₁ hτ₁ hu_τ₁ v₁ hv₁ y₁ hy₁_seg hy₁.2
    obtain ⟨huv₂, hv₂_D, hW₂_len, hlam₂0, hlam₂1, ht₂0, ht₂1, hy₂_xy, hy₂_z,
      s'₂, s'₃, β₁, β₂, β₃, hs'₂_c, hs'₃_c, he₂_s2, hs'2_s3, hβ₁0, hβ₂0, hβ₃0, hβ_sum,
      hΨ₂_eq, hCase₂⟩ := hCanonFlag u hu b τ₂ hτ₂ hu_τ₂ v₂ hv₂ y₂ hy₂_seg hy₂.2
    have hFlagEq : α₁ • simpBarycenter K₁.n {u, v₁} + α₂ • simpBarycenter K₁.n s₂ +
        α₃ • simpBarycenter K₁.n s₃ =
        β₁ • simpBarycenter K₁.n {u, v₂} + β₂ • simpBarycenter K₁.n s'₂ +
        β₃ • simpBarycenter K₁.n s'₃ := by
      rw [← hΨ₁_eq, ← hΨ₂_eq, hEqΨ]
    obtain ⟨hαβ₁, hαβ₂, hαβ₃, hv_of_α₁, hs₂_of_α₂, hs₃_of_α₃⟩ :=
      (zh_barycentric_flag_level_set_uniqueness_and_support K₁.n u v₁ s₂ s₃ α₁ α₂ α₃
        huv₁ hs₂_c hs₃_c he₁_s2 hs2_s3 hα₁0 hα₂0 hα₃0 hα_sum).2.2.2.2.2
        v₂ s'₂ s'₃ β₁ β₂ β₃ huv₂ hs'₂_c hs'₃_c he₂_s2 hs'2_s3 hβ₁0 hβ₂0 hβ₃0 hβ_sum hFlagEq
    set lam₁ := zhSegCoord2D (zhFinsetCentroid2D qPos {u, v₁}) (zhFinsetCentroid2D qPos (dTriFinset τ₁)) (y₁ 0, y₁ 1)
    set lam₂ := zhSegCoord2D (zhFinsetCentroid2D qPos {u, v₂}) (zhFinsetCentroid2D qPos (dTriFinset τ₂)) (y₂ 0, y₂ 1)
    set t₁ := z_b * y₁ 2
    set t₂ := z_b * y₂ 2
    set W₁ := zhEdgeHalfChain K₁ DVerts sideOfTet {u, v₁} (dTriFinset τ₁) b
    set W₂ := zhEdgeHalfChain K₁ DVerts sideOfTet {u, v₂} (dTriFinset τ₂) b
    have he₁_sub : ({u, v₁} : Finset (Fin K₁.n)) ⊆ dTriFinset τ₁ := by
      intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact hu_τ₁
      · exact (Finset.mem_sdiff.mp hv₁).1
    have he₂_sub : ({u, v₂} : Finset (Fin K₁.n)) ⊆ dTriFinset τ₂ := by
      intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact hu_τ₂
      · exact (Finset.mem_sdiff.mp hv₂).1
    have hCh₁ := hChains u hu v₁ hv₁_D huv₁ τ₁ hτ₁ he₁_sub b
    have hCh₂ := hChains u hu v₂ hv₂_D huv₂ τ₂ hτ₂ he₂_sub b
    have hd₁_from_W : s₃ = W₁[W₁.length - 1]'(by omega) → s₃ ∩ DVerts = dTriFinset τ₁ := by
      intro hs₃_eq; rw [hs₃_eq]; exact (hCh₁.2.2.1 (by omega)).choose_spec.2.2.2.2.1
    have hd₂_from_W : s'₃ = W₂[W₂.length - 1]'(by omega) → s'₃ ∩ DVerts = dTriFinset τ₂ := by
      intro hs'₃_eq; rw [hs'₃_eq]; exact (hCh₂.2.2.1 (by omega)).choose_spec.2.2.2.2.1
    rcases hCase₁ with ⟨ht₁_le, hα₁_def, hα₂_def, hα₃_def, hs₂_def, hs₃_def⟩ |
        ⟨k₁, hk₁, hk₁_lo, hk₁_hi, hα₁_def, hα₂₃_sum, hk₁_sub⟩
    · rcases hCase₂ with ⟨ht₂_le, hβ₁_def, hβ₂_def, hβ₃_def, hs'₂_def, hs'₃_def⟩ |
          ⟨k₂, hk₂, hk₂_lo, hk₂_hi, hβ₁_def, hβ₂₃_sum, hk₂_sub⟩
      · have hlam_eq : lam₁ = lam₂ := by linarith
        have ht_eq : t₁ = t₂ := by linarith
        apply hR3Ext
        · rw [hy₁_xy, hy₂_xy, ← hlam_eq]
          rcases eq_or_lt_of_le hlam₁0 with hlam0 | hlam_pos
          · rw [← hlam0]; simp
            rw [hv_of_α₁ (by linarith)]
          · have hd_eq : dTriFinset τ₁ = dTriFinset τ₂ := by
              have hsum23 : 0 < α₂ + α₃ := by linarith
              rcases eq_or_lt_of_le hα₂0 with hα₂_z | hα₂_p
              · have hs₃_eq := hs₃_of_α₃ (by linarith)
                rw [← hd₁_from_W (hs₃_def (by omega)), ← hd₂_from_W (hs'₃_def (by omega)), hs₃_eq]
              · have hs₂_eq := hs₂_of_α₂ hα₂_p
                rwa [hs₂_def, hs'₂_def] at hs₂_eq
            rw [hd_eq]
            rcases lt_or_eq_of_le hlam₁1 with hlam_lt1 | hlam1
            · rw [hv_of_α₁ (by linarith)]
            · rw [hlam1]; simp
        · rw [hy₁_z, hy₂_z, ht_eq]
      · have hs₂_ne : s₂ ≠ s'₂ := by
          intro hEqS
          have hs'₂_in_W₂ : ∃ j : Fin W₂.length, W₂[j.val]'j.isLt = s'₂ := by
            rcases hk₂_sub with ⟨_, _, h1, _, _, _⟩ | ⟨_, _, _, h1, _, _⟩
            · exact ⟨⟨k₂, Nat.lt_of_succ_lt hk₂⟩, h1.symm⟩
            · exact ⟨⟨k₂ + 1, hk₂⟩, h1.symm⟩
          obtain ⟨j₂, hj₂_eq⟩ := hs'₂_in_W₂
          obtain ⟨w, hw_notD, hw_eq⟩ := (hCh₂.2.2.2.2.1 j₂).1 (by rwa [hj₂_eq])
          have hw_in_s2 : w ∈ dTriFinset τ₁ := by
            rw [← hs₂_def, hEqS, ← hj₂_eq, hw_eq]; simp
          exact hw_notD ((hdTriDistinct τ₁ hτ₁).2.2.2.2 hw_in_s2)
        have hα₂_zero : α₂ = 0 := by
          rcases eq_or_lt_of_le hα₂0 with hz | hp
          · exact hz.symm
          · exact absurd (hs₂_of_α₂ hp) hs₂_ne
        have hβ₂_zero : β₂ = 0 := by linarith
        have hlam₁_t₁ : lam₁ = t₁ := by linarith
        have ht_eq : t₁ = t₂ := by linarith
        rcases eq_or_lt_of_le ht₁0 with ht0 | ht_pos
        · have ht₁_z : t₁ = 0 := ht0.symm
          have ht₂_z : t₂ = 0 := by linarith
          have hlam₁_z : lam₁ = 0 := by linarith
          have hN₂_pos : (0 : ℝ) < ((W₂.length - 1 : ℕ) : ℝ) := by
            exact_mod_cast (show 0 < W₂.length - 1 by omega)
          have hlam₂_z : lam₂ = 0 := by
            have hhi' : ((W₂.length - 1 : ℕ) : ℝ) * lam₂ ≤ 0 := by
              simpa [ht₂_z] using hk₂_hi
            nlinarith
          apply hR3Ext
          · rw [hy₁_xy, hy₂_xy, hlam₁_z, hlam₂_z, hv_of_α₁ (by linarith)]; simp
          · rw [hy₁_z, hy₂_z, ht₁_z, ht₂_z]
        · have hs₃_eq : s₃ = s'₃ := hs₃_of_α₃ (by linarith)
          have hs'₃_int3 : (s'₃ ∩ DVerts).card = 3 := by
            rw [← hs₃_eq, hd₁_from_W (hs₃_def (by omega))]
            exact (hdTriDistinct τ₁ hτ₁).2.2.2.1
          rcases hk₂_sub with ⟨_, _, _, hs'₃_W, hβ₂_f, _⟩ | ⟨_, _, hs'₃_W, _, _, _⟩
          · by_cases hk2_last : k₂ + 1 = W₂.length - 1
            · have hN₂_pos : (0 : ℝ) < ((W₂.length - 1 : ℕ) : ℝ) := by
                exact_mod_cast (show 0 < W₂.length - 1 by omega)
              have hlam₂_t₂ : lam₂ = t₂ := by
                have hk2_r : ((k₂ + 1 : ℕ) : ℝ) = ((W₂.length - 1 : ℕ) : ℝ) := by
                  exact_mod_cast hk2_last
                rw [hk2_r] at hβ₂_f
                nlinarith
              have hd_eq : dTriFinset τ₁ = dTriFinset τ₂ := by
                have hs'₃_last : s'₃ = W₂[W₂.length - 1]'(by omega) := by
                  simpa [hk2_last] using hs'₃_W
                rw [← hd₁_from_W (hs₃_def (by omega)), ← hd₂_from_W hs'₃_last, hs₃_eq]
              apply hR3Ext
              · rw [hy₁_xy, hy₂_xy, hlam₁_t₁, hlam₂_t₂, ht_eq, hd_eq]
                rcases lt_or_eq_of_le ht₂1 with ht_lt1 | ht1
                · rw [hv_of_α₁ (by linarith)]
                · rw [ht1]; simp
              · rw [hy₁_z, hy₂_z, ht_eq]
            · exfalso
              have hk2_lt2 : (k₂ + 1) + 1 < W₂.length := by omega
              have hInt2 := hNonSeedInter u hu v₂ hv₂_D huv₂ τ₂ hτ₂ he₂_sub b (k₂ + 1) hk2_lt2
              rw [← hs'₃_W] at hInt2
              rw [hInt2, Finset.card_pair huv₂] at hs'₃_int3
              omega
          · exfalso
            have hInt2 := hNonSeedInter u hu v₂ hv₂_D huv₂ τ₂ hτ₂ he₂_sub b k₂ hk₂
            rw [← hs'₃_W] at hInt2
            rw [hInt2, Finset.card_pair huv₂] at hs'₃_int3
            omega
    · rcases hCase₂ with ⟨ht₂_le, hβ₁_def, hβ₂_def, hβ₃_def, hs'₂_def, hs'₃_def⟩ |
          ⟨k₂, hk₂, hk₂_lo, hk₂_hi, hβ₁_def, hβ₂₃_sum, hk₂_sub⟩
      · have hs₂_ne : s₂ ≠ s'₂ := by
          intro hEqS
          have hs₂_in_W₁ : ∃ j : Fin W₁.length, W₁[j.val]'j.isLt = s₂ := by
            rcases hk₁_sub with ⟨_, _, h1, _, _, _⟩ | ⟨_, _, _, h1, _, _⟩
            · exact ⟨⟨k₁, Nat.lt_of_succ_lt hk₁⟩, h1.symm⟩
            · exact ⟨⟨k₁ + 1, hk₁⟩, h1.symm⟩
          obtain ⟨j₁, hj₁_eq⟩ := hs₂_in_W₁
          obtain ⟨w, hw_notD, hw_eq⟩ := (hCh₁.2.2.2.2.1 j₁).1 (by rwa [hj₁_eq])
          have hw_in_s'2 : w ∈ dTriFinset τ₂ := by
            rw [← hs'₂_def, ← hEqS, ← hj₁_eq, hw_eq]; simp
          exact hw_notD ((hdTriDistinct τ₂ hτ₂).2.2.2.2 hw_in_s'2)
        have hα₂_zero : α₂ = 0 := by
          rcases eq_or_lt_of_le hα₂0 with hz | hp
          · exact hz.symm
          · exact absurd (hs₂_of_α₂ hp) hs₂_ne
        have hβ₂_zero : β₂ = 0 := by linarith
        have hlam₂_t₂ : lam₂ = t₂ := by linarith
        have ht_eq : t₁ = t₂ := by linarith
        rcases eq_or_lt_of_le ht₂0 with ht0 | ht_pos
        · have ht₂_z : t₂ = 0 := ht0.symm
          have ht₁_z : t₁ = 0 := by linarith
          have hlam₂_z : lam₂ = 0 := by linarith
          have hN₁_pos : (0 : ℝ) < ((W₁.length - 1 : ℕ) : ℝ) := by
            exact_mod_cast (show 0 < W₁.length - 1 by omega)
          have hlam₁_z : lam₁ = 0 := by
            have hhi' : ((W₁.length - 1 : ℕ) : ℝ) * lam₁ ≤ 0 := by
              simpa [ht₁_z] using hk₁_hi
            nlinarith
          apply hR3Ext
          · rw [hy₁_xy, hy₂_xy, hlam₁_z, hlam₂_z, hv_of_α₁ (by linarith)]; simp
          · rw [hy₁_z, hy₂_z, ht₁_z, ht₂_z]
        · have hs₃_eq : s₃ = s'₃ := hs₃_of_α₃ (by linarith)
          have hs₃_int3 : (s₃ ∩ DVerts).card = 3 := by
            rw [hs₃_eq, hd₂_from_W (hs'₃_def (by omega))]
            exact (hdTriDistinct τ₂ hτ₂).2.2.2.1
          rcases hk₁_sub with ⟨_, _, _, hs₃_W, hα₂_f, _⟩ | ⟨_, _, hs₃_W, _, _, _⟩
          · by_cases hk1_last : k₁ + 1 = W₁.length - 1
            · have hN₁_pos : (0 : ℝ) < ((W₁.length - 1 : ℕ) : ℝ) := by
                exact_mod_cast (show 0 < W₁.length - 1 by omega)
              have hlam₁_t₁ : lam₁ = t₁ := by
                have hk1_r : ((k₁ + 1 : ℕ) : ℝ) = ((W₁.length - 1 : ℕ) : ℝ) := by
                  exact_mod_cast hk1_last
                rw [hk1_r] at hα₂_f
                nlinarith
              have hd_eq : dTriFinset τ₁ = dTriFinset τ₂ := by
                have hs₃_last : s₃ = W₁[W₁.length - 1]'(by omega) := by
                  simpa [hk1_last] using hs₃_W
                rw [← hd₁_from_W hs₃_last, ← hd₂_from_W (hs'₃_def (by omega)), hs₃_eq]
              apply hR3Ext
              · rw [hy₁_xy, hy₂_xy, hlam₁_t₁, hlam₂_t₂, ht_eq, hd_eq]
                rcases lt_or_eq_of_le ht₂1 with ht_lt1 | ht1
                · rw [hv_of_α₁ (by linarith)]
                · rw [ht1]; simp
              · rw [hy₁_z, hy₂_z, ht_eq]
            · exfalso
              have hk1_lt2 : (k₁ + 1) + 1 < W₁.length := by omega
              have hInt1 := hNonSeedInter u hu v₁ hv₁_D huv₁ τ₁ hτ₁ he₁_sub b (k₁ + 1) hk1_lt2
              rw [← hs₃_W] at hInt1
              rw [hInt1, Finset.card_pair huv₁] at hs₃_int3
              omega
          · exfalso
            have hInt1 := hNonSeedInter u hu v₁ hv₁_D huv₁ τ₁ hτ₁ he₁_sub b k₁ hk₁
            rw [← hs₃_W] at hInt1
            rw [hInt1, Finset.card_pair huv₁] at hs₃_int3
            omega
      · have ht_eq : t₁ = t₂ := by linarith
        have hN₁_pos : (0 : ℝ) < ((W₁.length - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < W₁.length - 1 by omega)
        have hN₂_pos : (0 : ℝ) < ((W₂.length - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < W₂.length - 1 by omega)
        rcases eq_or_lt_of_le ht₁0 with ht0 | ht_pos
        · have ht₁_z : t₁ = 0 := ht0.symm
          have ht₂_z : t₂ = 0 := by linarith
          have hlam₁_z : lam₁ = 0 := by
            have hhi' : ((W₁.length - 1 : ℕ) : ℝ) * lam₁ ≤ 0 := by simpa [ht₁_z] using hk₁_hi
            nlinarith
          have hlam₂_z : lam₂ = 0 := by
            have hhi' : ((W₂.length - 1 : ℕ) : ℝ) * lam₂ ≤ 0 := by simpa [ht₂_z] using hk₂_hi
            nlinarith
          apply hR3Ext
          · rw [hy₁_xy, hy₂_xy, hlam₁_z, hlam₂_z, hv_of_α₁ (by linarith)]; simp
          · rw [hy₁_z, hy₂_z, ht₁_z, ht₂_z]
        · rcases eq_or_lt_of_le hα₂0 with hα₂_z | hα₂_p
          · have hβ₂_z : β₂ = 0 := by linarith
            have hα₃_p : 0 < α₃ := by linarith
            have hs₃_eq : s₃ = s'₃ := hs₃_of_α₃ hα₃_p
            have hj₁_ex : ∃ j₁ : ℕ, ∃ hj₁ : j₁ < W₁.length,
                W₁[j₁]'hj₁ = s₃ ∧ ((W₁.length - 1 : ℕ) : ℝ) * lam₁ = (j₁ : ℝ) * t₁ := by
              rcases hk₁_sub with ⟨_, _, _, hs₃_W, hα₂_f, _⟩ | ⟨_, _, hs₃_W, _, _, hα₂_f⟩
              · exact ⟨k₁ + 1, hk₁, hs₃_W.symm, by linarith⟩
              · exact ⟨k₁, Nat.lt_of_succ_lt hk₁, hs₃_W.symm, by linarith⟩
            have hj₂_ex : ∃ j₂ : ℕ, ∃ hj₂ : j₂ < W₂.length,
                W₂[j₂]'hj₂ = s'₃ ∧ ((W₂.length - 1 : ℕ) : ℝ) * lam₂ = (j₂ : ℝ) * t₂ := by
              rcases hk₂_sub with ⟨_, _, _, hs'₃_W, hβ₂_f, _⟩ | ⟨_, _, hs'₃_W, _, _, hβ₂_f⟩
              · exact ⟨k₂ + 1, hk₂, hs'₃_W.symm, by linarith⟩
              · exact ⟨k₂, Nat.lt_of_succ_lt hk₂, hs'₃_W.symm, by linarith⟩
            obtain ⟨j₁, hj₁, hj₁_W, hj₁_lam⟩ := hj₁_ex
            obtain ⟨j₂, hj₂, hj₂_W, hj₂_lam⟩ := hj₂_ex
            by_cases hj₁_lt : j₁ + 1 < W₁.length
            · by_cases hj₂_lt : j₂ + 1 < W₂.length
              · have hMatch := hChainIdxMatch u hu b τ₁ hτ₁ hu_τ₁ v₁ hv₁ τ₂ hτ₂ hu_τ₂ v₂ hv₂
                  j₁ hj₁_lt j₂ hj₂_lt (by rw [hj₁_W, hj₂_W, hs₃_eq])
                rcases hMatch with ⟨hv_eq, ⟨hd_eq, hj_eq⟩ | ⟨rfl, rfl⟩⟩
                · have hN_eq : W₁.length = W₂.length := by dsimp [W₁, W₂]; rw [hv_eq, hd_eq]
                  have hlam_eq : lam₁ = lam₂ := by
                    have hN_r : ((W₁.length - 1 : ℕ) : ℝ) = ((W₂.length - 1 : ℕ) : ℝ) := by rw [hN_eq]
                    rw [hN_r, hj_eq, ht_eq] at hj₁_lam
                    nlinarith
                  apply hR3Ext
                  · rw [hy₁_xy, hy₂_xy, hlam_eq, hv_eq, hd_eq]
                  · rw [hy₁_z, hy₂_z, ht_eq]
                · have hlam₁_z : lam₁ = 0 := by
                    simp only [Nat.cast_zero, zero_mul] at hj₁_lam; nlinarith
                  have hlam₂_z : lam₂ = 0 := by
                    simp only [Nat.cast_zero, zero_mul] at hj₂_lam; nlinarith
                  apply hR3Ext
                  · rw [hy₁_xy, hy₂_xy, hlam₁_z, hlam₂_z, hv_eq]; simp
                  · rw [hy₁_z, hy₂_z, ht_eq]
              · exfalso
                have hj₂_last : j₂ = W₂.length - 1 := by omega
                have hInt₁ := hNonSeedInter u hu v₁ hv₁_D huv₁ τ₁ hτ₁ he₁_sub b j₁ hj₁_lt
                have hInt₂ := hd₂_from_W (by simp only [← hj₂_W, hj₂_last])
                have hc : ({u, v₁} : Finset (Fin K₁.n)).card = (dTriFinset τ₂).card := by
                  rw [← hInt₁, hj₁_W, hs₃_eq, hInt₂]
                rw [Finset.card_pair huv₁, (hdTriDistinct τ₂ hτ₂).2.2.2.1] at hc
                omega
            · have hj₁_last : j₁ = W₁.length - 1 := by omega
              have hj₂_last : j₂ = W₂.length - 1 := by
                by_contra hj₂_ne
                have hj₂_lt : j₂ + 1 < W₂.length := by omega
                have hInt₂ := hNonSeedInter u hu v₂ hv₂_D huv₂ τ₂ hτ₂ he₂_sub b j₂ hj₂_lt
                have hInt₁ := hd₁_from_W (by simp only [← hj₁_W, hj₁_last])
                have hc : (dTriFinset τ₁).card = ({u, v₂} : Finset (Fin K₁.n)).card := by
                  rw [← hInt₁, hs₃_eq, ← hj₂_W, hInt₂]
                rw [Finset.card_pair huv₂, (hdTriDistinct τ₁ hτ₁).2.2.2.1] at hc
                omega
              have hd_eq : dTriFinset τ₁ = dTriFinset τ₂ := by
                rw [← hd₁_from_W (by simp only [← hj₁_W, hj₁_last]),
                    ← hd₂_from_W (by simp only [← hj₂_W, hj₂_last]), hs₃_eq]
              have hlam₁_t₁ : lam₁ = t₁ := by rw [hj₁_last] at hj₁_lam; nlinarith
              have hlam₂_t₂ : lam₂ = t₂ := by rw [hj₂_last] at hj₂_lam; nlinarith
              apply hR3Ext
              · rw [hy₁_xy, hy₂_xy, hlam₁_t₁, hlam₂_t₂, ht_eq, hd_eq]
                rcases lt_or_eq_of_le ht₂1 with ht_lt1 | ht1
                · rw [hv_of_α₁ (by linarith)]
                · rw [ht1]; simp
              · rw [hy₁_z, hy₂_z, ht_eq]
          · have hs₂_eq : s₂ = s'₂ := hs₂_of_α₂ hα₂_p
            rcases eq_or_lt_of_le hα₃0 with hα₃_z | hα₃_p
            · have hβ₃_z : β₃ = 0 := by linarith
              have hj₁_ex : ∃ j₁ : ℕ, ∃ hj₁ : j₁ + 1 < W₁.length,
                  W₁[j₁]'(Nat.lt_of_succ_lt hj₁) = s₂ ∧
                  ((W₁.length - 1 : ℕ) : ℝ) * lam₁ = (j₁ : ℝ) * t₁ := by
                rcases hk₁_sub with ⟨_, _, hs₂_W, _, _, hα₃_f⟩ | ⟨_, hc3, _, hs₂_W, hα₃_f, _⟩
                · exact ⟨k₁, hk₁, hs₂_W.symm, by linarith⟩
                · have hk1_lt : (k₁ + 1) + 1 < W₁.length := by
                    by_contra hge
                    have hlast_eq : k₁ + 1 = W₁.length - 1 := by omega
                    obtain ⟨t_s, ht_s, _, _, hWlast, _, _⟩ := hCh₁.2.2.1 (by omega)
                    have hc4 : (W₁[k₁ + 1]'hk₁).card = 4 := by
                      simpa [W₁, hlast_eq, hWlast] using hTetCard4 t_s ht_s
                    omega
                  exact ⟨k₁ + 1, hk1_lt, hs₂_W.symm, by push_cast at hα₃_f ⊢; linarith⟩
              have hj₂_ex : ∃ j₂ : ℕ, ∃ hj₂ : j₂ + 1 < W₂.length,
                  W₂[j₂]'(Nat.lt_of_succ_lt hj₂) = s'₂ ∧
                  ((W₂.length - 1 : ℕ) : ℝ) * lam₂ = (j₂ : ℝ) * t₂ := by
                rcases hk₂_sub with ⟨_, _, hs'₂_W, _, _, hβ₃_f⟩ | ⟨_, hc3, _, hs'₂_W, hβ₃_f, _⟩
                · exact ⟨k₂, hk₂, hs'₂_W.symm, by linarith⟩
                · have hk2_lt : (k₂ + 1) + 1 < W₂.length := by
                    by_contra hge
                    have hlast_eq : k₂ + 1 = W₂.length - 1 := by omega
                    obtain ⟨t_s, ht_s, _, _, hWlast, _, _⟩ := hCh₂.2.2.1 (by omega)
                    have hc4 : (W₂[k₂ + 1]'hk₂).card = 4 := by
                      simpa [W₂, hlast_eq, hWlast] using hTetCard4 t_s ht_s
                    omega
                  exact ⟨k₂ + 1, hk2_lt, hs'₂_W.symm, by push_cast at hβ₃_f ⊢; linarith⟩
              obtain ⟨j₁, hj₁, hj₁_W, hj₁_lam⟩ := hj₁_ex
              obtain ⟨j₂, hj₂, hj₂_W, hj₂_lam⟩ := hj₂_ex
              have hMatch := hChainIdxMatch u hu b τ₁ hτ₁ hu_τ₁ v₁ hv₁ τ₂ hτ₂ hu_τ₂ v₂ hv₂
                j₁ hj₁ j₂ hj₂ (by rw [hj₁_W, hj₂_W, hs₂_eq])
              rcases hMatch with ⟨hv_eq, ⟨hd_eq, hj_eq⟩ | ⟨rfl, rfl⟩⟩
              · have hN_eq : W₁.length = W₂.length := by dsimp [W₁, W₂]; rw [hv_eq, hd_eq]
                have hlam_eq : lam₁ = lam₂ := by
                  have hN_r : ((W₁.length - 1 : ℕ) : ℝ) = ((W₂.length - 1 : ℕ) : ℝ) := by rw [hN_eq]
                  rw [hN_r, hj_eq, ht_eq] at hj₁_lam
                  nlinarith
                apply hR3Ext
                · rw [hy₁_xy, hy₂_xy, hlam_eq, hv_eq, hd_eq]
                · rw [hy₁_z, hy₂_z, ht_eq]
              · have hlam₁_z : lam₁ = 0 := by
                  simp only [Nat.cast_zero, zero_mul] at hj₁_lam; nlinarith
                have hlam₂_z : lam₂ = 0 := by
                  simp only [Nat.cast_zero, zero_mul] at hj₂_lam; nlinarith
                apply hR3Ext
                · rw [hy₁_xy, hy₂_xy, hlam₁_z, hlam₂_z, hv_eq]; simp
                · rw [hy₁_z, hy₂_z, ht_eq]
            · have hs₃_eq : s₃ = s'₃ := hs₃_of_α₃ hα₃_p
              have hj₁_s2 : ∃ j₁ : ℕ, ∃ hj₁ : j₁ + 1 < W₁.length,
                  W₁[j₁]'(Nat.lt_of_succ_lt hj₁) = s₂ ∧ (j₁ = k₁ ∨ j₁ = k₁ + 1) := by
                rcases hk₁_sub with ⟨_, _, hs₂_W, _, _, _⟩ | ⟨_, hc3, _, hs₂_W, _, _⟩
                · exact ⟨k₁, hk₁, hs₂_W.symm, Or.inl rfl⟩
                · have hk1_lt : (k₁ + 1) + 1 < W₁.length := by
                    by_contra hge
                    have hlast_eq : k₁ + 1 = W₁.length - 1 := by omega
                    obtain ⟨t_s, ht_s, _, _, hWlast, _, _⟩ := hCh₁.2.2.1 (by omega)
                    have hc4 : (W₁[k₁ + 1]'hk₁).card = 4 := by
                      simpa [W₁, hlast_eq, hWlast] using hTetCard4 t_s ht_s
                    omega
                  exact ⟨k₁ + 1, hk1_lt, hs₂_W.symm, Or.inr rfl⟩
              have hj₂_s2 : ∃ j₂ : ℕ, ∃ hj₂ : j₂ + 1 < W₂.length,
                  W₂[j₂]'(Nat.lt_of_succ_lt hj₂) = s'₂ ∧ (j₂ = k₂ ∨ j₂ = k₂ + 1) := by
                rcases hk₂_sub with ⟨_, _, hs'₂_W, _, _, _⟩ | ⟨_, hc3, _, hs'₂_W, _, _⟩
                · exact ⟨k₂, hk₂, hs'₂_W.symm, Or.inl rfl⟩
                · have hk2_lt : (k₂ + 1) + 1 < W₂.length := by
                    by_contra hge
                    have hlast_eq : k₂ + 1 = W₂.length - 1 := by omega
                    obtain ⟨t_s, ht_s, _, _, hWlast, _, _⟩ := hCh₂.2.2.1 (by omega)
                    have hc4 : (W₂[k₂ + 1]'hk₂).card = 4 := by
                      simpa [W₂, hlast_eq, hWlast] using hTetCard4 t_s ht_s
                    omega
                  exact ⟨k₂ + 1, hk2_lt, hs'₂_W.symm, Or.inr rfl⟩
              obtain ⟨j₁, hj₁, hj₁_W, hj₁_k⟩ := hj₁_s2
              obtain ⟨j₂, hj₂, hj₂_W, hj₂_k⟩ := hj₂_s2
              have hMatch := hChainIdxMatch u hu b τ₁ hτ₁ hu_τ₁ v₁ hv₁ τ₂ hτ₂ hu_τ₂ v₂ hv₂
                j₁ hj₁ j₂ hj₂ (by rw [hj₁_W, hj₂_W, hs₂_eq])
              have hv_eq : v₁ = v₂ := hMatch.1
              have hd_eq : dTriFinset τ₁ = dTriFinset τ₂ := by
                rcases hMatch.2 with ⟨hd, _⟩ | ⟨hj₁0, hj₂0⟩
                · exact hd
                · have hk₁0 : k₁ = 0 := by rcases hj₁_k with h | h <;> omega
                  have hk₂0 : k₂ = 0 := by rcases hj₂_k with h | h <;> omega
                  have hs₃_W1 : W₁[1]'(by omega) = s₃ := by
                    rcases hk₁_sub with ⟨_, _, _, h3, _, _⟩ | ⟨_, _, h3, h2, _, _⟩
                    · simpa [hk₁0] using h3.symm
                    · exfalso
                      have h01 : W₁[0]'(by omega) = W₁[1]'(by omega) := by
                        simpa [hj₁0, hk₁0] using hj₁_W.trans h2
                      exact (by omega : 0 ≠ 1) ((hCh₁.2.1.getElem_inj_iff).mp h01)
                  have hs'₃_W2 : W₂[1]'(by omega) = s'₃ := by
                    rcases hk₂_sub with ⟨_, _, _, h3, _, _⟩ | ⟨_, _, h3, h2, _, _⟩
                    · simpa [hk₂0] using h3.symm
                    · exfalso
                      have h01 : W₂[0]'(by omega) = W₂[1]'(by omega) := by
                        simpa [hj₂0, hk₂0] using hj₂_W.trans h2
                      exact (by omega : 0 ≠ 1) ((hCh₂.2.1.getElem_inj_iff).mp h01)
                  by_contra hdNe
                  have hNotBdry : ¬ ∃ f : Finset (Fin K₁.n),
                      K₁.isBdryFace f ∧ ({u, v₁} : Finset (Fin K₁.n)) ⊆ f := by
                    intro hBdry
                    subst hv_eq
                    exact hdNe ((hCh₁.2.2.2.2.2.2 hBdry).1 τ₂ hτ₂ he₂_sub).symm
                  obtain ⟨_, τ', _, _, _, hTwo, _, _, hDisjDrop, _⟩ := hCh₁.2.2.2.2.2.1 hNotBdry
                  have hd₂_eq : dTriFinset τ₂ = dTriFinset τ' := by
                    subst hv_eq
                    rcases hTwo τ₂ hτ₂ he₂_sub with h1 | h2
                    · exact absurd h1.symm hdNe
                    · exact h2
                  have hMemDrop1 : ∀ (L : List (Finset (Fin K₁.n))) (h1 : 1 < L.length), L[1]'h1 ∈ L.drop 1 := by
                    intro L h1
                    cases L with
                    | nil => simp at h1
                    | cons _ xs => cases xs with | nil => simp at h1 | cons _ _ => simp
                  have hm1 : W₁[1]'(by omega) ∈ W₁.drop 1 := hMemDrop1 W₁ (by omega)
                  have hm2 : W₁[1]'(by omega) ∈
                      (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v₁} (dTriFinset τ') b).drop 1 := by
                    have hW₂_eq : W₂ = zhEdgeHalfChain K₁ DVerts sideOfTet {u, v₁} (dTriFinset τ') b := by
                      dsimp [W₂]; rw [hv_eq, hd₂_eq]
                    rw [hs₃_W1, hs₃_eq, ← hs'₃_W2, ← hW₂_eq]
                    exact hMemDrop1 W₂ (by omega)
                  exact hDisjDrop _ hm1 hm2
              have hW_eq : W₁ = W₂ := by dsimp [W₁, W₂]; rw [hv_eq, hd_eq]
              have hk_eq : k₁ = k₂ := by
                rcases hk₁_sub with ⟨_, _, hs₂_W1, hs₃_W1, _, _⟩ | ⟨_, _, hs₃_W1, hs₂_W1, _, _⟩ <;>
                rcases hk₂_sub with ⟨_, _, hs'₂_W2, hs'₃_W2, _, _⟩ | ⟨_, _, hs'₃_W2, hs'₂_W2, _, _⟩
                · have hEqIdx : W₁[k₁]'(Nat.lt_of_succ_lt hk₁) = W₁[k₂]'(by omega) := by
                    simpa [← hW_eq] using hs₂_W1.symm.trans (hs₂_eq.trans hs'₂_W2)
                  exact (hCh₁.2.1.getElem_inj_iff).mp hEqIdx
                · exfalso
                  have hEqIdx1 : W₁[k₁]'(Nat.lt_of_succ_lt hk₁) = W₁[k₂ + 1]'(by omega) := by
                    simpa [← hW_eq] using hs₂_W1.symm.trans (hs₂_eq.trans hs'₂_W2)
                  have hEqIdx2 : W₁[k₁ + 1]'hk₁ = W₁[k₂]'(by omega) := by
                    simpa [← hW_eq] using hs₃_W1.symm.trans (hs₃_eq.trans hs'₃_W2)
                  have hi1 := (hCh₁.2.1.getElem_inj_iff).mp hEqIdx1
                  have hi2 := (hCh₁.2.1.getElem_inj_iff).mp hEqIdx2
                  omega
                · exfalso
                  have hEqIdx1 : W₁[k₁ + 1]'hk₁ = W₁[k₂]'(by omega) := by
                    simpa [← hW_eq] using hs₂_W1.symm.trans (hs₂_eq.trans hs'₂_W2)
                  have hEqIdx2 : W₁[k₁]'(Nat.lt_of_succ_lt hk₁) = W₁[k₂ + 1]'(by omega) := by
                    simpa [← hW_eq] using hs₃_W1.symm.trans (hs₃_eq.trans hs'₃_W2)
                  have hi1 := (hCh₁.2.1.getElem_inj_iff).mp hEqIdx1
                  have hi2 := (hCh₁.2.1.getElem_inj_iff).mp hEqIdx2
                  omega
                · have hEqIdx : W₁[k₁]'(Nat.lt_of_succ_lt hk₁) = W₁[k₂]'(by omega) := by
                    simpa [← hW_eq] using hs₃_W1.symm.trans (hs₃_eq.trans hs'₃_W2)
                  exact (hCh₁.2.1.getElem_inj_iff).mp hEqIdx
              have hN_eq : ((W₁.length - 1 : ℕ) : ℝ) = ((W₂.length - 1 : ℕ) : ℝ) := by rw [hW_eq]
              have hlam_eq : lam₁ = lam₂ := by
                rcases hk₁_sub with ⟨hc3_1, _, _, _, _, hα₃_f⟩ | ⟨hc4_1, _, _, _, _, hα₂_f⟩ <;>
                rcases hk₂_sub with ⟨hc3_2, _, _, _, _, hβ₃_f⟩ | ⟨hc4_2, _, _, _, _, hβ₂_f⟩
                · rw [hN_eq, hk_eq, ht_eq] at hα₃_f; nlinarith
                · exfalso
                  have hcEq : (W₁[k₁]'(Nat.lt_of_succ_lt hk₁)).card = (W₂[k₂]'(Nat.lt_of_succ_lt hk₂)).card := by
                    congr 1 <;> simp [← hW_eq, hk_eq]
                  omega
                · exfalso
                  have hcEq : (W₁[k₁]'(Nat.lt_of_succ_lt hk₁)).card = (W₂[k₂]'(Nat.lt_of_succ_lt hk₂)).card := by
                    congr 1 <;> simp [← hW_eq, hk_eq]
                  omega
                · rw [hN_eq, hk_eq, ht_eq] at hα₂_f; nlinarith
              apply hR3Ext
              · rw [hy₁_xy, hy₂_xy, hlam_eq, hv_eq, hd_eq]
              · rw [hy₁_z, hy₂_z, ht_eq]

  · 
    intro F hF
    rw [hWallTris_eq, List.mem_flatten] at hF
    obtain ⟨B, hB_mem, hF_B⟩ := hF
    rw [List.mem_map] at hB_mem
    obtain ⟨q, hq_mem, rfl⟩ := hB_mem
    have hq : q < 2 * num_sec := List.mem_range.mp hq_mem
    obtain ⟨hr, τ, hτ, _, hu_τ, hw_τ, hBlk⟩ := hBlkInfo q hq
    set v := if q % 2 = 0 then zs[q / 2]'hr.1 else zs[(q / 2 + 1) % zs.length]'hr.2
    rw [hBlk] at hF_B
    have hR := hRectSpec u hu τ hτ hu_τ v hw_τ b
    obtain ⟨_, _, ⟨A, hAF⟩, ⟨s₂, s₃, hs_cases, he_s2, hs2_s3, hImg⟩⟩ := hR.2.2.1 F hF_B
    have hSubRect : surfTriHull F ⊆ {y : R3 |
        (y 0, y 1) ∈ segment ℝ (zhFinsetCentroid2D qPos {u, v})
          (zhFinsetCentroid2D qPos (dTriFinset τ)) ∧
        (if 0 < z_b then 0 ≤ y 2 ∧ y 2 ≤ 1 else -1 ≤ y 2 ∧ y 2 ≤ 0)} := by
      rw [hR.1]
      exact fun y hy => Set.mem_iUnion₂.mpr ⟨F, hF_B, hy⟩
    have hEqF : Set.EqOn (Ψ_wall u b)
        (zhRectWallFanEval K₁.n (zhFinsetCentroid2D qPos {u, v})
          (zhFinsetCentroid2D qPos (dTriFinset τ)) z_b {u, v} (dTriFinset τ)
          (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b))
        (surfTriHull F) := by
      intro y hy
      have hyR := hSubRect hy
      exact hEqOnRect u hu b τ hτ hu_τ v hw_τ y hyR.1 ((hzCondIff b (y 2)).mp hyR.2)
    have hv_D : v ∈ DVerts := (hdTriDistinct τ hτ).2.2.2.2 (Finset.mem_sdiff.mp hw_τ).1
    have hvu : v ≠ u := by
      have hv_not := (Finset.mem_sdiff.mp hw_τ).2
      simpa using hv_not
    have he_sub : ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
      intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact hu_τ
      · exact (Finset.mem_sdiff.mp hw_τ).1
    have hCh := hChains u hu v hv_D hvu.symm τ hτ he_sub b
    set W := zhEdgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b
    have ht₁_ex : ∃ t₁ ∈ K₁.tets, sideOfTet t₁ = b ∧ s₃ = tetFinset t₁ := by
      rcases hs_cases with ⟨_, rfl⟩ | ⟨k, hk, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
      · have hlast : W.length - 1 < W.length :=
          Nat.sub_lt (Nat.zero_lt_of_lt hCh.1) Nat.zero_lt_one
        obtain ⟨t_s, ht_s, _, hside, hWlast, _, _⟩ := hCh.2.2.1 hlast
        refine ⟨t_s, ht_s, hside, ?_⟩
        simpa [List.getD, hlast] using hWlast
      · have hc4 : (W[k + 1]'hk).card = 4 := by
          rcases (hCh.2.2.2.1 k hk).1 with ⟨_, hc4, _⟩ | ⟨_, hc3, _⟩
          · exact hc4
          · exfalso
            have hlt := Finset.card_lt_card hs2_s3
            have hle := Finset.card_lt_card he_s2
            rw [Finset.card_pair hvu.symm] at hle
            dsimp only [W] at hlt hle
            omega
        obtain ⟨⟨t₁, ht₁, hside, hWt, _⟩, _⟩ := (hCh.2.2.2.2.1 ⟨k + 1, hk⟩).2 hc4
        exact ⟨t₁, ht₁, hside, hWt⟩
      · have hc4 : (W[k]'(Nat.lt_of_succ_lt hk)).card = 4 := by
          rcases (hCh.2.2.2.1 k hk).1 with ⟨hc3, _, _⟩ | ⟨hc4, _, _⟩
          · exfalso
            have hlt := Finset.card_lt_card hs2_s3
            have hle := Finset.card_lt_card he_s2
            rw [Finset.card_pair hvu.symm] at hle
            dsimp only [W] at hlt hle
            omega
          · exact hc4
        obtain ⟨⟨t₁, ht₁, hside, hWt, _⟩, _⟩ := (hCh.2.2.2.2.1 ⟨k, Nat.lt_of_succ_lt hk⟩).2 hc4
        exact ⟨t₁, ht₁, hside, hWt⟩
    obtain ⟨t₁, ht₁, hside, rfl⟩ := ht₁_ex
    refine ⟨⟨A, hEqF.trans hAF⟩, ⟨v, s₂, t₁, hv_D, hvu, ht₁, hside, he_s2, hs2_s3, ?_⟩⟩
    rw [hEqF.image_eq]
    exact hImg

  · 
    intro p hp
    obtain ⟨τ, hτ, hu_τ, v, hv, hp_seg0⟩ := hp
    have huv : u ≠ v := fun h => (Finset.mem_sdiff.mp hv).2 (by simp [h])
    have hp_seg : p ∈ segment ℝ (zhFinsetCentroid2D qPos {u, v})
        (zhFinsetCentroid2D qPos (dTriFinset τ)) := by
      rwa [hCentPair huv, hCentTri τ hτ]
    let x : R3 := BraidClosure.mkR3 p.1 p.2 0
    have hx01 : (x 0, x 1) = p := by ext <;> simp [x, BraidClosure.mkR3]
    have hx2 : x 2 = 0 := by simp [x, BraidClosure.mkR3]
    have hx_z : if b then 0 ≤ x 2 ∧ x 2 ≤ 1 else -1 ≤ x 2 ∧ x 2 ≤ 0 := by
      rw [hx2]; cases b <;> simp
    rw [hEqOnRect u hu b τ hτ hu_τ v hv x (by rwa [hx01]) hx_z]
    rw [segment_eq_image] at hp_seg
    obtain ⟨lam, hlam, hp_eq⟩ := hp_seg
    dsimp only at hp_eq
    have hEq0 := (hRectSpec u hu τ hτ hu_τ v hv b).2.2.2.2.2.1 lam hlam
    dsimp only at hEq0
    rw [hp_eq] at hEq0
    rw [hEq0, ← hp_eq, hCentPair huv, hCentTri τ hτ, hG1MedSeg τ hτ u hu_τ v hv lam hlam]

  · 
    intro y hy hy2_ne
    obtain ⟨τ, hτ, hu_τ, v, hv, hy_seg0⟩ := hy.1
    have huv0 : u ≠ v := fun h => (Finset.mem_sdiff.mp hv).2 (by simp [h])
    have hy_seg : (y 0, y 1) ∈ segment ℝ (zhFinsetCentroid2D qPos {u, v})
        (zhFinsetCentroid2D qPos (dTriFinset τ)) := by
      rwa [hCentPair huv0, hCentTri τ hτ]
    obtain ⟨huv, hv_D, _, _, _, ht0, _, _, hy2_eq,
      s₂, s₃, α₁, α₂, α₃, hs₂_c, hs₃_c, he_s2, hs2_s3, hα₁0, hα₂0, hα₃0, hα_sum,
      hΨ_eq, hCases⟩ := hCanonFlag u hu b τ hτ hu_τ v hv y hy_seg hy.2
    have ht_pos : 0 < z_b * y 2 := by
      rcases eq_or_lt_of_le ht0 with htz | htp
      · exfalso; rw [← htz, zero_mul] at hy2_eq; exact hy2_ne hy2_eq
      · exact htp
    have he_sub : ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
      intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact hu_τ
      · exact (Finset.mem_sdiff.mp hv).1
    have hCh := hChains u hu v hv_D huv τ hτ he_sub b
    have hSupp := (zh_barycentric_flag_level_set_uniqueness_and_support K₁.n u v s₂ s₃ α₁ α₂ α₃
      huv hs₂_c hs₃_c he_s2 hs2_s3 hα₁0 hα₂0 hα₃0 hα_sum).2.1
    rcases hCases with ⟨_, _, _, hα₃_def, _, hs₃_def⟩ | ⟨k, hk, _, _, _, hα₂₃_sum, hk_sub⟩
    · have hs₃_eq := hs₃_def (by have := hCh.1; omega)
      obtain ⟨t_s, _, _, _, hWlast, _, w, hw_t, hw_notD⟩ := hCh.2.2.1 (by have := hCh.1; omega)
      have hw_s3 : w ∈ s₃ := by rwa [hs₃_eq, hWlast]
      refine ⟨w, hw_notD, ?_⟩
      rw [hΨ_eq]
      exact (hSupp w).mpr (Or.inr (Or.inr ⟨by linarith, hw_s3⟩))
    · rcases eq_or_lt_of_le hα₂0 with hα₂_z | hα₂_p
      · have hα₃_p : 0 < α₃ := by linarith
        have hs₃_W : ∃ j : Fin (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b).length,
            s₃ = (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b)[j.val]'j.isLt := by
          rcases hk_sub with ⟨_, _, _, hs₃_eq, _, _⟩ | ⟨_, _, hs₃_eq, _, _, _⟩
          · exact ⟨⟨k + 1, hk⟩, hs₃_eq⟩
          · exact ⟨⟨k, Nat.lt_of_succ_lt hk⟩, hs₃_eq⟩
        obtain ⟨j, hj_eq⟩ := hs₃_W
        obtain ⟨⟨_, _, _, hWt, w, hw_t, hw_notD⟩, _⟩ :=
          (hCh.2.2.2.2.1 j).2 (by rwa [← hj_eq])
        refine ⟨w, hw_notD, ?_⟩
        rw [hΨ_eq]
        exact (hSupp w).mpr (Or.inr (Or.inr ⟨hα₃_p, by rwa [hj_eq, hWt]⟩))
      · have hs₂_W : ∃ j : Fin (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b).length,
            s₂ = (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b)[j.val]'j.isLt := by
          rcases hk_sub with ⟨_, _, hs₂_eq, _, _, _⟩ | ⟨_, _, _, hs₂_eq, _, _⟩
          · exact ⟨⟨k, Nat.lt_of_succ_lt hk⟩, hs₂_eq⟩
          · exact ⟨⟨k + 1, hk⟩, hs₂_eq⟩
        obtain ⟨j, hj_eq⟩ := hs₂_W
        obtain ⟨w, hw_notD, hw_eq⟩ := (hCh.2.2.2.2.1 j).1 (by rwa [← hj_eq])
        refine ⟨w, hw_notD, ?_⟩
        rw [hΨ_eq]
        exact (hSupp w).mpr (Or.inr (Or.inl ⟨hα₂_p, by rw [hj_eq, hw_eq]; simp⟩))

  · 
    intro v hv hvu
    refine ⟨?_, ?_⟩
    · intro y hy hInStar
      refine ⟨hy.1, ?_⟩
      obtain ⟨τ, hτ, hu_τ, v', hv', hy_seg0⟩ := hy.1
      by_cases hvv' : v = v'
      · subst hvv'
        refine ⟨τ, hτ, (Finset.mem_sdiff.mp hv').1, u, ?_, ?_⟩
        · rw [Finset.mem_sdiff]
          exact ⟨hu_τ, by simpa using hvu.symm⟩
        · rwa [add_comm ((1 / 2 : ℝ) • qPos v)]
      · have huv'0 : u ≠ v' := fun h => (Finset.mem_sdiff.mp hv').2 (by simp [h])
        have hy_seg : (y 0, y 1) ∈ segment ℝ (zhFinsetCentroid2D qPos {u, v'})
            (zhFinsetCentroid2D qPos (dTriFinset τ)) := by
          rwa [hCentPair huv'0, hCentTri τ hτ]
        obtain ⟨huv', hv'_D, hW_len, hlam0, hlam1, ht0, ht1, hy_xy, _,
          s₂, s₃, α₁, α₂, α₃, hs₂_c, hs₃_c, he_s2, hs2_s3, hα₁0, hα₂0, hα₃0, hα_sum,
          hΨ_eq, hCases⟩ := hCanonFlag u hu b τ hτ hu_τ v' hv' y hy_seg hy.2
        have hMaxV := hInStar.2
        rw [hΨ_eq] at hMaxV
        have hTie := ((zh_barycentric_flag_level_set_uniqueness_and_support K₁.n u v' s₂ s₃ α₁ α₂ α₃
          huv' hs₂_c hs₃_c he_s2 hs2_s3 hα₁0 hα₂0 hα₃0 hα_sum).2.2.2.1 v hvu).mp hMaxV
        rcases hTie with hv_eq | ⟨hα₁_z, hv_s2, hv_s3⟩
        · exact absurd hv_eq hvv'
        · have he_sub : ({u, v'} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
            intro x hx; simp at hx; rcases hx with rfl | rfl
            · exact hu_τ
            · exact (Finset.mem_sdiff.mp hv').1
          have hCh := hChains u hu v' hv'_D huv' τ hτ he_sub b
          set W := zhEdgeHalfChain K₁ DVerts sideOfTet {u, v'} (dTriFinset τ) b
          have hc_and_v : (y 0, y 1) = dTriCentroid2D qPos τ ∧ v ∈ dTriFinset τ := by
            rcases hCases with ⟨_, hα₁_f, _, _, hs₂_def, hs₃_def⟩ |
                ⟨k, hk, _, _, hα₁_f, hα₂₃_sum, hk_sub⟩
            · have hlam_one : zhSegCoord2D (zhFinsetCentroid2D qPos {u, v'})
                  (zhFinsetCentroid2D qPos (dTriFinset τ)) (y 0, y 1) = 1 := by linarith
              have hp_eq : (y 0, y 1) = dTriCentroid2D qPos τ := by
                rw [hy_xy, hlam_one, hCentTri τ hτ]; simp
              have hv_in : v ∈ dTriFinset τ := by
                rcases eq_or_lt_of_le hα₂0 with hα₂_z | hα₂_p
                · have hv3 : v ∈ s₃ := hv_s3 (by linarith)
                  obtain ⟨_, _, _, _, _, hInt, _⟩ := hCh.2.2.1 (by omega)
                  rw [hs₃_def (by omega)] at hv3
                  rw [← hInt]
                  exact Finset.mem_inter.mpr ⟨hv3, hv⟩
                · rw [← hs₂_def]
                  exact hv_s2 hα₂_p
              exact ⟨hp_eq, hv_in⟩
            · have hv_not_s2 : v ∉ s₂ := by
                have hs₂_W : ∃ j : Fin W.length, W[j.val]'j.isLt = s₂ := by
                  rcases hk_sub with ⟨_, _, h2, _, _, _⟩ | ⟨_, _, _, h2, _, _⟩
                  · exact ⟨⟨k, Nat.lt_of_succ_lt hk⟩, h2.symm⟩
                  · exact ⟨⟨k + 1, hk⟩, h2.symm⟩
                obtain ⟨j, hj_eq⟩ := hs₂_W
                obtain ⟨w, hw_notD, hw_eq⟩ := (hCh.2.2.2.2.1 j).1 (by rwa [hj_eq])
                rw [← hj_eq, hw_eq]
                intro hv_mem
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
                rcases hv_mem with rfl | rfl | rfl
                · exact hvu rfl
                · exact hvv' rfl
                · exact hw_notD hv
              have hα₂_z : α₂ = 0 := by
                rcases eq_or_lt_of_le hα₂0 with hz | hp
                · exact hz.symm
                · exact absurd (hv_s2 hp) hv_not_s2
              have ht_one : z_b * y 2 = 1 := by linarith
              have hv3 : v ∈ s₃ := hv_s3 (by linarith)
              rcases hk_sub with ⟨_, _, _, hs₃_W, hα₂_f, _⟩ | ⟨_, _, hs₃_W, _, _, _⟩
              · by_cases hk_last : k + 1 = W.length - 1
                · have hN_pos : (0 : ℝ) < ((W.length - 1 : ℕ) : ℝ) := by
                    exact_mod_cast (show 0 < W.length - 1 by omega)
                  have hlam_one : zhSegCoord2D (zhFinsetCentroid2D qPos {u, v'})
                      (zhFinsetCentroid2D qPos (dTriFinset τ)) (y 0, y 1) = 1 := by
                    have hf : ((W.length - 1 : ℕ) : ℝ) * 1 - ((W.length - 1 : ℕ) : ℝ) *
                        zhSegCoord2D (zhFinsetCentroid2D qPos {u, v'})
                          (zhFinsetCentroid2D qPos (dTriFinset τ)) (y 0, y 1) = 0 := by
                      have hk_cast : ((k + 1 : ℕ) : ℝ) = ((W.length - 1 : ℕ) : ℝ) := by
                        exact_mod_cast hk_last
                      dsimp only [z_b] at ht_one
                      rw [hk_cast, ht_one] at hα₂_f
                      linarith
                    nlinarith
                  obtain ⟨_, _, _, _, _, hInt, _⟩ := hCh.2.2.1 (by omega)
                  have hs₃_last : s₃ = W[W.length - 1]'(by omega) := by
                    simpa [hk_last] using hs₃_W
                  have hv_in : v ∈ dTriFinset τ := by
                    rw [← hInt, ← hs₃_last]
                    exact Finset.mem_inter.mpr ⟨hv3, hv⟩
                  refine ⟨?_, hv_in⟩
                  rw [hy_xy, hlam_one, hCentTri τ hτ]; simp
                · exfalso
                  have hInt := hNonSeedInter u hu v' hv'_D huv' τ hτ he_sub b (k + 1)
                    (by dsimp only [W] at hk hk_last ⊢; omega)
                  have hv_uv' : v ∈ ({u, v'} : Finset (Fin K₁.n)) := by
                    rw [← hInt, ← hs₃_W]
                    exact Finset.mem_inter.mpr ⟨hv3, hv⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hv_uv'
                  rcases hv_uv' with rfl | rfl
                  · exact hvu rfl
                  · exact hvv' rfl
              · exfalso
                have hInt := hNonSeedInter u hu v' hv'_D huv' τ hτ he_sub b k hk
                have hv_uv' : v ∈ ({u, v'} : Finset (Fin K₁.n)) := by
                  rw [← hInt, ← hs₃_W]
                  exact Finset.mem_inter.mpr ⟨hv3, hv⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv_uv'
                rcases hv_uv' with rfl | rfl
                · exact hvu rfl
                · exact hvv' rfl
          refine ⟨τ, hτ, hc_and_v.2, u, ?_, ?_⟩
          · rw [Finset.mem_sdiff]
            exact ⟨hu_τ, by simpa using hvu.symm⟩
          · rw [hc_and_v.1]
            exact right_mem_segment ℝ _ _
    · rintro y ⟨hy_u, hy_v⟩
      have hG1Gam : ∀ w₀ ∈ DVerts, ∀ p ∈ dualGammaInt2D qPos dTris w₀,
          ∃ τ₀ ∈ dTris, w₀ ∈ dTriFinset τ₀ ∧ ∃ w' ∈ dTriFinset τ₀ \ {w₀},
            ∃ lam ∈ Set.Icc (0 : ℝ) 1,
              p = (1 - lam) • ((1 / 2 : ℝ) • qPos w₀ + (1 / 2 : ℝ) • qPos w') +
                lam • dTriCentroid2D qPos τ₀ ∧
              g₁ p = (1 - lam) • simpBarycenter K₁.n {w₀, w'} +
                lam • simpBarycenter K₁.n (dTriFinset τ₀) := by
        intro w₀ hw₀ p hp
        obtain ⟨τ₀, hτ₀, hw₀_τ, w', hw', hp_seg⟩ := hp
        rw [segment_eq_image] at hp_seg
        obtain ⟨lam, hlam, hp_eq⟩ := hp_seg
        refine ⟨τ₀, hτ₀, hw₀_τ, w', hw', lam, hlam, hp_eq.symm, ?_⟩
        rw [← hp_eq]
        exact hG1MedSeg τ₀ hτ₀ w₀ hw₀_τ w' hw' lam hlam
      obtain ⟨τ₁, hτ₁, hu_τ₁, u', hu', lam₁, hlam₁, hp₁_eq, hg₁_u⟩ := hG1Gam u hu (y 0, y 1) hy_u.1
      obtain ⟨τ₂, hτ₂, hv_τ₂, v', hv', lam₂, hlam₂, _, hg₁_v⟩ := hG1Gam v hv (y 0, y 1) hy_v.1
      have huu' : u ≠ u' := fun h => (Finset.mem_sdiff.mp hu').2 (by simp [h])
      have hvv' : v ≠ v' := fun h => (Finset.mem_sdiff.mp hv').2 (by simp [h])
      have hd₁_card : (dTriFinset τ₁).card = 3 := (hdTriDistinct τ₁ hτ₁).2.2.2.1
      have hd₂_card : (dTriFinset τ₂).card = 3 := (hdTriDistinct τ₂ hτ₂).2.2.2.1
      have hval_u1 : g₁ (y 0, y 1) u = (1 - lam₁) / 2 + lam₁ / 3 := by
        rw [hg₁_u]
        simp [simpBarycenter, Finset.card_pair huu', hd₁_card, hu_τ₁]; ring
      have hval_v2 : g₁ (y 0, y 1) v = (1 - lam₂) / 2 + lam₂ / 3 := by
        rw [hg₁_v]
        simp [simpBarycenter, Finset.card_pair hvv', hd₂_card, hv_τ₂]; ring
      have hle_vu : g₁ (y 0, y 1) v ≤ (1 - lam₁) / 2 + lam₁ / 3 := by
        rw [hg₁_u]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
          Finset.card_pair huu', hd₁_card, Nat.cast_ofNat]
        have h1 : (if v ∈ ({u, u'} : Finset (Fin K₁.n)) then (1 : ℝ) / 2 else 0) ≤ 1 / 2 := by
          split_ifs <;> norm_num
        have h2 : (if v ∈ dTriFinset τ₁ then (1 : ℝ) / 3 else 0) ≤ 1 / 3 := by
          split_ifs <;> norm_num
        nlinarith [hlam₁.1, hlam₁.2]
      have hle_uv : g₁ (y 0, y 1) u ≤ (1 - lam₂) / 2 + lam₂ / 3 := by
        rw [hg₁_v]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
          Finset.card_pair hvv', hd₂_card, Nat.cast_ofNat]
        have h1 : (if u ∈ ({v, v'} : Finset (Fin K₁.n)) then (1 : ℝ) / 2 else 0) ≤ 1 / 2 := by
          split_ifs <;> norm_num
        have h2 : (if u ∈ dTriFinset τ₂ then (1 : ℝ) / 3 else 0) ≤ 1 / 3 := by
          split_ifs <;> norm_num
        nlinarith [hlam₂.1, hlam₂.2]
      have hg_eq : g₁ (y 0, y 1) v = (1 - lam₁) / 2 + lam₁ / 3 := by linarith
      have hCommon : v ∈ dTriFinset τ₁ ∧
          (y 0, y 1) ∈ segment ℝ (zhFinsetCentroid2D qPos {u, v})
            (zhFinsetCentroid2D qPos (dTriFinset τ₁)) := by
        rcases lt_or_eq_of_le hlam₁.2 with hlt1 | rfl
        · have hv_in_pair : v ∈ ({u, u'} : Finset (Fin K₁.n)) := by
            by_contra hni
            have hgv : g₁ (y 0, y 1) v ≤ lam₁ / 3 := by
              rw [hg₁_u]
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
                hd₁_card, Nat.cast_ofNat, hni, ↓reduceIte, mul_zero, zero_add]
              have h2 : (if v ∈ dTriFinset τ₁ then (1 : ℝ) / 3 else 0) ≤ 1 / 3 := by
                split_ifs <;> norm_num
              nlinarith [hlam₁.1]
            linarith
          have hv_eq_u' : v = u' := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in_pair
            rcases hv_in_pair with rfl | h
            · exact absurd rfl hvu
            · exact h
          subst hv_eq_u'
          refine ⟨(Finset.mem_sdiff.mp hu').1, ?_⟩
          rw [hCentPair hvu.symm, hCentTri τ₁ hτ₁, segment_eq_image]
          exact ⟨lam₁, hlam₁, hp₁_eq.symm⟩
        · have hv_in_τ₁ : v ∈ dTriFinset τ₁ := by
            by_contra hni
            have hgv : g₁ (y 0, y 1) v = 0 := by
              rw [hg₁_u]
              simp [simpBarycenter, hni]
            linarith
          refine ⟨hv_in_τ₁, ?_⟩
          rw [hp₁_eq, hCentTri τ₁ hτ₁]
          simpa using right_mem_segment ℝ (zhFinsetCentroid2D qPos {u, v}) (dTriCentroid2D qPos τ₁)
      have hv_sdiff : v ∈ dTriFinset τ₁ \ {u} :=
        Finset.mem_sdiff.mpr ⟨hCommon.1, by simp [hvu]⟩
      have hu_sdiff : u ∈ dTriFinset τ₁ \ {v} :=
        Finset.mem_sdiff.mpr ⟨hu_τ₁, by simp [hvu.symm]⟩
      have hseg_vu : (y 0, y 1) ∈ segment ℝ (zhFinsetCentroid2D qPos {v, u})
          (zhFinsetCentroid2D qPos (dTriFinset τ₁)) := by
        simpa [Finset.pair_comm u v] using hCommon.2
      rw [hEqOnRect u hu b τ₁ hτ₁ hu_τ₁ v hv_sdiff y hCommon.2 hy_u.2,
          hEqOnRect v hv b τ₁ hτ₁ hCommon.1 u hu_sdiff y hseg_vu hy_v.2,
          Finset.pair_comm u v]

  · 
    intro y hy
    obtain ⟨τ, hτ, hu_τ, v, hv, hy_seg0⟩ := hy.1
    have huv0 : u ≠ v := fun h => (Finset.mem_sdiff.mp hv).2 (by simp [h])
    have hy_seg : (y 0, y 1) ∈ segment ℝ (zhFinsetCentroid2D qPos {u, v})
        (zhFinsetCentroid2D qPos (dTriFinset τ)) := by
      rwa [hCentPair huv0, hCentTri τ hτ]
    have hBdry2D := ((hSector u hu).1 τ hτ hu_τ v hv).2 (y 0, y 1) hy_seg0
    obtain ⟨huv, hv_D, hW_len, hlam0, hlam1, ht0, ht1, hy_xy, hy_z,
      s₂, s₃, α₁, α₂, α₃, hs₂_c, hs₃_c, he_s2, hs2_s3, hα₁0, hα₂0, hα₃0, hα_sum,
      hΨ_eq, hCases⟩ := hCanonFlag u hu b τ hτ hu_τ v hv y hy_seg hy.2
    have he_sub : ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
      intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact hu_τ
      · exact (Finset.mem_sdiff.mp hv).1
    have hCh := hChains u hu v hv_D huv τ hτ he_sub b
    set W := zhEdgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b
    have hS4Bdry := (zh_barycentric_flag_level_set_uniqueness_and_support K₁.n u v s₂ s₃ α₁ α₂ α₃
      huv hs₂_c hs₃_c he_s2 hs2_s3 hα₁0 hα₂0 hα₃0 hα_sum).2.2.2.2.1
    constructor
    · rintro ⟨f, hf_bdry, hf_carr⟩
      rw [hΨ_eq] at hf_carr
      obtain ⟨hα₃_z, he_sub_f, hs₂_eq_f⟩ := (hS4Bdry f hf_bdry.1).mp hf_carr
      have hEdgeBdry : ∃ f' : Finset (Fin K₁.n), K₁.isBdryFace f' ∧ ({u, v} : Finset (Fin K₁.n)) ⊆ f' :=
        ⟨f, hf_bdry, he_sub_f⟩
      have hlam_z : zhSegCoord2D (zhFinsetCentroid2D qPos {u, v})
          (zhFinsetCentroid2D qPos (dTriFinset τ)) (y 0, y 1) = 0 := by
        rcases hCases with ⟨_, _, hα₂_f, hα₃_f, hs₂_def, _⟩ |
            ⟨k, hk, _, hk_hi, _, hα₂₃_sum, hk_sub⟩
        · have ht_z : z_b * y 2 = 0 := by linarith
          rcases eq_or_lt_of_le hlam0 with hz | hp
          · exact hz.symm
          · exfalso
            have hd_f : dTriFinset τ = f := by
              rw [← hs₂_def]
              exact hs₂_eq_f (by linarith)
            exact (hdTriG1 τ hτ).2.1 (hd_f ▸ hf_bdry)
        · have hN_pos : (0 : ℝ) < ((W.length - 1 : ℕ) : ℝ) := by
            exact_mod_cast (show 0 < W.length - 1 by omega)
          rcases eq_or_lt_of_le ht0 with htz | htp
          · have hhi' : ((W.length - 1 : ℕ) : ℝ) *
                zhSegCoord2D (zhFinsetCentroid2D qPos {u, v})
                  (zhFinsetCentroid2D qPos (dTriFinset τ)) (y 0, y 1) ≤ 0 := by
              simpa [← htz] using hk_hi
            nlinarith
          · have hα₂_p : 0 < α₂ := by linarith
            have hs₂_bdry : K₁.isBdryFace s₂ := (hs₂_eq_f hα₂_p).symm ▸ hf_bdry
            have hNotPos := (hCh.2.2.2.2.2.2 hEdgeBdry).2.2.1
            rcases hk_sub with ⟨_, _, hs₂_W, _, _, hα₃_f⟩ | ⟨_, _, _, hs₂_W, _, _⟩
            · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
              · simp only [Nat.cast_zero, zero_mul, sub_zero] at hα₃_f
                nlinarith
              · exfalso
                exact hNotPos ⟨k, Nat.lt_of_succ_lt hk⟩ hk_pos (hs₂_W ▸ hs₂_bdry)
            · exfalso
              exact hNotPos ⟨k + 1, hk⟩ (Nat.succ_pos k) (hs₂_W ▸ hs₂_bdry)
      have hp_me : (y 0, y 1) = (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v := by
        rw [hy_xy, hlam_z, hCentPair huv]; simp
      exact hBdry2D.mpr ⟨hp_me, hEdgeBdry⟩
    · intro hMax1
      obtain ⟨hp_me, hEdgeBdry⟩ := hBdry2D.mp hMax1
      obtain ⟨hf0_bdry, he_sub_W0⟩ := (hCh.2.2.2.2.2.2 hEdgeBdry).2.1 (by omega)
      have hy_m : y = BraidClosure.mkR3
          (zhFinsetCentroid2D qPos {u, v}).1
          (zhFinsetCentroid2D qPos {u, v}).2 ((z_b * y 2) * z_b) := by
        apply hR3Ext
        · rw [(hMkR3 _ _ _).1, (hMkR3 _ _ _).2.1, hCentPair huv]
          exact hp_me
        · rw [(hMkR3 _ _ _).2.2]
          exact hy_z
      have hTr_m := ((hRectSpec u hu τ hτ hu_τ v hv b).2.2.2.2.2.2.1
        (z_b * y 2) ⟨ht0, ht1⟩).1
      have hHeadW : W.headD ∅ = W[0]'(by omega) := hHeadDEq W ∅ (by omega)
      have hΨ_m : Ψ_wall u b y =
          (1 - z_b * y 2) • simpBarycenter K₁.n {u, v} +
            (z_b * y 2) • simpBarycenter K₁.n (W[0]'(by omega)) := by
        rw [hEqOnRect u hu b τ hτ hu_τ v hv y hy_seg hy.2]
        rw [← hy_m] at hTr_m
        rwa [hHeadW] at hTr_m
      refine ⟨W[0]'(by omega), hf0_bdry, ?_⟩
      rw [hΨ_m]
      set f₀ := W[0]'(by omega)
      have hf₀_card : f₀.card = 3 := hf0_bdry.1
      refine ⟨?_, ?_, ?_⟩
      · intro i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter]
        have h1 : 0 ≤ (if i ∈ ({u, v} : Finset (Fin K₁.n)) then (1 : ℝ) / ({u, v} : Finset _).card else 0) := by
          split_ifs
          · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
          · exact le_rfl
        have h2 : 0 ≤ (if i ∈ f₀ then (1 : ℝ) / f₀.card else 0) := by
          split_ifs
          · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
          · exact le_rfl
        nlinarith
      · have hsum_bary : ∀ (s : Finset (Fin K₁.n)), s.Nonempty → ∑ i : Fin K₁.n, simpBarycenter K₁.n s i = 1 := by
          intro s hs_ne
          have hs_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
          unfold simpBarycenter
          rw [← Finset.sum_filter]
          have hfil : Finset.univ.filter (fun i : Fin K₁.n => i ∈ s) = s := by ext i; simp
          rw [hfil, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hs_pos)]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hsum_bary {u, v} ⟨u, by simp⟩,
            hsum_bary f₀ (Finset.card_pos.mp (by omega))]
        ring
      · intro i hi_not
        have hi_not_uv : i ∉ ({u, v} : Finset (Fin K₁.n)) := fun h => hi_not (he_sub_W0 h)
        simp [simpBarycenter, hi_not, hi_not_uv]

  · 
    clear hWallBlk_def hWallTris_def hWallTris_eq hBlkInfo hWallBlkPair hCarrier
      hCanonFlag hClosed_tri hClosed_list hContUnionList hG1MedSeg
    let nSub : Fin K₁.n → Finset (Fin K₁.n) → ℕ := fun w τ_s =>
      max 1 ((zhEdgeHalfChain K₁ DVerts sideOfTet {u, w} τ_s b).length - 1)
    have hnSub_pos : ∀ w τ_s, 1 ≤ nSub w τ_s := fun _ _ => le_max_left 1 _
    have hSubSegs := (hSector u hu).2.2 nSub hnSub_pos
    dsimp only at hSubSegs
    have hsegs2D_ex : ∃ s2d : List ((ℝ × ℝ) × (ℝ × ℝ)),
        s2d = (List.range num_sec).flatMap (fun r =>
          if hr : r < zs.length ∧ (r + 1) % zs.length < zs.length then
            let w₁ := zs[r]'hr.1
            let w₂ := zs[(r + 1) % zs.length]'hr.2
            let τ_s : Finset (Fin K₁.n) := {u, w₁, w₂}
            let m₁ := zhFinsetCentroid2D qPos {u, w₁}
            let m₂ := zhFinsetCentroid2D qPos {u, w₂}
            let c_τ := zhFinsetCentroid2D qPos τ_s
            let N₁ := nSub w₁ τ_s
            let N₂ := nSub w₂ τ_s
            ((List.range N₁).map (fun k =>
              (zhWallFanPt2D m₁ c_τ N₁ k, zhWallFanPt2D m₁ c_τ N₁ (k + 1)))) ++
            ((List.range N₂).reverse.map (fun k =>
              (zhWallFanPt2D m₂ c_τ N₂ (k + 1), zhWallFanPt2D m₂ c_τ N₂ k)))
          else []) := ⟨_, rfl⟩
    rcases hsegs2D_ex with ⟨segs2D, hsegs2D_def⟩
    rw [← hsegs2D_def] at hSubSegs
    have hRimBlkSpec : ∀ r : ℕ, r < num_sec →
        ∃ (hr : r < zs.length ∧ (r + 1) % zs.length < zs.length) (τ : Fin K₁.n × Fin K₁.n × Fin K₁.n),
          let w₁ := zs[r]'hr.1
          let w₂ := zs[(r + 1) % zs.length]'hr.2
          let τ_s : Finset (Fin K₁.n) := {u, w₁, w₂}
          let W₁ := zhEdgeHalfChain K₁ DVerts sideOfTet {u, w₁} τ_s b
          let W₂ := zhEdgeHalfChain K₁ DVerts sideOfTet {u, w₂} τ_s b
          τ ∈ dTris ∧ dTriFinset τ = τ_s ∧
          2 ≤ W₁.length ∧ 2 ≤ W₂.length ∧
          nSub w₁ τ_s = W₁.length - 1 ∧ nSub w₂ τ_s = W₂.length - 1 ∧
          ∃ (hL0 : (rimBlk u b (2 * r)).length = W₁.length - 1)
            (hL1 : (rimBlk u b (2 * r + 1)).length = W₂.length - 1),
            (∀ k : ℕ, ∀ hk : k < (rimBlk u b (2 * r)).length,
              (rimBlk u b (2 * r))[k]'hk =
                (zhWallFanPt2D (zhFinsetCentroid2D qPos {u, w₁}) (zhFinsetCentroid2D qPos τ_s)
                  (W₁.length - 1) k,
                 zhWallFanPt2D (zhFinsetCentroid2D qPos {u, w₁}) (zhFinsetCentroid2D qPos τ_s)
                  (W₁.length - 1) (k + 1),
                 W₁[k]'(by omega), W₁[k + 1]'(by omega))) ∧
            (∀ j : ℕ, ∀ hj : j < (rimBlk u b (2 * r + 1)).length,
              let k := (W₂.length - 1) - 1 - j
              (rimBlk u b (2 * r + 1))[j]'hj =
                (zhWallFanPt2D (zhFinsetCentroid2D qPos {u, w₂}) (zhFinsetCentroid2D qPos τ_s)
                  (W₂.length - 1) (k + 1),
                 zhWallFanPt2D (zhFinsetCentroid2D qPos {u, w₂}) (zhFinsetCentroid2D qPos τ_s)
                  (W₂.length - 1) k,
                 W₂[k + 1]'(by omega), W₂[k]'(by omega))) := by
      intro r hr_sec
      obtain ⟨hr, hw₁_D, hw₂_D, hw₁_u, hw₂_u, _, τ, hτ, hdτ⟩ := hSecData r hr_sec
      have hCh₁ := hChains u hu _ hw₁_D hw₁_u.symm τ hτ
        (by rw [hdτ]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp) b
      have hCh₂ := hChains u hu _ hw₂_D hw₂_u.symm τ hτ
        (by rw [hdτ]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp) b
      have hW₁_len : 2 ≤ (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[r]'hr.1}
          {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} b).length := by
        simpa [hdτ] using hCh₁.1
      have hW₂_len : 2 ≤ (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
          {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} b).length := by
        simpa [hdτ] using hCh₂.1
      have hL0_pf : (rimBlk u b (2 * r)).length =
          (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[r]'hr.1}
            {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} b).length - 1 := by
        have hd2 : (2 * r) / 2 = r := by omega
        have hm2 : (2 * r) % 2 = 0 := by omega
        rw [hRimBlk_def]; dsimp only; simp only [hzs_eq]; simp [hd2, hm2, hr]
      have hL1_pf : (rimBlk u b (2 * r + 1)).length =
          (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
            {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} b).length - 1 := by
        have hd2 : (2 * r + 1) / 2 = r := by omega
        have hm2 : (2 * r + 1) % 2 = 1 := by omega
        rw [hRimBlk_def]; dsimp only; simp only [hzs_eq]; simp [hd2, hm2, hr]
      refine ⟨hr, τ, hτ, hdτ, hW₁_len, hW₂_len,
        max_eq_right (by omega), max_eq_right (by omega), hL0_pf, hL1_pf, ?_, ?_⟩
      · intro k hk
        have hd2 : (2 * r) / 2 = r := by omega
        have hm2 : (2 * r) % 2 = 0 := by omega
        have hk1 : k + 1 < (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[r]'hr.1}
            {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} b).length := by omega
        simp [hRimBlk_def, hzs_eq, hd2, hm2, hr, hk1]
      · intro j hj
        have hd2 : (2 * r + 1) / 2 = r := by omega
        have hm2 : (2 * r + 1) % 2 = 1 := by omega
        set N₂ := (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
            {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} b).length - 1
        have hk1 : (N₂ - 1 - j) + 1 < (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
            {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} b).length := by
          dsimp only [N₂]; omega
        simp [hRimBlk_def, hzs_eq, hd2, hm2, hr, List.getElem_reverse, hk1, N₂]

    have hrs_map2D : (rimSegs u b).map (fun s => (s.1, s.2.1)) = segs2D := by
      rw [hRimSegs_eq, hRange2Flatten, List.map_flatMap, hsegs2D_def]
      refine List.flatMap_congr (fun r hr_mem => ?_)
      have hr_sec : r < num_sec := List.mem_range.mp hr_mem
      obtain ⟨hr, _, _, _, hW₁_len, hW₂_len, hnSub1, hnSub2, hLen0, hLen1, hGet0, hGet1⟩ :=
        hRimBlkSpec r hr_sec
      rw [dif_pos hr, List.map_append]
      congr 1
      · apply List.ext_getElem
        · simp [hLen0, hnSub1]
        · intro k hk₁ hk₂
          rw [List.getElem_map, hGet0 k (by simpa using hk₁)]
          simp [hnSub1]
      · apply List.ext_getElem
        · simp [hLen1, hnSub2]
        · intro j hj₁ hj₂
          rw [List.getElem_map, hGet1 j (by simpa using hj₁)]
          simp [List.getElem_reverse, hnSub2]

    have hrs_len : (rimSegs u b).length = segs2D.length := by
      rw [← hrs_map2D, List.length_map]

    have hrs_fst : (rimSegs u b).map (fun seg => seg.1) = segs2D.map Prod.fst := by
      rw [← hrs_map2D, List.map_map]
      rfl
    clear hsegs2D_def hnSub_pos hSector

    have hInterSecLink : ∀ r r_next : ℕ, r < num_sec → r_next < num_sec → r ≠ r_next →
        r_next = (r + 1) % zs.length →
        (∀ (hr' : r_next < zs.length),
          ¬ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ ({u, zs[r_next]'hr'} : Finset (Fin K₁.n)) ⊆ f) →
        ∀ (hr : r < zs.length ∧ (r + 1) % zs.length < zs.length)
          (hr' : r_next < zs.length ∧ (r_next + 1) % zs.length < zs.length)
          (h0_2 : 0 < (zhEdgeHalfChain K₁ DVerts sideOfTet
            {u, zs[(r + 1) % zs.length]'hr.2} {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} b).length)
          (h0_1 : 0 < (zhEdgeHalfChain K₁ DVerts sideOfTet
            {u, zs[r_next]'hr'.1} {u, zs[r_next]'hr'.1, zs[(r_next + 1) % zs.length]'hr'.2} b).length),
        (zhEdgeHalfChain K₁ DVerts sideOfTet
          {u, zs[(r + 1) % zs.length]'hr.2} {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} b)[0]'h0_2 =
        (zhEdgeHalfChain K₁ DVerts sideOfTet
          {u, zs[r_next]'hr'.1} {u, zs[r_next]'hr'.1, zs[(r_next + 1) % zs.length]'hr'.2} b)[0]'h0_1 := by
      intro r r_next hr_s hr'_s hne_r hr_next_eq hNotBdry hr hr' h0_2 h0_1
      obtain ⟨_, _, hw₂_D, _, hw₂_u, _, τ_r, hτ_r, hdτ_r⟩ := hSecData r hr_s
      obtain ⟨_, _, _, _, _, _, τ_n, hτ_n, hdτ_n⟩ := hSecData r_next hr'_s
      have hw_eq : zs[(r + 1) % zs.length]'hr.2 = zs[r_next]'hr'.1 := by
        congr 1; exact hr_next_eq.symm
      have he_r : ({u, zs[(r + 1) % zs.length]'hr.2} : Finset (Fin K₁.n)) ⊆ dTriFinset τ_r := by
        rw [hdτ_r]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp
      have he_n : ({u, zs[(r + 1) % zs.length]'hr.2} : Finset (Fin K₁.n)) ⊆ dTriFinset τ_n := by
        rw [hdτ_n, hw_eq]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp
      have hCh_r := hChains u hu _ hw₂_D hw₂_u.symm τ_r hτ_r he_r b
      have hNotBdry' : ¬ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧
          ({u, zs[(r + 1) % zs.length]'hr.2} : Finset (Fin K₁.n)) ⊆ f := by
        simpa [hw_eq] using hNotBdry hr'.1
      obtain ⟨_, τ', _, _, _, hTwo, hLen', hHeadEq, _, _⟩ := hCh_r.2.2.2.2.2.1 hNotBdry'
      have hd_ne : dTriFinset τ_n ≠ dTriFinset τ_r := by
        rw [hdτ_n, hdτ_r]
        exact hSecTriNe r_next r hr'_s hr_s hne_r.symm hr' hr
      have hd_n_eq : dTriFinset τ_n = dTriFinset τ' := by
        rcases hTwo τ_n hτ_n he_n with h1 | h2
        · exact absurd h1 hd_ne
        · exact h2
      have hLen'_raw : 2 ≤ (zhEdgeHalfChain K₁ DVerts sideOfTet
          {u, zs[(r + 1) % zs.length]'hr.2} (dTriFinset τ') b).length := hLen'
      have hRes := hHeadEq (by simpa [hdτ_r] using h0_2) (by omega)
      simpa [hdτ_r, ← hd_n_eq, hdτ_n, hw_eq] using hRes

    let rimBlocks := (List.range (2 * num_sec)).map (rimBlk u b)
    have hRimFlat : rimSegs u b = rimBlocks.flatten := hRimSegs_eq
    have hChainAll := hFlattenChain
      (fun (s₁ s₂ : (ℝ × ℝ) × (ℝ × ℝ) × Finset (Fin K₁.n) × Finset (Fin K₁.n)) =>
        s₁.2.1 = s₂.1 ∧ s₁.2.2.2 = s₂.2.2.1)
      rimBlocks
      (by
        intro B hB
        rw [List.mem_map] at hB
        obtain ⟨q, hq_mem, rfl⟩ := hB
        have hq : q < 2 * num_sec := List.mem_range.mp hq_mem
        obtain ⟨_, _, _, _, hW₁_l, hW₂_l, _, _, hL0, hL1, _, _⟩ := hRimBlkSpec (q / 2) (by omega)
        intro hNil
        have hLenZ : (rimBlk u b q).length = 0 := by simp [hNil]
        by_cases hp : q % 2 = 0
        · have hq_eq : q = 2 * (q / 2) := by omega
          rw [hq_eq] at hLenZ; omega
        · have hq_eq : q = 2 * (q / 2) + 1 := by omega
          rw [hq_eq] at hLenZ; omega)
      (by
        intro B hB k hk
        rw [List.mem_map] at hB
        obtain ⟨q, hq_mem, rfl⟩ := hB
        have hq : q < 2 * num_sec := List.mem_range.mp hq_mem
        by_cases hp : q % 2 = 0
        · obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r := ⟨q / 2, by omega⟩
          obtain ⟨hr, _, _, _, hW₁_l, hW₂_l, _, _, hL0, hL1, hGet0, hGet1⟩ :=
            hRimBlkSpec r (by omega)
          rw [hGet0 k (Nat.lt_of_succ_lt hk), hGet0 (k + 1) hk]
          exact ⟨rfl, rfl⟩
        · obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r + 1 := ⟨q / 2, by omega⟩
          obtain ⟨hr, _, _, _, hW₁_l, hW₂_l, _, _, hL0, hL1, hGet0, hGet1⟩ :=
            hRimBlkSpec r (by omega)
          rw [hGet1 k (Nat.lt_of_succ_lt hk), hGet1 (k + 1) hk]
          dsimp only
          have hsub : ((zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
              {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} b).length - 1 - 1 - (k + 1)) + 1 =
              (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
              {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} b).length - 1 - 1 - k := by
            omega
          refine ⟨by simp [hsub], ?_⟩
          congr 1; omega)
      (by
        intro q hq1
        dsimp only [rimBlocks]
        intro h0 h1
        have hq_len : q + 1 < 2 * num_sec := by simpa [rimBlocks] using hq1
        simp only [List.getElem_map, List.getElem_range] at h0 h1 ⊢
        by_cases hp : q % 2 = 0
        · obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r := ⟨q / 2, by omega⟩
          obtain ⟨hr, _, _, _, hW₁_l, hW₂_l, _, _, hL0, hL1, hGet0, hGet1⟩ :=
            hRimBlkSpec r (by omega)
          have hA := hGet0 ((rimBlk u b (2 * r)).length - 1) (by omega)
          have hB := hGet1 0 (by omega)
          rw [hA, hB]
          dsimp only
          have hN₁_pos : (0 : ℝ) < (((zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[r]'hr.1}
              {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} b).length - 1 : ℕ) : ℝ) := by
            exact_mod_cast (show 0 < _ by omega)
          have hN₂_pos : (0 : ℝ) < (((zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
              {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} b).length - 1 : ℕ) : ℝ) := by
            exact_mod_cast (show 0 < _ by omega)
          have hk1_eq : (rimBlk u b (2 * r)).length - 1 + 1 =
              (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[r]'hr.1}
                {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} b).length - 1 := by omega
          have hk2_eq : ((zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
                {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} b).length - 1 - 1) + 1 =
              (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
                {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} b).length - 1 := by omega
          refine ⟨?_, ?_⟩
          · rw [Nat.sub_zero, hk1_eq, hk2_eq]
            unfold zhWallFanPt2D
            rw [div_self (ne_of_gt hN₁_pos), div_self (ne_of_gt hN₂_pos)]
            simp
          · have hLast := hChainLastEq
              {u, zs[r]'hr.1} {u, zs[(r + 1) % zs.length]'hr.2}
              {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} b (by omega) (by omega)
            simpa only [Nat.sub_zero, hk1_eq, hk2_eq] using hLast
        · obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r + 1 := ⟨q / 2, by omega⟩
          have hq1_eq : 2 * r + 1 + 1 = 2 * (r + 1) := by omega
          have hr1_sec : r + 1 < num_sec := by omega
          have hr1_lt_zs : r + 1 < zs.length := by
            rw [hNumSec_def] at hr1_sec
            split_ifs at hr1_sec <;> omega
          obtain ⟨hr, _, _, _, _, hW₂_l, _, _, _, hL1, _, hGet1⟩ :=
            hRimBlkSpec r (by omega)
          obtain ⟨hr', _, _, _, hW₁'_l, _, _, _, hL0', _, hGet0', _⟩ :=
            hRimBlkSpec (r + 1) hr1_sec
          have hA := hGet1 ((rimBlk u b (2 * r + 1)).length - 1) (by omega)
          have hB := hGet0' 0 (by omega)
          have hB' : (rimBlk u b (2 * r + 1 + 1))[0]'h1 =
              (zhWallFanPt2D (zhFinsetCentroid2D qPos {u, zs[r + 1]'hr'.1})
                (zhFinsetCentroid2D qPos {u, zs[r + 1]'hr'.1, zs[(r + 1 + 1) % zs.length]'hr'.2})
                ((zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[r + 1]'hr'.1}
                  {u, zs[r + 1]'hr'.1, zs[(r + 1 + 1) % zs.length]'hr'.2} b).length - 1) 0,
               zhWallFanPt2D (zhFinsetCentroid2D qPos {u, zs[r + 1]'hr'.1})
                (zhFinsetCentroid2D qPos {u, zs[r + 1]'hr'.1, zs[(r + 1 + 1) % zs.length]'hr'.2})
                ((zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[r + 1]'hr'.1}
                  {u, zs[r + 1]'hr'.1, zs[(r + 1 + 1) % zs.length]'hr'.2} b).length - 1) (0 + 1),
               (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[r + 1]'hr'.1}
                  {u, zs[r + 1]'hr'.1, zs[(r + 1 + 1) % zs.length]'hr'.2} b)[0]'(by omega),
               (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[r + 1]'hr'.1}
                  {u, zs[r + 1]'hr'.1, zs[(r + 1 + 1) % zs.length]'hr'.2} b)[0 + 1]'(by omega)) := by
            simpa only [hq1_eq] using hB
          rw [hA, hB']
          dsimp only
          have hk_z : (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
              {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} b).length - 1 - 1 -
              ((rimBlk u b (2 * r + 1)).length - 1) = 0 := by omega
          have hw_eq : zs[(r + 1) % zs.length]'hr.2 = zs[r + 1]'hr'.1 := by
            congr 1; exact Nat.mod_eq_of_lt hr1_lt_zs
          have hNotBdry : ∀ hr1_z : r + 1 < zs.length,
              ¬ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ ({u, zs[r + 1]'hr1_z} : Finset (Fin K₁.n)) ⊆ f := by
            intro hr1_z
            rcases hMaxCases with hlt_m | heq_m
            · rintro ⟨f, hf, hsub⟩
              have hMaxEq := (hVertBdryIff u hu).mp ⟨f, hf, hsub (by simp)⟩
              linarith
            · intro hEx
              have hEnd := ((hzs_bdry heq_m).2.2.2 ⟨r + 1, hr1_z⟩).mp hEx
              rw [hNumSec_def] at hr1_sec
              simp only [show ¬ max (|(qPos u).1|) (|(qPos u).2|) < 1 by linarith, ↓reduceIte] at hr1_sec
              dsimp at hEnd
              omega
          refine ⟨?_, ?_⟩
          · rw [hk_z, hw_eq]
            unfold zhWallFanPt2D
            simp
          · have hLink := hInterSecLink r (r + 1) (by omega) hr1_sec (by omega)
              (Nat.mod_eq_of_lt hr1_lt_zs).symm hNotBdry hr hr' (by omega) (by omega)
            simpa [hk_z] using hLink)

    have hrs_s1_nodup : ((rimSegs u b).map (fun seg => seg.2.2.1)).Nodup := by
      let s1Blocks : List (List (Finset (Fin K₁.n))) :=
        (List.range (2 * num_sec)).map (fun q => (rimBlk u b q).map (fun seg => seg.2.2.1))
      have hMapEq : (rimSegs u b).map (fun seg => seg.2.2.1) = s1Blocks.flatten := by
        dsimp [s1Blocks]
        rw [hRimSegs_eq, List.map_flatten, List.map_map]
        rfl
      rw [hMapEq, List.nodup_iff_injective_getElem]
      intro i j hEq
      by_contra hij
      refine hFlattenPair (fun (x y : Finset (Fin K₁.n)) => x ≠ y) s1Blocks
        (fun _ _ h => Ne.symm h) ?_ ?_ i j hij hEq
      · intro q i' j' hne hSame
        have hq : q.val < 2 * num_sec := by simpa [s1Blocks] using q.isLt
        simp only [s1Blocks, List.getElem_map, List.getElem_range] at hSame
        by_cases hp : q.val % 2 = 0
        · obtain ⟨r, hr_q⟩ : ∃ r, q.val = 2 * r := ⟨q.val / 2, by omega⟩
          obtain ⟨hr, τ, hτ, hdτ, hW₁_l, hW₂_l, _, _, hL0, hL1, hGet0, hGet1⟩ :=
            hRimBlkSpec r (by omega)
          obtain ⟨_, hw₁_D, hw₂_D, hw₁_u, hw₂_u, _, _⟩ := hSecData r (by omega)
          have hi_l : i'.val < (rimBlk u b (2 * r)).length := by
            have hi0 := i'.isLt
            simp only [s1Blocks, List.getElem_map, List.getElem_range, List.length_map, hr_q] at hi0
            exact hi0
          have hj_l : j'.val < (rimBlk u b (2 * r)).length := by
            have hj0 := j'.isLt
            simp only [s1Blocks, List.getElem_map, List.getElem_range, List.length_map, hr_q] at hj0
            exact hj0
          simp only [hr_q, hGet0 i'.val hi_l, hGet0 j'.val hj_l] at hSame
          have hCh₁ := hChains u hu _ hw₁_D hw₁_u.symm τ hτ
            (by rw [hdτ]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp) b
          have hNodup₁ : (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[r]'hr.1}
              {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} b).Nodup := by
            simpa [hdτ] using hCh₁.2.1
          exact hne (Fin.ext ((hNodup₁.getElem_inj_iff).mp hSame))
        · obtain ⟨r, hr_q⟩ : ∃ r, q.val = 2 * r + 1 := ⟨q.val / 2, by omega⟩
          obtain ⟨hr, τ, hτ, hdτ, hW₁_l, hW₂_l, _, _, hL0, hL1, hGet0, hGet1⟩ :=
            hRimBlkSpec r (by omega)
          obtain ⟨_, hw₁_D, hw₂_D, hw₁_u, hw₂_u, _, _⟩ := hSecData r (by omega)
          have hi_l : i'.val < (rimBlk u b (2 * r + 1)).length := by
            have hi0 := i'.isLt
            simp only [s1Blocks, List.getElem_map, List.getElem_range, List.length_map, hr_q] at hi0
            exact hi0
          have hj_l : j'.val < (rimBlk u b (2 * r + 1)).length := by
            have hj0 := j'.isLt
            simp only [s1Blocks, List.getElem_map, List.getElem_range, List.length_map, hr_q] at hj0
            exact hj0
          simp only [hr_q, hGet1 i'.val hi_l, hGet1 j'.val hj_l] at hSame
          have hCh₂ := hChains u hu _ hw₂_D hw₂_u.symm τ hτ
            (by rw [hdτ]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp) b
          have hNodup₂ : (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
              {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} b).Nodup := by
            simpa [hdτ] using hCh₂.2.1
          have hIdxEq := (hNodup₂.getElem_inj_iff).mp hSame
          exact hne (Fin.ext (by omega))
      · intro q₁ q₂ hne s₁ hs₁ s₂ hs₂ hSame
        have hq₁ : q₁.val < 2 * num_sec := by simpa [s1Blocks] using q₁.isLt
        have hq₂ : q₂.val < 2 * num_sec := by simpa [s1Blocks] using q₂.isLt
        simp only [s1Blocks, List.getElem_map, List.getElem_range, List.mem_map] at hs₁ hs₂
        obtain ⟨seg₁, hseg₁_mem, rfl⟩ := hs₁
        obtain ⟨seg₂, hseg₂_mem, rfl⟩ := hs₂
        obtain ⟨idx₁, hidx₁, rfl⟩ := List.mem_iff_getElem.mp hseg₁_mem
        obtain ⟨idx₂, hidx₂, rfl⟩ := List.mem_iff_getElem.mp hseg₂_mem
        have hClassify : ∀ (q : ℕ) (hq : q < 2 * num_sec) (idx : ℕ) (hidx : idx < (rimBlk u b q).length),
            let s := ((rimBlk u b q)[idx]'hidx).2.2.1
            (q % 2 = 1 ∧ idx = 0 ∧
              ∃ (hr : q / 2 < zs.length ∧ (q / 2 + 1) % zs.length < zs.length),
                s ∩ DVerts = {u, zs[q / 2]'hr.1, zs[(q / 2 + 1) % zs.length]'hr.2} ∧
                (s ∩ DVerts).card = 3) ∨
            (∃ (hr : q / 2 < zs.length ∧ (q / 2 + 1) % zs.length < zs.length)
               (τ : Fin K₁.n × Fin K₁.n × Fin K₁.n),
              let w_c := if q % 2 = 0 then zs[q / 2]'hr.1 else zs[(q / 2 + 1) % zs.length]'hr.2
              let W := zhEdgeHalfChain K₁ DVerts sideOfTet {u, w_c} (dTriFinset τ) b
              τ ∈ dTris ∧
              dTriFinset τ = {u, zs[q / 2]'hr.1, zs[(q / 2 + 1) % zs.length]'hr.2} ∧
              u ∈ dTriFinset τ ∧ w_c ∈ dTriFinset τ \ {u} ∧
              ∃ m : ℕ, ∃ hm : m + 1 < W.length,
                (q % 2 = 1 → 0 < m) ∧
                s = W[m]'(Nat.lt_of_succ_lt hm) ∧
                (s ∩ DVerts).card = 2) := by
          intro q hq idx hidx
          by_cases hp : q % 2 = 0
          · right
            obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r := ⟨q / 2, by omega⟩
            have hd2 : (2 * r) / 2 = r := by omega
            obtain ⟨hr, τ, hτ, hdτ, hW₁_l, hW₂_l, _, _, hL0, hL1, hGet0, hGet1⟩ :=
              hRimBlkSpec r (by omega)
            obtain ⟨_, hw₁_D, hw₂_D, hw₁_u, hw₂_u, _, _⟩ := hSecData r (by omega)
            have hr_div : (2 * r) / 2 < zs.length ∧ ((2 * r) / 2 + 1) % zs.length < zs.length := by
              simpa [hd2] using hr
            refine ⟨hr_div, τ, hτ, ?_, by rw [hdτ]; simp, ?_, idx, ?_, fun h1 => by omega, ?_, ?_⟩
            · simpa [hd2] using hdτ
            · rw [hdτ, Finset.mem_sdiff]; simp [hp, hd2, hw₁_u]
            · simp only [hp, ↓reduceIte, hdτ, hd2]; omega
            · simp only [hp, ↓reduceIte, hdτ, hd2]
              simpa using congrArg (fun x => x.2.2.1) (hGet0 idx hidx)
            · have hG := congrArg (fun x => x.2.2.1) (hGet0 idx hidx)
              have hInt := hNonSeedInter u hu _ hw₁_D hw₁_u.symm τ hτ
                (by rw [hdτ]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp) b
                idx (by rw [hdτ]; omega)
              have hs_eq : ((rimBlk u b (2 * r))[idx]'hidx).2.2.1 =
                  (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[r]'hr.1}
                    (dTriFinset τ) b)[idx]'(by rw [hdτ]; omega) := by
                simpa [hdτ] using hG
              rw [hs_eq, hInt, Finset.card_pair hw₁_u.symm]
          · have hp1 : q % 2 = 1 := by omega
            obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r + 1 := ⟨q / 2, by omega⟩
            have hd2 : (2 * r + 1) / 2 = r := by omega
            obtain ⟨hr, τ, hτ, hdτ, hW₁_l, hW₂_l, _, _, hL0, hL1, hGet0, hGet1⟩ :=
              hRimBlkSpec r (by omega)
            obtain ⟨_, hw₁_D, hw₂_D, hw₁_u, hw₂_u, _, _⟩ := hSecData r (by omega)
            have hr_div : (2 * r + 1) / 2 < zs.length ∧ ((2 * r + 1) / 2 + 1) % zs.length < zs.length := by
              simpa [hd2] using hr
            have hG := congrArg (fun x => x.2.2.1) (hGet1 idx hidx)
            rcases Nat.eq_zero_or_pos idx with rfl | hidx_pos
            · left
              have hCh₂ := hChains u hu _ hw₂_D hw₂_u.symm τ hτ
                (by rw [hdτ]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp) b
              obtain ⟨_, _, _, _, _, hInt, _⟩ :=
                hCh₂.2.2.1 (Nat.sub_lt (Nat.zero_lt_of_lt hCh₂.1) Nat.zero_lt_one)
              have hs_eq : ((rimBlk u b (2 * r + 1))[0]'hidx).2.2.1 =
                  (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
                    (dTriFinset τ) b)[
                    (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
                      (dTriFinset τ) b).length - 1]'(
                        Nat.sub_lt (Nat.zero_lt_of_lt hCh₂.1) Nat.zero_lt_one) := by
                have hk_top : ((zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
                    {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} b).length - 1 - 1) + 1 =
                    (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
                    {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} b).length - 1 := by omega
                simpa [hdτ, hk_top] using hG
              refine ⟨hp1, rfl, hr_div, ?_, ?_⟩
              · rw [hs_eq, hInt]; simpa [hd2] using hdτ
              · rw [hs_eq, hInt]; exact (hdTriDistinct τ hτ).2.2.2.1
            · right
              let m := ((zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
                  {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} b).length - 1 - 1 - idx) + 1
              have hm_lt : m + 1 < (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
                  (dTriFinset τ) b).length := by rw [hdτ]; dsimp [m]; omega
              have hs_eq : ((rimBlk u b (2 * r + 1))[idx]'hidx).2.2.1 =
                  (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
                    (dTriFinset τ) b)[m]'(Nat.lt_of_succ_lt hm_lt) := by
                simpa [hdτ, m] using hG
              refine ⟨hr_div, τ, hτ, ?_, by rw [hdτ]; simp, ?_, m, ?_, fun _ => Nat.succ_pos _, ?_, ?_⟩
              · simpa [hd2] using hdτ
              · rw [hdτ, Finset.mem_sdiff]; simp [hd2, hw₂_u]
              · simpa [hp, hd2] using hm_lt
              · simpa [hp, hd2] using hs_eq
              · have hInt := hNonSeedInter u hu _ hw₂_D hw₂_u.symm τ hτ
                  (by rw [hdτ]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp) b m hm_lt
                rw [hs_eq, hInt, Finset.card_pair hw₂_u.symm]
        rcases hClassify q₁.val hq₁ idx₁ hidx₁ with ⟨hp₁, _, hr₁, hInt₁, hc₁⟩ |
            ⟨hr₁, τ₁, hτ₁, hdτ₁, hu_τ₁, hw_τ₁, m₁, hm₁, hm₁_pos, hs₁_W, hc₁⟩ <;>
        rcases hClassify q₂.val hq₂ idx₂ hidx₂ with ⟨hp₂, _, hr₂, hInt₂, hc₂⟩ |
            ⟨hr₂, τ₂, hτ₂, hdτ₂, hu_τ₂, hw_τ₂, m₂, hm₂, hm₂_pos, hs₂_W, hc₂⟩
        · have hr_ne : q₁.val / 2 ≠ q₂.val / 2 := fun h => hne (Fin.ext (by omega))
          have hTriEq : ({u, zs[q₁.val / 2]'hr₁.1, zs[(q₁.val / 2 + 1) % zs.length]'hr₁.2} : Finset _) =
              {u, zs[q₂.val / 2]'hr₂.1, zs[(q₂.val / 2 + 1) % zs.length]'hr₂.2} := by
            rw [← hInt₁, ← hInt₂, hSame]
          exact hSecTriNe (q₁.val / 2) (q₂.val / 2) (by omega) (by omega) hr_ne hr₁ hr₂ hTriEq
        · rw [hSame] at hc₁; omega
        · rw [hSame] at hc₁; omega
        · have hMatch := hChainIdxMatch u hu b τ₁ hτ₁ hu_τ₁ _ hw_τ₁ τ₂ hτ₂ hu_τ₂ _ hw_τ₂
            m₁ hm₁ m₂ hm₂ (by rw [← hs₁_W, ← hs₂_W, hSame])
          rcases hMatch with ⟨hw_eq, ⟨hd_eq, _⟩ | ⟨hm₁0, hm₂0⟩⟩
          · have hr_eq : q₁.val / 2 = q₂.val / 2 := by
              by_contra hr_ne
              rw [hdτ₁, hdτ₂] at hd_eq
              exact hSecTriNe (q₁.val / 2) (q₂.val / 2) (by omega) (by omega) hr_ne hr₁ hr₂ hd_eq
            have hpar_eq : (q₁.val % 2 = 0) = (q₂.val % 2 = 0) := by
              obtain ⟨_, _, _, _, _, hw12_ne, _⟩ := hSecData (q₁.val / 2) (by omega)
              by_cases hp1 : q₁.val % 2 = 0 <;> by_cases hp2 : q₂.val % 2 = 0
              · simp [hp1, hp2]
              · exfalso; simp only [hp1, hp2, ↓reduceIte, ← hr_eq] at hw_eq; exact hw12_ne hw_eq
              · exfalso; simp only [hp1, hp2, ↓reduceIte, ← hr_eq] at hw_eq; exact hw12_ne.symm hw_eq
              · simp [hp1, hp2]
            exact hne (Fin.ext (by
              by_cases hp1 : q₁.val % 2 = 0
              · have hp2 : q₂.val % 2 = 0 := hpar_eq ▸ hp1; omega
              · have hp2 : q₂.val % 2 ≠ 0 := fun h2 => hp1 (hpar_eq.symm ▸ h2); omega))
          · have hp₁_even : q₁.val % 2 = 0 := by
              by_contra h1; have hp1 : q₁.val % 2 = 1 := by omega
              have := hm₁_pos hp1; omega
            have hp₂_even : q₂.val % 2 = 0 := by
              by_contra h2; have hp2 : q₂.val % 2 = 1 := by omega
              have := hm₂_pos hp2; omega
            simp only [hp₁_even, hp₂_even, ↓reduceIte] at hw_eq
            have hr_eq : q₁.val / 2 = q₂.val / 2 := (hzs_nodup.getElem_inj_iff).mp hw_eq
            exact hne (Fin.ext (by omega))

    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hNil
      apply hSubSegs.1
      rw [← hrs_map2D, hNil]; rfl
    · rw [hSubSegs.2.1]
      ext p
      simp only [← hrs_map2D, Set.mem_iUnion, List.mem_map]
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, hp⟩; exact ⟨s, hs, hp⟩
      · rintro ⟨s, hs, hp⟩; exact ⟨(s.1, s.2.1), ⟨s, hs, rfl⟩, hp⟩
    · rw [hSubSegs.2.2.1]
      ext p
      simp only [← hrs_map2D, Set.mem_iUnion, List.mem_map]
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, hp⟩; exact ⟨s, hs, hp⟩
      · rintro ⟨s, hs, hp⟩; exact ⟨(s.1, s.2.1), ⟨s, hs, rfl⟩, hp⟩
    · intro seg hseg
      have hmem : (seg.1, seg.2.1) ∈ segs2D := by
        rw [← hrs_map2D]; exact List.mem_map_of_mem hseg
      exact (hSubSegs.2.2.2.1 _ hmem).2
    · intro i j hij
      have hi_s : i.val < segs2D.length := by rw [← hrs_len]; exact i.isLt
      have hj_s : j.val < segs2D.length := by rw [← hrs_len]; exact j.isLt
      have hDisj := hSubSegs.2.2.2.2.1 ⟨i.val, hi_s⟩ ⟨j.val, hj_s⟩
        (fun hEq => hij (Fin.ext (by have hv := congrArg Fin.val hEq; exact hv)))
      have hgi : (segs2D[i.val]'hi_s) = (((rimSegs u b)[i.val]'i.isLt).1, ((rimSegs u b)[i.val]'i.isLt).2.1) := by
        have hm : ((rimSegs u b).map (fun s => (s.1, s.2.1)))[i.val]'(by simp) = segs2D[i.val]'hi_s := by
          simp only [hrs_map2D]
        simpa using hm.symm
      have hgj : (segs2D[j.val]'hj_s) = (((rimSegs u b)[j.val]'j.isLt).1, ((rimSegs u b)[j.val]'j.isLt).2.1) := by
        have hm : ((rimSegs u b).map (fun s => (s.1, s.2.1)))[j.val]'(by simp) = segs2D[j.val]'hj_s := by
          simp only [hrs_map2D]
        simpa using hm.symm
      simpa [hgi, hgj] using hDisj
    · intro k hk
      have hk_f : k + 1 < rimBlocks.flatten.length := by rwa [← hRimFlat]
      have hStep := hChainAll.2.2.2 k hk_f
      have hgk : ((rimSegs u b)[k]'(Nat.lt_of_succ_lt hk)) =
          rimBlocks.flatten[k]'(Nat.lt_of_succ_lt hk_f) := by simp only [hRimFlat]
      have hgk1 : ((rimSegs u b)[k + 1]'hk) = rimBlocks.flatten[k + 1]'hk_f := by simp only [hRimFlat]
      simpa [hgk, hgk1] using hStep
    · intro hlt_m
      have hInt2D := hSubSegs.2.2.2.2.2.1 hlt_m
      refine ⟨by rw [hrs_len]; exact hInt2D.1, hrs_s1_nodup, by rw [hrs_fst]; exact hInt2D.2, ?_⟩
      intro hne
      have h3_zs : 3 ≤ zs.length := (hzs_int hlt_m).1
      have hnum_eq : num_sec = zs.length := by rw [hNumSec_def]; simp [hlt_m]
      have hb_pos : 0 < rimBlocks.length := by simp [rimBlocks]; omega
      obtain ⟨hr₀, _, _, _, hW₁0_l, _, _, _, hL0_0, _, hGet0_0, _⟩ :=
        hRimBlkSpec 0 (by omega)
      obtain ⟨hrL, _, _, _, _, hW₂L_l, _, _, _, hL1_L, _, hGet1_L⟩ :=
        hRimBlkSpec (num_sec - 1) (by omega)
      have h0_blk : 0 < (rimBlocks[0]'hb_pos).length := by
        have hb0_eq : rimBlocks[0]'hb_pos = rimBlk u b (2 * 0) := by simp [rimBlocks]
        rw [hb0_eq, hL0_0]; omega
      have hL_blk : 0 < (rimBlocks[rimBlocks.length - 1]'(by omega)).length := by
        have hidx' : 2 * num_sec - 1 = 2 * (num_sec - 1) + 1 := by omega
        have hbL_eq : rimBlocks[rimBlocks.length - 1]'(by omega) =
            rimBlk u b (2 * (num_sec - 1) + 1) := by simp [rimBlocks, hidx']
        rw [hbL_eq, hL1_L]; omega
      have hf_pos : 0 < rimBlocks.flatten.length := by rwa [← hRimFlat]
      have hFirstEq : (rimSegs u b)[0]'hne = (rimBlk u b (2 * 0))[0]'(by omega) := by
        have h1 := hChainAll.2.1 hb_pos h0_blk hf_pos
        have hB0 : (rimBlocks[0]'hb_pos)[0]'h0_blk = (rimBlk u b (2 * 0))[0]'(by omega) := by
          simp [rimBlocks]
        rw [← hB0, ← h1]
        simp only [hRimFlat]
      have hLastEq : (rimSegs u b)[(rimSegs u b).length - 1]'(by omega) =
          (rimBlk u b (2 * (num_sec - 1) + 1))[
            (rimBlk u b (2 * (num_sec - 1) + 1)).length - 1]'(by omega) := by
        have h2 := hChainAll.2.2.1 hb_pos hL_blk hf_pos
        have hidx' : 2 * num_sec - 1 = 2 * (num_sec - 1) + 1 := by omega
        have hBL : (rimBlocks[rimBlocks.length - 1]'(by omega))[
              (rimBlocks[rimBlocks.length - 1]'(by omega)).length - 1]'(by omega) =
            (rimBlk u b (2 * (num_sec - 1) + 1))[
              (rimBlk u b (2 * (num_sec - 1) + 1)).length - 1]'(by omega) := by
          simp [rimBlocks, hidx']
        rw [← hBL, ← h2]
        simp only [hRimFlat]
      rw [hFirstEq, hLastEq, hGet0_0 0 (by omega),
          hGet1_L ((rimBlk u b (2 * (num_sec - 1) + 1)).length - 1) (by omega)]
      dsimp only
      have hk_z : (zhEdgeHalfChain K₁ DVerts sideOfTet
          {u, zs[(num_sec - 1 + 1) % zs.length]'hrL.2}
          {u, zs[num_sec - 1]'hrL.1, zs[(num_sec - 1 + 1) % zs.length]'hrL.2} b).length - 1 - 1 -
          ((rimBlk u b (2 * (num_sec - 1) + 1)).length - 1) = 0 := by omega
      have hmod0 : (num_sec - 1 + 1) % zs.length = 0 := by
        rw [show num_sec - 1 + 1 = zs.length by omega, Nat.mod_self]
      have hw_eq : zs[(num_sec - 1 + 1) % zs.length]'hrL.2 = zs[0]'hr₀.1 := by
        congr 1
      have hNotBdry0 : ∀ hr0_z : 0 < zs.length,
          ¬ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ ({u, zs[0]'hr0_z} : Finset (Fin K₁.n)) ⊆ f := by
        intro _ ⟨f, hf, hsub⟩
        have hMaxEq := (hVertBdryIff u hu).mp ⟨f, hf, hsub (by simp)⟩
        linarith
      refine ⟨?_, ?_⟩
      · rw [hk_z, hw_eq]; unfold zhWallFanPt2D; simp
      · have hLink := hInterSecLink (num_sec - 1) 0 (by omega) (by omega) (by omega)
          hmod0.symm hNotBdry0 hrL hr₀ (by omega) (by omega)
        simpa [hk_z] using hLink
    · intro heq_m hne hzs2
      rw [hzs_eq] at hzs2
      have hnum_eq : num_sec = zs.length - 1 := by
        rw [hNumSec_def]; simp [show ¬ max (|(qPos u).1|) (|(qPos u).2|) < 1 by linarith]
      have hb_pos : 0 < rimBlocks.length := by simp [rimBlocks]; omega
      obtain ⟨hr₀, τ₀, hτ₀, hdτ₀, hW₁0_l, _, _, _, hL0_0, _, hGet0_0, _⟩ :=
        hRimBlkSpec 0 (by omega)
      obtain ⟨hrL, τL, hτL, hdτL, _, hW₂L_l, _, _, _, hL1_L, _, hGet1_L⟩ :=
        hRimBlkSpec (num_sec - 1) (by omega)
      have h0_blk : 0 < (rimBlocks[0]'hb_pos).length := by
        have hb0_eq : rimBlocks[0]'hb_pos = rimBlk u b (2 * 0) := by simp [rimBlocks]
        rw [hb0_eq, hL0_0]; omega
      have hL_blk : 0 < (rimBlocks[rimBlocks.length - 1]'(by omega)).length := by
        have hidx' : 2 * num_sec - 1 = 2 * (num_sec - 1) + 1 := by omega
        have hbL_eq : rimBlocks[rimBlocks.length - 1]'(by omega) =
            rimBlk u b (2 * (num_sec - 1) + 1) := by simp [rimBlocks, hidx']
        rw [hbL_eq, hL1_L]; omega
      have hf_pos : 0 < rimBlocks.flatten.length := by rwa [← hRimFlat]
      have hFirstEq : (rimSegs u b)[0]'hne = (rimBlk u b (2 * 0))[0]'(by omega) := by
        have h1 := hChainAll.2.1 hb_pos h0_blk hf_pos
        have hB0 : (rimBlocks[0]'hb_pos)[0]'h0_blk = (rimBlk u b (2 * 0))[0]'(by omega) := by
          simp [rimBlocks]
        rw [← hB0, ← h1]
        simp only [hRimFlat]
      have hLastEq : (rimSegs u b)[(rimSegs u b).length - 1]'(by omega) =
          (rimBlk u b (2 * (num_sec - 1) + 1))[
            (rimBlk u b (2 * (num_sec - 1) + 1)).length - 1]'(by omega) := by
        have h2 := hChainAll.2.2.1 hb_pos hL_blk hf_pos
        have hidx' : 2 * num_sec - 1 = 2 * (num_sec - 1) + 1 := by omega
        have hBL : (rimBlocks[rimBlocks.length - 1]'(by omega))[
              (rimBlocks[rimBlocks.length - 1]'(by omega)).length - 1]'(by omega) =
            (rimBlk u b (2 * (num_sec - 1) + 1))[
              (rimBlk u b (2 * (num_sec - 1) + 1)).length - 1]'(by omega) := by
          simp [rimBlocks, hidx']
        rw [← hBL, ← h2]
        simp only [hRimFlat]
      have hk_z : (zhEdgeHalfChain K₁ DVerts sideOfTet
          {u, zs[(num_sec - 1 + 1) % zs.length]'hrL.2}
          {u, zs[num_sec - 1]'hrL.1, zs[(num_sec - 1 + 1) % zs.length]'hrL.2} b).length - 1 - 1 -
          ((rimBlk u b (2 * (num_sec - 1) + 1)).length - 1) = 0 := by omega
      have hmodL : (num_sec - 1 + 1) % zs.length = zs.length - 1 := by
        rw [show num_sec - 1 + 1 = zs.length - 1 by omega]
        exact Nat.mod_eq_of_lt (by omega)
      have hwL_eq : zs[(num_sec - 1 + 1) % zs.length]'hrL.2 = zs[zs.length - 1]'(by omega) := by
        congr 1
      obtain ⟨_, hw₀_D, _, hw₀_u, _, _, _⟩ := hSecData 0 (by omega)
      obtain ⟨_, _, hwL_D, _, hwL_u, _, _⟩ := hSecData (num_sec - 1) (by omega)
      have hp_first : ((rimSegs u b)[0]'hne).1 = (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos (zs[0]'(by omega)) := by
        rw [hFirstEq, hGet0_0 0 (by omega)]
        dsimp only
        unfold zhWallFanPt2D
        simp [hCentPair hw₀_u.symm]
      have hp_last : ((rimSegs u b)[(rimSegs u b).length - 1]'(by omega)).2.1 =
          (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos (zs[zs.length - 1]'(by omega)) := by
        rw [hLastEq, hGet1_L ((rimBlk u b (2 * (num_sec - 1) + 1)).length - 1) (by omega)]
        dsimp only
        rw [hk_z, hwL_eq]
        unfold zhWallFanPt2D
        have hu_wL : u ≠ zs[zs.length - 1]'(by omega) := by simpa [hwL_eq] using hwL_u.symm
        simp [hCentPair hu_wL]
      have hs_first_eq : ((rimSegs u b)[0]'hne).2.2.1 =
          (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[0]'hr₀.1} (dTriFinset τ₀) b)[0]'(by
            simpa [hdτ₀] using Nat.zero_lt_of_lt hW₁0_l) := by
        rw [hFirstEq, hGet0_0 0 (by omega)]
        dsimp only; simp [hdτ₀]
      have hs_last_eq : ((rimSegs u b)[(rimSegs u b).length - 1]'(by omega)).2.2.2 =
          (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(num_sec - 1 + 1) % zs.length]'hrL.2}
            (dTriFinset τL) b)[0]'(by simpa [hdτL] using Nat.zero_lt_of_lt hW₂L_l) := by
        rw [hLastEq, hGet1_L ((rimBlk u b (2 * (num_sec - 1) + 1)).length - 1) (by omega)]
        dsimp only; simp [hk_z, hdτL]
      have hBdryFirst_ex : ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧
          ({u, zs[0]'hr₀.1} : Finset (Fin K₁.n)) ⊆ f :=
        ((hzs_bdry heq_m).2.2.2 ⟨0, hr₀.1⟩).mpr (Or.inl rfl)
      have hBdryLast_ex : ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧
          ({u, zs[(num_sec - 1 + 1) % zs.length]'hrL.2} : Finset (Fin K₁.n)) ⊆ f := by
        refine ((hzs_bdry heq_m).2.2.2 ⟨(num_sec - 1 + 1) % zs.length, hrL.2⟩).mpr (Or.inr ?_)
        dsimp; rw [hmodL]; omega
      have hCh₀ := hChains u hu _ hw₀_D hw₀_u.symm τ₀ hτ₀
        (by rw [hdτ₀]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp) b
      have hChL := hChains u hu _ hwL_D hwL_u.symm τL hτL
        (by rw [hdτL]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp) b
      obtain ⟨hs_first_bdry, hs_first_sub⟩ :=
        (hCh₀.2.2.2.2.2.2 hBdryFirst_ex).2.1 (Nat.zero_lt_of_lt hCh₀.1)
      obtain ⟨hs_last_bdry, hs_last_sub⟩ :=
        (hChL.2.2.2.2.2.2 hBdryLast_ex).2.1 (Nat.zero_lt_of_lt hChL.1)
      have hNotMemLast :
          ((rimSegs u b)[(rimSegs u b).length - 1]'(by omega)).2.2.2 ∉
            (rimSegs u b).map (fun seg => seg.2.2.1) := by
        intro hMem
        rw [List.mem_map] at hMem
        obtain ⟨seg, hseg_rs, hseg_eq⟩ := hMem
        rw [hRimSegs_eq, List.mem_flatten] at hseg_rs
        obtain ⟨B, hB_mem, hseg_B⟩ := hseg_rs
        rw [List.mem_map] at hB_mem
        obtain ⟨q, hq_mem, rfl⟩ := hB_mem
        have hq : q < 2 * num_sec := List.mem_range.mp hq_mem
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hseg_B
        have hs_last_int :
            (((rimSegs u b)[(rimSegs u b).length - 1]'(by omega)).2.2.2) ∩ DVerts =
              {u, zs[zs.length - 1]'(by omega)} := by
          rw [hs_last_eq, ← hwL_eq]
          exact hNonSeedInter u hu _ hwL_D hwL_u.symm τL hτL
            (by rw [hdτL]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp) b
            0 (show 0 + 1 < _ from hChL.1)
        by_cases hp : q % 2 = 0
        · obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r := ⟨q / 2, by omega⟩
          obtain ⟨hr_q, τ_q, hτ_q, hdτ_q, _, _, _, _, hL0_q, hL1_q, hGet0_q, hGet1_q⟩ :=
            hRimBlkSpec r (by omega)
          obtain ⟨_, hw₁_qD, hw₂_qD, hw₁_qu, hw₂_qu, _, _⟩ := hSecData r (by omega)
          have hs_q : ((rimBlk u b (2 * r))[idx]'hidx).2.2.1 =
              (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[r]'hr_q.1} (dTriFinset τ_q) b)[idx]'(by
                rw [hdτ_q]; omega) := by
            simpa [hdτ_q] using congrArg (fun x => x.2.2.1) (hGet0_q idx hidx)
          have hInt_q := hNonSeedInter u hu _ hw₁_qD hw₁_qu.symm τ_q hτ_q
            (by rw [hdτ_q]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp) b
            idx (by rw [hdτ_q]; omega)
          have hPairEq : ({u, zs[r]'hr_q.1} : Finset (Fin K₁.n)) =
              {u, zs[zs.length - 1]'(by omega)} := by
            rw [← hInt_q, ← hs_q, hseg_eq, hs_last_int]
          have hw_eq_last : zs[r]'hr_q.1 = zs[zs.length - 1]'(by omega) := by
            have hm : zs[r]'hr_q.1 ∈ ({u, zs[zs.length - 1]'(by omega)} : Finset _) := by
              rw [← hPairEq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact absurd h hw₁_qu
            · exact h
          have hidx_eq := (hzs_nodup.getElem_inj_iff).mp hw_eq_last
          omega
        · obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r + 1 := ⟨q / 2, by omega⟩
          obtain ⟨hr_q, τ_q, hτ_q, hdτ_q, _, _, _, _, hL0_q, hL1_q, hGet0_q, hGet1_q⟩ :=
            hRimBlkSpec r (by omega)
          obtain ⟨_, hw₁_qD, hw₂_qD, hw₁_qu, hw₂_qu, _, _⟩ := hSecData r (by omega)
          have hG := congrArg (fun x => x.2.2.1) (hGet1_q idx hidx)
          rcases Nat.eq_zero_or_pos idx with rfl | hidx_pos
          · have hCh₂_q := hChains u hu _ hw₂_qD hw₂_qu.symm τ_q hτ_q
              (by rw [hdτ_q]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp) b
            obtain ⟨_, _, _, _, _, hInt_seed, _⟩ :=
              hCh₂_q.2.2.1 (Nat.sub_lt (Nat.zero_lt_of_lt hCh₂_q.1) Nat.zero_lt_one)
            have hs_q : ((rimBlk u b (2 * r + 1))[0]'hidx).2.2.1 =
                (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr_q.2}
                  (dTriFinset τ_q) b)[
                  (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr_q.2}
                    (dTriFinset τ_q) b).length - 1]'(
                      Nat.sub_lt (Nat.zero_lt_of_lt hCh₂_q.1) Nat.zero_lt_one) := by
              have hk_top : ((zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr_q.2}
                  {u, zs[r]'hr_q.1, zs[(r + 1) % zs.length]'hr_q.2} b).length - 1 - 1) + 1 =
                  (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr_q.2}
                  {u, zs[r]'hr_q.1, zs[(r + 1) % zs.length]'hr_q.2} b).length - 1 := by omega
              simpa [hdτ_q, hk_top] using hG
            have hc_eq : (dTriFinset τ_q).card = ({u, zs[zs.length - 1]'(by omega)} : Finset _).card := by
              rw [← hInt_seed, ← hs_q, hseg_eq, hs_last_int]
            have hu_wL : u ≠ zs[zs.length - 1]'(by omega) := by simpa [hwL_eq] using hwL_u.symm
            rw [(hdTriDistinct τ_q hτ_q).2.2.2.1, Finset.card_pair hu_wL] at hc_eq
            omega
          · let m := ((zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr_q.2}
                {u, zs[r]'hr_q.1, zs[(r + 1) % zs.length]'hr_q.2} b).length - 1 - 1 - idx) + 1
            have hm_lt : m + 1 < (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr_q.2}
                (dTriFinset τ_q) b).length := by rw [hdτ_q]; dsimp [m]; omega
            have hs_q : ((rimBlk u b (2 * r + 1))[idx]'hidx).2.2.1 =
                (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr_q.2}
                  (dTriFinset τ_q) b)[m]'(Nat.lt_of_succ_lt hm_lt) := by
              simpa [hdτ_q, m] using hG
            have hInt_q := hNonSeedInter u hu _ hw₂_qD hw₂_qu.symm τ_q hτ_q
              (by rw [hdτ_q]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp) b m hm_lt
            have hPairEq : ({u, zs[(r + 1) % zs.length]'hr_q.2} : Finset (Fin K₁.n)) =
                {u, zs[zs.length - 1]'(by omega)} := by
              rw [← hInt_q, ← hs_q, hseg_eq, hs_last_int]
            have hw_eq_last : zs[(r + 1) % zs.length]'hr_q.2 = zs[zs.length - 1]'(by omega) := by
              have hm_in : zs[(r + 1) % zs.length]'hr_q.2 ∈ ({u, zs[zs.length - 1]'(by omega)} : Finset _) := by
                rw [← hPairEq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm_in
              rcases hm_in with h | h
              · exact absurd h hw₂_qu
              · exact h
            have hmod_q : (r + 1) % zs.length = r + 1 := Nat.mod_eq_of_lt (by omega)
            have hidx_eq := (hzs_nodup.getElem_inj_iff).mp hw_eq_last
            have hr_eq_L : r = num_sec - 1 := by omega
            subst hr_eq_L
            have hd_eq_L : dTriFinset τ_q = dTriFinset τL := by rw [hdτ_q, hdτL]
            have hElemEq : (zhEdgeHalfChain K₁ DVerts sideOfTet
                  {u, zs[(num_sec - 1 + 1) % zs.length]'hrL.2} (dTriFinset τL) b)[m]'(by
                    simpa [hd_eq_L] using Nat.lt_of_succ_lt hm_lt) =
                (zhEdgeHalfChain K₁ DVerts sideOfTet
                  {u, zs[(num_sec - 1 + 1) % zs.length]'hrL.2} (dTriFinset τL) b)[0]'(
                    Nat.zero_lt_of_lt hChL.1) := by
              have hlhs : ((rimBlk u b (2 * (num_sec - 1) + 1))[idx]'hidx).2.2.1 =
                  (zhEdgeHalfChain K₁ DVerts sideOfTet
                    {u, zs[(num_sec - 1 + 1) % zs.length]'hrL.2} (dTriFinset τL) b)[m]'(by
                      simpa [hd_eq_L] using Nat.lt_of_succ_lt hm_lt) := by
                simpa [hd_eq_L] using hs_q
              rw [← hlhs, hseg_eq, hs_last_eq]
            have hm_z := (hChL.2.1.getElem_inj_iff).mp hElemEq
            dsimp [m] at hm_z
            omega
      have hNodupApp : (((rimSegs u b).map (fun seg => seg.2.2.1)) ++
          [((rimSegs u b)[(rimSegs u b).length - 1]'(by omega)).2.2.2]).Nodup :=
        hrs_s1_nodup.append (List.nodup_singleton _)
          (fun x hx hx_s => hNotMemLast ((List.mem_singleton.mp hx_s) ▸ hx))
      have hPoly2D : IsPosOrientedSimplePoly2D
          ([qPos u] ++ (rimSegs u b).map (fun seg => seg.1) ++
            [((rimSegs u b)[(rimSegs u b).length - 1]'(by omega)).2.1]) := by
        have hne_s : 0 < segs2D.length := by rwa [← hrs_len]
        have hLast2D : (segs2D[segs2D.length - 1]'(Nat.sub_lt hne_s Nat.zero_lt_one)).2 =
            ((rimSegs u b)[(rimSegs u b).length - 1]'(by omega)).2.1 := by
          have hm : ((rimSegs u b).map (fun s => (s.1, s.2.1)))[(rimSegs u b).length - 1]'(by simp; omega) =
              segs2D[segs2D.length - 1]'(Nat.sub_lt hne_s Nat.zero_lt_one) := by
            simp only [hrs_map2D, hrs_len]
          simpa using congrArg Prod.snd hm.symm
        rw [hrs_fst, ← hLast2D]
        exact hSubSegs.2.2.2.2.2.2 heq_m hne_s
      refine ⟨hp_first, hp_last, hNodupApp, hPoly2D,
        hs_first_eq ▸ hs_first_bdry, hs_first_eq ▸ hs_first_sub,
        hs_last_eq ▸ hs_last_bdry, ?_⟩
      rw [hs_last_eq, ← hwL_eq]
      exact hs_last_sub
    · clear hΨ_wall_def hEqOnRect hRectSpec hSubSegs hrs_map2D hrs_len hrs_fst
        hInterSecLink hChainAll hrs_s1_nodup
      intro t₁ ht₁ hside hu_t₁ v hv_t₁ hv_D hvu w hw_t₁ hw_notD
      have he_sub_t₁ : ({u, v} : Finset (Fin K₁.n)) ⊆ tetFinset t₁ := by
        intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      have he_simp : K₁.isSimplexOf {u, v} := ⟨⟨u, by simp⟩, t₁, ht₁, he_sub_t₁⟩
      obtain ⟨τ₀, hτ₀, he_sub_τ₀⟩ := hFull1D u hu v hv_D hvu.symm he_simp
      have hv_in_zs : v ∈ zs := by
        rcases hMaxCases with hlt_m | heq_m
        · exact ((hzs_int hlt_m).2.1 v hv_D hvu).mpr ⟨τ₀, hτ₀, he_sub_τ₀⟩
        · exact ((hzs_bdry heq_m).2.1 v hv_D hvu).mpr ⟨τ₀, hτ₀, he_sub_τ₀⟩
      obtain ⟨idx_v, hidx_v, hv_zs_eq⟩ := List.mem_iff_getElem.mp hv_in_zs
      have huvw_card : ({u, v, w} : Finset (Fin K₁.n)).card = 3 := by
        have hwu : w ≠ u := fun h => hw_notD (h ▸ hu)
        have hwv : w ≠ v := fun h => hw_notD (h ▸ hv_D)
        have h_eq : ({u, v, w} : Finset (Fin K₁.n)) = insert w {u, v} := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
        rw [h_eq, Finset.card_insert_of_notMem (by simp [hwu, hwv]), Finset.card_pair hvu.symm]
      let Q_pred : ((ℝ × ℝ) × (ℝ × ℝ) × Finset (Fin K₁.n) × Finset (Fin K₁.n)) → Prop :=
        fun seg => ({seg.2.2.1, seg.2.2.2} : Set (Finset (Fin K₁.n))) =
          ({({u, v, w} : Finset (Fin K₁.n)), tetFinset t₁} : Set (Finset (Fin K₁.n)))
      have hBlkMustHaveV : ∀ q : ℕ, ∀ hq : q < 2 * num_sec,
          ∀ seg ∈ rimBlk u b q, Q_pred seg →
          ∀ hr : q / 2 < zs.length ∧ (q / 2 + 1) % zs.length < zs.length,
            (if q % 2 = 0 then zs[q / 2]'hr.1 else zs[(q / 2 + 1) % zs.length]'hr.2) = v := by
        intro q hq seg hseg hQ hr
        obtain ⟨hr', τ_q, hτ_q, hdτ_q, _, _, _, _, _, _, hGet0_q, hGet1_q⟩ :=
          hRimBlkSpec (q / 2) (by omega)
        obtain ⟨_, hw₁_qD, hw₂_qD, hw₁_qu, hw₂_qu, _, _⟩ := hSecData (q / 2) (by omega)
        obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hseg
        set w_c := if q % 2 = 0 then zs[q / 2]'hr.1 else zs[(q / 2 + 1) % zs.length]'hr.2
        have hw_cD : w_c ∈ DVerts := by dsimp [w_c]; split_ifs <;> assumption
        have hw_cu : w_c ≠ u := by dsimp [w_c]; split_ifs <;> assumption
        have hCh_q := hChains u hu w_c hw_cD hw_cu.symm τ_q hτ_q
          (by rw [hdτ_q]; dsimp [w_c]; split_ifs <;> (intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp)) b
        set W_q := zhEdgeHalfChain K₁ DVerts sideOfTet {u, w_c} (dTriFinset τ_q) b
        have hk_ex : ∃ k : ℕ, ∃ hk : k + 1 < W_q.length,
            ({((rimBlk u b q)[m]'hm).2.2.1, ((rimBlk u b q)[m]'hm).2.2.2} : Set _) =
            {W_q[k]'(Nat.lt_of_succ_lt hk), W_q[k + 1]'hk} := by
          by_cases hp : q % 2 = 0
          · have hq_2 : 2 * (q / 2) = q := by omega
            have hm' : m < (rimBlk u b (2 * (q / 2))).length := by rwa [hq_2]
            have hG := hGet0_q m hm'
            refine ⟨m, by dsimp [W_q, w_c]; simp only [hp, ↓reduceIte, hdτ_q]; omega, ?_⟩
            have hseg_eq : (rimBlk u b q)[m]'hm = (rimBlk u b (2 * (q / 2)))[m]'hm' := by
              simp only [hq_2]
            rw [hseg_eq, hG]
            dsimp [W_q, w_c]; simp only [hp, ↓reduceIte, hdτ_q]
          · have hq_2 : 2 * (q / 2) + 1 = q := by omega
            have hm' : m < (rimBlk u b (2 * (q / 2) + 1)).length := by rwa [hq_2]
            have hG := hGet1_q m hm'
            let k := ((zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(q / 2 + 1) % zs.length]'hr'.2}
                {u, zs[q / 2]'hr'.1, zs[(q / 2 + 1) % zs.length]'hr'.2} b).length - 1 - 1 - m)
            refine ⟨k, by dsimp [W_q, w_c, k]; simp only [hp, ↓reduceIte, hdτ_q]; omega, ?_⟩
            have hseg_eq : (rimBlk u b q)[m]'hm = (rimBlk u b (2 * (q / 2) + 1))[m]'hm' := by
              simp only [hq_2]
            rw [hseg_eq, hG]
            dsimp [W_q, w_c, k]; simp only [hp, ↓reduceIte, hdτ_q]
            exact Set.pair_comm _ _
        obtain ⟨k, hk, hPairW⟩ := hk_ex
        rw [hQ] at hPairW
        have huvw_mem : ({u, v, w} : Finset (Fin K₁.n)) ∈
            ({W_q[k]'(Nat.lt_of_succ_lt hk), W_q[k + 1]'hk} : Set _) := by
          rw [← hPairW]; simp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at huvw_mem
        have hs3_eq : ∃ j : Fin W_q.length, (W_q[j.val]'j.isLt).card = 3 ∧
            W_q[j.val]'j.isLt = {u, v, w} := by
          rcases huvw_mem with h1 | h2
          · exact ⟨⟨k, Nat.lt_of_succ_lt hk⟩, h1 ▸ huvw_card, h1.symm⟩
          · exact ⟨⟨k + 1, hk⟩, h2 ▸ huvw_card, h2.symm⟩
        obtain ⟨j, hj_c3, hj_eq⟩ := hs3_eq
        obtain ⟨w', hw'_notD, hw'_eq⟩ := (hCh_q.2.2.2.2.1 j).1 hj_c3
        have hIntEq : ({u, w_c, w'} : Finset (Fin K₁.n)) ∩ DVerts =
            ({u, v, w} : Finset (Fin K₁.n)) ∩ DVerts := by
          rw [← hw'_eq, hj_eq]
        have hPairD : ({u, w_c} : Finset (Fin K₁.n)) = {u, v} := by
          have hl : ({u, w_c, w'} : Finset (Fin K₁.n)) ∩ DVerts = {u, w_c} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hxD⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd hxD hw'_notD
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, hu⟩
              · exact ⟨Or.inr (Or.inl rfl), hw_cD⟩
          have hr_set : ({u, v, w} : Finset (Fin K₁.n)) ∩ DVerts = {u, v} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hxD⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd hxD hw_notD
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, hu⟩
              · exact ⟨Or.inr (Or.inl rfl), hv_D⟩
          rw [← hl, ← hr_set, hIntEq]
        have hw_c_mem : w_c ∈ ({u, v} : Finset (Fin K₁.n)) := by rw [← hPairD]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_c_mem
        rcases hw_c_mem with h | h
        · exact absurd h hw_cu
        · exact h
      have hEvenBlockIff : ∀ r : ℕ, ∀ hr_s : r < num_sec,
          ∀ (hr : r < zs.length ∧ (r + 1) % zs.length < zs.length),
          zs[r]'hr.1 = v →
          let W₁ := zhEdgeHalfChain K₁ DVerts sideOfTet {u, v}
            {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} b
          (∀ j : Fin (rimBlk u b (2 * r)).length,
            Q_pred ((rimBlk u b (2 * r))[j.val]'j.isLt) ↔
              ∃ hj : j.val < W₁.length - 1,
                ({W₁[j.val]'(by omega), W₁[j.val + 1]'(by omega)} : Set _) =
                  {({u, v, w} : Finset _), tetFinset t₁}) := by
        intro r hr_s hr hv_eq W₁ j
        obtain ⟨hr', _, _, _, hW₁_l, _, _, _, hL0, _, hGet0, _⟩ := hRimBlkSpec r hr_s
        have hW_eq : zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[r]'hr'.1}
            {u, zs[r]'hr'.1, zs[(r + 1) % zs.length]'hr'.2} b = W₁ := by
          dsimp only [W₁]
          have he_v : ({u, zs[r]'hr'.1} : Finset (Fin K₁.n)) = {u, v} := by rw [hv_eq]
          rw [he_v]
        have hj_W : j.val < W₁.length - 1 := by
          rw [← hW_eq, ← hL0]; exact j.isLt
        rw [hGet0 j.val j.isLt]
        dsimp [Q_pred]
        constructor
        · intro hQ; refine ⟨hj_W, ?_⟩; simpa only [hW_eq] using hQ
        · rintro ⟨_, hQ⟩; simpa only [hW_eq] using hQ
      have hOddBlockIff : ∀ r : ℕ, ∀ hr_s : r < num_sec,
          ∀ (hr : r < zs.length ∧ (r + 1) % zs.length < zs.length),
          zs[(r + 1) % zs.length]'hr.2 = v →
          let W₂ := zhEdgeHalfChain K₁ DVerts sideOfTet {u, v}
            {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} b
          (∀ j : Fin (rimBlk u b (2 * r + 1)).length,
            Q_pred ((rimBlk u b (2 * r + 1))[j.val]'j.isLt) ↔
              let k := (W₂.length - 1) - 1 - j.val
              ∃ hk : k < W₂.length - 1,
                ({W₂[k]'(by omega), W₂[k + 1]'(by omega)} : Set _) =
                  {({u, v, w} : Finset _), tetFinset t₁}) := by
        intro r hr_s hr hv_eq W₂ j
        obtain ⟨hr', _, _, _, _, hW₂_l, _, _, _, hL1, _, hGet1⟩ := hRimBlkSpec r hr_s
        have hW_eq : zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr'.2}
            {u, zs[r]'hr'.1, zs[(r + 1) % zs.length]'hr'.2} b = W₂ := by
          dsimp only [W₂]
          have he_v : ({u, zs[(r + 1) % zs.length]'hr'.2} : Finset (Fin K₁.n)) = {u, v} := by rw [hv_eq]
          rw [he_v]
        have hj_W : j.val < W₂.length - 1 := by
          rw [← hW_eq, ← hL1]; exact j.isLt
        rw [hGet1 j.val j.isLt]
        dsimp [Q_pred]
        rw [Set.pair_comm]
        constructor
        · intro hQ; refine ⟨by omega, ?_⟩; simpa only [hW_eq] using hQ
        · rintro ⟨_, hQ⟩; simpa only [hW_eq] using hQ
      suffices hFlat : ∃! k : Fin rimBlocks.flatten.length, Q_pred (rimBlocks.flatten[k.val]'k.isLt) by
        obtain ⟨k₀, hk₀, hk_u⟩ := hFlat
        have hlen_eq : (rimSegs u b).length = rimBlocks.flatten.length := congrArg List.length hRimFlat
        refine ⟨⟨k₀.val, by rw [hlen_eq]; exact k₀.isLt⟩, ?_, ?_⟩
        · dsimp only
          have hg : ((rimSegs u b)[k₀.val]'(by rw [hlen_eq]; exact k₀.isLt)) =
              rimBlocks.flatten[k₀.val]'k₀.isLt := by simp only [hRimFlat]
          rwa [hg]
        · intro k hkQ
          have hg : ((rimSegs u b)[k.val]'k.isLt) =
              rimBlocks.flatten[k.val]'(by rw [← hlen_eq]; exact k.isLt) := by simp only [hRimFlat]
          rw [hg] at hkQ
          have heq := hk_u ⟨k.val, by rw [← hlen_eq]; exact k.isLt⟩ hkQ
          have hv := congrArg Fin.val heq
          exact Fin.ext hv
      apply hFlattenExistsUnique Q_pred rimBlocks
      have hRimBlkGet : ∀ (q : ℕ) (hq : q < rimBlocks.length),
          rimBlocks[q]'hq = rimBlk u b q := by
        intro q hq; simp [rimBlocks]
      by_cases hBdryE : ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ ({u, v} : Finset (Fin K₁.n)) ⊆ f
      · have heq_m : max (|(qPos u).1|) (|(qPos u).2|) = 1 := by
          rcases hBdryE with ⟨f, hf, hsub⟩
          exact (hVertBdryIff u hu).mp ⟨f, hf, hsub (by simp)⟩
        have h2_zs : 2 ≤ zs.length := (hzs_bdry heq_m).1
        have hnum_eq : num_sec = zs.length - 1 := by
          rw [hNumSec_def]; simp [show ¬ max (|(qPos u).1|) (|(qPos u).2|) < 1 by linarith]
        have hEndIdx := ((hzs_bdry heq_m).2.2.2 ⟨idx_v, hidx_v⟩).mp (hv_zs_eq.symm ▸ hBdryE)
        dsimp at hEndIdx
        rcases hEndIdx with rfl | hLastIdx
        · obtain ⟨hr₀, τ_0, hτ_0, hdτ_0, hW₁_l, _, _, _, hL0, _, _, _⟩ := hRimBlkSpec 0 (by omega)
          have hCh0 := hChains u hu v hv_D hvu.symm τ_0 hτ_0
            (by rw [hdτ_0, ← hv_zs_eq]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp) b
          obtain ⟨k₀, hk₀, hk_u⟩ :=
            (hCh0.2.2.2.2.2.2 hBdryE).2.2.2 t₁ ht₁ hside he_sub_t₁ w hw_t₁ hw_notD
          have hk₀_lt : k₀.val < (rimBlk u b 0).length := by
            rw [show (0 : ℕ) = 2 * 0 from rfl, hL0]
            have he_v : ({u, zs[0]'hr₀.1} : Finset (Fin K₁.n)) = {u, v} := by rw [hv_zs_eq]
            rw [he_v, ← hdτ_0]
            exact k₀.isLt
          refine ⟨⟨0, by simp [rimBlocks]; omega⟩, ?_, ?_⟩
          · dsimp only
            rw [hRimBlkGet 0 (by simp [rimBlocks]; omega)]
            refine ⟨⟨k₀.val, hk₀_lt⟩, ?_, ?_⟩
            · exact (hEvenBlockIff 0 (by omega) hr₀ hv_zs_eq ⟨k₀.val, hk₀_lt⟩).mpr
                ⟨by simpa [hdτ_0] using k₀.isLt, by simpa [hdτ_0] using hk₀⟩
            · intro j hjQ
              obtain ⟨hj_lt, hj_eq⟩ :=
                (hEvenBlockIff 0 (by omega) hr₀ hv_zs_eq j).mp hjQ
              have heq := hk_u ⟨j.val, by simpa [hdτ_0] using hj_lt⟩ (by simpa [hdτ_0] using hj_eq)
              have hv := congrArg Fin.val heq
              exact Fin.ext hv
          · intro q hq_ne seg hseg hQ
            have hq : q.val < 2 * num_sec := by simpa [rimBlocks] using q.isLt
            simp only [rimBlocks, List.getElem_map, List.getElem_range] at hseg
            obtain ⟨hr_q, _⟩ := hSecData (q.val / 2) (by omega)
            have hw_v := hBlkMustHaveV q.val hq seg hseg hQ hr_q
            rw [← hv_zs_eq] at hw_v
            by_cases hp : q.val % 2 = 0
            · simp only [hp, ↓reduceIte] at hw_v
              have hr0 := (hzs_nodup.getElem_inj_iff).mp hw_v
              exact hq_ne (Fin.ext (show q.val = 0 by omega))
            · simp only [hp, ↓reduceIte] at hw_v
              have hmod := (hzs_nodup.getElem_inj_iff).mp hw_v
              rw [Nat.mod_eq_of_lt (by omega : q.val / 2 + 1 < zs.length)] at hmod
              omega
        · let q_last := 2 * (num_sec - 1) + 1
          obtain ⟨hrL, τ_L, hτ_L, hdτ_L, _, hW₂_l, _, _, _, hL1, _, _⟩ :=
            hRimBlkSpec (num_sec - 1) (by omega)
          have hwL_v : zs[(num_sec - 1 + 1) % zs.length]'hrL.2 = v := by
            rw [← hv_zs_eq]; congr 1
            rw [show num_sec - 1 + 1 = idx_v by omega]
            exact Nat.mod_eq_of_lt hidx_v
          have hChL := hChains u hu v hv_D hvu.symm τ_L hτ_L
            (by rw [hdτ_L, hwL_v]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp) b
          set N₂ := (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ_L) b).length - 1
          obtain ⟨k₀, hk₀, hk_u⟩ :=
            (hChL.2.2.2.2.2.2 hBdryE).2.2.2 t₁ ht₁ hside he_sub_t₁ w hw_t₁ hw_notD
          have hk₀_N2 : k₀.val < N₂ := k₀.isLt
          have hN_eq : (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v}
              {u, zs[num_sec - 1]'hrL.1, zs[(num_sec - 1 + 1) % zs.length]'hrL.2} b).length - 1 = N₂ := by
            dsimp [N₂]; rw [hdτ_L]
          have hRimLen_N2 : (rimBlk u b q_last).length = N₂ := by
            dsimp only [q_last]
            rw [hL1, ← hN_eq]
            have he_v : ({u, zs[(num_sec - 1 + 1) % zs.length]'hrL.2} : Finset (Fin K₁.n)) = {u, v} := by
              rw [hwL_v]
            rw [he_v]
          let j₀ : ℕ := N₂ - 1 - k₀.val
          have hj₀_lt : j₀ < (rimBlk u b q_last).length := by
            rw [hRimLen_N2]; dsimp [j₀]; omega
          refine ⟨⟨q_last, by simp [rimBlocks, q_last]; omega⟩, ?_, ?_⟩
          · dsimp only
            rw [hRimBlkGet q_last (by simp [rimBlocks, q_last]; omega)]
            refine ⟨⟨j₀, hj₀_lt⟩, ?_, ?_⟩
            · apply (hOddBlockIff (num_sec - 1) (by omega) hrL hwL_v ⟨j₀, hj₀_lt⟩).mpr
              have hk_back : N₂ - 1 - j₀ = k₀.val := by dsimp [j₀]; omega
              refine ⟨by rw [hN_eq, hk_back]; exact k₀.isLt, ?_⟩
              simpa [hdτ_L, hN_eq, hk_back] using hk₀
            · intro j hjQ
              obtain ⟨hk_lt, hj_eq⟩ :=
                (hOddBlockIff (num_sec - 1) (by omega) hrL hwL_v j).mp hjQ
              have hj_N2 : j.val < N₂ := by
                rw [← hRimLen_N2]; exact j.isLt
              have heq := hk_u ⟨N₂ - 1 - j.val, by omega⟩ (by simpa [hdτ_L, hN_eq] using hj_eq)
              have hv_eq := congrArg Fin.val heq
              change N₂ - 1 - j.val = k₀.val at hv_eq
              exact Fin.ext (show j.val = j₀ by dsimp only [j₀]; omega)
          · intro q hq_ne seg hseg hQ
            have hq : q.val < 2 * num_sec := by simpa [rimBlocks] using q.isLt
            simp only [rimBlocks, List.getElem_map, List.getElem_range] at hseg
            obtain ⟨hr_q, _⟩ := hSecData (q.val / 2) (by omega)
            have hw_v := hBlkMustHaveV q.val hq seg hseg hQ hr_q
            rw [← hv_zs_eq] at hw_v
            by_cases hp : q.val % 2 = 0
            · simp only [hp, ↓reduceIte] at hw_v
              have hr_idx := (hzs_nodup.getElem_inj_iff).mp hw_v
              omega
            · simp only [hp, ↓reduceIte] at hw_v
              have hmod := (hzs_nodup.getElem_inj_iff).mp hw_v
              rw [Nat.mod_eq_of_lt (by omega : q.val / 2 + 1 < zs.length)] at hmod
              exact hq_ne (Fin.ext (show q.val = q_last by dsimp [q_last]; omega))
      · have hidx_sec : idx_v < num_sec := by
          rcases hMaxCases with hlt_m | heq_m
          · rw [hNumSec_def]; simp [hlt_m]; exact hidx_v
          · rw [hNumSec_def]; simp [show ¬ max (|(qPos u).1|) (|(qPos u).2|) < 1 by linarith]
            have hNotEnd : ¬ (idx_v = 0 ∨ idx_v + 1 = zs.length) := by
              intro hEnd
              exact hBdryE (hv_zs_eq ▸ ((hzs_bdry heq_m).2.2.2 ⟨idx_v, hidx_v⟩).mpr hEnd)
            omega
        have hr_prev_ex : ∃ r_prev : ℕ, r_prev < num_sec ∧ r_prev ≠ idx_v ∧
            (r_prev + 1) % zs.length = idx_v := by
          rcases hMaxCases with hlt_m | heq_m
          · have h3 : 3 ≤ zs.length := (hzs_int hlt_m).1
            have hnum_eq : num_sec = zs.length := by rw [hNumSec_def]; simp [hlt_m]
            rcases Nat.eq_zero_or_pos idx_v with rfl | hpos
            · refine ⟨zs.length - 1, by omega, by omega, ?_⟩
              rw [show zs.length - 1 + 1 = zs.length by omega, Nat.mod_self]
            · refine ⟨idx_v - 1, by omega, by omega, ?_⟩
              rw [show idx_v - 1 + 1 = idx_v by omega, Nat.mod_eq_of_lt hidx_v]
          · have hnum_eq : num_sec = zs.length - 1 := by
              rw [hNumSec_def]; simp [show ¬ max (|(qPos u).1|) (|(qPos u).2|) < 1 by linarith]
            have hNotEnd : ¬ (idx_v = 0 ∨ idx_v + 1 = zs.length) := by
              intro hEnd
              exact hBdryE (hv_zs_eq ▸ ((hzs_bdry heq_m).2.2.2 ⟨idx_v, hidx_v⟩).mpr hEnd)
            refine ⟨idx_v - 1, by omega, by omega, ?_⟩
            rw [show idx_v - 1 + 1 = idx_v by omega, Nat.mod_eq_of_lt hidx_v]
        obtain ⟨r_prev, hr_prev_sec, hr_prev_ne, hr_prev_mod⟩ := hr_prev_ex
        obtain ⟨hr_ev, τ_ev, hτ_ev, hdτ_ev, _, _, _, _, hL0_ev, _, _, _⟩ :=
          hRimBlkSpec idx_v hidx_sec
        obtain ⟨hr_od, τ_od, hτ_od, hdτ_od, _, _, _, _, _, hL1_od, _, _⟩ :=
          hRimBlkSpec r_prev hr_prev_sec
        have hw_od_v : zs[(r_prev + 1) % zs.length]'hr_od.2 = v := by
          rw [← hv_zs_eq]; congr 1
        have he_ev : ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ_ev := by
          rw [hdτ_ev, ← hv_zs_eq]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp
        have he_od : ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ_od := by
          rw [hdτ_od, hw_od_v]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp
        have hCh_ev := hChains u hu v hv_D hvu.symm τ_ev hτ_ev he_ev b
        obtain ⟨_, τ', _, _, _, hTwo, _, _, _, hCollarSplit⟩ := hCh_ev.2.2.2.2.2.1 hBdryE
        have hd_od_ne : dTriFinset τ_od ≠ dTriFinset τ_ev := by
          rw [hdτ_od, hdτ_ev]
          exact hSecTriNe r_prev idx_v hr_prev_sec hidx_sec hr_prev_ne hr_od hr_ev
        have hd_od_eq : dTriFinset τ_od = dTriFinset τ' := by
          rcases hTwo τ_od hτ_od he_od with h1 | h2
          · exact absurd h1 hd_od_ne
          · exact h2
        have hOtherBlkNone : ∀ q : ℕ, ∀ hq : q < 2 * num_sec,
            q ≠ 2 * idx_v → q ≠ 2 * r_prev + 1 →
            ∀ seg ∈ rimBlk u b q, ¬ Q_pred seg := by
          intro q hq hne_ev hne_od seg hseg hQ
          obtain ⟨hr_q, _⟩ := hSecData (q / 2) (by omega)
          have hw_v := hBlkMustHaveV q hq seg hseg hQ hr_q
          rw [← hv_zs_eq] at hw_v
          by_cases hp : q % 2 = 0
          · simp only [hp, ↓reduceIte] at hw_v
            have hr_eq := (hzs_nodup.getElem_inj_iff).mp hw_v
            exact hne_ev (by omega)
          · simp only [hp, ↓reduceIte] at hw_v
            have hmod_eq := (hzs_nodup.getElem_inj_iff).mp hw_v
            rw [← hr_prev_mod] at hmod_eq
            have hr_eq : q / 2 = r_prev := by
              have hlt1 : q / 2 < zs.length := hr_q.1
              have hlt2 : r_prev < zs.length := hr_od.1
              by_cases h1 : q / 2 + 1 < zs.length <;> by_cases h2 : r_prev + 1 < zs.length
              · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod_eq; omega
              · have he2 : r_prev + 1 = zs.length := by omega
                rw [Nat.mod_eq_of_lt h1, he2, Nat.mod_self] at hmod_eq; omega
              · have he1 : q / 2 + 1 = zs.length := by omega
                rw [he1, Nat.mod_self, Nat.mod_eq_of_lt h2] at hmod_eq; omega
              · omega
            exact hne_od (by omega)
        rcases hCollarSplit t₁ ht₁ hside he_sub_t₁ w hw_t₁ hw_notD with hInEv | hInOd
        · obtain ⟨k₀, ⟨hk₀_eq, hk₀_not_od⟩, hk₀_uniq⟩ := hInEv
          have hk₀_lt : k₀.val < (rimBlk u b (2 * idx_v)).length := by
            rw [hL0_ev]
            have he_v : ({u, zs[idx_v]'hr_ev.1} : Finset (Fin K₁.n)) = {u, v} := by rw [hv_zs_eq]
            rw [he_v, ← hdτ_ev]
            exact k₀.isLt
          refine ⟨⟨2 * idx_v, by simp [rimBlocks]; omega⟩, ?_, ?_⟩
          · dsimp only
            rw [hRimBlkGet (2 * idx_v) (by simp [rimBlocks]; omega)]
            refine ⟨⟨k₀.val, hk₀_lt⟩, ?_, ?_⟩
            · exact (hEvenBlockIff idx_v hidx_sec hr_ev hv_zs_eq ⟨k₀.val, hk₀_lt⟩).mpr
                ⟨by simpa [hdτ_ev] using k₀.isLt, by simpa [hdτ_ev] using hk₀_eq⟩
            · intro j hjQ
              obtain ⟨hj_lt, hj_eq⟩ :=
                (hEvenBlockIff idx_v hidx_sec hr_ev hv_zs_eq j).mp hjQ
              have heq := hk₀_uniq ⟨j.val, by simpa [hdτ_ev] using hj_lt⟩
                ⟨by simpa [hdτ_ev] using hj_eq, hk₀_not_od⟩
              have hv := congrArg Fin.val heq
              exact Fin.ext hv
          · intro q hq_ne seg hseg hQ
            have hq : q.val < 2 * num_sec := by simpa [rimBlocks] using q.isLt
            simp only [rimBlocks, List.getElem_map, List.getElem_range] at hseg
            by_cases hq_od : q.val = 2 * r_prev + 1
            · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hseg
              have hj' : j < (rimBlk u b (2 * r_prev + 1)).length := by rwa [← hq_od]
              have hQ' : Q_pred ((rimBlk u b (2 * r_prev + 1))[j]'hj') := by simpa [hq_od] using hQ
              obtain ⟨hk_lt, hk_eq⟩ :=
                (hOddBlockIff r_prev hr_prev_sec hr_od hw_od_v ⟨j, hj'⟩).mp hQ'
              have hk_lt' : ((zhEdgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ') b).length - 1 - 1 - j) <
                  (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ') b).length - 1 := by
                simpa [← hd_od_eq, hdτ_od] using hk_lt
              exact hk₀_not_od ⟨_, hk_lt'⟩ (by simpa [← hd_od_eq, hdτ_od] using hk_eq)
            · exact hOtherBlkNone q.val hq
                (fun h => hq_ne (Fin.ext (show q.val = 2 * idx_v from h))) hq_od seg hseg hQ
        · set N₂ := (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ') b).length - 1
          obtain ⟨k₀, ⟨hk₀_eq, hk₀_not_ev⟩, hk₀_uniq⟩ := hInOd
          have hk₀_N2 : k₀.val < N₂ := k₀.isLt
          have hN₂_eq : (zhEdgeHalfChain K₁ DVerts sideOfTet {u, v}
              {u, zs[r_prev]'hr_od.1, zs[(r_prev + 1) % zs.length]'hr_od.2} b).length - 1 = N₂ := by
            dsimp [N₂]; rw [← hd_od_eq, hdτ_od]
          have hRimLen_N2 : (rimBlk u b (2 * r_prev + 1)).length = N₂ := by
            rw [hL1_od, ← hN₂_eq]
            have he_v : ({u, zs[(r_prev + 1) % zs.length]'hr_od.2} : Finset (Fin K₁.n)) = {u, v} := by
              rw [hw_od_v]
            rw [he_v]
          let j₀ : ℕ := N₂ - 1 - k₀.val
          have hj₀_lt : j₀ < (rimBlk u b (2 * r_prev + 1)).length := by
            rw [hRimLen_N2]; dsimp [j₀]; omega
          refine ⟨⟨2 * r_prev + 1, by simp [rimBlocks]; omega⟩, ?_, ?_⟩
          · dsimp only
            rw [hRimBlkGet (2 * r_prev + 1) (by simp [rimBlocks]; omega)]
            refine ⟨⟨j₀, hj₀_lt⟩, ?_, ?_⟩
            · apply (hOddBlockIff r_prev hr_prev_sec hr_od hw_od_v ⟨j₀, hj₀_lt⟩).mpr
              have hk_back : N₂ - 1 - j₀ = k₀.val := by dsimp [j₀]; omega
              refine ⟨by rw [hN₂_eq, hk_back]; exact k₀.isLt, ?_⟩
              simpa [← hd_od_eq, hdτ_od, hN₂_eq, hk_back] using hk₀_eq
            · intro j hjQ
              obtain ⟨hk_lt, hj_eq⟩ :=
                (hOddBlockIff r_prev hr_prev_sec hr_od hw_od_v j).mp hjQ
              have hj_N2 : j.val < N₂ := by
                rw [← hRimLen_N2]; exact j.isLt
              have heq := hk₀_uniq ⟨N₂ - 1 - j.val, by omega⟩
                ⟨by simpa [← hd_od_eq, hdτ_od, hN₂_eq] using hj_eq, hk₀_not_ev⟩
              have hv_eq := congrArg Fin.val heq
              change N₂ - 1 - j.val = k₀.val at hv_eq
              exact Fin.ext (show j.val = j₀ by dsimp only [j₀]; omega)
          · intro q hq_ne seg hseg hQ
            have hq : q.val < 2 * num_sec := by simpa [rimBlocks] using q.isLt
            simp only [rimBlocks, List.getElem_map, List.getElem_range] at hseg
            by_cases hq_ev : q.val = 2 * idx_v
            · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hseg
              have hj' : j < (rimBlk u b (2 * idx_v)).length := by rwa [← hq_ev]
              have hQ' : Q_pred ((rimBlk u b (2 * idx_v))[j]'hj') := by simpa [hq_ev] using hQ
              obtain ⟨hj_lt, hj_eq⟩ :=
                (hEvenBlockIff idx_v hidx_sec hr_ev hv_zs_eq ⟨j, hj'⟩).mp hQ'
              exact hk₀_not_ev ⟨j, by simpa [hdτ_ev] using hj_lt⟩ (by simpa [hdτ_ev] using hj_eq)
            · exact hOtherBlkNone q.val hq hq_ev
                (fun h => hq_ne (Fin.ext (show q.val = 2 * r_prev + 1 from h))) seg hseg hQ
    · intro seg hseg
      have hp_ne : seg.1 ≠ seg.2.1 := by
        have hmem : (seg.1, seg.2.1) ∈ segs2D := by
          rw [← hrs_map2D]; exact List.mem_map_of_mem hseg
        exact (hSubSegs.2.2.2.1 _ hmem).1
      clear hSubSegs hrs_map2D hrs_len hrs_fst hInterSecLink hChainAll hrs_s1_nodup
      rw [hRimSegs_eq, List.mem_flatten] at hseg
      obtain ⟨B, hB_mem, hseg_B⟩ := hseg
      rw [List.mem_map] at hB_mem
      obtain ⟨q, hq_mem, rfl⟩ := hB_mem
      have hq : q < 2 * num_sec := List.mem_range.mp hq_mem
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hseg_B
      refine ⟨hp_ne, ?_⟩
      by_cases hp : q % 2 = 0
      · obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r := ⟨q / 2, by omega⟩
        obtain ⟨hr, τ, hτ, hdτ, hW₁_l, hW₂_l, _, _, hL0, hL1, hGet0, hGet1⟩ :=
          hRimBlkSpec r (by omega)
        obtain ⟨_, hw₁_D, hw₂_D, hw₁_u, hw₂_u, _, _⟩ := hSecData r (by omega)
        rw [hGet0 idx hidx]
        dsimp only
        have he_sub : ({u, zs[r]'hr.1} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
          rw [hdτ]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp
        have hCh₁ := hChains u hu _ hw₁_D hw₁_u.symm τ hτ he_sub b
        have hk1 : idx + 1 < (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[r]'hr.1}
            (dTriFinset τ) b).length := by rw [hdτ]; omega
        obtain ⟨hCards, t₁, ht₁, hside, he_t₁, hst₁, w, hw_int, hw_notD, _⟩ :=
          hCh₁.2.2.2.1 idx hk1
        have hv_int : zs[r]'hr.1 ∈
            ((zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[r]'hr.1} (dTriFinset τ) b)[idx]'(Nat.lt_of_succ_lt hk1)) ∩
            ((zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[r]'hr.1} (dTriFinset τ) b)[idx + 1]'hk1) := by
          rcases hCards with ⟨hc3, _, hss⟩ | ⟨_, hc3, hss⟩
          · obtain ⟨_, _, hw_eq⟩ := (hCh₁.2.2.2.2.1 ⟨idx, Nat.lt_of_succ_lt hk1⟩).1 hc3
            have hm : zs[r]'hr.1 ∈ (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[r]'hr.1}
                (dTriFinset τ) b)[idx]'(Nat.lt_of_succ_lt hk1) := by rw [hw_eq]; simp
            exact Finset.mem_inter.mpr ⟨hm, hss.1 hm⟩
          · obtain ⟨_, _, hw_eq⟩ := (hCh₁.2.2.2.2.1 ⟨idx + 1, hk1⟩).1 hc3
            have hm : zs[r]'hr.1 ∈ (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[r]'hr.1}
                (dTriFinset τ) b)[idx + 1]'hk1 := by rw [hw_eq]; simp
            exact Finset.mem_inter.mpr ⟨hss.1 hm, hm⟩
        refine ⟨by simpa [hdτ] using hCards,
          ⟨t₁, ht₁, hside, he_t₁ (by simp), by simpa [hdτ] using hst₁,
            ⟨w, by simpa [hdτ] using hw_int, hw_notD⟩,
            ⟨zs[r]'hr.1, by simpa [hdτ] using hv_int, hw₁_D, hw₁_u⟩⟩, ?_⟩
        intro α hα
        have hw₁_sdiff : zs[r]'hr.1 ∈ dTriFinset τ \ {u} := by
          rw [hdτ, Finset.mem_sdiff]; exact ⟨by simp, by simpa using hw₁_u⟩
        have hTop := (hRectSpec u hu τ hτ (by rw [hdτ]; simp) _ hw₁_sdiff b).2.2.2.2.2.2.2
          idx hk1 α hα
        dsimp only at hTop
        set m₁ := zhFinsetCentroid2D qPos {u, zs[r]'hr.1}
        set c_τ := zhFinsetCentroid2D qPos (dTriFinset τ)
        set N₁ := (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[r]'hr.1} (dTriFinset τ) b).length - 1
        set p := (1 - α) • zhWallFanPt2D m₁ c_τ N₁ idx + α • zhWallFanPt2D m₁ c_τ N₁ (idx + 1)
        have hpt_seg : ∀ r₀ : ℕ, r₀ ≤ N₁ → zhWallFanPt2D m₁ c_τ N₁ r₀ ∈ segment ℝ m₁ c_τ := by
          intro r₀ hr₀
          rw [segment_eq_image]
          have hN_pos : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr (by dsimp only [N₁]; omega)
          refine ⟨(r₀ : ℝ) / (N₁ : ℝ), ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos),
            (div_le_one hN_pos).mpr (Nat.cast_le.mpr hr₀)⟩, rfl⟩
        have hp_seg : p ∈ segment ℝ m₁ c_τ :=
          (convex_segment m₁ c_τ) (hpt_seg idx (by dsimp only [N₁]; omega))
            (hpt_seg (idx + 1) (by dsimp only [N₁]; omega))
            (by linarith [hα.2]) hα.1 (by ring)
        let y_top := BraidClosure.mkR3 p.1 p.2 z_b
        have hy_seg : (y_top 0, y_top 1) ∈ segment ℝ m₁ c_τ := by
          have h01 : (y_top 0, y_top 1) = p := by ext <;> simp [y_top, BraidClosure.mkR3]
          rwa [h01]
        have hy_z : if b then 0 ≤ y_top 2 ∧ y_top 2 ≤ 1 else -1 ≤ y_top 2 ∧ y_top 2 ≤ 0 := by
          have h2 : y_top 2 = z_b := by simp [y_top, BraidClosure.mkR3]
          rw [h2]; cases b <;> simp [z_b]
        have hEqTop := hEqOnRect u hu b τ hτ (by rw [hdτ]; simp) _ hw₁_sdiff y_top hy_seg hy_z
        simpa [hdτ, y_top, p, m₁, c_τ, N₁] using hEqTop.trans hTop
      · obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r + 1 := ⟨q / 2, by omega⟩
        obtain ⟨hr, τ, hτ, hdτ, hW₁_l, hW₂_l, _, _, hL0, hL1, hGet0, hGet1⟩ :=
          hRimBlkSpec r (by omega)
        obtain ⟨_, hw₁_D, hw₂_D, hw₁_u, hw₂_u, _, _⟩ := hSecData r (by omega)
        rw [hGet1 idx hidx]
        dsimp only
        have he_sub : ({u, zs[(r + 1) % zs.length]'hr.2} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
          rw [hdτ]; intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp
        have hCh₂ := hChains u hu _ hw₂_D hw₂_u.symm τ hτ he_sub b
        let k := ((zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
            {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} b).length - 1 - 1 - idx)
        have hk1 : k + 1 < (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
            (dTriFinset τ) b).length := by rw [hdτ]; dsimp [k]; omega
        obtain ⟨hCards, t₁, ht₁, hside, he_t₁, hst₁, w, hw_int, hw_notD, _⟩ :=
          hCh₂.2.2.2.1 k hk1
        have hCards_rev :
            (((zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
                (dTriFinset τ) b)[k + 1]'hk1).card = 3 ∧
             ((zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
                (dTriFinset τ) b)[k]'(Nat.lt_of_succ_lt hk1)).card = 4 ∧
             ((zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
                (dTriFinset τ) b)[k + 1]'hk1) ⊂
             ((zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
                (dTriFinset τ) b)[k]'(Nat.lt_of_succ_lt hk1))) ∨
            (((zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
                (dTriFinset τ) b)[k + 1]'hk1).card = 4 ∧
             ((zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
                (dTriFinset τ) b)[k]'(Nat.lt_of_succ_lt hk1)).card = 3 ∧
             ((zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
                (dTriFinset τ) b)[k]'(Nat.lt_of_succ_lt hk1)) ⊂
             ((zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
                (dTriFinset τ) b)[k + 1]'hk1)) := by
          rcases hCards with h1 | h2
          · exact Or.inr ⟨h1.2.1, h1.1, h1.2.2⟩
          · exact Or.inl ⟨h2.2.1, h2.1, h2.2.2⟩
        have hv_int : zs[(r + 1) % zs.length]'hr.2 ∈
            ((zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
              (dTriFinset τ) b)[k + 1]'hk1) ∩
            ((zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
              (dTriFinset τ) b)[k]'(Nat.lt_of_succ_lt hk1)) := by
          rcases hCards with ⟨hc3, _, hss⟩ | ⟨_, hc3, hss⟩
          · obtain ⟨_, _, hw_eq⟩ := (hCh₂.2.2.2.2.1 ⟨k, Nat.lt_of_succ_lt hk1⟩).1 hc3
            have hm : zs[(r + 1) % zs.length]'hr.2 ∈
                (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
                (dTriFinset τ) b)[k]'(Nat.lt_of_succ_lt hk1) := by rw [hw_eq]; simp
            exact Finset.mem_inter.mpr ⟨hss.1 hm, hm⟩
          · obtain ⟨_, _, hw_eq⟩ := (hCh₂.2.2.2.2.1 ⟨k + 1, hk1⟩).1 hc3
            have hm : zs[(r + 1) % zs.length]'hr.2 ∈
                (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
                (dTriFinset τ) b)[k + 1]'hk1 := by rw [hw_eq]; simp
            exact Finset.mem_inter.mpr ⟨hm, hss.1 hm⟩
        have hw_int_rev : w ∈
            ((zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
              (dTriFinset τ) b)[k + 1]'hk1) ∩
            ((zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
              (dTriFinset τ) b)[k]'(Nat.lt_of_succ_lt hk1)) := by
          rwa [Finset.inter_comm]
        refine ⟨by simpa [hdτ, k] using hCards_rev,
          ⟨t₁, ht₁, hside, he_t₁ (by simp), by simpa [hdτ, k] using hst₁.symm,
            ⟨w, by simpa [hdτ, k] using hw_int_rev, hw_notD⟩,
            ⟨zs[(r + 1) % zs.length]'hr.2, by simpa [hdτ, k] using hv_int, hw₂_D, hw₂_u⟩⟩, ?_⟩
        intro α hα
        have hw₂_sdiff : zs[(r + 1) % zs.length]'hr.2 ∈ dTriFinset τ \ {u} := by
          rw [hdτ, Finset.mem_sdiff]; exact ⟨by simp, by simpa using hw₂_u⟩
        have hα' : 1 - α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
        have hTop := (hRectSpec u hu τ hτ (by rw [hdτ]; simp) _ hw₂_sdiff b).2.2.2.2.2.2.2
          k hk1 (1 - α) hα'
        dsimp only at hTop
        set m₂ := zhFinsetCentroid2D qPos {u, zs[(r + 1) % zs.length]'hr.2}
        set c_τ := zhFinsetCentroid2D qPos (dTriFinset τ)
        set N₂ := (zhEdgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
            (dTriFinset τ) b).length - 1
        set p := (1 - α) • zhWallFanPt2D m₂ c_τ N₂ (k + 1) + α • zhWallFanPt2D m₂ c_τ N₂ k
        have hp_swap : (1 - (1 - α)) • zhWallFanPt2D m₂ c_τ N₂ k +
            (1 - α) • zhWallFanPt2D m₂ c_τ N₂ (k + 1) = p := by
          dsimp [p]; ext <;> dsimp <;> ring
        have hpt_seg : ∀ r₀ : ℕ, r₀ ≤ N₂ → zhWallFanPt2D m₂ c_τ N₂ r₀ ∈ segment ℝ m₂ c_τ := by
          intro r₀ hr₀
          rw [segment_eq_image]
          have hN_pos : (0 : ℝ) < (N₂ : ℝ) := Nat.cast_pos.mpr (by dsimp only [N₂]; omega)
          refine ⟨(r₀ : ℝ) / (N₂ : ℝ), ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos),
            (div_le_one hN_pos).mpr (Nat.cast_le.mpr hr₀)⟩, rfl⟩
        have hp_seg : p ∈ segment ℝ m₂ c_τ :=
          (convex_segment m₂ c_τ) (hpt_seg (k + 1) (by dsimp only [N₂]; omega))
            (hpt_seg k (by dsimp only [N₂]; omega))
            (by linarith [hα.2]) hα.1 (by ring)
        let y_top := BraidClosure.mkR3 p.1 p.2 z_b
        have hy_seg : (y_top 0, y_top 1) ∈ segment ℝ m₂ c_τ := by
          have h01 : (y_top 0, y_top 1) = p := by ext <;> simp [y_top, BraidClosure.mkR3]
          rwa [h01]
        have hy_z : if b then 0 ≤ y_top 2 ∧ y_top 2 ≤ 1 else -1 ≤ y_top 2 ∧ y_top 2 ≤ 0 := by
          have h2 : y_top 2 = z_b := by simp [y_top, BraidClosure.mkR3]
          rw [h2]; cases b <;> simp [z_b]
        have hEqTop := hEqOnRect u hu b τ hτ (by rw [hdτ]; simp) _ hw₂_sdiff y_top hy_seg hy_z
        rw [hp_swap, sub_sub_cancel] at hTop
        have hRes := hEqTop.trans hTop
        rw [add_comm (α • _)] at hRes
        simpa [hdτ, y_top, p, m₂, c_τ, N₂, k] using hRes


theorem zhrc_flags_det_conformity_and_sphere_inj : ∀ (N_base : ℕ) (O_B : Set (Fin N_base → ℝ)) (K K₁ : ZHLoopMan3 N_base)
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
      ∀ u ∈ DVerts, ∀ b : Bool,
        let q_c := (puncData u b).1
        let i₀ := (puncData u b).2.1
        let σ₀ := (puncData u b).2.2.1
        let ρ := (puncData u b).2.2.2.1
        let η := (puncData u b).2.2.2.2
        let S_dom := plCubeBdry ρ \ cubeFacePatchOpen ρ i₀ σ₀ q_c η
        let items := zhrc_buildResFlags K₁ DVerts sideOfTet u b
        let R_car : Set (Fin K₁.n → ℝ) := ⋃ r ∈ items, zhFlagTriHull r.2.2.2
        0 < ρ ∧ (σ₀ = 1 ∨ σ₀ = -1) ∧ q_c ∈ plCubeBdry ρ ∧ q_c i₀ = σ₀ * ρ ∧ 0 < η ∧
        (∀ j : Fin 3, j ≠ i₀ → |q_c j| + η < ρ) ∧
        items ≠ [] ∧
        (∀ r ∈ items,
          let w := r.1; let s₂ := r.2.1; let t₁ := r.2.2.1; let fTri := r.2.2.2
          w ∉ DVerts ∧ w ≠ u ∧ t₁ ∈ K₁.tets ∧ sideOfTet t₁ = b ∧
          ({u, w} : Finset (Fin K₁.n)) ⊂ s₂ ∧ s₂ ⊂ tetFinset t₁ ∧
          zhFlagTriVerts fTri =
            ({simpBarycenter K₁.n {u, w}, simpBarycenter K₁.n s₂,
              simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)) ∧
          0 < det3Vec (K₁.starGeom u fTri.1 - K₁.starPos u u)
                      (K₁.starGeom u fTri.2.1 - K₁.starPos u u)
                      (K₁.starGeom u fTri.2.2 - K₁.starPos u u) ∧
          (∀ z ∈ zhFlagTriHull fTri,
            z u = z w ∧
            0 < cubeNorm3 (K₁.starGeom u z - K₁.starPos u u) ∧
            cubeSphereProj ρ (K₁.starGeom u z - K₁.starPos u u) ∈ S_dom)) ∧
        Set.InjOn (fun z => cubeSphereProj ρ (K₁.starGeom u z - K₁.starPos u u)) R_car ∧
        (∀ i j : Fin items.length,
          let T₁ := (items[i.val]'i.isLt).2.2.2
          let T₂ := (items[j.val]'j.isLt).2.2.2
          (i = j → T₁ = T₂) ∧
          zhFlagTriHull T₁ ∩ zhFlagTriHull T₂ = convexHull ℝ (zhFlagTriVerts T₁ ∩ zhFlagTriVerts T₂) ∧
          (i ≠ j → zhFlagTriVerts T₁ ≠ zhFlagTriVerts T₂)) :=
by
  intro N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁ sideOfTet dStarVerts puncData hConf hSide u hu b
    q_c i₀ σ₀ ρ η S_dom items R_car
  rcases hConf with
    ⟨_, _, _, _, _, _, hNodupMap, hCard4, _, hStar, _, _, _, _, _, _, _, _, _, hNotSubD, _⟩
  obtain ⟨hStarDet, hStarInj⟩ := hStar u
  let lkB := K₁.tets.filter (fun t => decide (u ∈ tetFinset t) && (sideOfTet t == b))
  rcases hSide.2.2 u hu b with
    ⟨hlkB_ne, _, _, _, hρ_pos, hσ₀_cases, hqc_bdry, hqc_i₀, hη_pos, hqc_clear, _, hlkB_punc⟩
  let P : Fin K₁.n → R3 := K₁.starPos u

  have hBarySum : ∀ (s : Finset (Fin K₁.n)), s.Nonempty →
      ∑ i : Fin K₁.n, simpBarycenter K₁.n s i = 1 := by
    intro s hs
    have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
    unfold simpBarycenter
    rw [Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hcard_pos)]

  have hBaryPosIff : ∀ (s : Finset (Fin K₁.n)), s.Nonempty → ∀ i : Fin K₁.n,
      0 < simpBarycenter K₁.n s i ↔ i ∈ s := by
    intro s hs i
    have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
    unfold simpBarycenter
    split_ifs with hi
    · exact ⟨fun _ => hi, fun _ => div_pos one_pos hcard_pos⟩
    · exact ⟨fun h => absurd h (lt_irrefl 0), fun h => absurd h hi⟩

  have hBaryInj : ∀ {s t : Finset (Fin K₁.n)}, s.Nonempty → t.Nonempty →
      simpBarycenter K₁.n s = simpBarycenter K₁.n t → s = t := by
    intro s t hs ht hEq
    ext i
    rw [← hBaryPosIff s hs i, ← hBaryPosIff t ht i, hEq]

  have hStarSub : ∀ (z : Fin K₁.n → ℝ), (∑ i : Fin K₁.n, z i = 1) →
      K₁.starGeom u z - P u = ∑ i : Fin K₁.n, z i • (P i - P u) := by
    intro z hz
    calc K₁.starGeom u z - P u
        = (∑ i : Fin K₁.n, z i • P i) - (1 : ℝ) • P u := by rw [ZHLoopMan3.starGeom, one_smul]
      _ = (∑ i : Fin K₁.n, z i • P i) - (∑ i : Fin K₁.n, z i) • P u := by rw [hz]
      _ = (∑ i : Fin K₁.n, z i • P i) - (∑ i : Fin K₁.n, z i • P u) := by rw [Finset.sum_smul]
      _ = ∑ i : Fin K₁.n, (z i • P i - z i • P u) := (Finset.sum_sub_distrib _ _).symm
      _ = ∑ i : Fin K₁.n, z i • (P i - P u) :=
          Finset.sum_congr rfl (fun i _ => (smul_sub (z i) (P i) (P u)).symm)

  have hBaryStarSub : ∀ (s : Finset (Fin K₁.n)), s.Nonempty →
      K₁.starGeom u (simpBarycenter K₁.n s) - P u =
        ((1 : ℝ) / (s.card : ℝ)) • ∑ i ∈ s, (P i - P u) := by
    intro s hs
    rw [hStarSub _ (hBarySum s hs)]
    unfold simpBarycenter
    simp only [ite_smul, zero_smul]
    rw [Fintype.sum_ite_mem, ← Finset.smul_sum]

  have hTriHullDecomp : ∀ {A B C z : Fin K₁.n → ℝ},
      z ∈ convexHull ℝ ({A, B, C} : Set (Fin K₁.n → ℝ)) →
      ∃ l₁ l₂ l₃ : ℝ, 0 ≤ l₁ ∧ 0 ≤ l₂ ∧ 0 ≤ l₃ ∧ l₁ + l₂ + l₃ = 1 ∧
        z = l₁ • A + l₂ • B + l₃ • C := by
    intro A B C z hz
    let S : Set (Fin K₁.n → ℝ) := {q | ∃ l₁ l₂ l₃ : ℝ,
      0 ≤ l₁ ∧ 0 ≤ l₂ ∧ 0 ≤ l₃ ∧ l₁ + l₂ + l₃ = 1 ∧ q = l₁ • A + l₂ • B + l₃ • C}
    have hSub : ({A, B, C} : Set (Fin K₁.n → ℝ)) ⊆ S := by
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
    have hConv : Convex ℝ S := by
      rintro q₁ ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, hsuma, rfl⟩
        q₂ ⟨b₁, b₂, b₃, hb₁, hb₂, hb₃, hsumb, rfl⟩ s t hs ht hst
      refine ⟨s * a₁ + t * b₁, s * a₂ + t * b₂, s * a₃ + t * b₃,
        by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
      ext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    exact convexHull_min hSub hConv hz

  have hConvComb3 : ∀ {S : Set (Fin K₁.n → ℝ)} {p₁ p₂ p₃ : Fin K₁.n → ℝ} {l₁ l₂ l₃ : ℝ},
      Convex ℝ S → p₁ ∈ S → p₂ ∈ S → p₃ ∈ S →
      0 ≤ l₁ → 0 ≤ l₂ → 0 ≤ l₃ → l₁ + l₂ + l₃ = 1 →
      l₁ • p₁ + l₂ • p₂ + l₃ • p₃ ∈ S := by
    intro S p₁ p₂ p₃ l₁ l₂ l₃ hConv hp₁ hp₂ hp₃ hl₁ hl₂ hl₃ hsum
    rcases eq_or_lt_of_le (add_nonneg hl₂ hl₃) with h23_zero | h23_pos
    · have hl2_0 : l₂ = 0 := by linarith
      have hl3_0 : l₃ = 0 := by linarith
      have hl1_1 : l₁ = 1 := by linarith
      rw [hl1_1, hl2_0, hl3_0]
      simpa using hp₁
    · have hne : l₂ + l₃ ≠ 0 := ne_of_gt h23_pos
      let q : Fin K₁.n → ℝ := (l₂ / (l₂ + l₃)) • p₂ + (l₃ / (l₂ + l₃)) • p₃
      have hq : q ∈ S :=
        hConv hp₂ hp₃ (div_nonneg hl₂ (le_of_lt h23_pos))
          (div_nonneg hl₃ (le_of_lt h23_pos)) (by field_simp [hne])
      have hcomb : l₁ • p₁ + (l₂ + l₃) • q ∈ S :=
        hConv hp₁ hq hl₁ (le_of_lt h23_pos) (by linarith)
      have hexp : l₁ • p₁ + (l₂ + l₃) • q = l₁ • p₁ + l₂ • p₂ + l₃ • p₃ := by
        dsimp only [q]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hne,
          mul_div_cancel₀ _ hne, add_assoc]
      rwa [hexp] at hcomb

  have hDetLinComb : ∀ (d₁ d₂ d₃ : R3) (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : ℝ),
      det3Vec (a₁ • d₁ + a₂ • d₂ + a₃ • d₃)
              (b₁ • d₁ + b₂ • d₂ + b₃ • d₃)
              (c₁ • d₁ + c₂ • d₂ + c₃ • d₃) =
      (a₁ * (b₂ * c₃ - b₃ * c₂) - a₂ * (b₁ * c₃ - b₃ * c₁) + a₃ * (b₁ * c₂ - b₂ * c₁)) *
        det3Vec d₁ d₂ d₃ := by
    intro d₁ d₂ d₃ a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃
    unfold det3Vec
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hOrientFlag : ∀ (t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (w x : Fin K₁.n),
      t₁ ∈ K₁.tets → u ∈ tetFinset t₁ → w ∈ tetFinset t₁ → x ∈ tetFinset t₁ →
      w ≠ u → x ≠ u → x ≠ w →
      let s₂ : Finset (Fin K₁.n) := {u, w, x}
      let b₁ := simpBarycenter K₁.n {u, w}
      let b₂ := simpBarycenter K₁.n s₂
      let b₃ := simpBarycenter K₁.n (tetFinset t₁)
      let fTri := zhrc_orientFlagTri K₁ u b₁ b₂ b₃
      ({u, w} : Finset (Fin K₁.n)) ⊂ s₂ ∧
      s₂ ⊂ tetFinset t₁ ∧
      zhFlagTriVerts fTri = ({b₁, b₂, b₃} : Set (Fin K₁.n → ℝ)) ∧
      0 < det3Vec (K₁.starGeom u fTri.1 - P u)
                  (K₁.starGeom u fTri.2.1 - P u)
                  (K₁.starGeom u fTri.2.2 - P u) := by
    intro t₁ w x ht₁ hu_t hw_t hx_t hwu hxu hxw
    dsimp only
    let s₂ : Finset (Fin K₁.n) := {u, w, x}
    have hu_not_w : u ∉ ({w} : Finset (Fin K₁.n)) := Finset.notMem_singleton.mpr hwu.symm
    have hcard_uw : ({u, w} : Finset (Fin K₁.n)).card = 2 := by
      rw [Finset.card_insert_of_notMem hu_not_w, Finset.card_singleton]
    have hu_not_wx : u ∉ ({w, x} : Finset (Fin K₁.n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hwu.symm, hxu.symm⟩
    have hw_not_x : w ∉ ({x} : Finset (Fin K₁.n)) := Finset.notMem_singleton.mpr hxw.symm
    have hcard_s2 : s₂.card = 3 := by
      dsimp only [s₂]
      rw [Finset.card_insert_of_notMem hu_not_wx, Finset.card_insert_of_notMem hw_not_x,
        Finset.card_singleton]
    have huw_sub_s2 : ({u, w} : Finset (Fin K₁.n)) ⊆ s₂ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      dsimp only [s₂]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have huw_ssub_s2 : ({u, w} : Finset (Fin K₁.n)) ⊂ s₂ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨huw_sub_s2, fun hEq => ?_⟩
      have hc := congrArg Finset.card hEq
      omega
    have hs2_sub_t1 : s₂ ⊆ tetFinset t₁ := by
      intro z hz
      dsimp only [s₂] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hu_t
      · exact hw_t
      · exact hx_t
    have hcard_t1 : (tetFinset t₁).card = 4 := hCard4 t₁ ht₁
    have hs2_ssub_t1 : s₂ ⊂ tetFinset t₁ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hs2_sub_t1, fun hEq => ?_⟩
      have hc := congrArg Finset.card hEq
      omega
    have hsdiff_card : (tetFinset t₁ \ s₂).card = 1 := by
      rw [Finset.card_sdiff_of_subset hs2_sub_t1, hcard_t1, hcard_s2]
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have hy_mem_sdiff : y ∈ tetFinset t₁ \ s₂ := by rw [hy_eq]; exact Finset.mem_singleton_self y
    have hy_t : y ∈ tetFinset t₁ := (Finset.mem_sdiff.mp hy_mem_sdiff).1
    have hy_not_s2 : y ∉ s₂ := (Finset.mem_sdiff.mp hy_mem_sdiff).2
    have hyu : y ≠ u := fun h => hy_not_s2 (by subst h; dsimp [s₂]; simp)
    have hyw : y ≠ w := fun h => hy_not_s2 (by subst h; dsimp [s₂]; simp)
    have hyx : y ≠ x := fun h => hy_not_s2 (by subst h; dsimp [s₂]; simp)
    have ht1_eq : tetFinset t₁ = {u, w, x, y} := by
      ext z
      constructor
      · intro hz
        by_cases hzs : z ∈ s₂
        · dsimp only [s₂] at hzs
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzs ⊢
          tauto
        · have hz_sdiff : z ∈ tetFinset t₁ \ s₂ := Finset.mem_sdiff.mpr ⟨hz, hzs⟩
          rw [hy_eq, Finset.mem_singleton] at hz_sdiff
          subst hz_sdiff
          simp
      · intro hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact hu_t
        · exact hw_t
        · exact hx_t
        · exact hy_t
    let dw : R3 := P w - P u
    let dx : R3 := P x - P u
    let dy : R3 := P y - P u
    let cw : Fin K₁.n → ℝ := fun v => if v = w then 1 else 0
    let cx : Fin K₁.n → ℝ := fun v => if v = x then 1 else 0
    let cy : Fin K₁.n → ℝ := fun v => if v = y then 1 else 0
    have hDispVert : ∀ v ∈ tetFinset t₁,
        P v - P u = cw v • dw + cx v • dx + cy v • dy := by
      intro v hv
      rw [ht1_eq] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · dsimp only [cw, cx, cy]
        simp only [hwu.symm, hxu.symm, hyu.symm, ↓reduceIte, zero_smul, add_zero, sub_self]
      · dsimp only [cw, cx, cy, dw]
        simp only [↓reduceIte, hxw.symm, hyw.symm, one_smul, zero_smul, add_zero]
      · dsimp only [cw, cx, cy, dx]
        simp only [hxw, ↓reduceIte, hyx.symm, one_smul, zero_smul, zero_add, add_zero]
      · dsimp only [cw, cx, cy, dy]
        simp only [hyw, hyx, ↓reduceIte, one_smul, zero_smul, zero_add]
    have hDispPair : ∀ v ∈ tetFinset t₁, ∀ v₀ ∈ tetFinset t₁,
        P v - P v₀ = (cw v - cw v₀) • dw + (cx v - cx v₀) • dx + (cy v - cy v₀) • dy := by
      intro v hv v₀ hv₀
      calc P v - P v₀ = (P v - P u) - (P v₀ - P u) := by abel
        _ = (cw v • dw + cx v • dx + cy v • dy) -
            (cw v₀ • dw + cx v₀ • dx + cy v₀ • dy) := by
              rw [hDispVert v hv, hDispVert v₀ hv₀]
        _ = (cw v - cw v₀) • dw + (cx v - cx v₀) • dx + (cy v - cy v₀) • dy := by
              simp only [sub_smul]
              abel
    have ht1_1 : t₁.1 ∈ tetFinset t₁ := by
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, true_or]
    have ht1_2 : t₁.2.1 ∈ tetFinset t₁ := by
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
    have ht1_3 : t₁.2.2.1 ∈ tetFinset t₁ := by
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
    have ht1_4 : t₁.2.2.2 ∈ tetFinset t₁ := by
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, or_true]
    have hDetPosBase : 0 < det3Vec (P t₁.2.1 - P t₁.1) (P t₁.2.2.1 - P t₁.1)
        (P t₁.2.2.2 - P t₁.1) := hStarDet t₁ ht₁ hu_t
    have hDetBaseNe : det3Vec dw dx dy ≠ 0 := by
      intro hZero
      rw [hDispPair t₁.2.1 ht1_2 t₁.1 ht1_1,
          hDispPair t₁.2.2.1 ht1_3 t₁.1 ht1_1,
          hDispPair t₁.2.2.2 ht1_4 t₁.1 ht1_1,
          hDetLinComb, hZero, mul_zero] at hDetPosBase
      exact lt_irrefl 0 hDetPosBase
    let b₁ := simpBarycenter K₁.n {u, w}
    let b₂ := simpBarycenter K₁.n s₂
    let b₃ := simpBarycenter K₁.n (tetFinset t₁)
    let v₁ := K₁.starGeom u b₁ - P u
    let v₂ := K₁.starGeom u b₂ - P u
    let v₃ := K₁.starGeom u b₃ - P u
    have hv₁_eq : v₁ = (1 / 2 : ℝ) • dw + (0 : ℝ) • dx + (0 : ℝ) • dy := by
      dsimp only [v₁, b₁]
      rw [hBaryStarSub {u, w} ⟨u, by simp⟩, hcard_uw, Finset.sum_insert hu_not_w,
        Finset.sum_singleton]
      simp only [Nat.cast_ofNat, sub_self, zero_add, zero_smul, add_zero]
      rfl
    have hv₂_eq : v₂ = (1 / 3 : ℝ) • dw + (1 / 3 : ℝ) • dx + (0 : ℝ) • dy := by
      dsimp only [v₂, b₂]
      rw [hBaryStarSub s₂ ⟨u, by dsimp [s₂]; simp⟩, hcard_s2]
      dsimp only [s₂]
      rw [Finset.sum_insert hu_not_wx, Finset.sum_insert hw_not_x, Finset.sum_singleton]
      simp only [Nat.cast_ofNat, sub_self, zero_add, smul_add, zero_smul, add_zero]
      rfl
    have hu_not_wxy : u ∉ ({w, x, y} : Finset (Fin K₁.n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hwu.symm, hxu.symm, hyu.symm⟩
    have hw_not_xy : w ∉ ({x, y} : Finset (Fin K₁.n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hxw.symm, hyw.symm⟩
    have hx_not_y : x ∉ ({y} : Finset (Fin K₁.n)) := Finset.notMem_singleton.mpr hyx.symm
    have hv₃_eq : v₃ = (1 / 4 : ℝ) • dw + (1 / 4 : ℝ) • dx + (1 / 4 : ℝ) • dy := by
      dsimp only [v₃, b₃]
      rw [hBaryStarSub (tetFinset t₁) ⟨u, hu_t⟩, hcard_t1, ht1_eq]
      rw [Finset.sum_insert hu_not_wxy, Finset.sum_insert hw_not_xy,
          Finset.sum_insert hx_not_y, Finset.sum_singleton]
      simp only [Nat.cast_ofNat, sub_self, zero_add, smul_add]
      abel
    have hDetV_ne : det3Vec v₁ v₂ v₃ ≠ 0 := by
      rw [hv₁_eq, hv₂_eq, hv₃_eq, hDetLinComb]
      have hfac : ((1 / 2 : ℝ) * ((1 / 3) * (1 / 4) - 0 * (1 / 4)) -
          0 * ((1 / 3) * (1 / 4) - 0 * (1 / 4)) +
          0 * ((1 / 3) * (1 / 4) - (1 / 3) * (1 / 4))) = 1 / 24 := by norm_num
      rw [hfac]
      exact mul_ne_zero (by norm_num) hDetBaseNe
    have hDetSwap : det3Vec v₁ v₃ v₂ = -det3Vec v₁ v₂ v₃ := by
      unfold det3Vec; ring
    refine ⟨huw_ssub_s2, hs2_ssub_t1, ?_, ?_⟩
    · unfold zhrc_orientFlagTri
      split_ifs with hpos
      · rfl
      · ext z
        simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
    · unfold zhrc_orientFlagTri
      split_ifs with hpos
      · exact hpos
      · dsimp only
        change 0 < det3Vec v₁ v₃ v₂
        rw [hDetSwap]
        rcases lt_trichotomy (det3Vec v₁ v₂ v₃) 0 with hneg | hzero | hgt
        · linarith
        · exact absurd hzero hDetV_ne
        · exact absurd hgt hpos

  have hCubeNormScale : ∀ {c : ℝ}, 0 < c → ∀ v : R3,
      cubeNorm3 (c • v) = c * cubeNorm3 v := by
    intro c hc v
    unfold cubeNorm3
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc]
    rw [← mul_max_of_nonneg _ _ (le_of_lt hc), ← mul_max_of_nonneg _ _ (le_of_lt hc)]

  have hCubeProjScale : ∀ {c : ℝ}, 0 < c → ∀ v : R3,
      cubeSphereProj ρ (c • v) = cubeSphereProj ρ v := by
    intro c hc v
    unfold cubeSphereProj
    rw [hCubeNormScale hc v, smul_smul]
    congr 1
    have hc_ne : c ≠ 0 := ne_of_gt hc
    calc ρ / (c * cubeNorm3 v) * c
        = (ρ / cubeNorm3 v) * (c / c) := by ring
      _ = ρ / cubeNorm3 v := by rw [div_self hc_ne, mul_one]

  have hCubeProjBdry : ∀ (v : R3), 0 < cubeNorm3 v → cubeSphereProj ρ v ∈ plCubeBdry ρ := by
    intro v hv_pos
    let r := cubeNorm3 v
    have hr_pos : 0 < r := hv_pos
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hdiv_pos : 0 < ρ / r := div_pos hρ_pos hr_pos
    have hv_coord_le : ∀ j : Fin 3, |v j| ≤ r := by
      intro j
      dsimp only [r, cubeNorm3]
      fin_cases j
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_max_right _ _
    refine ⟨?_, ?_⟩
    · intro j
      unfold cubeSphereProj
      change |(ρ / r) * v j| ≤ ρ
      rw [abs_mul, abs_of_pos hdiv_pos]
      calc (ρ / r) * |v j| ≤ (ρ / r) * r := mul_le_mul_of_nonneg_left (hv_coord_le j) (le_of_lt hdiv_pos)
        _ = ρ := div_mul_cancel₀ ρ hr_ne
    · intro hOpen
      have hlt_coord : ∀ j : Fin 3, |v j| < r := by
        intro j
        have hj : |(ρ / r) * v j| < ρ := hOpen j
        rw [abs_mul, abs_of_pos hdiv_pos] at hj
        have hmul : ((ρ / r) * |v j|) * r < ρ * r := mul_lt_mul_of_pos_right hj hr_pos
        have hlhs : ((ρ / r) * |v j|) * r = ρ * |v j| := by
          calc ((ρ / r) * |v j|) * r = ((ρ / r) * r) * |v j| := by ring
            _ = ρ * |v j| := by rw [div_mul_cancel₀ ρ hr_ne]
        rw [hlhs] at hmul
        exact lt_of_mul_lt_mul_left hmul (le_of_lt hρ_pos)
      have hmax_lt : max (max (|v 0|) (|v 1|)) (|v 2|) < r :=
        max_lt (max_lt (hlt_coord 0) (hlt_coord 1)) (hlt_coord 2)
      exact lt_irrefl r hmax_lt

  have hLinkRescale : ∀ {w : Fin K₁.n} {s₂ : Finset (Fin K₁.n)}
      {t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n}
      {fTri : (Fin K₁.n → ℝ) × (Fin K₁.n → ℝ) × (Fin K₁.n → ℝ)} {z : Fin K₁.n → ℝ},
      w ≠ u →
      ({u, w} : Finset (Fin K₁.n)) ⊂ s₂ →
      s₂ ⊂ tetFinset t₁ →
      (tetFinset t₁).card = 4 →
      zhFlagTriVerts fTri =
        ({simpBarycenter K₁.n {u, w}, simpBarycenter K₁.n s₂,
          simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)) →
      z ∈ zhFlagTriHull fTri →
      let z₀ : Fin K₁.n → ℝ := fun i => if i = u then 0 else z i / (1 - z u)
      z u = z w ∧
      0 < 1 - z u ∧
      (∀ i : Fin K₁.n, z i ≤ z u) ∧
      (∀ i : Fin K₁.n, (if i = u then z u else 0) + (1 - z u) * z₀ i = z i) ∧
      z₀ ∈ simplexCarrier K₁.n (tetFinset t₁ \ {u}) ∧
      K₁.starGeom u z - P u = (1 - z u) • (K₁.starGeom u z₀ - P u) := by
    intro w s₂ t₁ fTri z hwu huw_s2 hs2_t1 hcard4 hVerts hz
    dsimp only
    let z₀ : Fin K₁.n → ℝ := fun i => if i = u then 0 else z i / (1 - z u)
    have hu_not_w : u ∉ ({w} : Finset (Fin K₁.n)) := Finset.notMem_singleton.mpr hwu.symm
    have hcard_uw : ({u, w} : Finset (Fin K₁.n)).card = 2 := by
      rw [Finset.card_insert_of_notMem hu_not_w, Finset.card_singleton]
    have hlt1 : 2 < s₂.card := by
      rw [← hcard_uw]; exact Finset.card_lt_card huw_s2
    have hlt2 : s₂.card < 4 := by
      rw [← hcard4]; exact Finset.card_lt_card hs2_t1
    have hcard_s2 : s₂.card = 3 := by omega
    have hz_hull : z ∈ convexHull ℝ
        ({simpBarycenter K₁.n {u, w}, simpBarycenter K₁.n s₂,
          simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)) := by
      unfold zhFlagTriHull at hz
      rwa [hVerts] at hz
    obtain ⟨l₁, l₂, l₃, hl₁, hl₂, hl₃, hsum_l, hz_eq⟩ := hTriHullDecomp hz_hull
    have hu_uw : u ∈ ({u, w} : Finset (Fin K₁.n)) := by simp
    have hw_uw : w ∈ ({u, w} : Finset (Fin K₁.n)) := by simp
    have hu_s2 : u ∈ s₂ := huw_s2.1 hu_uw
    have hw_s2 : w ∈ s₂ := huw_s2.1 hw_uw
    have hu_t1 : u ∈ tetFinset t₁ := hs2_t1.1 hu_s2
    have hw_t1 : w ∈ tetFinset t₁ := hs2_t1.1 hw_s2
    have hzu_val : z u = l₁ * (1 / 2) + l₂ * (1 / 3) + l₃ * (1 / 4) := by
      rw [hz_eq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
        hu_uw, hu_s2, hu_t1, ↓reduceIte, hcard_uw, hcard_s2, hcard4, Nat.cast_ofNat]
    have hzw_val : z w = l₁ * (1 / 2) + l₂ * (1 / 3) + l₃ * (1 / 4) := by
      rw [hz_eq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
        hw_uw, hw_s2, hw_t1, ↓reduceIte, hcard_uw, hcard_s2, hcard4, Nat.cast_ofNat]
    have hzu_eq_zw : z u = z w := hzu_val.trans hzw_val.symm
    have h1_sub_pos : 0 < 1 - z u := by linarith
    have hc_ne : 1 - z u ≠ 0 := ne_of_gt h1_sub_pos
    have hz_nonneg : ∀ i : Fin K₁.n, 0 ≤ z i := by
      intro i
      rw [hz_eq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
        hcard_uw, hcard_s2, hcard4, Nat.cast_ofNat]
      have h1 : 0 ≤ (if i ∈ ({u, w} : Finset (Fin K₁.n)) then (1 : ℝ) / 2 else 0) := by
        split_ifs <;> norm_num
      have h2 : 0 ≤ (if i ∈ s₂ then (1 : ℝ) / 3 else 0) := by split_ifs <;> norm_num
      have h3 : 0 ≤ (if i ∈ tetFinset t₁ then (1 : ℝ) / 4 else 0) := by split_ifs <;> norm_num
      nlinarith
    have hz_le_zu : ∀ i : Fin K₁.n, z i ≤ z u := by
      intro i
      rw [hzu_val, hz_eq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
        hcard_uw, hcard_s2, hcard4, Nat.cast_ofNat]
      have h1 : (if i ∈ ({u, w} : Finset (Fin K₁.n)) then (1 : ℝ) / 2 else 0) ≤ 1 / 2 := by
        split_ifs <;> norm_num
      have h2 : (if i ∈ s₂ then (1 : ℝ) / 3 else 0) ≤ 1 / 3 := by split_ifs <;> norm_num
      have h3 : (if i ∈ tetFinset t₁ then (1 : ℝ) / 4 else 0) ≤ 1 / 4 := by split_ifs <;> norm_num
      nlinarith
    have hz_out : ∀ i : Fin K₁.n, i ∉ tetFinset t₁ → z i = 0 := by
      intro i hi
      have hi_s2 : i ∉ s₂ := fun h => hi (hs2_t1.1 h)
      have hi_uw : i ∉ ({u, w} : Finset (Fin K₁.n)) := fun h => hi_s2 (huw_s2.1 h)
      rw [hz_eq]
      simp [simpBarycenter, hi, hi_s2, hi_uw]
    have hz_sum : ∑ i : Fin K₁.n, z i = 1 := by
      rw [hz_eq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hBarySum {u, w} ⟨u, hu_uw⟩, hBarySum s₂ ⟨u, hu_s2⟩, hBarySum (tetFinset t₁) ⟨u, hu_t1⟩]
      linarith
    have hRecon : ∀ i : Fin K₁.n, (if i = u then z u else 0) + (1 - z u) * z₀ i = z i := by
      intro i
      dsimp only [z₀]
      split_ifs with hi
      · subst hi; ring
      · rw [zero_add, mul_div_cancel₀ _ hc_ne]
    have hz₀_sum : ∑ i : Fin K₁.n, z₀ i = 1 := by
      have hsum_eq : ∑ i : Fin K₁.n, ((if i = u then z u else 0) + (1 - z u) * z₀ i) =
          ∑ i : Fin K₁.n, z i :=
        Finset.sum_congr rfl (fun i _ => hRecon i)
      rw [Finset.sum_add_distrib, Fintype.sum_ite_eq' u (fun _ => z u),
          ← Finset.mul_sum, hz_sum] at hsum_eq
      have hmul_eq : (1 - z u) * (∑ i : Fin K₁.n, z₀ i) = (1 - z u) * 1 := by linarith
      exact mul_left_cancel₀ hc_ne hmul_eq
    have hz₀_carr : z₀ ∈ simplexCarrier K₁.n (tetFinset t₁ \ {u}) := by
      refine ⟨?_, hz₀_sum, ?_⟩
      · intro i
        dsimp only [z₀]
        split_ifs with hi
        · exact le_rfl
        · exact div_nonneg (hz_nonneg i) (le_of_lt h1_sub_pos)
      · intro i hi
        dsimp only [z₀]
        split_ifs with hiu
        · rfl
        · have hi_not_t1 : i ∉ tetFinset t₁ := fun ht =>
            hi (Finset.mem_sdiff.mpr ⟨ht, Finset.notMem_singleton.mpr hiu⟩)
          rw [hz_out i hi_not_t1, zero_div]
    have hStarScale : K₁.starGeom u z - P u = (1 - z u) • (K₁.starGeom u z₀ - P u) := by
      rw [hStarSub z hz_sum, hStarSub z₀ hz₀_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases hiu : i = u
      · subst hiu
        simp only [sub_self, smul_zero]
      · have hzi : z i = (1 - z u) * z₀ i := by
          have hr := hRecon i
          simp only [hiu, ↓reduceIte, zero_add] at hr
          exact hr.symm
        rw [hzi, mul_smul]
    exact ⟨hzu_eq_zw, h1_sub_pos, hz_le_zu, hRecon, hz₀_carr, hStarScale⟩

  have hOrderConformity : ∀ {w₁ w₂ : Fin K₁.n} {B₁ B₂ C₁ C₂ : Finset (Fin K₁.n)}
      {T₁ T₂ : (Fin K₁.n → ℝ) × (Fin K₁.n → ℝ) × (Fin K₁.n → ℝ)},
      w₁ ≠ u → ({u, w₁} : Finset (Fin K₁.n)) ⊂ B₁ → B₁ ⊂ C₁ → C₁.card = 4 →
      zhFlagTriVerts T₁ =
        ({simpBarycenter K₁.n {u, w₁}, simpBarycenter K₁.n B₁,
          simpBarycenter K₁.n C₁} : Set (Fin K₁.n → ℝ)) →
      w₂ ≠ u → ({u, w₂} : Finset (Fin K₁.n)) ⊂ B₂ → B₂ ⊂ C₂ → C₂.card = 4 →
      zhFlagTriVerts T₂ =
        ({simpBarycenter K₁.n {u, w₂}, simpBarycenter K₁.n B₂,
          simpBarycenter K₁.n C₂} : Set (Fin K₁.n → ℝ)) →
      zhFlagTriHull T₁ ∩ zhFlagTriHull T₂ = convexHull ℝ (zhFlagTriVerts T₁ ∩ zhFlagTriVerts T₂) ∧
      (zhFlagTriVerts T₁ = zhFlagTriVerts T₂ → w₁ = w₂ ∧ B₁ = B₂ ∧ C₁ = C₂) := by
    intro w₁ w₂ B₁ B₂ C₁ C₂ T₁ T₂ hw₁ hAB₁ hBC₁ hC₁_card hV₁ hw₂ hAB₂ hBC₂ hC₂_card hV₂
    set A₁ : Finset (Fin K₁.n) := {u, w₁}
    set A₂ : Finset (Fin K₁.n) := {u, w₂}
    have hA₁_card : A₁.card = 2 := by
      dsimp only [A₁]
      rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hw₁.symm), Finset.card_singleton]
    have hA₂_card : A₂.card = 2 := by
      dsimp only [A₂]
      rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hw₂.symm), Finset.card_singleton]
    have hB₁_card : B₁.card = 3 := by
      have h1 : 2 < B₁.card := by rw [← hA₁_card]; exact Finset.card_lt_card hAB₁
      have h2 : B₁.card < 4 := by rw [← hC₁_card]; exact Finset.card_lt_card hBC₁
      omega
    have hB₂_card : B₂.card = 3 := by
      have h1 : 2 < B₂.card := by rw [← hA₂_card]; exact Finset.card_lt_card hAB₂
      have h2 : B₂.card < 4 := by rw [← hC₂_card]; exact Finset.card_lt_card hBC₂
      omega
    have hA₁_ne : A₁.Nonempty := Finset.card_pos.mp (by omega)
    have hB₁_ne : B₁.Nonempty := Finset.card_pos.mp (by omega)
    have hC₁_ne : C₁.Nonempty := Finset.card_pos.mp (by omega)
    have hA₂_ne : A₂.Nonempty := Finset.card_pos.mp (by omega)
    have hB₂_ne : B₂.Nonempty := Finset.card_pos.mp (by omega)
    have hC₂_ne : C₂.Nonempty := Finset.card_pos.mp (by omega)

    have hFlagEval : ∀ (A B C : Finset (Fin K₁.n)) (a₁ a₂ a₃ : ℝ),
        A.card = 2 → B.card = 3 → C.card = 4 → A ⊆ B → B ⊆ C →
        0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ →
        let q := a₁ • simpBarycenter K₁.n A + a₂ • simpBarycenter K₁.n B +
          a₃ • simpBarycenter K₁.n C
        (∀ i ∈ C, a₃ / 4 ≤ q i) ∧
        (∀ i ∈ B, a₂ / 3 + a₃ / 4 ≤ q i) ∧
        (∀ i ∈ C \ B, q i = a₃ / 4) ∧
        (∀ i ∈ B \ A, q i = a₂ / 3 + a₃ / 4) ∧
        (0 < a₃ → Finset.univ.filter (fun i => 0 < q i) = C) ∧
        (a₃ = 0 → Finset.univ.filter (fun i => 0 < q i) ⊆ B) ∧
        (0 < a₂ → Finset.univ.filter (fun i => a₃ / 4 < q i) = B) ∧
        (a₂ = 0 → Finset.univ.filter (fun i => a₃ / 4 < q i) ⊆ A) ∧
        (0 < a₁ → Finset.univ.filter (fun i => a₂ / 3 + a₃ / 4 < q i) = A) := by
      intro A B C a₁ a₂ a₃ hAc hBc hCc hAB hBC ha₁ ha₂ ha₃ q
      have hq_val : ∀ i : Fin K₁.n,
          q i = a₁ * (if i ∈ A then (1 : ℝ) / 2 else 0) +
                a₂ * (if i ∈ B then (1 : ℝ) / 3 else 0) +
                a₃ * (if i ∈ C then (1 : ℝ) / 4 else 0) := by
        intro i
        dsimp only [q]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
          hAc, hBc, hCc, Nat.cast_ofNat]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hiC
        rw [hq_val i]
        have h1 : 0 ≤ (if i ∈ A then (1 : ℝ) / 2 else 0) := by split_ifs <;> norm_num
        have h2 : 0 ≤ (if i ∈ B then (1 : ℝ) / 3 else 0) := by split_ifs <;> norm_num
        simp only [hiC, ↓reduceIte]
        nlinarith
      · intro i hiB
        have hiC : i ∈ C := hBC hiB
        rw [hq_val i]
        have h1 : 0 ≤ (if i ∈ A then (1 : ℝ) / 2 else 0) := by split_ifs <;> norm_num
        simp only [hiB, hiC, ↓reduceIte]
        nlinarith
      · intro i hiCB
        have hiC : i ∈ C := (Finset.mem_sdiff.mp hiCB).1
        have hiB : i ∉ B := (Finset.mem_sdiff.mp hiCB).2
        have hiA : i ∉ A := fun h => hiB (hAB h)
        rw [hq_val i]
        simp only [hiA, hiB, hiC, ↓reduceIte]
        ring
      · intro i hiBA
        have hiB : i ∈ B := (Finset.mem_sdiff.mp hiBA).1
        have hiA : i ∉ A := (Finset.mem_sdiff.mp hiBA).2
        have hiC : i ∈ C := hBC hiB
        rw [hq_val i]
        simp only [hiA, hiB, hiC, ↓reduceIte]
        ring
      · intro ha₃_pos
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hq_val i]
        by_cases hiC : i ∈ C
        · simp only [hiC, iff_true, ↓reduceIte]
          have h1 : 0 ≤ (if i ∈ A then (1 : ℝ) / 2 else 0) := by split_ifs <;> norm_num
          have h2 : 0 ≤ (if i ∈ B then (1 : ℝ) / 3 else 0) := by split_ifs <;> norm_num
          nlinarith
        · have hiB : i ∉ B := fun h => hiC (hBC h)
          have hiA : i ∉ A := fun h => hiB (hAB h)
          simp [hiA, hiB, hiC]
      · intro ha₃_zero i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_contra hiB
        have hiA : i ∉ A := fun h => hiB (hAB h)
        rw [hq_val i, ha₃_zero] at hi
        simp only [hiA, hiB, ↓reduceIte, mul_zero, zero_mul, add_zero] at hi
        exact lt_irrefl 0 hi
      · intro ha₂_pos
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hq_val i]
        by_cases hiB : i ∈ B
        · have hiC : i ∈ C := hBC hiB
          simp only [hiB, hiC, iff_true, ↓reduceIte]
          have h1 : 0 ≤ (if i ∈ A then (1 : ℝ) / 2 else 0) := by split_ifs <;> norm_num
          nlinarith
        · have hiA : i ∉ A := fun h => hiB (hAB h)
          simp only [hiB, iff_false, not_lt, hiA, ↓reduceIte, mul_zero, zero_add]
          have h3 : (if i ∈ C then (1 : ℝ) / 4 else 0) ≤ 1 / 4 := by split_ifs <;> norm_num
          nlinarith
      · intro ha₂_zero i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_contra hiA
        rw [hq_val i, ha₂_zero] at hi
        simp only [hiA, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add] at hi
        have h3 : (if i ∈ C then (1 : ℝ) / 4 else 0) ≤ 1 / 4 := by split_ifs <;> norm_num
        nlinarith
      · intro ha₁_pos
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hq_val i]
        by_cases hiA : i ∈ A
        · have hiB : i ∈ B := hAB hiA
          have hiC : i ∈ C := hBC hiB
          simp only [hiA, hiB, hiC, iff_true, ↓reduceIte]
          linarith
        · simp only [hiA, iff_false, not_lt, ↓reduceIte, mul_zero, zero_add]
          have h2 : (if i ∈ B then (1 : ℝ) / 3 else 0) ≤ 1 / 3 := by split_ifs <;> norm_num
          have h3 : (if i ∈ C then (1 : ℝ) / 4 else 0) ≤ 1 / 4 := by split_ifs <;> norm_num
          nlinarith

    refine ⟨?_, ?_⟩
    · apply Set.Subset.antisymm
      · rintro z ⟨hz₁, hz₂⟩
        have hz₁' : z ∈ convexHull ℝ
            ({simpBarycenter K₁.n A₁, simpBarycenter K₁.n B₁,
              simpBarycenter K₁.n C₁} : Set (Fin K₁.n → ℝ)) := by
          unfold zhFlagTriHull at hz₁; rwa [hV₁] at hz₁
        have hz₂' : z ∈ convexHull ℝ
            ({simpBarycenter K₁.n A₂, simpBarycenter K₁.n B₂,
              simpBarycenter K₁.n C₂} : Set (Fin K₁.n → ℝ)) := by
          unfold zhFlagTriHull at hz₂; rwa [hV₂] at hz₂
        obtain ⟨l₁, l₂, l₃, hl₁, hl₂, hl₃, hsum_l, hz_l⟩ := hTriHullDecomp hz₁'
        obtain ⟨m₁, m₂, m₃, hm₁, hm₂, hm₃, hsum_m, hz_m⟩ := hTriHullDecomp hz₂'
        obtain ⟨hLoC₁, hLoB₁, hEqCB₁, hEqBA₁, hS0_eq₁, hS0_sub₁, hS1_eq₁, hS1_sub₁, hS2_eq₁⟩ :=
          hFlagEval A₁ B₁ C₁ l₁ l₂ l₃ hA₁_card hB₁_card hC₁_card hAB₁.1 hBC₁.1 hl₁ hl₂ hl₃
        obtain ⟨hLoC₂, hLoB₂, hEqCB₂, hEqBA₂, hS0_eq₂, hS0_sub₂, hS1_eq₂, hS1_sub₂, hS2_eq₂⟩ :=
          hFlagEval A₂ B₂ C₂ m₁ m₂ m₃ hA₂_card hB₂_card hC₂_card hAB₂.1 hBC₂.1 hm₁ hm₂ hm₃
        rw [← hz_l] at hLoC₁ hLoB₁ hEqCB₁ hEqBA₁ hS0_eq₁ hS0_sub₁ hS1_eq₁ hS1_sub₁ hS2_eq₁
        rw [← hz_m] at hLoC₂ hLoB₂ hEqCB₂ hEqBA₂ hS0_eq₂ hS0_sub₂ hS1_eq₂ hS1_sub₂ hS2_eq₂
        have hCB₁_ne : (C₁ \ B₁).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_sdiff_of_subset hBC₁.1]; omega)
        have hCB₂_ne : (C₂ \ B₂).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_sdiff_of_subset hBC₂.1]; omega)
        have hBA₁_ne : (B₁ \ A₁).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_sdiff_of_subset hAB₁.1]; omega)
        have hBA₂_ne : (B₂ \ A₂).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_sdiff_of_subset hAB₂.1]; omega)
        obtain ⟨y₁, hy₁⟩ := hCB₁_ne
        obtain ⟨y₂, hy₂⟩ := hCB₂_ne
        obtain ⟨x₁, hx₁⟩ := hBA₁_ne
        obtain ⟨x₂, hx₂⟩ := hBA₂_ne
        have hl3_iff_m3 : 0 < l₃ ↔ 0 < m₃ := by
          constructor
          · intro hl₃_pos
            rcases eq_or_lt_of_le hm₃ with hm₃_0 | hm₃_pos
            · exfalso
              have hsub : C₁ ⊆ B₂ := by rw [← hS0_eq₁ hl₃_pos]; exact hS0_sub₂ hm₃_0.symm
              have hle := Finset.card_le_card hsub
              omega
            · exact hm₃_pos
          · intro hm₃_pos
            rcases eq_or_lt_of_le hl₃ with hl₃_0 | hl₃_pos
            · exfalso
              have hsub : C₂ ⊆ B₁ := by rw [← hS0_eq₂ hm₃_pos]; exact hS0_sub₁ hl₃_0.symm
              have hle := Finset.card_le_card hsub
              omega
            · exact hl₃_pos
        have hC_and_l3 : (0 < l₃ → C₁ = C₂) ∧ l₃ = m₃ := by
          rcases eq_or_lt_of_le hl₃ with hl₃_0 | hl₃_pos
          · have hm₃_0 : m₃ = 0 := by
              rcases eq_or_lt_of_le hm₃ with hm0 | hmp
              · exact hm0.symm
              · exact absurd (hl3_iff_m3.mpr hmp) (by linarith)
            exact ⟨fun h => absurd h (by linarith), by linarith⟩
          · have hm₃_pos : 0 < m₃ := hl3_iff_m3.mp hl₃_pos
            have hC_eq : C₁ = C₂ := (hS0_eq₁ hl₃_pos).symm.trans (hS0_eq₂ hm₃_pos)
            have hy₁_C₂ : y₁ ∈ C₂ := hC_eq ▸ (Finset.mem_sdiff.mp hy₁).1
            have hy₂_C₁ : y₂ ∈ C₁ := hC_eq.symm ▸ (Finset.mem_sdiff.mp hy₂).1
            have h1 := hLoC₂ y₁ hy₁_C₂
            have h2 := hEqCB₁ y₁ hy₁
            have h3 := hLoC₁ y₂ hy₂_C₁
            have h4 := hEqCB₂ y₂ hy₂
            exact ⟨fun _ => hC_eq, by linarith⟩
        have hl₃_eq_m₃ : l₃ = m₃ := hC_and_l3.2
        rw [← hl₃_eq_m₃] at hLoB₂ hEqBA₂ hS1_eq₂ hS1_sub₂ hS2_eq₂
        have hl2_iff_m2 : 0 < l₂ ↔ 0 < m₂ := by
          constructor
          · intro hl₂_pos
            rcases eq_or_lt_of_le hm₂ with hm₂_0 | hm₂_pos
            · exfalso
              have hsub : B₁ ⊆ A₂ := by rw [← hS1_eq₁ hl₂_pos]; exact hS1_sub₂ hm₂_0.symm
              have hle := Finset.card_le_card hsub
              omega
            · exact hm₂_pos
          · intro hm₂_pos
            rcases eq_or_lt_of_le hl₂ with hl₂_0 | hl₂_pos
            · exfalso
              have hsub : B₂ ⊆ A₁ := by rw [← hS1_eq₂ hm₂_pos]; exact hS1_sub₁ hl₂_0.symm
              have hle := Finset.card_le_card hsub
              omega
            · exact hl₂_pos
        have hB_and_l2 : (0 < l₂ → B₁ = B₂) ∧ l₂ = m₂ := by
          rcases eq_or_lt_of_le hl₂ with hl₂_0 | hl₂_pos
          · have hm₂_0 : m₂ = 0 := by
              rcases eq_or_lt_of_le hm₂ with hm0 | hmp
              · exact hm0.symm
              · exact absurd (hl2_iff_m2.mpr hmp) (by linarith)
            exact ⟨fun h => absurd h (by linarith), by linarith⟩
          · have hm₂_pos : 0 < m₂ := hl2_iff_m2.mp hl₂_pos
            have hB_eq : B₁ = B₂ := (hS1_eq₁ hl₂_pos).symm.trans (hS1_eq₂ hm₂_pos)
            have hx₁_B₂ : x₁ ∈ B₂ := hB_eq ▸ (Finset.mem_sdiff.mp hx₁).1
            have hx₂_B₁ : x₂ ∈ B₁ := hB_eq.symm ▸ (Finset.mem_sdiff.mp hx₂).1
            have h1 := hLoB₂ x₁ hx₁_B₂
            have h2 := hEqBA₁ x₁ hx₁
            have h3 := hLoB₁ x₂ hx₂_B₁
            have h4 := hEqBA₂ x₂ hx₂
            exact ⟨fun _ => hB_eq, by linarith⟩
        have hl₂_eq_m₂ : l₂ = m₂ := hB_and_l2.2
        have hl₁_eq_m₁ : l₁ = m₁ := by linarith
        rw [← hl₂_eq_m₂] at hS2_eq₂
        have hA_if_l1 : 0 < l₁ → A₁ = A₂ := by
          intro hl₁_pos
          have hm₁_pos : 0 < m₁ := by linarith
          exact (hS2_eq₁ hl₁_pos).symm.trans (hS2_eq₂ hm₁_pos)
        let V_cap : Set (Fin K₁.n → ℝ) := zhFlagTriVerts T₁ ∩ zhFlagTriVerts T₂
        have hb₁_mem : 0 < l₁ → simpBarycenter K₁.n A₁ ∈ V_cap := by
          intro hp
          refine ⟨by rw [hV₁]; simp [A₁], ?_⟩
          rw [hV₂, hA_if_l1 hp]; simp
        have hb₂_mem : 0 < l₂ → simpBarycenter K₁.n B₁ ∈ V_cap := by
          intro hp
          refine ⟨by rw [hV₁]; simp, ?_⟩
          rw [hV₂, hB_and_l2.1 hp]; simp
        have hb₃_mem : 0 < l₃ → simpBarycenter K₁.n C₁ ∈ V_cap := by
          intro hp
          refine ⟨by rw [hV₁]; simp, ?_⟩
          rw [hV₂, hC_and_l3.1 hp]; simp
        have hVcap_ne : V_cap.Nonempty := by
          rcases lt_or_eq_of_le hl₁ with hp₁ | h0₁
          · exact ⟨_, hb₁_mem hp₁⟩
          · rcases lt_or_eq_of_le hl₂ with hp₂ | h0₂
            · exact ⟨_, hb₂_mem hp₂⟩
            · have hp₃ : 0 < l₃ := by linarith
              exact ⟨_, hb₃_mem hp₃⟩
        obtain ⟨v₀, hv₀⟩ := hVcap_ne
        classical
        let p₁ : Fin K₁.n → ℝ := if 0 < l₁ then simpBarycenter K₁.n A₁ else v₀
        let p₂ : Fin K₁.n → ℝ := if 0 < l₂ then simpBarycenter K₁.n B₁ else v₀
        let p₃ : Fin K₁.n → ℝ := if 0 < l₃ then simpBarycenter K₁.n C₁ else v₀
        have hp₁_hull : p₁ ∈ convexHull ℝ V_cap := by
          apply subset_convexHull ℝ V_cap
          dsimp only [p₁]; split_ifs with h; exact hb₁_mem h; exact hv₀
        have hp₂_hull : p₂ ∈ convexHull ℝ V_cap := by
          apply subset_convexHull ℝ V_cap
          dsimp only [p₂]; split_ifs with h; exact hb₂_mem h; exact hv₀
        have hp₃_hull : p₃ ∈ convexHull ℝ V_cap := by
          apply subset_convexHull ℝ V_cap
          dsimp only [p₃]; split_ifs with h; exact hb₃_mem h; exact hv₀
        have hz_p : z = l₁ • p₁ + l₂ • p₂ + l₃ • p₃ := by
          rw [hz_l]
          have e1 : l₁ • simpBarycenter K₁.n A₁ = l₁ • p₁ := by
            dsimp only [p₁]; split_ifs with h
            · rfl
            · have h0 : l₁ = 0 := le_antisymm (not_lt.mp h) hl₁
              rw [h0, zero_smul, zero_smul]
          have e2 : l₂ • simpBarycenter K₁.n B₁ = l₂ • p₂ := by
            dsimp only [p₂]; split_ifs with h
            · rfl
            · have h0 : l₂ = 0 := le_antisymm (not_lt.mp h) hl₂
              rw [h0, zero_smul, zero_smul]
          have e3 : l₃ • simpBarycenter K₁.n C₁ = l₃ • p₃ := by
            dsimp only [p₃]; split_ifs with h
            · rfl
            · have h0 : l₃ = 0 := le_antisymm (not_lt.mp h) hl₃
              rw [h0, zero_smul, zero_smul]
          rw [e1, e2, e3]
        rw [hz_p]
        exact hConvComb3 (convex_convexHull ℝ V_cap) hp₁_hull hp₂_hull hp₃_hull hl₁ hl₂ hl₃ hsum_l
      · exact Set.subset_inter
          (convexHull_mono Set.inter_subset_left)
          (convexHull_mono Set.inter_subset_right)
    · intro hEqV
      rw [hV₁, hV₂] at hEqV
      have hA_in : simpBarycenter K₁.n A₁ ∈
          ({simpBarycenter K₁.n A₂, simpBarycenter K₁.n B₂,
            simpBarycenter K₁.n C₂} : Set (Fin K₁.n → ℝ)) := by
        rw [← hEqV]; simp [A₁]
      have hB_in : simpBarycenter K₁.n B₁ ∈
          ({simpBarycenter K₁.n A₂, simpBarycenter K₁.n B₂,
            simpBarycenter K₁.n C₂} : Set (Fin K₁.n → ℝ)) := by
        rw [← hEqV]; simp
      have hC_in : simpBarycenter K₁.n C₁ ∈
          ({simpBarycenter K₁.n A₂, simpBarycenter K₁.n B₂,
            simpBarycenter K₁.n C₂} : Set (Fin K₁.n → ℝ)) := by
        rw [← hEqV]; simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA_in hB_in hC_in
      have hA_eq : A₁ = A₂ := by
        rcases hA_in with h | h | h
        · exact hBaryInj hA₁_ne hA₂_ne h
        · exfalso; have he := congrArg Finset.card (hBaryInj hA₁_ne hB₂_ne h); omega
        · exfalso; have he := congrArg Finset.card (hBaryInj hA₁_ne hC₂_ne h); omega
      have hB_eq : B₁ = B₂ := by
        rcases hB_in with h | h | h
        · exfalso; have he := congrArg Finset.card (hBaryInj hB₁_ne hA₂_ne h); omega
        · exact hBaryInj hB₁_ne hB₂_ne h
        · exfalso; have he := congrArg Finset.card (hBaryInj hB₁_ne hC₂_ne h); omega
      have hC_eq : C₁ = C₂ := by
        rcases hC_in with h | h | h
        · exfalso; have he := congrArg Finset.card (hBaryInj hC₁_ne hA₂_ne h); omega
        · exfalso; have he := congrArg Finset.card (hBaryInj hC₁_ne hB₂_ne h); omega
        · exact hBaryInj hC₁_ne hC₂_ne h
      have hw_eq : w₁ = w₂ := by
        have hw₁_mem : w₁ ∈ A₂ := by rw [← hA_eq]; dsimp [A₁]; simp
        dsimp only [A₂] at hw₁_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁_mem
        rcases hw₁_mem with h | h
        · exact absurd h hw₁
        · exact h
      exact ⟨hw_eq, hB_eq, hC_eq⟩

  let mkItem : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Fin K₁.n → Fin K₁.n → ZHResFlagItem K₁ :=
    fun t₁ w x =>
      let s₂ : Finset (Fin K₁.n) := {u, w, x}
      let b₁ := simpBarycenter K₁.n {u, w}
      let b₂ := simpBarycenter K₁.n s₂
      let b₃ := simpBarycenter K₁.n (tetFinset t₁)
      (w, s₂, t₁, zhrc_orientFlagTri K₁ u b₁ b₂ b₃)
  let lx : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Fin K₁.n → List (Fin K₁.n) :=
    fun t₁ w => (List.finRange K₁.n).filter (fun x => decide (x ∈ tetFinset t₁ ∧ x ≠ u ∧ x ≠ w))
  let lw : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → List (Fin K₁.n) :=
    fun t₁ => (List.finRange K₁.n).filter (fun w => decide (w ∈ tetFinset t₁ ∧ w ≠ u ∧ w ∉ DVerts))

  have hItemsEq : items = lkB.flatMap (fun t₁ => (lw t₁).flatMap (fun w => (lx t₁ w).map (mkItem t₁ w))) := by
    dsimp only [items, zhrc_buildResFlags]
    simp only [hu, ↓reduceIte]
    rfl

  have hMemLkB : ∀ t₁, t₁ ∈ lkB ↔ t₁ ∈ K₁.tets ∧ u ∈ tetFinset t₁ ∧ sideOfTet t₁ = b := by
    intro t₁
    simp only [lkB, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]

  have hMemItem : ∀ r : ZHResFlagItem K₁,
      r ∈ items ↔
        ∃ t₁ ∈ lkB, ∃ w : Fin K₁.n, (w ∈ tetFinset t₁ ∧ w ≠ u ∧ w ∉ DVerts) ∧
          ∃ x : Fin K₁.n, (x ∈ tetFinset t₁ ∧ x ≠ u ∧ x ≠ w) ∧ r = mkItem t₁ w x := by
    intro r
    rw [hItemsEq]
    simp only [List.mem_flatMap, List.mem_map, lw, lx, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨t₁, ht₁, w, hw, x, hx, rfl⟩
      exact ⟨t₁, ht₁, w, hw, x, hx, rfl⟩
    · rintro ⟨t₁, ht₁, w, hw, x, hx, rfl⟩
      exact ⟨t₁, ht₁, w, hw, x, hx, rfl⟩

  have hItemsNeNil : items ≠ [] := by
    obtain ⟨t₁, ht₁_lk⟩ := List.exists_mem_of_ne_nil lkB hlkB_ne
    obtain ⟨ht₁_tets, hu_t1, _⟩ := (hMemLkB t₁).mp ht₁_lk
    obtain ⟨w, hw_t1, hw_notD⟩ := Finset.not_subset.mp (hNotSubD t₁ ht₁_tets)
    have hwu : w ≠ u := fun h => hw_notD (h ▸ hu)
    have huw_sub : ({u, w} : Finset (Fin K₁.n)) ⊆ tetFinset t₁ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl; exact hu_t1; exact hw_t1
    have huw_card : ({u, w} : Finset (Fin K₁.n)).card = 2 := by
      rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hwu.symm), Finset.card_singleton]
    have hsdiff_pos : 0 < (tetFinset t₁ \ {u, w}).card := by
      rw [Finset.card_sdiff_of_subset huw_sub, hCard4 t₁ ht₁_tets, huw_card]
      omega
    obtain ⟨x, hx_sdiff⟩ := Finset.card_pos.mp hsdiff_pos
    have hx_t1 : x ∈ tetFinset t₁ := (Finset.mem_sdiff.mp hx_sdiff).1
    have hx_not_uw : x ∉ ({u, w} : Finset (Fin K₁.n)) := (Finset.mem_sdiff.mp hx_sdiff).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx_not_uw
    have hmem : mkItem t₁ w x ∈ items :=
      (hMemItem _).mpr ⟨t₁, ht₁_lk, w, ⟨hw_t1, hwu, hw_notD⟩, x, ⟨hx_t1, hx_not_uw.1, hx_not_uw.2⟩, rfl⟩
    intro hNil
    rw [hNil] at hmem
    exact List.not_mem_nil hmem

  have hTetsNodup : K₁.tets.Nodup := List.Nodup.of_map tetFinset hNodupMap

  have hItemsNodup : items.Nodup := by
    rw [hItemsEq, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro t₁ _
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro w _
        have hlx_nodup : (lx t₁ w).Nodup := (List.nodup_finRange K₁.n).filter _
        rw [List.nodup_map_iff_inj_on hlx_nodup]
        intro x₁ hx₁ x₂ _ hEq
        have hx₁_mem : x₁ ∈ tetFinset t₁ ∧ x₁ ≠ u ∧ x₁ ≠ w := by
          simpa only [lx, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] using hx₁
        have hs2_eq : ({u, w, x₁} : Finset (Fin K₁.n)) = {u, w, x₂} :=
          congrArg (fun r => r.2.1) hEq
        have hx₁_in : x₁ ∈ ({u, w, x₂} : Finset (Fin K₁.n)) := by
          rw [← hs2_eq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁_in
        rcases hx₁_in with h | h | h
        · exact absurd h hx₁_mem.2.1
        · exact absurd h hx₁_mem.2.2
        · exact h
      · refine ((List.nodup_finRange K₁.n).filter _).pairwise_of_forall_ne ?_
        intro w₁ _ w₂ _ hw_ne r hr₁ hr₂
        rcases List.mem_map.mp hr₁ with ⟨x₁, _, heq₁⟩
        rcases List.mem_map.mp hr₂ with ⟨x₂, _, heq₂⟩
        have hw1_r : r.1 = w₁ := by rw [← heq₁]
        have hw2_r : r.1 = w₂ := by rw [← heq₂]
        exact hw_ne (hw1_r.symm.trans hw2_r)
    · refine (hTetsNodup.filter _).pairwise_of_forall_ne ?_
      intro t₁ _ t₂ _ ht_ne r hr₁ hr₂
      rcases List.mem_flatMap.mp hr₁ with ⟨w₁, _, hr₁'⟩
      rcases List.mem_map.mp hr₁' with ⟨x₁, _, heq₁⟩
      rcases List.mem_flatMap.mp hr₂ with ⟨w₂, _, hr₂'⟩
      rcases List.mem_map.mp hr₂' with ⟨x₂, _, heq₂⟩
      have ht1_r : r.2.2.1 = t₁ := by rw [← heq₁]
      have ht2_r : r.2.2.1 = t₂ := by rw [← heq₂]
      exact ht_ne (ht1_r.symm.trans ht2_r)

  have hPerItem : ∀ r ∈ items,
      let w := r.1; let s₂ := r.2.1; let t₁ := r.2.2.1; let fTri := r.2.2.2
      w ∉ DVerts ∧ w ≠ u ∧ t₁ ∈ K₁.tets ∧ t₁ ∈ lkB ∧ sideOfTet t₁ = b ∧
      ({u, w} : Finset (Fin K₁.n)) ⊂ s₂ ∧ s₂ ⊂ tetFinset t₁ ∧
      zhFlagTriVerts fTri =
        ({simpBarycenter K₁.n {u, w}, simpBarycenter K₁.n s₂,
          simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)) ∧
      0 < det3Vec (K₁.starGeom u fTri.1 - P u)
                  (K₁.starGeom u fTri.2.1 - P u)
                  (K₁.starGeom u fTri.2.2 - P u) ∧
      (∀ z ∈ zhFlagTriHull fTri,
        z u = z w ∧
        0 < cubeNorm3 (K₁.starGeom u z - P u) ∧
        cubeSphereProj ρ (K₁.starGeom u z - P u) ∈ S_dom) := by
    intro r hr
    obtain ⟨t₁, ht₁_lk, w, ⟨hw_t1, hwu, hw_notD⟩, x, ⟨hx_t1, hxu, hxw⟩, rfl⟩ :=
      (hMemItem r).mp hr
    obtain ⟨ht₁_tets, hu_t1, hside_t1⟩ := (hMemLkB t₁).mp ht₁_lk
    obtain ⟨huw_s2, hs2_t1, hVerts, hDet⟩ :=
      hOrientFlag t₁ w x ht₁_tets hu_t1 hw_t1 hx_t1 hwu hxu hxw
    dsimp only [mkItem]
    refine ⟨hw_notD, hwu, ht₁_tets, ht₁_lk, hside_t1, huw_s2, hs2_t1, hVerts, hDet, ?_⟩
    intro z hz
    obtain ⟨hzu_zw, hc_pos, _, _, hz₀_carr, hStarScale⟩ :=
      hLinkRescale hwu huw_s2 hs2_t1 (hCard4 t₁ ht₁_tets) hVerts hz
    obtain ⟨hNorm₀_pos, hProj₀_not_patch⟩ := hlkB_punc t₁ ht₁_lk _ hz₀_carr
    have hNorm_pos : 0 < cubeNorm3 (K₁.starGeom u z - P u) := by
      rw [hStarScale, hCubeNormScale hc_pos]
      exact mul_pos hc_pos hNorm₀_pos
    have hProj_Sdom : cubeSphereProj ρ (K₁.starGeom u z - P u) ∈ S_dom := by
      rw [hStarScale, hCubeProjScale hc_pos]
      exact ⟨hCubeProjBdry _ hNorm₀_pos, hProj₀_not_patch⟩
    exact ⟨hzu_zw, hNorm_pos, hProj_Sdom⟩

  refine ⟨hρ_pos, hσ₀_cases, hqc_bdry, hqc_i₀, hη_pos, hqc_clear, hItemsNeNil, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨h1, h2, h3, _, h4, h5, h6, h7, h8, h9⟩ := hPerItem r hr
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · intro z₁ hz₁ z₂ hz₂ hProjEq
    obtain ⟨r₁, hr₁, hz₁_hull⟩ := Set.mem_iUnion₂.mp hz₁
    obtain ⟨r₂, hr₂, hz₂_hull⟩ := Set.mem_iUnion₂.mp hz₂
    obtain ⟨_, hw₁_u, ht₁_tets, ht₁_lk, _, huw₁_s2, hs2₁_t1, hVerts₁, _, _⟩ := hPerItem r₁ hr₁
    obtain ⟨_, hw₂_u, ht₂_tets, ht₂_lk, _, huw₂_s2, hs2₂_t1, hVerts₂, _, _⟩ := hPerItem r₂ hr₂
    let z₀₁ : Fin K₁.n → ℝ := fun i => if i = u then 0 else z₁ i / (1 - z₁ u)
    let z₀₂ : Fin K₁.n → ℝ := fun i => if i = u then 0 else z₂ i / (1 - z₂ u)
    obtain ⟨hz₁_uw, hc₁_pos, hz₁_le, hRecon₁, hz₀₁_carr, hScale₁⟩ :=
      hLinkRescale hw₁_u huw₁_s2 hs2₁_t1 (hCard4 r₁.2.2.1 ht₁_tets) hVerts₁ hz₁_hull
    obtain ⟨hz₂_uw, hc₂_pos, hz₂_le, hRecon₂, hz₀₂_carr, hScale₂⟩ :=
      hLinkRescale hw₂_u huw₂_s2 hs2₂_t1 (hCard4 r₂.2.2.1 ht₂_tets) hVerts₂ hz₂_hull
    let v₀₁ : R3 := K₁.starGeom u z₀₁ - P u
    let v₀₂ : R3 := K₁.starGeom u z₀₂ - P u
    have hn₁_pos : 0 < cubeNorm3 v₀₁ := (hlkB_punc r₁.2.2.1 ht₁_lk z₀₁ hz₀₁_carr).1
    have hn₂_pos : 0 < cubeNorm3 v₀₂ := (hlkB_punc r₂.2.2.1 ht₂_lk z₀₂ hz₀₂_carr).1
    dsimp only at hProjEq
    change cubeSphereProj ρ (K₁.starGeom u z₁ - P u) =
      cubeSphereProj ρ (K₁.starGeom u z₂ - P u) at hProjEq
    rw [hScale₁, hScale₂, hCubeProjScale hc₁_pos, hCubeProjScale hc₂_pos] at hProjEq
    change (ρ / cubeNorm3 v₀₁) • v₀₁ = (ρ / cubeNorm3 v₀₂) • v₀₂ at hProjEq
    let c_min : ℝ := min (cubeNorm3 v₀₁) (cubeNorm3 v₀₂) / 2
    have hc_min_pos : 0 < c_min := div_pos (lt_min hn₁_pos hn₂_pos) two_pos
    let α₁ : ℝ := c_min / cubeNorm3 v₀₁
    let α₂ : ℝ := c_min / cubeNorm3 v₀₂
    have hα₁_pos : 0 < α₁ := div_pos hc_min_pos hn₁_pos
    have hα₂_pos : 0 < α₂ := div_pos hc_min_pos hn₂_pos
    have hα₁_lt1 : α₁ < 1 := (div_lt_one hn₁_pos).mpr (by
      dsimp only [c_min]; linarith [min_le_left (cubeNorm3 v₀₁) (cubeNorm3 v₀₂)])
    have hα₂_lt1 : α₂ < 1 := (div_lt_one hn₂_pos).mpr (by
      dsimp only [c_min]; linarith [min_le_right (cubeNorm3 v₀₁) (cubeNorm3 v₀₂)])
    have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
    have hα_vec_eq : α₁ • v₀₁ = α₂ • v₀₂ := by
      have h1 : α₁ = (c_min / ρ) * (ρ / cubeNorm3 v₀₁) := by
        dsimp only [α₁]; field_simp [hρ_ne]
      have h2 : α₂ = (c_min / ρ) * (ρ / cubeNorm3 v₀₂) := by
        dsimp only [α₂]; field_simp [hρ_ne]
      rw [h1, h2, mul_smul, mul_smul, hProjEq]
    let w_til₁ : Fin K₁.n → ℝ := (1 - α₁) • simpBarycenter K₁.n {u} + α₁ • z₀₁
    let w_til₂ : Fin K₁.n → ℝ := (1 - α₂) • simpBarycenter K₁.n {u} + α₂ • z₀₂
    have hConeStar : ∀ {t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n}
        {z₀ : Fin K₁.n → ℝ} {α : ℝ},
        t₁ ∈ K₁.tets → u ∈ tetFinset t₁ →
        z₀ ∈ simplexCarrier K₁.n (tetFinset t₁ \ {u}) →
        0 < α → α < 1 →
        let w_til := (1 - α) • simpBarycenter K₁.n {u} + α • z₀
        w_til ∈ K₁.closedStar u ∧
        K₁.starGeom u w_til = α • (K₁.starGeom u z₀ - P u) + P u := by
      intro t₁ z₀ α ht_tets hu_t hz₀_c hα_p hα_1
      dsimp only
      let w_til := (1 - α) • simpBarycenter K₁.n {u} + α • z₀
      have hw_sum : ∑ i : Fin K₁.n, w_til i = 1 := by
        dsimp only [w_til]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hBarySum {u} ⟨u, Finset.mem_singleton_self u⟩, hz₀_c.2.1]
        ring
      have hw_star : w_til ∈ K₁.closedStar u := by
        refine ⟨t₁, ht_tets, hu_t, ?_, hw_sum, ?_⟩
        · intro i
          dsimp only [w_til]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
            Finset.card_singleton, Nat.cast_one, div_one]
          have hbu : 0 ≤ (if i ∈ ({u} : Finset (Fin K₁.n)) then (1 : ℝ) else 0) := by
            split_ifs <;> norm_num
          have hz0_nn : 0 ≤ z₀ i := hz₀_c.1 i
          nlinarith
        · intro i hi
          have hiu : i ≠ u := fun h => hi (h ▸ hu_t)
          have hi_sdiff : i ∉ tetFinset t₁ \ {u} := fun h => hi (Finset.mem_sdiff.mp h).1
          dsimp only [w_til]
          simp [simpBarycenter, hiu, hz₀_c.2.2 i hi_sdiff]
      have hw_geom : K₁.starGeom u w_til - P u = α • (K₁.starGeom u z₀ - P u) := by
        rw [hStarSub w_til hw_sum, hStarSub z₀ hz₀_c.2.1, Finset.smul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        dsimp only [w_til]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul]
        have hzero : (1 - α) • (simpBarycenter K₁.n {u} i • (P i - P u)) = 0 := by
          unfold simpBarycenter
          by_cases hiu : i = u
          · subst hiu; simp only [sub_self, smul_zero]
          · simp only [Finset.mem_singleton, hiu, ↓reduceIte, zero_smul, smul_zero]
        rw [hzero, zero_add]
      exact ⟨hw_star, eq_add_of_sub_eq hw_geom⟩
    have hu_t1₁ : u ∈ tetFinset r₁.2.2.1 := (hMemLkB r₁.2.2.1).mp ht₁_lk |>.2.1
    have hu_t1₂ : u ∈ tetFinset r₂.2.2.1 := (hMemLkB r₂.2.2.1).mp ht₂_lk |>.2.1
    obtain ⟨hw₁_star, hw₁_geom⟩ := hConeStar ht₁_tets hu_t1₁ hz₀₁_carr hα₁_pos hα₁_lt1
    obtain ⟨hw₂_star, hw₂_geom⟩ := hConeStar ht₂_tets hu_t1₂ hz₀₂_carr hα₂_pos hα₂_lt1
    have hw_geom_eq : K₁.starGeom u w_til₁ = K₁.starGeom u w_til₂ := by
      rw [hw₁_geom, hw₂_geom, hα_vec_eq]
    have hw_til_eq : w_til₁ = w_til₂ := hStarInj hw₁_star hw₂_star hw_geom_eq
    have hα_eq : α₁ = α₂ := by
      have hu_eval := congrFun hw_til_eq u
      dsimp only [w_til₁, w_til₂, z₀₁, z₀₂] at hu_eval
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
        Finset.mem_singleton, ↓reduceIte, Finset.card_singleton, Nat.cast_one,
        div_one, mul_one, mul_zero, add_zero] at hu_eval
      linarith
    have hz₀_eq : z₀₁ = z₀₂ := by
      ext i
      by_cases hiu : i = u
      · subst hiu; simp [z₀₁, z₀₂]
      · have hi_eval := congrFun hw_til_eq i
        dsimp only [w_til₁, w_til₂] at hi_eval
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
          Finset.mem_singleton, hiu, ↓reduceIte, mul_zero, zero_add] at hi_eval
        rw [hα_eq] at hi_eval
        exact mul_left_cancel₀ (ne_of_gt hα₂_pos) hi_eval
    have hRatio_le1 : z₁ u / (1 - z₁ u) ≤ z₂ u / (1 - z₂ u) := by
      have hw1_eval : z₀₁ r₁.1 = z₀₂ r₁.1 := congrFun hz₀_eq r₁.1
      dsimp only [z₀₁, z₀₂] at hw1_eval
      simp only [hw₁_u, ↓reduceIte, ← hz₁_uw] at hw1_eval
      rw [hw1_eval]
      exact div_le_div_of_nonneg_right (hz₂_le r₁.1) (le_of_lt hc₂_pos)
    have hRatio_le2 : z₂ u / (1 - z₂ u) ≤ z₁ u / (1 - z₁ u) := by
      have hw2_eval : z₀₂ r₂.1 = z₀₁ r₂.1 := (congrFun hz₀_eq r₂.1).symm
      dsimp only [z₀₁, z₀₂] at hw2_eval
      simp only [hw₂_u, ↓reduceIte, ← hz₂_uw] at hw2_eval
      rw [hw2_eval]
      exact div_le_div_of_nonneg_right (hz₁_le r₂.1) (le_of_lt hc₁_pos)
    have hRatio_eq : z₁ u / (1 - z₁ u) = z₂ u / (1 - z₂ u) :=
      le_antisymm hRatio_le1 hRatio_le2
    have hzu_eq : z₁ u = z₂ u := by
      have hmul := (div_eq_div_iff (ne_of_gt hc₁_pos) (ne_of_gt hc₂_pos)).mp hRatio_eq
      linarith
    ext i
    calc z₁ i = (if i = u then z₁ u else 0) + (1 - z₁ u) * z₀₁ i := (hRecon₁ i).symm
      _ = (if i = u then z₂ u else 0) + (1 - z₂ u) * z₀₂ i := by rw [hzu_eq, hz₀_eq]
      _ = z₂ i := hRecon₂ i
  · intro i j
    dsimp only
    let r₁ := items[i.val]'i.isLt
    let r₂ := items[j.val]'j.isLt
    have hr₁_mem : r₁ ∈ items := List.getElem_mem _
    have hr₂_mem : r₂ ∈ items := List.getElem_mem _
    obtain ⟨_, hw₁_u, ht₁_tets, _, _, huw₁_s2, hs2₁_t1, hVerts₁, _, _⟩ := hPerItem r₁ hr₁_mem
    obtain ⟨_, hw₂_u, ht₂_tets, _, _, huw₂_s2, hs2₂_t1, hVerts₂, _, _⟩ := hPerItem r₂ hr₂_mem
    obtain ⟨hHullInter, hVertInj⟩ :=
      hOrderConformity hw₁_u huw₁_s2 hs2₁_t1 (hCard4 r₁.2.2.1 ht₁_tets) hVerts₁
                       hw₂_u huw₂_s2 hs2₂_t1 (hCard4 r₂.2.2.1 ht₂_tets) hVerts₂
    refine ⟨fun hij => by subst hij; rfl, hHullInter, ?_⟩
    intro hij hEqVerts
    obtain ⟨hw_eq, hs2_eq, htet_eq⟩ := hVertInj hEqVerts
    have ht_eq : r₁.2.2.1 = r₂.2.2.1 :=
      (List.nodup_map_iff_inj_on hTetsNodup).mp hNodupMap r₁.2.2.1 ht₁_tets r₂.2.2.1 ht₂_tets htet_eq
    have hr_fTri : ∀ r ∈ items,
        r.2.2.2 = zhrc_orientFlagTri K₁ u
          (simpBarycenter K₁.n {u, r.1})
          (simpBarycenter K₁.n r.2.1)
          (simpBarycenter K₁.n (tetFinset r.2.2.1)) := by
      intro r hr
      obtain ⟨t₁, _, w, _, x, _, rfl⟩ := (hMemItem r).mp hr
      rfl
    have hfTri_eq : r₁.2.2.2 = r₂.2.2.2 := by
      rw [hr_fTri r₁ hr₁_mem, hr_fTri r₂ hr₂_mem, hw_eq, hs2_eq, ht_eq]
    have hr_eq : r₁ = r₂ :=
      Prod.ext hw_eq (Prod.ext hs2_eq (Prod.ext ht_eq hfTri_eq))
    have hidx_eq : i.val = j.val :=
      (List.Nodup.getElem_inj_iff hItemsNodup).mp hr_eq
    exact hij (Fin.ext hidx_eq)


theorem zhrc_bdry_hemisphere_arc_walk_and_exhaustion : ∀ (N_base : ℕ) (O_B : Set (Fin N_base → ℝ)) (K K₁ : ZHLoopMan3 N_base)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (g : ℝ × ℝ → (Fin K.n → ℝ))
      (DVerts : Finset (Fin K₁.n))
      (qPos : Fin K₁.n → ℝ × ℝ)
      (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ))
      (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
      (dStarVerts : Fin K₁.n → List (Fin K₁.n))
      (puncData : Fin K₁.n → Bool → R3 × Fin 3 × ℝ × ℝ × ℝ)
      (wallTris : Fin K₁.n → Bool → List (R3 × R3 × R3))
      (Ψ_wall : Fin K₁.n → Bool → R3 → (Fin K₁.n → ℝ))
      (rimSegs : Fin K₁.n → Bool →
        List ((ℝ × ℝ) × (ℝ × ℝ) × Finset (Fin K₁.n) × Finset (Fin K₁.n))),
      IsZHConformedFullDisk O_B K K₁ ι₁ g DVerts qPos dTris g₁ →
      ZHCoherentTwoSidedLinkData K₁ DVerts qPos dTris sideOfTet dStarVerts puncData →
      ZHValidWallFanFamily K₁ DVerts qPos dTris g₁ sideOfTet dStarVerts
        wallTris Ψ_wall rimSegs →
      ∀ u ∈ DVerts, ∀ b : Bool,
        max (|(qPos u).1|) (|(qPos u).2|) = 1 →
        ∃ vs : List (Fin K₁.n), ∀ hne : 0 < (rimSegs u b).length,
          ZHRC_ValidBdryArcWalk K₁ DVerts sideOfTet
            ((rimSegs u b)[0]'hne).2.2.1
            ((rimSegs u b)[(rimSegs u b).length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2.2.2
            u b vs :=
by
  classical
  intro N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁ sideOfTet dStarVerts puncData
    wallTris Ψ_wall rimSegs hConf hSide hWall u hu b hmax
  have hGetCongr : ∀ {β : Type} (l : List β) {i j : ℕ} (hi : i < l.length) (hj : j < l.length),
      i = j → l[i]'hi = l[j]'hj := by
    rintro β l i _ hi hj rfl; rfl
  have hPairOther : ∀ {x a c : Fin K₁.n}, ({x, a} : Finset (Fin K₁.n)) = {a, c} → x ≠ a → x = c := by
    intro x a c hEq hne
    have hmem : x ∈ ({a, c} : Finset (Fin K₁.n)) := hEq ▸ Finset.mem_insert_self x {a}
    rcases Finset.mem_insert.mp hmem with rfl | hc
    · exact absurd rfl hne
    · exact Finset.mem_singleton.mp hc
  have hTwoEdgesEq : ∀ {S : Finset (Finset (Fin K₁.n))} {e₁ e₂ e : Finset (Fin K₁.n)},
      S.card = 2 → e₁ ∈ S → e₂ ∈ S → e₁ ≠ e₂ → e ∈ S → e = e₁ ∨ e = e₂ := by
    intro S e₁ e₂ e hCard h1 h2 hne12 he
    have hSub : ({e₁, e₂} : Finset (Finset (Fin K₁.n))) ⊆ S := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz2
      · exact h1
      · exact (Finset.mem_singleton.mp hz2) ▸ h2
    have hEqS : ({e₁, e₂} : Finset (Finset (Fin K₁.n))) = S :=
      Finset.eq_of_subset_of_card_le hSub (by rw [hCard, Finset.card_pair hne12])
    rw [← hEqS] at he
    rcases Finset.mem_insert.mp he with rfl | he2
    · exact Or.inl rfl
    · exact Or.inr (Finset.mem_singleton.mp he2)
  have hUnion_eq : ∀ e' : Finset (Fin K₁.n), e' ∪ {u} = insert u e' := by
    intro e'; ext x; simp [or_comm]
  
  rcases hConf with ⟨_, _, _, _, _, _, _, hTetCard, _, _, _, _, _, _, _, hdTris, _,
    hFull1, hFull2, _, _, _, _, hLinkAll⟩
  obtain ⟨_, ρ, _, _, _, hBdryLkImp⟩ := hLinkAll u hu
  let E : Finset (Finset (Fin K₁.n)) := (Finset.univ : Finset (Finset (Fin K₁.n))).filter
    (fun e' => e'.card = 2 ∧ u ∉ e' ∧
      ((e' ∪ {u}).card = 3 ∧
        (K₁.tets.filter (fun t => decide (e' ∪ {u} ⊆ tetFinset t))).length = 1))
  let V : Finset (Fin K₁.n) := Finset.univ.filter (fun w => ∃ e' ∈ E, w ∈ e')
  obtain ⟨_, hConnVE, hDegE, _⟩ := hBdryLkImp hmax
  obtain ⟨_, hStarAll, hSideLinkAll⟩ := hSide
  obtain ⟨hzs_nodup, hu_not_zs, hzs_in_D, _, hzs_bdry_imp⟩ := hStarAll u hu
  obtain ⟨hzs_len, hzs_iff, _, hzs_ends⟩ := hzs_bdry_imp hmax
  obtain ⟨_, _, hSideConst, _⟩ := hSideLinkAll u hu b
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hrs_ne, _, _, _, _, hrs_chain, _,
    hrs_bdry_imp, hrs_uniq, hrs_seg⟩ := hWall u hu b
  
  have hBdryUniqueTet : ∀ {f : Finset (Fin K₁.n)}, K₁.isBdryFace f →
      (∃ t₀ ∈ K₁.tets, f ⊆ tetFinset t₀) ∧
      (∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets, f ⊆ tetFinset t₁ → f ⊆ tetFinset t₂ → t₁ = t₂) := by
    intro f ⟨_, hlen1⟩
    obtain ⟨t₀, ht₀_eq⟩ := List.length_eq_one_iff.mp hlen1
    have ht₀_filt : t₀ ∈ K₁.tets.filter (fun t => decide (f ⊆ tetFinset t)) := by
      rw [ht₀_eq]; exact List.mem_singleton.mpr rfl
    obtain ⟨ht₀_mem, ht₀_dec⟩ := List.mem_filter.mp ht₀_filt
    have ht₀_sub : f ⊆ tetFinset t₀ := of_decide_eq_true ht₀_dec
    refine ⟨⟨t₀, ht₀_mem, ht₀_sub⟩, fun t₁ ht₁ t₂ ht₂ hs₁ hs₂ => ?_⟩
    have h₁ : t₁ ∈ [t₀] := ht₀_eq ▸ List.mem_filter.mpr ⟨ht₁, decide_eq_true hs₁⟩
    have h₂ : t₂ ∈ [t₀] := ht₀_eq ▸ List.mem_filter.mpr ⟨ht₂, decide_eq_true hs₂⟩
    exact (List.mem_singleton.mp h₁).trans (List.mem_singleton.mp h₂).symm
  have hMemE_iff : ∀ e' : Finset (Fin K₁.n),
      e' ∈ E ↔ e'.card = 2 ∧ u ∉ e' ∧ K₁.isBdryFace (insert u e') := by
    intro e'
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, hUnion_eq, ZHLoopMan3.isBdryFace]
  have hFaceEraseMemE : ∀ {f : Finset (Fin K₁.n)}, K₁.isBdryFace f → u ∈ f → f.erase u ∈ E := by
    intro f hf huf
    rw [hMemE_iff]
    refine ⟨?_, Finset.notMem_erase u f, ?_⟩
    · rw [Finset.card_erase_of_mem huf, hf.1]
    · rwa [Finset.insert_erase huf]
  
  let E_b : Finset (Finset (Fin K₁.n)) :=
    E.filter (fun e => ∃ t ∈ K₁.tets, sideOfTet t = b ∧ insert u e ⊆ tetFinset t)
  let V_b : Finset (Fin K₁.n) := E_b.biUnion id
  have hEb_sub_E : E_b ⊆ E := Finset.filter_subset _ E
  have hEb_props : ∀ e ∈ E_b, e.card = 2 ∧ u ∉ e ∧ e ⊆ V_b ∧ K₁.isBdryFace (insert u e) ∧
      (∃ t ∈ K₁.tets, sideOfTet t = b ∧ insert u e ⊆ tetFinset t) := by
    intro e he
    obtain ⟨heE, ht⟩ := Finset.mem_filter.mp he
    obtain ⟨hcard, hnu, hbdry⟩ := (hMemE_iff e).mp heE
    refine ⟨hcard, hnu, fun v hv => Finset.mem_biUnion.mpr ⟨e, he, hv⟩, hbdry, ht⟩
  have hVb_sub_V : V_b ⊆ V := by
    intro v hv
    obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, e, hEb_sub_E he, hve⟩
  have hVb_ne_u : ∀ v ∈ V_b, v ≠ u := by
    intro v hv hEq
    obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
    exact (hEb_props e he).2.1 (hEq ▸ hve)
  
  let zs := dStarVerts u
  have hzs_len' : 2 ≤ zs.length := hzs_len
  let w_end : Fin K₁.n := zs[0]'(by omega)
  let w_start : Fin K₁.n := zs[zs.length - 1]'(by omega)
  have hw_end_D : w_end ∈ DVerts := hzs_in_D w_end (List.getElem_mem _)
  have hw_start_D : w_start ∈ DVerts := hzs_in_D w_start (List.getElem_mem _)
  have hw_end_ne_u : w_end ≠ u := fun h =>
    hu_not_zs ((congrArg (fun x => x ∈ zs) h).mp (List.getElem_mem _))
  have hw_start_ne_u : w_start ≠ u := fun h =>
    hu_not_zs ((congrArg (fun x => x ∈ zs) h).mp (List.getElem_mem _))
  have hw_ne : w_start ≠ w_end := by
    intro hEq
    have hIdx : zs.length - 1 = 0 := (hzs_nodup.getElem_inj_iff).mp hEq
    omega
  
  have hV_inter_D : ∀ v ∈ V, v ∈ DVerts → v = w_start ∨ v = w_end := by
    intro v hvV hvD
    obtain ⟨_, e', he'E, hv_e'⟩ := Finset.mem_filter.mp hvV
    obtain ⟨_, hu_not_e', hbdry_e'⟩ := (hMemE_iff e').mp he'E
    have hv_ne_u : v ≠ u := fun h => hu_not_e' (h ▸ hv_e')
    obtain ⟨⟨t₀, ht₀_mem, ht₀_sub⟩, _⟩ := hBdryUniqueTet hbdry_e'
    have huv_sub_f : ({u, v} : Finset (Fin K₁.n)) ⊆ insert u e' := by
      intro x hx
      rcases Finset.mem_insert.mp hx with hxu | hxv
      · rw [hxu]; exact Finset.mem_insert_self u e'
      · exact Finset.mem_insert_of_mem ((Finset.mem_singleton.mp hxv) ▸ hv_e')
    have huv_simp : K₁.isSimplexOf {u, v} :=
      ⟨⟨u, Finset.mem_insert_self u {v}⟩, t₀, ht₀_mem, huv_sub_f.trans ht₀_sub⟩
    obtain ⟨τ, hτ_mem, hτ_sub⟩ := hFull1 u hu v hvD hv_ne_u.symm huv_simp
    have hv_zs : v ∈ zs := (hzs_iff v hvD hv_ne_u).mpr ⟨τ, hτ_mem, hτ_sub⟩
    obtain ⟨k, hk, hvk⟩ := List.mem_iff_getElem.mp hv_zs
    have hEnds : k = 0 ∨ k + 1 = zs.length :=
      (hzs_ends ⟨k, hk⟩).mp ⟨insert u e', hbdry_e', hvk.symm ▸ huv_sub_f⟩
    rcases hEnds with hk0 | hkL
    · exact Or.inr (hvk.symm.trans (hGetCongr zs hk (by omega) hk0))
    · exact Or.inl (hvk.symm.trans (hGetCongr zs hk (by omega) (by omega : k = zs.length - 1)))
  
  have hw_pair_not_E : ({w_start, w_end} : Finset (Fin K₁.n)) ∉ E := by
    intro he_bad
    obtain ⟨_, _, hbdry_bad⟩ := (hMemE_iff {w_start, w_end}).mp he_bad
    let f_bad : Finset (Fin K₁.n) := insert u {w_start, w_end}
    obtain ⟨⟨t₀, ht₀_mem, ht₀_sub⟩, _⟩ := hBdryUniqueTet hbdry_bad
    have hf_sub_D : f_bad ⊆ DVerts := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact hu
      · rcases Finset.mem_insert.mp hx2 with rfl | hx3
        · exact hw_start_D
        · exact (Finset.mem_singleton.mp hx3) ▸ hw_end_D
    have hf_simp : K₁.isSimplexOf f_bad :=
      ⟨⟨u, Finset.mem_insert_self _ _⟩, t₀, ht₀_mem, ht₀_sub⟩
    obtain ⟨τ, hτ_mem, hτ_eq⟩ := hFull2 f_bad hbdry_bad.1 hf_sub_D hf_simp
    exact (hdTris τ hτ_mem).2.1 (hτ_eq ▸ hbdry_bad)
  have hw_pair_not_Eb : ({w_start, w_end} : Finset (Fin K₁.n)) ∉ E_b :=
    fun h => hw_pair_not_E (hEb_sub_E h)
  
  let rs := rimSegs u b
  have hne₀ : 0 < rs.length := List.length_pos_iff.mpr hrs_ne
  let s_first : Finset (Fin K₁.n) := (rs[0]'hne₀).2.2.1
  let s_last : Finset (Fin K₁.n) := (rs[rs.length - 1]'(Nat.sub_lt hne₀ Nat.zero_lt_one)).2.2.2
  obtain ⟨_, _, _, _, hs_first_bdry, huw_end_sfirst, hs_last_bdry, huw_start_slast⟩ :=
    hrs_bdry_imp hmax hne₀ hzs_len
  let e_end : Finset (Fin K₁.n) := s_first.erase u
  let e_start : Finset (Fin K₁.n) := s_last.erase u
  have hu_sfirst : u ∈ s_first := huw_end_sfirst (Finset.mem_insert_self u {w_end})
  have hu_slast : u ∈ s_last := huw_start_slast (Finset.mem_insert_self u {w_start})
  have hw_end_in : w_end ∈ e_end :=
    Finset.mem_erase.mpr ⟨hw_end_ne_u,
      huw_end_sfirst (Finset.mem_insert_of_mem (Finset.mem_singleton_self w_end))⟩
  have hw_start_in : w_start ∈ e_start :=
    Finset.mem_erase.mpr ⟨hw_start_ne_u,
      huw_start_slast (Finset.mem_insert_of_mem (Finset.mem_singleton_self w_start))⟩
  have he_end_mem : e_end ∈ E_b := by
    refine Finset.mem_filter.mpr ⟨hFaceEraseMemE hs_first_bdry hu_sfirst, ?_⟩
    obtain ⟨_, hCard0, ⟨t_f, ht_f_mem, ht_f_side, _, ht_f_or, _, _⟩, _⟩ :=
      hrs_seg (rs[0]'hne₀) (List.getElem_mem _)
    have hs_first_card3 : s_first.card = 3 := hs_first_bdry.1
    have hsub_seg : s_first ⊆ (rs[0]'hne₀).2.2.2 := by
      rcases hCard0 with ⟨_, _, hss⟩ | ⟨hc4, _, _⟩
      · exact hss.subset
      · dsimp only [s_first] at hs_first_card3; omega
    have hseg_eq_tet : (rs[0]'hne₀).2.2.2 = tetFinset t_f := by
      rcases ht_f_or with hEqA | hEqB
      · exfalso
        have hc4 := hTetCard t_f ht_f_mem
        dsimp only [s_first] at hs_first_card3
        rw [← hEqA] at hc4; omega
      · exact hEqB
    refine ⟨t_f, ht_f_mem, ht_f_side, ?_⟩
    rw [Finset.insert_erase hu_sfirst, ← hseg_eq_tet]
    exact hsub_seg
  have he_start_mem : e_start ∈ E_b := by
    refine Finset.mem_filter.mpr ⟨hFaceEraseMemE hs_last_bdry hu_slast, ?_⟩
    let segL := rs[rs.length - 1]'(Nat.sub_lt hne₀ Nat.zero_lt_one)
    obtain ⟨_, hCardL, ⟨t_l, ht_l_mem, ht_l_side, _, ht_l_or, _, _⟩, _⟩ :=
      hrs_seg segL (List.getElem_mem _)
    have hs_last_card3 : s_last.card = 3 := hs_last_bdry.1
    have hsub_seg : s_last ⊆ segL.2.2.1 := by
      rcases hCardL with ⟨_, hc4, _⟩ | ⟨_, _, hss⟩
      · dsimp only [s_last, segL] at hs_last_card3 hc4 ⊢; omega
      · exact hss.subset
    have hseg_eq_tet : segL.2.2.1 = tetFinset t_l := by
      rcases ht_l_or with hEqA | hEqB
      · exact hEqA
      · exfalso
        have hc4 := hTetCard t_l ht_l_mem
        dsimp only [s_last, segL] at hs_last_card3 hEqB
        rw [← hEqB] at hc4; omega
    refine ⟨t_l, ht_l_mem, ht_l_side, ?_⟩
    rw [Finset.insert_erase hu_slast, ← hseg_eq_tet]
    exact hsub_seg
  have hw_start_not_eend : w_start ∉ e_end := by
    intro hws
    have hSub : ({w_start, w_end} : Finset (Fin K₁.n)) ⊆ e_end := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact hws
      · exact (Finset.mem_singleton.mp hx2) ▸ hw_end_in
    have hEq : ({w_start, w_end} : Finset (Fin K₁.n)) = e_end :=
      Finset.eq_of_subset_of_card_le hSub
        (by rw [(hEb_props e_end he_end_mem).1, Finset.card_pair hw_ne])
    exact hw_pair_not_Eb (hEq ▸ he_end_mem)
  have hw_end_not_estart : w_end ∉ e_start := by
    intro hwe
    have hSub : ({w_start, w_end} : Finset (Fin K₁.n)) ⊆ e_start := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact hw_start_in
      · exact (Finset.mem_singleton.mp hx2) ▸ hwe
    have hEq : ({w_start, w_end} : Finset (Fin K₁.n)) = e_start :=
      Finset.eq_of_subset_of_card_le hSub
        (by rw [(hEb_props e_start he_start_mem).1, Finset.card_pair hw_ne])
    exact hw_pair_not_Eb (hEq ▸ he_start_mem)
  have hCollarForcing : ∀ e ∈ E_b, ∀ w₀ : Fin K₁.n,
      (w₀ = w_start ∨ w₀ = w_end) → w₀ ∈ e → e = e_start ∨ e = e_end := by
    intro e he w₀ hw₀_or hw₀_in
    obtain ⟨he_card, hu_not_e, he_sub_Vb, hs'_bdry, ⟨t', ht'_mem, ht'_side, hs'_sub_t'⟩⟩ :=
      hEb_props e he
    have hw₀_D : w₀ ∈ DVerts := by rcases hw₀_or with rfl | rfl <;> assumption
    have hw₀_ne_u : w₀ ≠ u := by rcases hw₀_or with rfl | rfl <;> assumption
    have hcard_er : (e.erase w₀).card = 1 := by
      rw [Finset.card_erase_of_mem hw₀_in, he_card]
    obtain ⟨v', hv'_sing⟩ := Finset.card_eq_one.mp hcard_er
    have hv'_er : v' ∈ e.erase w₀ := hv'_sing ▸ Finset.mem_singleton_self v'
    obtain ⟨hv'_ne_w₀, hv'_in_e⟩ := Finset.mem_erase.mp hv'_er
    have he_pair : ({w₀, v'} : Finset (Fin K₁.n)) = e := by
      calc ({w₀, v'} : Finset (Fin K₁.n)) = insert w₀ (e.erase w₀) := by rw [hv'_sing]
        _ = e := Finset.insert_erase hw₀_in
    have hv'_notD : v' ∉ DVerts := by
      intro hv'D
      have hv'V : v' ∈ V := hVb_sub_V (he_sub_Vb hv'_in_e)
      rcases hV_inter_D v' hv'V hv'D with rfl | rfl
      · rcases hw₀_or with rfl | rfl
        · exact hv'_ne_w₀ rfl
        · rw [Finset.pair_comm] at he_pair
          exact hw_pair_not_Eb (he_pair ▸ he)
      · rcases hw₀_or with rfl | rfl
        · exact hw_pair_not_Eb (he_pair ▸ he)
        · exact hv'_ne_w₀ rfl
    let s' : Finset (Fin K₁.n) := insert u e
    have hs'_eq_uvw : ({u, w₀, v'} : Finset (Fin K₁.n)) = s' := by
      dsimp only [s']; rw [← he_pair]
    have hu_t' : u ∈ tetFinset t' := hs'_sub_t' (Finset.mem_insert_self u e)
    have hw₀_t' : w₀ ∈ tetFinset t' := hs'_sub_t' (Finset.mem_insert_of_mem hw₀_in)
    have hv'_t' : v' ∈ tetFinset t' := hs'_sub_t' (Finset.mem_insert_of_mem hv'_in_e)
    obtain ⟨k, hk_pair, hk_uniq⟩ :=
      hrs_uniq t' ht'_mem ht'_side hu_t' w₀ hw₀_t' hw₀_D hw₀_ne_u v' hv'_t' hv'_notD
    have hk_lt_rs : k.val < rs.length := k.isLt
    have hrs_len_eq : (rimSegs u b).length = rs.length := rfl
    dsimp only at hk_pair hk_uniq
    rw [hs'_eq_uvw] at hk_pair hk_uniq
    have hs'_in_pair : s' ∈ ({(rs[k.val]'k.isLt).2.2.1, (rs[k.val]'k.isLt).2.2.2} :
        Set (Finset (Fin K₁.n))) := hk_pair.symm ▸ Set.mem_insert s' _
    rcases Set.mem_insert_iff.mp hs'_in_pair with hs'_eq1 | hs'_mem2
    · have hk0 : k.val = 0 := by
        by_contra hk_ne0
        let k' : Fin rs.length := ⟨k.val - 1, by omega⟩
        have hk'_val : k'.val = k.val - 1 := rfl
        have hch := (hrs_chain k'.val (by omega)).2
        rw [hGetCongr rs _ k.isLt (show k'.val + 1 = k.val by omega)] at hch
        have hsb' : (rs[k'.val]'k'.isLt).2.2.2 = s' := hch.trans hs'_eq1.symm
        obtain ⟨_, hCard', ⟨t'', ht''_mem, _, _, ht''_or, _, _⟩, _⟩ :=
          hrs_seg (rs[k'.val]'k'.isLt) (List.getElem_mem _)
        have hsub' : s' ⊆ (rs[k'.val]'k'.isLt).2.2.1 := by
          rcases hCard' with ⟨_, hc4, _⟩ | ⟨_, _, hss⟩
          · rw [hsb', hs'_bdry.1] at hc4; omega
          · rw [hsb'] at hss; exact hss.subset
        have hsa'_tet : (rs[k'.val]'k'.isLt).2.2.1 = tetFinset t'' := by
          rcases ht''_or with hEqA | hEqB
          · exact hEqA
          · exfalso
            have hc4 := hTetCard t'' ht''_mem
            rw [← hEqB, hsb', hs'_bdry.1] at hc4; omega
        have ht''_eq_t' : t'' = t' :=
          (hBdryUniqueTet hs'_bdry).2 t'' ht''_mem t' ht'_mem (hsa'_tet ▸ hsub') hs'_sub_t'
        have hk'_pair : ({(rs[k'.val]'k'.isLt).2.2.1, (rs[k'.val]'k'.isLt).2.2.2} :
            Set (Finset (Fin K₁.n))) = {s', tetFinset t'} := by
          rw [hsa'_tet, ht''_eq_t', hsb', Set.pair_comm]
        have hk'_eq_k : k' = k := hk_uniq k' hk'_pair
        have : k.val - 1 = k.val := congrArg Fin.val hk'_eq_k
        omega
      right
      calc e = s'.erase u := (Finset.erase_insert hu_not_e).symm
        _ = ((rs[k.val]'k.isLt).2.2.1).erase u := by rw [hs'_eq1]
        _ = e_end := by rw [hGetCongr rs k.isLt hne₀ hk0]
    · have hs'_eq2 : s' = (rs[k.val]'k.isLt).2.2.2 := Set.mem_singleton_iff.mp hs'_mem2
      have hkL : k.val = rs.length - 1 := by
        by_contra hk_neL
        have hk_lt : k.val + 1 < rs.length := by omega
        let k' : Fin rs.length := ⟨k.val + 1, hk_lt⟩
        have hsa' : (rs[k'.val]'k'.isLt).2.2.1 = s' :=
          (hrs_chain k.val hk_lt).2.symm.trans hs'_eq2.symm
        obtain ⟨_, hCard', ⟨t'', ht''_mem, _, _, ht''_or, _, _⟩, _⟩ :=
          hrs_seg (rs[k'.val]'k'.isLt) (List.getElem_mem _)
        have hsub' : s' ⊆ (rs[k'.val]'k'.isLt).2.2.2 := by
          rcases hCard' with ⟨_, _, hss⟩ | ⟨hc4, _, _⟩
          · rw [hsa'] at hss; exact hss.subset
          · rw [hsa', hs'_bdry.1] at hc4; omega
        have hsb'_tet : (rs[k'.val]'k'.isLt).2.2.2 = tetFinset t'' := by
          rcases ht''_or with hEqA | hEqB
          · exfalso
            have hc4 := hTetCard t'' ht''_mem
            rw [← hEqA, hsa', hs'_bdry.1] at hc4; omega
          · exact hEqB
        have ht''_eq_t' : t'' = t' :=
          (hBdryUniqueTet hs'_bdry).2 t'' ht''_mem t' ht'_mem (hsb'_tet ▸ hsub') hs'_sub_t'
        have hk'_pair : ({(rs[k'.val]'k'.isLt).2.2.1, (rs[k'.val]'k'.isLt).2.2.2} :
            Set (Finset (Fin K₁.n))) = {s', tetFinset t'} := by
          rw [hsa', hsb'_tet, ht''_eq_t']
        have hk'_eq_k : k' = k := hk_uniq k' hk'_pair
        have : k.val + 1 = k.val := congrArg Fin.val hk'_eq_k
        omega
      left
      calc e = s'.erase u := (Finset.erase_insert hu_not_e).symm
        _ = ((rs[k.val]'k.isLt).2.2.2).erase u := by rw [hs'_eq2]
        _ = e_start := by rw [hGetCongr rs k.isLt (Nat.sub_lt hne₀ Nat.zero_lt_one) hkL]
  have hUniq_start : ∀ e ∈ E_b, w_start ∈ e → e = e_start := by
    intro e he hws
    rcases hCollarForcing e he w_start (Or.inl rfl) hws with h1 | h2
    · exact h1
    · exact absurd (h2 ▸ hws) hw_start_not_eend
  have hUniq_end : ∀ e ∈ E_b, w_end ∈ e → e = e_end := by
    intro e he hwe
    rcases hCollarForcing e he w_end (Or.inr rfl) hwe with h1 | h2
    · exact absurd (h1 ▸ hwe) hw_end_not_estart
    · exact h2
  
  have hInt_notD : ∀ x ∈ V_b, x ≠ w_start → x ≠ w_end → x ∉ DVerts := by
    intro x hx hns hne hxD
    rcases hV_inter_D x (hVb_sub_V hx) hxD with rfl | rfl
    · exact hns rfl
    · exact hne rfl
  have hE_closed : ∀ x ∈ V_b, x ≠ w_start → x ≠ w_end → ∀ e ∈ E, x ∈ e → e ∈ E_b := by
    intro x hx_Vb hns hne e₂ he₂E hx_e₂
    have hx_notD : x ∉ DVerts := hInt_notD x hx_Vb hns hne
    obtain ⟨e₁, he₁_Eb, hx_e₁⟩ := Finset.mem_biUnion.mp hx_Vb
    obtain ⟨_, _, _, _, ⟨t₁, ht₁_mem, ht₁_side, ht₁_sub⟩⟩ := hEb_props e₁ he₁_Eb
    obtain ⟨_, _, hbdry₂⟩ := (hMemE_iff e₂).mp he₂E
    obtain ⟨⟨t₂, ht₂_mem, ht₂_sub⟩, _⟩ := hBdryUniqueTet hbdry₂
    have ht₂_side : sideOfTet t₂ = b := by
      rw [← ht₁_side]
      exact (hSideConst t₁ ht₁_mem t₂ ht₂_mem
        (ht₁_sub (Finset.mem_insert_self u e₁))
        (ht₂_sub (Finset.mem_insert_self u e₂))
        x hx_notD
        (ht₁_sub (Finset.mem_insert_of_mem hx_e₁))
        (ht₂_sub (Finset.mem_insert_of_mem hx_e₂))).symm
    exact Finset.mem_filter.mpr ⟨he₂E, t₂, ht₂_mem, ht₂_side, ht₂_sub⟩
  have hDeg2 : ∀ x ∈ V_b, x ≠ w_start → x ≠ w_end → (E_b.filter (fun e => x ∈ e)).card = 2 := by
    intro x hx_Vb hns hne
    have hFiltEq : E_b.filter (fun e => x ∈ e) = E.filter (fun e => x ∈ e) := by
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨he, hxe⟩ => ⟨hEb_sub_E he, hxe⟩,
        fun ⟨he, hxe⟩ => ⟨hE_closed x hx_Vb hns hne e he hxe, hxe⟩⟩
    rw [hFiltEq]
    exact hDegE x (hVb_sub_V hx_Vb)
  have hEb_card_sub : ∀ e ∈ E_b, e.card = 2 ∧ e ⊆ V_b :=
    fun e he => ⟨(hEb_props e he).1, (hEb_props e he).2.2.1⟩
  
  let ValidPrefix : List (Fin K₁.n) → Prop := fun vs =>
    2 ≤ vs.length ∧
    vs.Nodup ∧
    (∀ v ∈ vs, v ∈ V_b) ∧
    (∀ h0 : 0 < vs.length, vs[0]'h0 = w_start) ∧
    (∀ m : ℕ, ∀ hm : m + 1 < vs.length, 0 < m →
      vs[m]'(by omega) ≠ w_start ∧ vs[m]'(by omega) ≠ w_end) ∧
    (∀ h1 : 1 < vs.length, ({vs[0]'(by omega), vs[1]'h1} : Finset (Fin K₁.n)) = e_start) ∧
    (∀ r : ℕ, ∀ hr : r + 1 < vs.length, ({vs[r]'(by omega), vs[r + 1]'hr} : Finset (Fin K₁.n)) ∈ E_b)
  have hBase : ∃ vs₀ : List (Fin K₁.n), ValidPrefix vs₀ := by
    have hcard_es : (e_start.erase w_start).card = 1 := by
      rw [Finset.card_erase_of_mem hw_start_in, (hEb_card_sub e_start he_start_mem).1]
    obtain ⟨z₁, hz₁_eq⟩ := Finset.card_eq_one.mp hcard_es
    have hz₁_mem_er : z₁ ∈ e_start.erase w_start := hz₁_eq ▸ Finset.mem_singleton_self z₁
    obtain ⟨hz₁_ne, hz₁_in⟩ := Finset.mem_erase.mp hz₁_mem_er
    have he_start_pair : ({w_start, z₁} : Finset (Fin K₁.n)) = e_start := by
      change insert w_start {z₁} = e_start
      rw [← hz₁_eq, Finset.insert_erase hw_start_in]
    refine ⟨[w_start, z₁], by simp, ?_, ?_, fun _ => rfl, ?_, fun _ => he_start_pair, ?_⟩
    · simp [hz₁_ne.symm]
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv2
      · exact (hEb_card_sub e_start he_start_mem).2 hw_start_in
      · rcases List.mem_singleton.mp hv2 with rfl
        exact (hEb_card_sub e_start he_start_mem).2 hz₁_in
    · intro m hm _; simp at hm; omega
    · intro r hr
      simp at hr
      subst hr
      simpa [he_start_pair] using he_start_mem
  have hStep : ∀ vs : List (Fin K₁.n), ValidPrefix vs →
      (∀ hL : vs.length - 1 < vs.length, vs[vs.length - 1]'hL ≠ w_end) →
      ∃ nxt : Fin K₁.n, ValidPrefix (vs ++ [nxt]) := by
    intro vs ⟨hLen2, hNodup, hInVb, hHead, hInt, hFirstEdge, hEdges⟩ hNotEnd
    let L := vs.length
    have hL2 : 2 ≤ L := hLen2
    let curr := vs[L - 1]'(by omega)
    let prev := vs[L - 2]'(by omega)
    have hcurr_ne_end : curr ≠ w_end := hNotEnd (by omega)
    have hcurr_ne_start : curr ≠ w_start := by
      intro hEq
      have h0 : vs[0]'(by omega) = w_start := hHead (by omega)
      have hIdxEq : L - 1 = 0 := (hNodup.getElem_inj_iff).mp (hEq.trans h0.symm)
      omega
    have hcurr_Vb : curr ∈ V_b := hInVb curr (List.getElem_mem _)
    have hDeg_curr : (E_b.filter (fun e => curr ∈ e)).card = 2 :=
      hDeg2 curr hcurr_Vb hcurr_ne_start hcurr_ne_end
    let e_in : Finset (Fin K₁.n) := {prev, curr}
    have he_in_Eb : e_in ∈ E_b := by
      have hraw := hEdges (L - 2) (by omega)
      rwa [hGetCongr vs _ (by omega) (by omega : (L - 2) + 1 = L - 1)] at hraw
    have he_in_filt : e_in ∈ E_b.filter (fun e => curr ∈ e) :=
      Finset.mem_filter.mpr ⟨he_in_Eb, Finset.mem_insert_of_mem (Finset.mem_singleton_self curr)⟩
    have hcard_out : ((E_b.filter (fun e => curr ∈ e)).erase e_in).card = 1 := by
      rw [Finset.card_erase_of_mem he_in_filt, hDeg_curr]
    obtain ⟨e_out, he_out_eq_sing⟩ := Finset.card_eq_one.mp hcard_out
    have he_out_er : e_out ∈ (E_b.filter (fun e => curr ∈ e)).erase e_in :=
      he_out_eq_sing ▸ Finset.mem_singleton_self e_out
    obtain ⟨he_out_ne_in, he_out_filt⟩ := Finset.mem_erase.mp he_out_er
    obtain ⟨he_out_Eb, hcurr_eout⟩ := Finset.mem_filter.mp he_out_filt
    have hcard_nxt : (e_out.erase curr).card = 1 := by
      rw [Finset.card_erase_of_mem hcurr_eout, (hEb_card_sub e_out he_out_Eb).1]
    obtain ⟨nxt, hnxt_eq_sing⟩ := Finset.card_eq_one.mp hcard_nxt
    have hnxt_er : nxt ∈ e_out.erase curr := hnxt_eq_sing ▸ Finset.mem_singleton_self nxt
    obtain ⟨hnxt_ne_curr, hnxt_in_eout⟩ := Finset.mem_erase.mp hnxt_er
    have hnxt_Vb : nxt ∈ V_b := (hEb_card_sub e_out he_out_Eb).2 hnxt_in_eout
    have he_out_pair : ({curr, nxt} : Finset (Fin K₁.n)) = e_out := by
      change insert curr {nxt} = e_out
      rw [← hnxt_eq_sing, Finset.insert_erase hcurr_eout]
    have hnxt_not_vs : nxt ∉ vs := by
      intro hmem_vs
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem_vs
      have hjL : j < L := hj
      by_cases hj1 : j = L - 1
      · exact hnxt_ne_curr (hj_eq.symm.trans (hGetCongr vs hj (by omega) hj1))
      · by_cases hj2 : j = L - 2
        · have hnxt_prev : nxt = prev := hj_eq.symm.trans (hGetCongr vs hj (by omega) hj2)
          apply he_out_ne_in
          rw [← he_out_pair, hnxt_prev, Finset.pair_comm]
        · by_cases hj0 : j = 0
          · have hnxt_start : nxt = w_start :=
              hj_eq.symm.trans ((hGetCongr vs hj (by omega) hj0).trans (hHead (by omega)))
            have he_out_es : e_out = e_start :=
              hUniq_start e_out he_out_Eb (hnxt_start ▸ hnxt_in_eout)
            have hPairEq : ({curr, w_start} : Finset (Fin K₁.n)) = {w_start, vs[1]'(by omega)} := by
              calc ({curr, w_start} : Finset (Fin K₁.n)) = {curr, nxt} := by rw [hnxt_start]
                _ = e_out := he_out_pair
                _ = e_start := he_out_es
                _ = {vs[0]'(by omega), vs[1]'(by omega)} := (hFirstEdge (by omega)).symm
                _ = {w_start, vs[1]'(by omega)} := by rw [hHead (by omega)]
            have hcurr_eq_v1 : curr = vs[1]'(by omega) := hPairOther hPairEq hcurr_ne_start
            have hIdx : L - 1 = 1 := (hNodup.getElem_inj_iff).mp hcurr_eq_v1
            omega
          · have hj_pos : 0 < j := by omega
            have hj_int_lt : j + 1 < L := by omega
            obtain ⟨hvj_ne_s, hvj_ne_e⟩ := hInt j hj_int_lt hj_pos
            have hvj_Vb : vs[j]'hj ∈ V_b := hInVb _ (List.getElem_mem _)
            have hDeg_vj : (E_b.filter (fun e => vs[j]'hj ∈ e)).card = 2 :=
              hDeg2 _ hvj_Vb hvj_ne_s hvj_ne_e
            let e₁ : Finset (Fin K₁.n) := {vs[j - 1]'(by omega), vs[j]'hj}
            let e₂ : Finset (Fin K₁.n) := {vs[j]'hj, vs[j + 1]'hj_int_lt}
            have he₁_Eb : e₁ ∈ E_b := by
              have hraw := hEdges (j - 1) (by omega)
              rwa [hGetCongr vs _ hj (by omega : (j - 1) + 1 = j)] at hraw
            have he₂_Eb : e₂ ∈ E_b := hEdges j hj_int_lt
            have he₁_filt : e₁ ∈ E_b.filter (fun e => vs[j]'hj ∈ e) :=
              Finset.mem_filter.mpr ⟨he₁_Eb, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
            have he₂_filt : e₂ ∈ E_b.filter (fun e => vs[j]'hj ∈ e) :=
              Finset.mem_filter.mpr ⟨he₂_Eb, Finset.mem_insert_self _ _⟩
            have he12_ne : e₁ ≠ e₂ := by
              intro hEq12
              have hmem12 : vs[j - 1]'(by omega) ∈ e₂ :=
                hEq12 ▸ (Finset.mem_insert_self _ _ : vs[j - 1]'(by omega) ∈ e₁)
              rcases Finset.mem_insert.mp hmem12 with hEqA | hEqB
              · have := (hNodup.getElem_inj_iff).mp hEqA; omega
              · have := (hNodup.getElem_inj_iff).mp (Finset.mem_singleton.mp hEqB); omega
            have he_out_filt_vj : e_out ∈ E_b.filter (fun e => vs[j]'hj ∈ e) :=
              Finset.mem_filter.mpr ⟨he_out_Eb, hj_eq ▸ hnxt_in_eout⟩
            rcases hTwoEdgesEq hDeg_vj he₁_filt he₂_filt he12_ne he_out_filt_vj with hOut1 | hOut2
            · have hPair1 : ({curr, vs[j]'hj} : Finset (Fin K₁.n)) =
                  {vs[j]'hj, vs[j - 1]'(by omega)} := by
                calc ({curr, vs[j]'hj} : Finset (Fin K₁.n)) = {curr, nxt} := by rw [hj_eq]
                  _ = e_out := he_out_pair
                  _ = e₁ := hOut1
                  _ = {vs[j]'hj, vs[j - 1]'(by omega)} := Finset.pair_comm _ _
              have hcurr_jm1 : curr = vs[j - 1]'(by omega) :=
                hPairOther hPair1 (fun h => hnxt_ne_curr (hj_eq.symm.trans h.symm))
              have := (hNodup.getElem_inj_iff).mp hcurr_jm1; omega
            · have hPair2 : ({curr, vs[j]'hj} : Finset (Fin K₁.n)) =
                  {vs[j]'hj, vs[j + 1]'hj_int_lt} := by
                calc ({curr, vs[j]'hj} : Finset (Fin K₁.n)) = {curr, nxt} := by rw [hj_eq]
                  _ = e_out := he_out_pair
                  _ = e₂ := hOut2
              have hcurr_jp1 : curr = vs[j + 1]'hj_int_lt :=
                hPairOther hPair2 (fun h => hnxt_ne_curr (hj_eq.symm.trans h.symm))
              have := (hNodup.getElem_inj_iff).mp hcurr_jp1; omega
    refine ⟨nxt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]; omega
    · rw [List.nodup_append]
      refine ⟨hNodup, List.nodup_singleton nxt, fun a ha d hd hEq => ?_⟩
      rw [List.mem_singleton.mp hd] at hEq
      exact hnxt_not_vs (hEq ▸ ha)
    · intro v hv
      rcases List.mem_append.mp hv with hv1 | hv2
      · exact hInVb v hv1
      · exact (List.mem_singleton.mp hv2) ▸ hnxt_Vb
    · intro h0
      rw [List.getElem_append_left (by omega : 0 < L)]
      exact hHead (by omega)
    · intro m hm hm0
      have hm_lt_L : m < L := by simp only [List.length_append, List.length_singleton] at hm; omega
      rw [List.getElem_append_left hm_lt_L]
      by_cases hm_int : m + 1 < L
      · exact hInt m hm_int hm0
      · have hm_eq : m = L - 1 := by omega
        rw [hGetCongr vs hm_lt_L (by omega) hm_eq]
        exact ⟨hcurr_ne_start, hcurr_ne_end⟩
    · intro h1
      rw [List.getElem_append_left (by omega : 0 < L), List.getElem_append_left (by omega : 1 < L)]
      exact hFirstEdge (by omega)
    · intro r hr
      have hr_le : r + 1 ≤ L := by simp only [List.length_append, List.length_singleton] at hr; omega
      by_cases hr_lt : r + 1 < L
      · rw [List.getElem_append_left (by omega : r < L), List.getElem_append_left hr_lt]
        exact hEdges r hr_lt
      · have hr_eq : r = L - 1 := by omega
        have hr1_eq : r + 1 = L := by omega
        have hLeft : (vs ++ [nxt])[r]'(by omega) = curr := by
          rw [List.getElem_append_left (by omega : r < L)]
          exact hGetCongr vs (by omega) (by omega) hr_eq
        have hRight : (vs ++ [nxt])[r + 1]'hr = nxt := by
          rw [List.getElem_append_right (by omega : L ≤ r + 1)]
          simp [hr1_eq]
        rw [hLeft, hRight, he_out_pair]
        exact he_out_Eb
  have hIter : ∀ k : ℕ, ∃ vs : List (Fin K₁.n), ValidPrefix vs ∧
      ((∃ hL : vs.length - 1 < vs.length, vs[vs.length - 1]'hL = w_end) ∨ k + 2 ≤ vs.length) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨vs₀, hPref₀⟩ := hBase
      exact ⟨vs₀, hPref₀, Or.inr hPref₀.1⟩
    | succ k ih =>
      obtain ⟨vs, hPref, hOr⟩ := ih
      have hL_lt : vs.length - 1 < vs.length := by have := hPref.1; omega
      by_cases hEnd : vs[vs.length - 1]'hL_lt = w_end
      · exact ⟨vs, hPref, Or.inl ⟨hL_lt, hEnd⟩⟩
      · rcases hOr with ⟨_, hEnd'⟩ | hLenK
        · exact absurd hEnd' hEnd
        · obtain ⟨nxt, hPref'⟩ := hStep vs hPref (fun _ => hEnd)
          refine ⟨vs ++ [nxt], hPref', Or.inr ?_⟩
          simp only [List.length_append, List.length_singleton]
          omega
  obtain ⟨vs, hPref, hTerm⟩ := hIter V_b.card
  obtain ⟨hLen2, hNodup, hInVb, hHead, hInt, hFirstEdge, hEdges⟩ := hPref
  have hLen_le_card : vs.length ≤ V_b.card := by
    rw [← List.toFinset_card_of_nodup hNodup]
    exact Finset.card_le_card (fun x hx => hInVb x (List.mem_toFinset.mp hx))
  have hLastEq : ∀ hL : vs.length - 1 < vs.length, vs[vs.length - 1]'hL = w_end := by
    rcases hTerm with ⟨_, hEnd⟩ | hBig
    · intro _; exact hEnd
    · omega
  have hLen3 : 3 ≤ vs.length := by
    by_contra hlt3
    have hEq2 : vs.length = 2 := by omega
    have h0 : vs[0]'(by omega) = w_start := hHead (by omega)
    have h1 : vs[1]'(by omega) = w_end := by
      have hL := hLastEq (by omega)
      rwa [hGetCongr vs (by omega) (by omega) (show vs.length - 1 = 1 by omega)] at hL
    have he_s : ({w_start, w_end} : Finset (Fin K₁.n)) = e_start := by
      have hf := hFirstEdge (by omega)
      rwa [h0, h1] at hf
    exact hw_pair_not_Eb (he_s ▸ he_start_mem)
  have hLastEdge : ({vs[vs.length - 2]'(by omega), vs[vs.length - 1]'(by omega)} :
      Finset (Fin K₁.n)) = e_end := by
    have hraw := hEdges (vs.length - 2) (by omega)
    rw [hGetCongr vs _ (by omega) (show (vs.length - 2) + 1 = vs.length - 1 by omega)] at hraw
    exact hUniq_end _ hraw
      (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hLastEq (by omega)).symm))
  
  have hSat : ∀ (i : ℕ) (hi : i < vs.length) (e : Finset (Fin K₁.n)),
      e ∈ E_b → vs[i]'hi ∈ e →
      ∃ (r : ℕ) (hr : r + 1 < vs.length), e = ({vs[r]'(by omega), vs[r + 1]'hr} : Finset (Fin K₁.n)) := by
    intro i hi e he hvi_e
    by_cases hi0 : i = 0
    · have h_ws_e : w_start ∈ e := by
        rwa [← hHead (by omega), ← hGetCongr vs hi (by omega) hi0]
      exact ⟨0, by omega, (hUniq_start e he h_ws_e).trans (hFirstEdge (by omega)).symm⟩
    · by_cases hiL : i = vs.length - 1
      · have h_we_e : w_end ∈ e := by
          rwa [← hLastEq (by omega), ← hGetCongr vs hi (by omega) hiL]
        refine ⟨vs.length - 2, by omega, ?_⟩
        rw [hGetCongr vs _ (by omega) (show (vs.length - 2) + 1 = vs.length - 1 by omega)]
        exact (hUniq_end e he h_we_e).trans hLastEdge.symm
      · have hi_pos : 0 < i := by omega
        have hi_int : i + 1 < vs.length := by omega
        obtain ⟨hvi_ns, hvi_ne⟩ := hInt i hi_int hi_pos
        have hDeg_vi : (E_b.filter (fun e' => vs[i]'hi ∈ e')).card = 2 :=
          hDeg2 _ (hInVb _ (List.getElem_mem _)) hvi_ns hvi_ne
        let e₁ : Finset (Fin K₁.n) := {vs[i - 1]'(by omega), vs[i]'hi}
        let e₂ : Finset (Fin K₁.n) := {vs[i]'hi, vs[i + 1]'hi_int}
        have he₁_Eb : e₁ ∈ E_b := by
          have hraw := hEdges (i - 1) (by omega)
          rwa [hGetCongr vs _ hi (by omega : (i - 1) + 1 = i)] at hraw
        have he₂_Eb : e₂ ∈ E_b := hEdges i hi_int
        have he₁_filt : e₁ ∈ E_b.filter (fun e' => vs[i]'hi ∈ e') :=
          Finset.mem_filter.mpr ⟨he₁_Eb, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        have he₂_filt : e₂ ∈ E_b.filter (fun e' => vs[i]'hi ∈ e') :=
          Finset.mem_filter.mpr ⟨he₂_Eb, Finset.mem_insert_self _ _⟩
        have he12_ne : e₁ ≠ e₂ := by
          intro hEq12
          have hmem12 : vs[i - 1]'(by omega) ∈ e₂ :=
            hEq12 ▸ (Finset.mem_insert_self _ _ : vs[i - 1]'(by omega) ∈ e₁)
          rcases Finset.mem_insert.mp hmem12 with hA | hB
          · have := (hNodup.getElem_inj_iff).mp hA; omega
          · have := (hNodup.getElem_inj_iff).mp (Finset.mem_singleton.mp hB); omega
        have he_filt : e ∈ E_b.filter (fun e' => vs[i]'hi ∈ e') := Finset.mem_filter.mpr ⟨he, hvi_e⟩
        rcases hTwoEdgesEq hDeg_vi he₁_filt he₂_filt he12_ne he_filt with rfl | rfl
        · refine ⟨i - 1, by omega, ?_⟩
          rw [hGetCongr vs _ hi (show (i - 1) + 1 = i by omega)]
        · exact ⟨i, hi_int, rfl⟩
  have hws_vs : w_start ∈ vs := hHead (by omega) ▸ List.getElem_mem (by omega : 0 < vs.length)
  have hwe_vs : w_end ∈ vs :=
    hLastEq (by omega) ▸ List.getElem_mem (by omega : vs.length - 1 < vs.length)
  let R : Fin K₁.n → Fin K₁.n → Prop := fun a c => ∃ e ∈ E, a ∈ e ∧ c ∈ e
  let P : Fin K₁.n → Prop := fun z => z ∈ V_b ∧ z ∉ vs
  have hStepP : ∀ {a c : Fin K₁.n}, P a → R a c → P c := by
    rintro a c ⟨ha_Vb, ha_nvs⟩ ⟨e, heE, ha_e, hc_e⟩
    have ha_ns : a ≠ w_start := fun h => ha_nvs (h ▸ hws_vs)
    have ha_ne : a ≠ w_end := fun h => ha_nvs (h ▸ hwe_vs)
    have he_Eb : e ∈ E_b := hE_closed a ha_Vb ha_ns ha_ne e heE ha_e
    refine ⟨(hEb_card_sub e he_Eb).2 hc_e, fun hc_vs => ha_nvs ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc_vs
    obtain ⟨r, hr, rfl⟩ := hSat i hi e he_Eb hc_e
    rcases Finset.mem_insert.mp ha_e with rfl | ha_r1
    · exact List.getElem_mem _
    · rw [Finset.mem_singleton.mp ha_r1]; exact List.getElem_mem _
  have hNotP_conn : ∀ z : Fin K₁.n, Relation.ReflTransGen R z w_start → ¬ P z := by
    intro z hRT
    refine @Relation.ReflTransGen.head_induction_on (Fin K₁.n) R w_start
      (fun x _ => ¬ P x) z hRT ?_ ?_
    · intro hw; exact hw.2 hws_vs
    · intro a c hRac _ ih ha; exact ih (hStepP ha hRac)
  have hExh : ∀ e ∈ E_b, ∃ r : ℕ, ∃ hr : r + 1 < vs.length,
      e = ({vs[r]'(by omega), vs[r + 1]'hr} : Finset (Fin K₁.n)) := by
    intro e he
    have he_pos : 0 < e.card := by rw [(hEb_card_sub e he).1]; omega
    obtain ⟨x, hx_e⟩ := Finset.card_pos.mp he_pos
    have hx_Vb : x ∈ V_b := (hEb_card_sub e he).2 hx_e
    have hx_V : x ∈ V := hVb_sub_V hx_Vb
    have hws_V : w_start ∈ V := hVb_sub_V ((hEb_card_sub e_start he_start_mem).2 hw_start_in)
    have hNP : ¬ P x := hNotP_conn x (hConnVE x hx_V w_start hws_V)
    have hx_vs : x ∈ vs := by
      by_contra hnx
      exact hNP ⟨hx_Vb, hnx⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx_vs
    exact hSat i hi e he hx_e
  
  refine ⟨vs, fun hne => ⟨hLen3, hNodup, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro v hv
    exact hVb_ne_u v (hInVb v hv)
  · intro h0
    rw [hHead h0]
    exact hw_start_D
  · intro hL
    rw [hLastEq hL]
    exact hw_end_D
  · intro m hm hm0
    obtain ⟨hns, hne_m⟩ := hInt m hm hm0
    exact hInt_notD _ (hInVb _ (List.getElem_mem _)) hns hne_m
  · intro h1
    refine ⟨?_, ?_⟩
    · change insert u ({vs[0]'(by omega), vs[1]'h1} : Finset (Fin K₁.n)) = s_last
      rw [hFirstEdge h1]
      exact Finset.insert_erase hu_slast
    · change insert u ({vs[vs.length - 2]'(by omega), vs[vs.length - 1]'(by omega)} :
          Finset (Fin K₁.n)) = s_first
      rw [hLastEdge]
      exact Finset.insert_erase hu_sfirst
  · intro r hr
    obtain ⟨_, _, _, hbdry_r, ht_r⟩ := hEb_props _ (hEdges r hr)
    exact ⟨hbdry_r, ht_r⟩
  · intro f t ht hf_bdry huf hf_sub ht_side
    have he_f : f.erase u ∈ E_b := by
      refine Finset.mem_filter.mpr ⟨hFaceEraseMemE hf_bdry huf, t, ht, ht_side, ?_⟩
      rwa [Finset.insert_erase huf]
    obtain ⟨r, hr, hEq_er⟩ := hExh (f.erase u) he_f
    refine ⟨r, hr, ?_⟩
    calc f = insert u (f.erase u) := (Finset.insert_erase huf).symm
      _ = insert u ({vs[r]'(by omega), vs[r + 1]'hr} : Finset (Fin K₁.n)) := by rw [hEq_er]
      _ = ({u, vs[r]'(by omega), vs[r + 1]'hr} : Finset (Fin K₁.n)) := rfl

