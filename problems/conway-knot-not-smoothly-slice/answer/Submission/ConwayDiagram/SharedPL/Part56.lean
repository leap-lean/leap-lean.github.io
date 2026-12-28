import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part54
import Submission.ConwayDiagram.SharedPL.Part55

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem unordered_edge_wall_fan_strips : WindingEngineSpec →
    ∀ (O_B : Set R3) (K K₁ : CombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (g : ℝ × ℝ → (Fin K.n → ℝ))
      (DVerts : Finset (Fin K₁.n))
      (qPos : Fin K₁.n → ℝ × ℝ)
      (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ))
      (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
      (dStarVerts : Fin K₁.n → List (Fin K₁.n))
      (puncData : Fin K₁.n → Bool → R3 × Fin 3 × ℝ × ℝ × ℝ),
      IsConformedFullDisk O_B K K₁ ι₁ g DVerts qPos dTris g₁ →
      CoherentTwoSidedLinkData K₁ DVerts qPos dTris sideOfTet dStarVerts puncData →
      ∃ (wallTris : Fin K₁.n → Bool → List (R3 × R3 × R3))
        (Ψ_wall : Fin K₁.n → Bool → R3 → (Fin K₁.n → ℝ))
        (rimSegs : Fin K₁.n → Bool →
          List ((ℝ × ℝ) × (ℝ × ℝ) × Finset (Fin K₁.n) × Finset (Fin K₁.n))),
        ValidWallFanFamily K₁ DVerts qPos dTris g₁ sideOfTet dStarVerts wallTris Ψ_wall rimSegs :=
by
  classical
  intro _hWind O_B K K₁ ι₁ g DVerts qPos dTris g₁ sideOfTet dStarVerts puncData hConf hSide
  have hChains : ValidEdgeHalfChainSpec K₁ DVerts dTris sideOfTet :=
    unordered_disk_edge_barycentric_half_chains O_B K K₁ ι₁ g DVerts qPos dTris g₁
      sideOfTet dStarVerts puncData hConf hSide
  have hStar2D :=
    star_sector_subdiv_polygon_pos_oriented_simple O_B K K₁ ι₁ g DVerts qPos dTris g₁
      sideOfTet dStarVerts puncData hConf hSide
  obtain ⟨hNodupTets, hDetPosTet, hFaceDeg, hSqTri, hMemDVerts, hDiskTris, hOneFull, hNotAllD, hVertProp⟩ :
      (List.map tetFinset K₁.tets).Nodup ∧
      (∀ t₁ ∈ K₁.tets, 0 < det3Vec (K₁.pos t₁.2.1 - K₁.pos t₁.1)
        (K₁.pos t₁.2.2.1 - K₁.pos t₁.1) (K₁.pos t₁.2.2.2 - K₁.pos t₁.1)) ∧
      (∀ (f : Finset (Fin K₁.n)), f.card = 3 → K₁.isSimplexOf f →
        (K₁.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 ∨
        (K₁.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 2) ∧
      IsSquareTri2 (dTris.map (fun τ => (qPos τ.1, qPos τ.2.1, qPos τ.2.2))) ∧
      (∀ u : Fin K₁.n, u ∈ DVerts ↔ ∃ τ ∈ dTris, u ∈ dTriFinset τ) ∧
      (∀ τ ∈ dTris, K₁.isSimplexOf (dTriFinset τ) ∧ ¬K₁.isBdryFace (dTriFinset τ) ∧
        ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
          g₁ (α • qPos τ.1 + β • qPos τ.2.1 + γ • qPos τ.2.2) =
            α • simpBarycenter K₁.n {τ.1} + β • simpBarycenter K₁.n {τ.2.1} + γ • simpBarycenter K₁.n {τ.2.2}) ∧
      (∀ u ∈ DVerts, ∀ v ∈ DVerts, u ≠ v → K₁.isSimplexOf {u, v} → ∃ τ ∈ dTris, {u, v} ⊆ dTriFinset τ) ∧
      (∀ t₁ ∈ K₁.tets, ¬tetFinset t₁ ⊆ DVerts) ∧
      (∀ u ∈ DVerts, (∃ f, K₁.isBdryFace f ∧ u ∈ f) ↔ max (|(qPos u).1|) (|(qPos u).2|) = 1) := by
    obtain ⟨_, _, _, _, _, _, hNodupTets, hDetPosTet, _, hFaceDeg, _, hSqTri, _,
      hMemDVerts, hDiskTris, _, hOneFull, _, hNotAllD, hVertProp, _, _, _⟩ := hConf
    exact ⟨hNodupTets, hDetPosTet, hFaceDeg, hSqTri, hMemDVerts, hDiskTris, hOneFull, hNotAllD, hVertProp⟩
  clear _hWind hConf O_B K ι₁ g

  have hEtaR3 : ∀ y : R3, BraidClosure.mkR3 (y 0) (y 1) (y 2) = y := by
    intro y
    ext i
    fin_cases i <;> simp [BraidClosure.mkR3]

  have hMkR3_0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]

  have hTetCard4 : ∀ t₁ ∈ K₁.tets, (tetFinset t₁).card = 4 := by
    intro t₁ ht₁
    have hdet := hDetPosTet t₁ ht₁
    have h12 : t₁.1 ≠ t₁.2.1 := by
      intro h; rw [h] at hdet; simp [det3Vec] at hdet
    have h13 : t₁.1 ≠ t₁.2.2.1 := by
      intro h; rw [h] at hdet; simp [det3Vec] at hdet
    have h14 : t₁.1 ≠ t₁.2.2.2 := by
      intro h; rw [h] at hdet; simp [det3Vec] at hdet
    have h23 : t₁.2.1 ≠ t₁.2.2.1 := by
      intro h; rw [h] at hdet; dsimp [det3Vec] at hdet; linarith
    have h24 : t₁.2.1 ≠ t₁.2.2.2 := by
      intro h; rw [h] at hdet; dsimp [det3Vec] at hdet; linarith
    have h34 : t₁.2.2.1 ≠ t₁.2.2.2 := by
      intro h; rw [h] at hdet; dsimp [det3Vec] at hdet; linarith
    unfold tetFinset
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]),
        Finset.card_insert_of_notMem (by simp [h34]),
        Finset.card_singleton]

  have hDTriProps : ∀ τ ∈ dTris,
      τ.1 ≠ τ.2.1 ∧ τ.1 ≠ τ.2.2 ∧ τ.2.1 ≠ τ.2.2 ∧
      (dTriFinset τ).card = 3 ∧ dTriFinset τ ⊆ DVerts := by
    intro τ hτ
    have hdet : 0 < det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) := by
      have hmem : (qPos τ.1, qPos τ.2.1, qPos τ.2.2) ∈
          dTris.map (fun t => (qPos t.1, qPos t.2.1, qPos t.2.2)) :=
        List.mem_map.mpr ⟨τ, hτ, rfl⟩
      exact hSqTri.1 _ hmem
    have h12 : τ.1 ≠ τ.2.1 := by
      intro h; rw [h] at hdet; simp [det2D] at hdet
    have h13 : τ.1 ≠ τ.2.2 := by
      intro h; rw [h] at hdet; simp [det2D] at hdet
    have h23 : τ.2.1 ≠ τ.2.2 := by
      intro h; rw [h] at hdet; dsimp [det2D] at hdet; linarith
    have hcard : (dTriFinset τ).card = 3 := by
      unfold dTriFinset
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]),
          Finset.card_singleton]
    have hsub : dTriFinset τ ⊆ DVerts := by
      intro x hx
      exact (hMemDVerts x).mpr ⟨τ, hτ, hx⟩
    exact ⟨h12, h13, h23, hcard, hsub⟩

  have hSsubsetCard : ∀ {s t : Finset (Fin K₁.n)}, s ⊆ t → s.card < t.card → s ⊂ t :=
    fun hsub hlt => lt_of_le_of_ne hsub (fun heq => by rw [heq] at hlt; omega)

  have hGetElem_congr : ∀ {α : Type} {L₁ L₂ : List α} (h : L₁ = L₂) {i₁ i₂ : ℕ} (hi : i₁ = i₂)
      (h₁ : i₁ < L₁.length) (h₂ : i₂ < L₂.length), L₁[i₁]'h₁ = L₂[i₂]'h₂ := by
    intro α L₁ L₂ h i₁ i₂ hi h₁ h₂; cases h; cases hi; rfl

  have hNodupIdxEq : ∀ {α : Type} {L : List α}, L.Nodup →
      ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), L[i]'hi = L[j]'hj → i = j := by
    intro α L hnd i j hi hj hEq
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    exact Fin.mk.inj (@hinj ⟨i, hi⟩ ⟨j, hj⟩ hEq)

  have hSub12_123 : ∀ (a b c : Fin K₁.n), ({a, b} : Finset (Fin K₁.n)) ⊆ {a, b, c} := by
    intro a b c x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

  have hSub13_123 : ∀ (a b c : Fin K₁.n), ({a, c} : Finset (Fin K₁.n)) ⊆ {a, b, c} := by
    intro a b c x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)

  have hSubPairTriple : ∀ (a b c : Fin K₁.n) (S : Finset (Fin K₁.n)),
      S = {a, b, c} → ({a, b} : Finset (Fin K₁.n)) ⊆ S := by
    rintro a b c _ rfl
    exact hSub12_123 a b c

  have hUnion_append : ∀ (L₁ L₂ : List (R3 × R3 × R3)),
      (⋃ F ∈ L₁ ++ L₂, surfTriHull F) = (⋃ F ∈ L₁, surfTriHull F) ∪ (⋃ F ∈ L₂, surfTriHull F) := by
    intro L₁ L₂
    ext y
    simp only [Set.mem_iUnion, Set.mem_union, List.mem_append]
    exact ⟨fun ⟨F, hF, hy⟩ => hF.elim (fun h1 => Or.inl ⟨F, h1, hy⟩) (fun h2 => Or.inr ⟨F, h2, hy⟩),
           fun h => h.elim (fun ⟨F, h1, hy⟩ => ⟨F, Or.inl h1, hy⟩) (fun ⟨F, h2, hy⟩ => ⟨F, Or.inr h2, hy⟩)⟩

  have hGetD_inter : ∀ (L : List (Finset (Fin K₁.n))) (i j : ℕ)
      (hi : i < L.length) (hj : j < L.length),
      L.getD i ∅ ∩ L.getD j ∅ = L[i]'hi ∩ L[j]'hj := by
    intro L i j hi hj
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]

  have hGetD_or_pair : ∀ (L : List (Finset (Fin K₁.n))) (i j : ℕ)
      (hi : i < L.length) (hj : j < L.length) (A B : Finset (Fin K₁.n)),
      ((L.getD i ∅ = A ∧ L.getD j ∅ = B) ∨ (L.getD i ∅ = B ∧ L.getD j ∅ = A)) ↔
        ((L[i]'hi = A ∧ L[j]'hj = B) ∨ (L[i]'hi = B ∧ L[j]'hj = A)) := by
    intro L i j hi hj A B
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]

  have hMemDrop1 : ∀ {α : Type} (L : List α) (j : ℕ) (hj : j < L.length),
      0 < j → L[j]'hj ∈ L.drop 1 := by
    intro α L j hj hj_pos
    rw [List.mem_iff_getElem]
    refine ⟨j - 1, by rw [List.length_drop]; omega, ?_⟩
    rw [List.getElem_drop]
    exact hGetElem_congr rfl (by omega) _ hj

  have hUniqueSeed : ∀ τ ∈ dTris, ∀ b : Bool,
      (∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets,
        dTriFinset τ ⊆ tetFinset t₁ → sideOfTet t₁ = b →
        dTriFinset τ ⊆ tetFinset t₂ → sideOfTet t₂ = b → t₁ = t₂) ∧
      (∀ t₁ ∈ K₁.tets, dTriFinset τ ⊆ tetFinset t₁ → sideOfTet t₁ = b →
        tetFinset t₁ ∩ DVerts = dTriFinset τ) := by
    intro τ hτ b
    obtain ⟨_, _, _, hcard3, hsubD⟩ := hDTriProps τ hτ
    obtain ⟨hSimp, hNotBdry, _⟩ := hDiskTris τ hτ
    obtain ⟨t_pos, ⟨ht_pos, hsub_pos, hside_pos, hw_pos⟩, _⟩ := hSide.1 τ hτ true
    obtain ⟨t_neg, ⟨ht_neg, hsub_neg, hside_neg, hw_neg⟩, _⟩ := hSide.1 τ hτ false
    have hpos_ne_neg : t_pos ≠ t_neg := by
      intro heq; rw [heq, hside_neg] at hside_pos; exact Bool.noConfusion hside_pos
    let L := K₁.tets.filter (fun t => decide (dTriFinset τ ⊆ tetFinset t))
    have hL_nodup : L.Nodup := (List.Nodup.of_map tetFinset hNodupTets).filter _
    have hlen_or := hFaceDeg (dTriFinset τ) hcard3 hSimp
    have hlen_ne1 : L.length ≠ 1 := fun h1 => hNotBdry ⟨hcard3, h1⟩
    have hlen2 : L.length = 2 := by
      rcases hlen_or with h1 | h2
      · exact absurd h1 hlen_ne1
      · exact h2
    have hpos_L : t_pos ∈ L := List.mem_filter.mpr ⟨ht_pos, decide_eq_true hsub_pos⟩
    have hneg_L : t_neg ∈ L := List.mem_filter.mpr ⟨ht_neg, decide_eq_true hsub_neg⟩
    have hMemTwo : ∀ t ∈ L, t = t_pos ∨ t = t_neg := by
      rcases List.length_eq_two.mp hlen2 with ⟨a, c, hL_eq⟩
      rw [hL_eq] at hL_nodup hpos_L hneg_L
      have hac : a ≠ c := (List.nodup_cons.mp hL_nodup).1 ∘ List.mem_singleton.mpr
      intro t ht
      rw [hL_eq] at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpos_L hneg_L ht
      rcases hpos_L with rfl | rfl <;> rcases hneg_L with h_eq | h_eq
      · exact absurd h_eq.symm hpos_ne_neg
      · subst h_eq; exact ht
      · subst h_eq; exact ht.symm
      · exact absurd h_eq.symm hpos_ne_neg
    have hEqTarget : ∀ t₁ ∈ K₁.tets, dTriFinset τ ⊆ tetFinset t₁ → sideOfTet t₁ = b →
        t₁ = (if b then t_pos else t_neg) := by
      intro t₁ ht₁ hsub₁ hside₁
      have ht₁_L : t₁ ∈ L := List.mem_filter.mpr ⟨ht₁, decide_eq_true hsub₁⟩
      rcases hMemTwo t₁ ht₁_L with rfl | rfl
      · rw [← hside₁, hside_pos]; rfl
      · rw [← hside₁, hside_neg]; rfl
    refine ⟨?_, ?_⟩
    · intro t₁ ht₁ t₂ ht₂ hsub₁ hside₁ hsub₂ hside₂
      rw [hEqTarget t₁ ht₁ hsub₁ hside₁, hEqTarget t₂ ht₂ hsub₂ hside₂]
    · intro t₁ ht₁ hsub₁ hside₁
      have ht₁_eq := hEqTarget t₁ ht₁ hsub₁ hside₁
      ext x
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨hx_tet, hx_D⟩
        by_contra hx_not
        have hx_sdiff : x ∈ tetFinset t₁ \ dTriFinset τ :=
          Finset.mem_sdiff.mpr ⟨hx_tet, hx_not⟩
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at ht₁_eq
          subst ht₁_eq
          exact (hw_neg x hx_sdiff).1 hx_D
        · simp only [↓reduceIte] at ht₁_eq
          subst ht₁_eq
          exact (hw_pos x hx_sdiff).1 hx_D
      · intro hx_tri
        exact ⟨hsub₁ hx_tri, hsubD hx_tri⟩

  have hCent2 : ∀ (u v : Fin K₁.n), u ≠ v →
      finsetCentroid2D qPos {u, v} = (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v := by
    intro u v huv
    unfold finsetCentroid2D
    rw [Finset.card_pair huv, Finset.sum_pair huv]
    ext <;> simp [Prod.smul_fst, Prod.smul_snd] <;> ring

  have hCent3 : ∀ (u w₁ w₂ : Fin K₁.n), u ≠ w₁ → u ≠ w₂ → w₁ ≠ w₂ →
      finsetCentroid2D qPos {u, w₁, w₂} =
        (1 / 3 : ℝ) • qPos u + (1 / 3 : ℝ) • qPos w₁ + (1 / 3 : ℝ) • qPos w₂ := by
    intro u w₁ w₂ hu1 hu2 h12
    have hcard : ({u, w₁, w₂} : Finset (Fin K₁.n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hu1, hu2]),
          Finset.card_insert_of_notMem (by simp [h12]),
          Finset.card_singleton]
    have hsum : ∑ i ∈ ({u, w₁, w₂} : Finset (Fin K₁.n)), qPos i =
        qPos u + (qPos w₁ + qPos w₂) := by
      rw [Finset.sum_insert (by simp [hu1, hu2]),
          Finset.sum_insert (by simp [h12]),
          Finset.sum_singleton]
    unfold finsetCentroid2D
    rw [hcard, hsum]
    ext <;> simp [Prod.smul_fst, Prod.smul_snd] <;> ring

  have hCentDTri : ∀ τ ∈ dTris,
      finsetCentroid2D qPos (dTriFinset τ) = dTriCentroid2D qPos τ := by
    intro τ hτ
    obtain ⟨h12, h13, h23, _, _⟩ := hDTriProps τ hτ
    unfold dTriFinset dTriCentroid2D
    exact hCent3 τ.1 τ.2.1 τ.2.2 h12 h13 h23

  have hClosed_tri : ∀ F : R3 × R3 × R3, IsClosed (surfTriHull F) := by
    intro F
    let K_box : Set (ℝ × (ℝ × ℝ)) :=
      Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    let K_simp : Set (ℝ × (ℝ × ℝ)) :=
      K_box ∩ {p : ℝ × (ℝ × ℝ) | p.1 + p.2.1 + p.2.2 = 1}
    let φ : ℝ × (ℝ × ℝ) → R3 := fun p => p.1 • F.1 + p.2.1 • F.2.1 + p.2.2 • F.2.2
    have hComp_K : IsCompact K_simp := by
      have hComp_box : IsCompact K_box :=
        isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
      have hCl_sum : IsClosed {p : ℝ × (ℝ × ℝ) | p.1 + p.2.1 + p.2.2 = 1} :=
        isClosed_eq
          (((continuous_fst).add (continuous_fst.comp continuous_snd)).add
            (continuous_snd.comp continuous_snd))
          continuous_const
      exact hComp_box.inter_right hCl_sum
    have hCont_φ : Continuous φ :=
      (((continuous_fst).smul continuous_const).add
        ((continuous_fst.comp continuous_snd).smul continuous_const)).add
        ((continuous_snd.comp continuous_snd).smul continuous_const)
    have hHull_eq : surfTriHull F = φ '' K_simp := by
      unfold surfTriHull surfTriVerts
      refine Set.Subset.antisymm ?_ ?_
      · have hSubF : ({F.1, F.2.1, F.2.2} : Set R3) ⊆ φ '' K_simp := by
          rintro x (rfl | rfl | rfl)
          · refine ⟨(1, (0, 0)), ⟨⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩,
              by norm_num⟩, ?_⟩
            dsimp [φ]; simp
          · refine ⟨(0, (1, 0)), ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩,
              by norm_num⟩, ?_⟩
            dsimp [φ]; simp
          · refine ⟨(0, (0, 1)), ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩,
              by norm_num⟩, ?_⟩
            dsimp [φ]; simp
        have hConv_img : Convex ℝ (φ '' K_simp) := by
          rintro _ ⟨⟨a₁, b₁, c₁⟩, ⟨⟨⟨ha₁0, _⟩, ⟨hb₁0, _⟩, ⟨hc₁0, _⟩⟩, hsum₁⟩, rfl⟩
                 _ ⟨⟨a₂, b₂, c₂⟩, ⟨⟨⟨ha₂0, _⟩, ⟨hb₂0, _⟩, ⟨hc₂0, _⟩⟩, hsum₂⟩, rfl⟩
                 r₁ r₂ hr₁ hr₂ hrsum
          have hsum₁' : a₁ + b₁ + c₁ = 1 := hsum₁
          have hsum₂' : a₂ + b₂ + c₂ = 1 := hsum₂
          refine ⟨(r₁ * a₁ + r₂ * a₂, (r₁ * b₁ + r₂ * b₂, r₁ * c₁ + r₂ * c₂)),
            ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩,
              by change (r₁ * a₁ + r₂ * a₂) + (r₁ * b₁ + r₂ * b₂) + (r₁ * c₁ + r₂ * c₂) = 1; nlinarith⟩, ?_⟩
          dsimp [φ]
          module
        exact convexHull_min hSubF hConv_img
      · rintro _ ⟨⟨a, b, c⟩, ⟨⟨⟨ha0, _⟩, ⟨hb0, _⟩, ⟨hc0, _⟩⟩, hsum⟩, rfl⟩
        have hsum' : a + b + c = 1 := hsum
        have h1 : F.1 ∈ convexHull ℝ ({F.1, F.2.1, F.2.2} : Set R3) :=
          subset_convexHull ℝ _ (by simp)
        have h2 : F.2.1 ∈ convexHull ℝ ({F.1, F.2.1, F.2.2} : Set R3) :=
          subset_convexHull ℝ _ (by simp)
        have h3 : F.2.2 ∈ convexHull ℝ ({F.1, F.2.1, F.2.2} : Set R3) :=
          subset_convexHull ℝ _ (by simp)
        have hConvH := convex_convexHull ℝ ({F.1, F.2.1, F.2.2} : Set R3)
        dsimp [φ]
        rcases eq_or_lt_of_le (add_nonneg hb0 hc0) with hbc0 | hbc_pos
        · have hb_eq : b = 0 := by linarith
          have hc_eq : c = 0 := by linarith
          have ha_eq : a = 1 := by linarith
          rw [ha_eq, hb_eq, hc_eq]
          simpa using h1
        · have hbc_ne : b + c ≠ 0 := ne_of_gt hbc_pos
          let q : R3 := (b / (b + c)) • F.2.1 + (c / (b + c)) • F.2.2
          have hq : q ∈ convexHull ℝ ({F.1, F.2.1, F.2.2} : Set R3) :=
            hConvH h2 h3 (div_nonneg hb0 (le_of_lt hbc_pos)) (div_nonneg hc0 (le_of_lt hbc_pos))
              (by rw [← add_div, div_self hbc_ne])
          have hcomb : a • F.1 + (b + c) • q ∈ convexHull ℝ ({F.1, F.2.1, F.2.2} : Set R3) :=
            hConvH h1 hq ha0 (le_of_lt hbc_pos) (by linarith)
          have hEqVec : a • F.1 + b • F.2.1 + c • F.2.2 = a • F.1 + (b + c) • q := by
            dsimp only [q]
            rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbc_ne,
                mul_div_cancel₀ _ hbc_ne, ← add_assoc]
          rwa [hEqVec]
    rw [hHull_eq]
    exact (hComp_K.image hCont_φ).isClosed

  have hClosed_list : ∀ L : List (R3 × R3 × R3), IsClosed (⋃ F ∈ L, surfTriHull F) := by
    intro L
    induction L with
    | nil => simp
    | cons F rest ih =>
      have hEq : (⋃ x ∈ F :: rest, surfTriHull x) = surfTriHull F ∪ (⋃ x ∈ rest, surfTriHull x) := by
        ext y; simp
      rw [hEq]
      exact (hClosed_tri F).union ih

  have hConvHull3_2D : ∀ (A B C : ℝ × ℝ) (μ₀ μ₁ μ₂ : ℝ),
      0 ≤ μ₀ → 0 ≤ μ₁ → 0 ≤ μ₂ → μ₀ + μ₁ + μ₂ = 1 →
      μ₀ • A + μ₁ • B + μ₂ • C ∈ triHull2D (A, B, C) := by
    intro A B C μ₀ μ₁ μ₂ h0 h1 h2 hsum
    unfold triHull2D
    have hA : A ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
    have hB : B ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
    have hC : C ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
    have hConv := convex_convexHull ℝ ({A, B, C} : Set (ℝ × ℝ))
    rcases eq_or_lt_of_le (add_nonneg h1 h2) with h12_zero | h12_pos
    · have h1_eq : μ₁ = 0 := by linarith
      have h2_eq : μ₂ = 0 := by linarith
      have h0_eq : μ₀ = 1 := by linarith
      rw [h0_eq, h1_eq, h2_eq]
      simpa using hA
    · have h12_ne : μ₁ + μ₂ ≠ 0 := ne_of_gt h12_pos
      let q : ℝ × ℝ := (μ₁ / (μ₁ + μ₂)) • B + (μ₂ / (μ₁ + μ₂)) • C
      have hq : q ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) :=
        hConv hB hC (div_nonneg h1 (le_of_lt h12_pos)) (div_nonneg h2 (le_of_lt h12_pos))
          (by rw [← add_div, div_self h12_ne])
      have hcomb := hConv hA hq h0 (le_of_lt h12_pos) (by linarith)
      have hEq : μ₀ • A + μ₁ • B + μ₂ • C = μ₀ • A + (μ₁ + μ₂) • q := by
        dsimp only [q]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12_ne,
            mul_div_cancel₀ _ h12_ne, ← add_assoc]
      rwa [hEq]

  have hPosToTriInt : ∀ (A B C : ℝ × ℝ) (μ₀ μ₁ μ₂ : ℝ),
      det2D (B - A) (C - A) ≠ 0 →
      0 < μ₀ → 0 < μ₁ → 0 < μ₂ → μ₀ + μ₁ + μ₂ = 1 →
      μ₀ • A + μ₁ • B + μ₂ • C ∈ triInt2D (A, B, C) := by
    intro A B C μ₀ μ₁ μ₂ hdet h0 h1 h2 hsum
    refine ⟨hConvHull3_2D A B C μ₀ μ₁ μ₂ (le_of_lt h0) (le_of_lt h1) (le_of_lt h2) hsum, ?_⟩
    unfold triEdges2D
    rintro ((hAB | hBC) | hCA)
    · rcases hAB with ⟨a, b, _, _, hab, hEq⟩
      have hrel : det2D (B - A) ((μ₀ • A + μ₁ • B + μ₂ • C) - A) =
          det2D (B - A) ((a • A + b • B) - A) := by rw [hEq]
      have hL : det2D (B - A) ((μ₀ • A + μ₁ • B + μ₂ • C) - A) = μ₂ * det2D (B - A) (C - A) := by
        have hμ₀ : μ₀ = 1 - μ₁ - μ₂ := by linarith
        rw [hμ₀]; dsimp [det2D]; ring
      have hR : det2D (B - A) ((a • A + b • B) - A) = 0 := by
        have ha : a = 1 - b := by linarith
        rw [ha]; dsimp [det2D]; ring
      rw [hL, hR] at hrel
      exact absurd (mul_eq_zero.mp hrel) (by push_neg; exact ⟨ne_of_gt h2, hdet⟩)
    · rcases hBC with ⟨a, b, _, _, hab, hEq⟩
      have hrel : det2D (C - B) ((μ₀ • A + μ₁ • B + μ₂ • C) - B) =
          det2D (C - B) ((a • B + b • C) - B) := by rw [hEq]
      have hL : det2D (C - B) ((μ₀ • A + μ₁ • B + μ₂ • C) - B) = μ₀ * det2D (B - A) (C - A) := by
        have hμ₁ : μ₁ = 1 - μ₀ - μ₂ := by linarith
        rw [hμ₁]; dsimp [det2D]; ring
      have hR : det2D (C - B) ((a • B + b • C) - B) = 0 := by
        have ha : a = 1 - b := by linarith
        rw [ha]; dsimp [det2D]; ring
      rw [hL, hR] at hrel
      exact absurd (mul_eq_zero.mp hrel) (by push_neg; exact ⟨ne_of_gt h0, hdet⟩)
    · rcases hCA with ⟨a, b, _, _, hab, hEq⟩
      have hrel : det2D ((μ₀ • A + μ₁ • B + μ₂ • C) - A) (C - A) =
          det2D ((a • C + b • A) - A) (C - A) := by rw [hEq]
      have hL : det2D ((μ₀ • A + μ₁ • B + μ₂ • C) - A) (C - A) = μ₁ * det2D (B - A) (C - A) := by
        have hμ₀ : μ₀ = 1 - μ₁ - μ₂ := by linarith
        rw [hμ₀]; dsimp [det2D]; ring
      have hR : det2D ((a • C + b • A) - A) (C - A) = 0 := by
        have hb : b = 1 - a := by linarith
        rw [hb]; dsimp [det2D]; ring
      rw [hL, hR] at hrel
      exact absurd (mul_eq_zero.mp hrel) (by push_neg; exact ⟨ne_of_gt h1, hdet⟩)

  have hSymPairwise_append : ∀ {α : Type} (R : α → α → Prop),
      (∀ x y, R x y → R y x) →
      ∀ (L₁ L₂ : List α),
        (∀ i j : Fin L₁.length, i ≠ j → R (L₁[i.val]'i.isLt) (L₁[j.val]'j.isLt)) →
        (∀ i j : Fin L₂.length, i ≠ j → R (L₂[i.val]'i.isLt) (L₂[j.val]'j.isLt)) →
        (∀ x ∈ L₁, ∀ y ∈ L₂, R x y) →
        ∀ i j : Fin (L₁ ++ L₂).length, i ≠ j →
          R ((L₁ ++ L₂)[i.val]'i.isLt) ((L₁ ++ L₂)[j.val]'j.isLt) := by
    intro α R hSym L₁ L₂ h₁ h₂ hCross i j hij
    have hi_len : i.val < L₁.length + L₂.length := by simpa [List.length_append] using i.isLt
    have hj_len : j.val < L₁.length + L₂.length := by simpa [List.length_append] using j.isLt
    by_cases hi : i.val < L₁.length <;> by_cases hj : j.val < L₁.length
    · rw [List.getElem_append_left hi, List.getElem_append_left hj]
      exact h₁ ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
    · rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
      exact hCross _ (List.getElem_mem _) _ (List.getElem_mem _)
    · rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
      exact hSym _ _ (hCross _ (List.getElem_mem _) _ (List.getElem_mem _))
    · have hi2 : i.val - L₁.length < L₂.length := by omega
      have hj2 : j.val - L₁.length < L₂.length := by omega
      rw [List.getElem_append_right (Nat.le_of_not_lt hi),
          List.getElem_append_right (Nat.le_of_not_lt hj)]
      refine h₂ ⟨i.val - L₁.length, hi2⟩ ⟨j.val - L₁.length, hj2⟩ (fun h => ?_)
      have hval : i.val - L₁.length = j.val - L₁.length := Fin.mk.inj h
      exact hij (Fin.ext (by omega))

  have hSymPairwise_flatMap : ∀ {α : Type} (R : α → α → Prop),
      (∀ x y, R x y → R y x) →
      ∀ (M : ℕ) (f : ℕ → List α),
        (∀ r < M, ∀ i j : Fin (f r).length, i ≠ j →
          R ((f r)[i.val]'i.isLt) ((f r)[j.val]'j.isLt)) →
        (∀ r₁ < M, ∀ r₂ < M, r₁ ≠ r₂ → ∀ x ∈ f r₁, ∀ y ∈ f r₂, R x y) →
        ∀ i j : Fin ((List.range M).flatMap f).length, i ≠ j →
          R (((List.range M).flatMap f)[i.val]'i.isLt)
            (((List.range M).flatMap f)[j.val]'j.isLt) := by
    intro α R hSym M f hIn hBetween
    induction M with
    | zero =>
      intro i
      exact Fin.elim0 i
    | succ m ih =>
      have hEq : (List.range (m + 1)).flatMap f = (List.range m).flatMap f ++ f m := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil]
      intro i j hij
      have hi_lt : i.val < ((List.range m).flatMap f ++ f m).length :=
        Nat.lt_of_lt_of_eq i.isLt (congrArg List.length hEq)
      have hj_lt : j.val < ((List.range m).flatMap f ++ f m).length :=
        Nat.lt_of_lt_of_eq j.isLt (congrArg List.length hEq)
      let i' : Fin ((List.range m).flatMap f ++ f m).length := ⟨i.val, hi_lt⟩
      let j' : Fin ((List.range m).flatMap f ++ f m).length := ⟨j.val, hj_lt⟩
      have hij' : i' ≠ j' := fun h => hij (Fin.ext (Fin.mk.inj h))
      rw [hGetElem_congr hEq rfl i.isLt hi_lt, hGetElem_congr hEq rfl j.isLt hj_lt]
      refine hSymPairwise_append R hSym _ _
        (ih (fun r hr => hIn r (by omega)) (fun r₁ hr₁ r₂ hr₂ hne => hBetween r₁ (by omega) r₂ (by omega) hne))
        (hIn m (by omega)) ?_ i' j' hij'
      intro x hx y hy
      rcases List.mem_flatMap.mp hx with ⟨r, hr_mem, hxr⟩
      have hr_lt : r < m := List.mem_range.mp hr_mem
      exact hBetween r (by omega) m (by omega) (by omega) x hxr y hy

  have hNodup_flatMap : ∀ {α : Type} (M : ℕ) (f : ℕ → List α),
      (∀ r < M, (f r).Nodup) →
      (∀ r₁ < M, ∀ r₂ < M, r₁ ≠ r₂ → ∀ x ∈ f r₁, x ∉ f r₂) →
      ((List.range M).flatMap f).Nodup := by
    intro α M f hNd hDisj
    induction M with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine List.Nodup.append
        (ih (fun r hr => hNd r (by omega))
            (fun r₁ hr₁ r₂ hr₂ hne => hDisj r₁ (by omega) r₂ (by omega) hne))
        (hNd m (by omega)) ?_
      intro x hx hy
      rcases List.mem_flatMap.mp hx with ⟨r, hr_mem, hxr⟩
      have hr_lt : r < m := List.mem_range.mp hr_mem
      exact hDisj r (by omega) m (by omega) (by omega) x hxr hy

  have hChain_append : ∀ {α : Type} (Rel : α → α → Prop) (L₁ L₂ : List α)
      (hpos₁ : 0 < L₁.length) (hpos₂ : 0 < L₂.length),
      (∀ k : ℕ, ∀ hk : k + 1 < L₁.length, Rel (L₁[k]'(Nat.lt_of_succ_lt hk)) (L₁[k + 1]'hk)) →
      (∀ k : ℕ, ∀ hk : k + 1 < L₂.length, Rel (L₂[k]'(Nat.lt_of_succ_lt hk)) (L₂[k + 1]'hk)) →
      Rel (L₁[L₁.length - 1]'(Nat.sub_lt hpos₁ Nat.zero_lt_one)) (L₂[0]'hpos₂) →
      0 < (L₁ ++ L₂).length ∧
      (∀ h0 : 0 < (L₁ ++ L₂).length, (L₁ ++ L₂)[0]'h0 = L₁[0]'hpos₁) ∧
      (∀ hL : (L₁ ++ L₂).length - 1 < (L₁ ++ L₂).length,
        (L₁ ++ L₂)[(L₁ ++ L₂).length - 1]'hL = L₂[L₂.length - 1]'(Nat.sub_lt hpos₂ Nat.zero_lt_one)) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < (L₁ ++ L₂).length,
        Rel ((L₁ ++ L₂)[k]'(Nat.lt_of_succ_lt hk)) ((L₁ ++ L₂)[k + 1]'hk)) := by
    intro α Rel L₁ L₂ hpos₁ hpos₂ hc₁ hc₂ hlink
    have hlen : (L₁ ++ L₂).length = L₁.length + L₂.length := List.length_append
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro h0
      exact List.getElem_append_left hpos₁
    · intro hL
      rw [List.getElem_append_right (by omega)]
      exact hGetElem_congr rfl (by omega) _ _
    · intro k hk
      by_cases hk1 : k + 1 < L₁.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hk1]
        exact hc₁ k hk1
      · by_cases hk_eq : k + 1 = L₁.length
        · have hk_lt : k < L₁.length := by omega
          rw [List.getElem_append_left hk_lt, List.getElem_append_right (by omega)]
          have h1 : k = L₁.length - 1 := by omega
          have h2 : k + 1 - L₁.length = 0 := by omega
          rw [hGetElem_congr rfl h1 hk_lt (Nat.sub_lt hpos₁ Nat.zero_lt_one),
              hGetElem_congr rfl h2 _ hpos₂]
          exact hlink
        · have hk_ge : L₁.length ≤ k := by omega
          rw [List.getElem_append_right hk_ge, List.getElem_append_right (by omega)]
          have hk2 : (k - L₁.length) + 1 < L₂.length := by omega
          have hidx : k + 1 - L₁.length = (k - L₁.length) + 1 := by omega
          simpa only [hidx] using hc₂ (k - L₁.length) hk2

  have hChain_flatMap : ∀ {α : Type} (Rel : α → α → Prop) (M : ℕ) (f : ℕ → List α)
      (hM : 0 < M) (hPos : ∀ r < M, 0 < (f r).length),
      (∀ r < M, ∀ k : ℕ, ∀ hk : k + 1 < (f r).length,
        Rel ((f r)[k]'(Nat.lt_of_succ_lt hk)) ((f r)[k + 1]'hk)) →
      (∀ r : ℕ, ∀ hr : r + 1 < M,
        Rel ((f r)[(f r).length - 1]'(Nat.sub_lt (hPos r (Nat.lt_of_succ_lt hr)) Nat.zero_lt_one))
            ((f (r + 1))[0]'(hPos (r + 1) hr))) →
      0 < ((List.range M).flatMap f).length ∧
      (∀ h0 : 0 < ((List.range M).flatMap f).length,
        ((List.range M).flatMap f)[0]'h0 = (f 0)[0]'(hPos 0 hM)) ∧
      (∀ hL : ((List.range M).flatMap f).length - 1 < ((List.range M).flatMap f).length,
        ((List.range M).flatMap f)[((List.range M).flatMap f).length - 1]'hL =
          (f (M - 1))[(f (M - 1)).length - 1]'(Nat.sub_lt
            (hPos (M - 1) (Nat.sub_lt hM Nat.zero_lt_one)) Nat.zero_lt_one)) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < ((List.range M).flatMap f).length,
        Rel (((List.range M).flatMap f)[k]'(Nat.lt_of_succ_lt hk))
            (((List.range M).flatMap f)[k + 1]'hk)) := by
    intro α Rel M f hM hPos hCh hLink
    induction M with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        have hEq : (List.range 1).flatMap f = f 0 := by simp
        refine ⟨by rw [hEq]; exact hPos 0 (by omega), ?_, ?_, ?_⟩
        · intro h0
          exact hGetElem_congr hEq rfl h0 (hPos 0 (by omega))
        · intro hL
          exact hGetElem_congr hEq (by rw [hEq]) hL _
        · intro k hk
          have hk' : k + 1 < (f 0).length := Nat.lt_of_lt_of_eq hk (congrArg List.length hEq)
          rw [hGetElem_congr hEq rfl (Nat.lt_of_succ_lt hk) (Nat.lt_of_succ_lt hk'),
              hGetElem_congr hEq rfl hk hk']
          exact hCh 0 (by omega) k hk'
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        obtain ⟨hL_pos, hL_first, hL_last, hL_ch⟩ :=
          ih hm_pos (fun r hr => hPos r (by omega))
            (fun r hr => hCh r (by omega))
            (fun r hr => hLink r (by omega))
        have hEq : (List.range (m + 1)).flatMap f = (List.range m).flatMap f ++ f m := by
          rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil]
        have hLink_m : Rel (((List.range m).flatMap f)[((List.range m).flatMap f).length - 1]'(Nat.sub_lt hL_pos Nat.zero_lt_one))
            ((f m)[0]'(hPos m (by omega))) := by
          rw [hL_last (Nat.sub_lt hL_pos Nat.zero_lt_one)]
          have hm1 : m - 1 + 1 = m := by omega
          have harg := hLink (m - 1) (by omega)
          rwa [show ((f (m - 1 + 1))[0]'(hPos (m - 1 + 1) (by omega))) =
            ((f m)[0]'(hPos m (by omega))) by congr 2] at harg
        obtain ⟨hApp_pos, hApp_first, hApp_last, hApp_ch⟩ :=
          hChain_append Rel ((List.range m).flatMap f) (f m) hL_pos (hPos m (by omega))
            hL_ch (hCh m (by omega)) hLink_m
        refine ⟨by rwa [hEq], ?_, ?_, ?_⟩
        · intro h0
          have h0' : 0 < ((List.range m).flatMap f ++ f m).length :=
            Nat.lt_of_lt_of_eq h0 (congrArg List.length hEq)
          rw [hGetElem_congr hEq rfl h0 h0', hApp_first h0', hL_first hL_pos]
        · intro hL
          have hL' : ((List.range m).flatMap f ++ f m).length - 1 <
              ((List.range m).flatMap f ++ f m).length := by rw [← hEq]; exact hL
          rw [hGetElem_congr hEq (by rw [hEq]) hL hL', hApp_last hL']
          simp only [Nat.add_sub_cancel]
        · intro k hk
          have hk' : k + 1 < ((List.range m).flatMap f ++ f m).length :=
            Nat.lt_of_lt_of_eq hk (congrArg List.length hEq)
          rw [hGetElem_congr hEq rfl (Nat.lt_of_succ_lt hk) (Nat.lt_of_succ_lt hk'),
              hGetElem_congr hEq rfl hk hk']
          exact hApp_ch k hk'

  have hExistsUnique_append_left : ∀ {α : Type} (Q : α → Prop) (L₁ L₂ : List α),
      (∃! i : Fin L₁.length, Q (L₁[i.val]'i.isLt)) →
      (∀ y ∈ L₂, ¬ Q y) →
      ∃! k : Fin (L₁ ++ L₂).length, Q ((L₁ ++ L₂)[k.val]'k.isLt) := by
    intro α Q L₁ L₂ ⟨i₀, hi₀, huniq⟩ hNo₂
    have hi₀_app : i₀.val < (L₁ ++ L₂).length := by rw [List.length_append]; omega
    refine ⟨⟨i₀.val, hi₀_app⟩, ?_, ?_⟩
    · dsimp only
      rw [List.getElem_append_left i₀.isLt]
      exact hi₀
    · intro k hk
      by_cases hk_lt : k.val < L₁.length
      · rw [List.getElem_append_left hk_lt] at hk
        have heq := huniq ⟨k.val, hk_lt⟩ hk
        exact Fin.ext (Fin.mk.inj heq)
      · rw [List.getElem_append_right (Nat.le_of_not_lt hk_lt)] at hk
        exact absurd hk (hNo₂ _ (List.getElem_mem _))

  have hExistsUnique_append_right : ∀ {α : Type} (Q : α → Prop) (L₁ L₂ : List α),
      (∀ x ∈ L₁, ¬ Q x) →
      (∃! j : Fin L₂.length, Q (L₂[j.val]'j.isLt)) →
      ∃! k : Fin (L₁ ++ L₂).length, Q ((L₁ ++ L₂)[k.val]'k.isLt) := by
    intro α Q L₁ L₂ hNo₁ ⟨j₀, hj₀, huniq⟩
    have hj₀_app : L₁.length + j₀.val < (L₁ ++ L₂).length := by rw [List.length_append]; omega
    refine ⟨⟨L₁.length + j₀.val, hj₀_app⟩, ?_, ?_⟩
    · dsimp only
      rw [List.getElem_append_right (by omega)]
      simpa only [Nat.add_sub_cancel_left] using hj₀
    · intro k hk
      by_cases hk_lt : k.val < L₁.length
      · rw [List.getElem_append_left hk_lt] at hk
        exact absurd hk (hNo₁ _ (List.getElem_mem _))
      · rw [List.getElem_append_right (Nat.le_of_not_lt hk_lt)] at hk
        have hk_len : k.val < L₁.length + L₂.length := by simpa [List.length_append] using k.isLt
        have hk2 : k.val - L₁.length < L₂.length := by omega
        have heq := huniq ⟨k.val - L₁.length, hk2⟩ hk
        have hval : k.val - L₁.length = j₀.val := Fin.mk.inj heq
        exact Fin.ext (by dsimp only; omega)

  have hExistsUnique_flatMap : ∀ {α : Type} (Q : α → Prop) (M : ℕ) (f : ℕ → List α),
      (∃ r₀ < M,
        (∃! i : Fin (f r₀).length, Q ((f r₀)[i.val]'i.isLt)) ∧
        (∀ r < M, r ≠ r₀ → ∀ x ∈ f r, ¬ Q x)) →
      ∃! k : Fin ((List.range M).flatMap f).length,
        Q (((List.range M).flatMap f)[k.val]'k.isLt) := by
    intro α Q M f ⟨r₀, hr₀, hU, hNo⟩
    induction M with
    | zero => omega
    | succ m ih =>
      have hEq : (List.range (m + 1)).flatMap f = (List.range m).flatMap f ++ f m := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil]
      suffices hApp : ∃! k : Fin ((List.range m).flatMap f ++ f m).length,
          Q (((List.range m).flatMap f ++ f m)[k.val]'k.isLt) by
        obtain ⟨k₀, hk₀, huniq⟩ := hApp
        have hk₀_lt : k₀.val < ((List.range (m + 1)).flatMap f).length :=
          Nat.lt_of_lt_of_eq k₀.isLt (congrArg List.length hEq.symm)
        refine ⟨⟨k₀.val, hk₀_lt⟩, ?_, ?_⟩
        · dsimp only
          rw [hGetElem_congr hEq rfl hk₀_lt k₀.isLt]
          exact hk₀
        · intro k hk
          have hk_lt : k.val < ((List.range m).flatMap f ++ f m).length :=
            Nat.lt_of_lt_of_eq k.isLt (congrArg List.length hEq)
          rw [hGetElem_congr hEq rfl k.isLt hk_lt] at hk
          have heq := huniq ⟨k.val, hk_lt⟩ hk
          exact Fin.ext (Fin.mk.inj heq)
      by_cases hrm : r₀ = m
      · subst hrm
        refine hExistsUnique_append_right Q _ _ ?_ hU
        intro x hx
        rcases List.mem_flatMap.mp hx with ⟨r, hr_mem, hxr⟩
        exact hNo r (by have := List.mem_range.mp hr_mem; omega) (by have := List.mem_range.mp hr_mem; omega) x hxr
      · have hr₀_lt : r₀ < m := by omega
        refine hExistsUnique_append_left Q _ _
          (ih hr₀_lt (fun r hr hne => hNo r (by omega) hne))
          (hNo m (by omega) (Ne.symm hrm))

  let wallSecTris := wallSecTrisDef K₁ DVerts qPos sideOfTet dStarVerts
  let rimSecSegs := rimSecSegsDef K₁ DVerts qPos sideOfTet dStarVerts
  let wallTris := wallTrisDef K₁ DVerts qPos sideOfTet dStarVerts
  let rimSegs := rimSegsDef K₁ DVerts qPos sideOfTet dStarVerts
  let Ψ_wall := wallPsiDef K₁ DVerts qPos dTris sideOfTet

  have hRectInst : ∀ u ∈ DVerts, ∀ b : Bool, ∀ τ ∈ dTris, u ∈ dTriFinset τ →
      ∀ v ∈ dTriFinset τ \ {u},
        let m_e := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v
        let c_τ := dTriCentroid2D qPos τ
        let z_b : ℝ := if b then 1 else -1
        let O_u := BraidClosure.mkR3 (qPos u).1 (qPos u).2 0
        let W := edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b
        let N := W.length - 1
        let R_rect : Set R3 :=
          {y : R3 | (y 0, y 1) ∈ segment ℝ m_e c_τ ∧
            (if b then 0 ≤ y 2 ∧ y 2 ≤ 1 else -1 ≤ y 2 ∧ y 2 ≤ 0)}
        let tris := rectWallFanTris O_u m_e c_τ z_b N
        let Φ := rectWallFanEval K₁.n m_e c_τ z_b {u, v} (dTriFinset τ) W
        R_rect = (⋃ F ∈ tris, surfTriHull F) ∧
        Continuous Φ ∧
        (∀ F ∈ tris,
          0 < tetDet (O_u, F.1, F.2.1, F.2.2) ∧
          (∀ x ∈ interior (polyCellSet (tetCell (O_u, F.1, F.2.1, F.2.2))),
            ∃ μ₀ μ₁ μ₂ : ℝ, 0 < μ₀ ∧ 0 < μ₁ ∧ 0 < μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
              (x 0, x 1) = μ₀ • qPos u + μ₁ • m_e + μ₂ • c_τ ∧ |x 2| < μ₁ + μ₂) ∧
          (∃ A : R3 →ᵃ[ℝ] (Fin K₁.n → ℝ), Set.EqOn Φ A (surfTriHull F)) ∧
          (∃ s₂ s₃ : Finset (Fin K₁.n),
            ((s₂ = dTriFinset τ ∧ s₃ = W.getD N ∅) ∨
             ∃ k : ℕ, ∃ hk : k + 1 < W.length,
               ((s₂ = W[k]'(Nat.lt_of_succ_lt hk) ∧ s₃ = W[k + 1]'hk) ∨
                (s₂ = W[k + 1]'hk ∧ s₃ = W[k]'(Nat.lt_of_succ_lt hk)))) ∧
            ({u, v} : Finset (Fin K₁.n)) ⊂ s₂ ∧ s₂ ⊂ s₃ ∧
            Φ '' (surfTriHull F) ⊆
              convexHull ℝ ({simpBarycenter K₁.n {u, v}, simpBarycenter K₁.n s₂,
                simpBarycenter K₁.n s₃} : Set (Fin K₁.n → ℝ)))) ∧
        (∀ i j : Fin tris.length, i ≠ j →
          Disjoint
            (interior (polyCellSet (tetCell (O_u,
              (tris[i.val]'i.isLt).1, (tris[i.val]'i.isLt).2.1, (tris[i.val]'i.isLt).2.2))))
            (interior (polyCellSet (tetCell (O_u,
              (tris[j.val]'j.isLt).1, (tris[j.val]'j.isLt).2.1, (tris[j.val]'j.isLt).2.2))))) ∧
        (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          let p := (1 - lam) • m_e + lam • c_τ
          let y := BraidClosure.mkR3 p.1 p.2 (t * z_b)
          (t ≤ lam →
            Φ y = (1 - lam) • simpBarycenter K₁.n {u, v} +
              (lam - t) • simpBarycenter K₁.n (dTriFinset τ) +
              t • simpBarycenter K₁.n (W.getD N ∅)) ∧
          (lam < t →
            ∃ k : ℕ, ∃ hk : k + 1 < W.length,
              (k : ℝ) * t ≤ (N : ℝ) * lam ∧ (N : ℝ) * lam ≤ ((k + 1 : ℕ) : ℝ) * t ∧
              Φ y = (1 - t) • simpBarycenter K₁.n {u, v} +
                ((N : ℝ) * lam - (k : ℝ) * t) • simpBarycenter K₁.n (W[k + 1]'hk) +
                (((k + 1 : ℕ) : ℝ) * t - (N : ℝ) * lam) •
                  simpBarycenter K₁.n (W[k]'(Nat.lt_of_succ_lt hk)))) ∧
        (∀ lam ∈ Set.Icc (0 : ℝ) 1,
          let p := (1 - lam) • m_e + lam • c_τ
          Φ (BraidClosure.mkR3 p.1 p.2 0) =
            (1 - lam) • simpBarycenter K₁.n {u, v} + lam • simpBarycenter K₁.n (dTriFinset τ)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          Φ (BraidClosure.mkR3 m_e.1 m_e.2 (t * z_b)) =
            (1 - t) • simpBarycenter K₁.n {u, v} + t • simpBarycenter K₁.n (W.headD ∅) ∧
          Φ (BraidClosure.mkR3 c_τ.1 c_τ.2 (t * z_b)) =
            (1 - t) • simpBarycenter K₁.n (dTriFinset τ) + t • simpBarycenter K₁.n (W.getD N ∅)) ∧
        (∀ k : ℕ, ∀ hk : k + 1 < W.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
          let p := (1 - α) • wallFanPt2D m_e c_τ N k + α • wallFanPt2D m_e c_τ N (k + 1)
          Φ (BraidClosure.mkR3 p.1 p.2 z_b) =
            (1 - α) • simpBarycenter K₁.n (W[k]'(Nat.lt_of_succ_lt hk)) +
            α • simpBarycenter K₁.n (W[k + 1]'hk)) := by
    intro u hu b τ hτ huτ v hv_sdiff
    obtain ⟨_, _, _, hcard_τ, hsubD_τ⟩ := hDTriProps τ hτ
    have hv_mem : v ∈ dTriFinset τ := (Finset.mem_sdiff.mp hv_sdiff).1
    have hvu : v ≠ u := fun h => (Finset.mem_sdiff.mp hv_sdiff).2 (Finset.mem_singleton.mpr h)
    have huv : u ≠ v := hvu.symm
    have hvD : v ∈ DVerts := hsubD_τ hv_mem
    have he_sub : ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have he_card : ({u, v} : Finset (Fin K₁.n)).card = 2 := Finset.card_pair huv
    have he_ssub : ({u, v} : Finset (Fin K₁.n)) ⊂ dTriFinset τ :=
      hSsubsetCard he_sub (by omega)
    obtain ⟨hW_len, hW_nd, hW_last, hW_adj, hW_elt, _, _⟩ :=
      hChains u hu v hvD huv τ hτ he_sub b
    have hdet_ne : det2D (((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v) - qPos u)
        (dTriCentroid2D qPos τ - qPos u) ≠ 0 :=
      ((hStar2D u hu).1 τ hτ huτ v hv_sdiff).1
    have hzb_or : (if b then (1 : ℝ) else -1) = 1 ∨ (if b then (1 : ℝ) else -1) = -1 := by
      cases b <;> simp
    have hW_ne : ∀ s ∈ edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b,
        s ≠ {u, v} ∧ s ≠ dTriFinset τ := by
      intro s hs
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
      have hcard_34 : (edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b)[j].card = 3 ∨
          (edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b)[j].card = 4 := by
        by_cases hj1 : j + 1 < (edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b).length
        · rcases (hW_adj j hj1).1 with ⟨hc3, _, _⟩ | ⟨hc4, _, _⟩
          · exact Or.inl hc3
          · exact Or.inr hc4
        · have hj_pos : 0 < j := by omega
          rcases (hW_adj (j - 1) (by omega)).1 with ⟨_, hc4, _⟩ | ⟨_, hc3, _⟩
          · right; simpa only [show j - 1 + 1 = j by omega] using hc4
          · left; simpa only [show j - 1 + 1 = j by omega] using hc3
      refine ⟨?_, ?_⟩
      · intro hEq; rw [hEq, he_card] at hcard_34; omega
      · rcases hcard_34 with hc3 | hc4
        · obtain ⟨w, hwNotD, hw_eq⟩ := (hW_elt ⟨j, hj⟩).1 hc3
          intro hEq
          have hw_in : w ∈ dTriFinset τ := by rw [← hEq, hw_eq]; simp
          exact hwNotD (hsubD_τ hw_in)
        · intro hEq; rw [hEq, hcard_τ] at hc4; omega
    have hW_step : ∀ k : ℕ, ∀ hk : k + 1 < (edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b).length,
        let W := edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b
        let s_a := W[k]'(Nat.lt_of_succ_lt hk)
        let s_b := W[k + 1]'hk
        (s_a.card = 3 ∧ s_b.card = 4 ∧ ({u, v} : Finset (Fin K₁.n)) ⊂ s_a ∧ s_a ⊂ s_b) ∨
        (s_a.card = 4 ∧ s_b.card = 3 ∧ ({u, v} : Finset (Fin K₁.n)) ⊂ s_b ∧ s_b ⊂ s_a) := by
      intro k hk
      obtain ⟨h34, _, _, _, he_tet, _, w_int, _, _, h_inter⟩ := hW_adj k hk
      rcases h34 with ⟨hc3, hc4, hss⟩ | ⟨hc4, hc3, hss⟩
      · left
        have hsa_eq : (edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b)[k]'(Nat.lt_of_succ_lt hk) = {u, v, w_int} := by
          rw [← Finset.inter_eq_left.mpr hss.1, h_inter]
        exact ⟨hc3, hc4, hSsubsetCard (hSubPairTriple u v w_int _ hsa_eq) (by omega), hss⟩
      · right
        have hsb_eq : (edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b)[k + 1]'hk = {u, v, w_int} := by
          rw [← Finset.inter_eq_right.mpr hss.1, h_inter]
        exact ⟨hc4, hc3, hSsubsetCard (hSubPairTriple u v w_int _ hsb_eq) (by omega), hss⟩
    have hW_end : ∀ hlast : (edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b).length - 1 <
        (edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b).length,
        dTriFinset τ ⊂ (edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b)[
          (edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b).length - 1]'hlast := by
      intro hlast
      obtain ⟨t_s, ht_s, hsub_s, _, hEq_s, _⟩ := hW_last hlast
      rw [hEq_s]
      exact hSsubsetCard hsub_s (by rw [hcard_τ, hTetCard4 t_s ht_s]; omega)
    have hRaw := vertical_wall_fan_rect_geometry_and_bary_eval K₁.n (qPos u)
      ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v) (dTriCentroid2D qPos τ)
      (if b then 1 else -1) {u, v} (dTriFinset τ)
      (edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b)
      hdet_ne hzb_or he_card hcard_τ hW_len hW_nd hW_ne hW_step he_ssub hW_end
    have hSetEq :
        {y : R3 | (y 0, y 1) ∈ segment ℝ ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v)
            (dTriCentroid2D qPos τ) ∧
          (if (0 : ℝ) < (if b then 1 else -1) then 0 ≤ y 2 ∧ y 2 ≤ 1 else -1 ≤ y 2 ∧ y 2 ≤ 0)} =
        {y : R3 | (y 0, y 1) ∈ segment ℝ ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v)
            (dTriCentroid2D qPos τ) ∧
          (if b then 0 ≤ y 2 ∧ y 2 ≤ 1 else -1 ≤ y 2 ∧ y 2 ≤ 0)} := by
      ext y; cases b <;> norm_num
    dsimp only at hRaw
    rwa [hSetEq] at hRaw

  have hRectEqOn : ∀ u ∈ DVerts, ∀ b : Bool, ∀ τ ∈ dTris, u ∈ dTriFinset τ →
      ∀ v ∈ dTriFinset τ \ {u},
        Set.EqOn (Ψ_wall u b)
          (rectWallFanEval K₁.n ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v)
            (dTriCentroid2D qPos τ) (if b then 1 else -1) {u, v} (dTriFinset τ)
            (edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b))
          {y : R3 | (y 0, y 1) ∈ segment ℝ ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v)
              (dTriCentroid2D qPos τ) ∧
            (if b then 0 ≤ y 2 ∧ y 2 ≤ 1 else -1 ≤ y 2 ∧ y 2 ≤ 0)} := by
    intro u hu b τ hτ huτ v hv_sdiff y hy
    have hv_mem : v ∈ dTriFinset τ := (Finset.mem_sdiff.mp hv_sdiff).1
    have huv : u ≠ v := fun h => (Finset.mem_sdiff.mp hv_sdiff).2 (Finset.mem_singleton.mpr h.symm)
    have hvD : v ∈ DVerts := (hDTriProps τ hτ).2.2.2.2 hv_mem
    have hEx : ∃ τ' ∈ dTris, u ∈ dTriFinset τ' ∧ ∃ v' ∈ dTriFinset τ' \ {u},
        (y 0, y 1) ∈ segment ℝ ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v')
          (dTriCentroid2D qPos τ') := ⟨τ, hτ, huτ, v, hv_sdiff, hy.1⟩
    dsimp only [Ψ_wall, wallPsiDef]
    rw [if_pos hu, dif_pos hEx]
    let hSpec₀ := Classical.choose_spec hEx
    rcases (⟨Classical.choose hSpec₀.2.2, rfl⟩ : ∃ v₀, Classical.choose hSpec₀.2.2 = v₀) with ⟨v₀, hv₀_def⟩
    obtain ⟨hv₀_sdiff, hy_seg₀⟩ := Classical.choose_spec hSpec₀.2.2
    rw [hv₀_def] at hv₀_sdiff hy_seg₀ ⊢
    have hτ₀ : Classical.choose hEx ∈ dTris := hSpec₀.1
    have huτ₀ : u ∈ dTriFinset (Classical.choose hEx) := hSpec₀.2.1
    rcases (⟨Classical.choose hEx, rfl⟩ : ∃ τ₀, Classical.choose hEx = τ₀) with ⟨τ₀, hτ₀_def⟩
    rw [hτ₀_def] at hτ₀ huτ₀ hv₀_sdiff hy_seg₀ ⊢
    clear hEx hSpec₀ hv₀_def hτ₀_def
    have huv₀ : u ≠ v₀ := fun h => (Finset.mem_sdiff.mp hv₀_sdiff).2 (Finset.mem_singleton.mpr h.symm)
    have hv₀D : v₀ ∈ DVerts := (hDTriProps τ₀ hτ₀).2.2.2.2 (Finset.mem_sdiff.mp hv₀_sdiff).1
    rw [hCent2 u v₀ huv₀, hCentDTri τ₀ hτ₀]
    by_cases hSame : v₀ = v ∧ dTriFinset τ₀ = dTriFinset τ
    · rcases hSame with ⟨rfl, hEqSet⟩
      have hCentEq : dTriCentroid2D qPos τ₀ = dTriCentroid2D qPos τ := by
        rw [← hCentDTri τ₀ hτ₀, ← hCentDTri τ hτ, hEqSet]
      rw [hEqSet, hCentEq]
    · have hDiff : v₀ ≠ v ∨ dTriFinset τ₀ ≠ dTriFinset τ := by
        by_cases hv : v₀ = v
        · exact Or.inr (fun h => hSame ⟨hv, h⟩)
        · exact Or.inl hv
      let z_b : ℝ := if b then 1 else -1
      let t : ℝ := z_b * y 2
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp only [t, z_b]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hy ⊢; exact ⟨by linarith [hy.2.2], by linarith [hy.2.1]⟩
        · simp only [↓reduceIte] at hy ⊢; exact ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩
      have hy2_eq : t * z_b = y 2 := by
        dsimp only [t, z_b]; cases b <;> simp <;> ring
      have hSideEdges₀ := (hRectInst u hu b τ₀ hτ₀ huτ₀ v₀ hv₀_sdiff).2.2.2.2.2.2.1
      have hSideEdges := (hRectInst u hu b τ hτ huτ v hv_sdiff).2.2.2.2.2.2.1
      have hInter := ((hStar2D u hu).2.1 τ₀ hτ₀ huτ₀ v₀ hv₀_sdiff τ hτ huτ v hv_sdiff hDiff).2
        (y 0, y 1) ⟨hy_seg₀, hy.1⟩
      rcases hInter with ⟨hEqSet, hAtC⟩ | ⟨rfl, hAtM⟩
      · have hCentEq : dTriCentroid2D qPos τ₀ = dTriCentroid2D qPos τ := by
          rw [← hCentDTri τ₀ hτ₀, ← hCentDTri τ hτ, hEqSet]
        have hy_mk : y = BraidClosure.mkR3 (dTriCentroid2D qPos τ).1 (dTriCentroid2D qPos τ).2 (t * z_b) := by
          have h0 : y 0 = (dTriCentroid2D qPos τ).1 := by
            have := congrArg Prod.fst hAtC; simpa only [hCentEq] using this
          have h1 : y 1 = (dTriCentroid2D qPos τ).2 := by
            have := congrArg Prod.snd hAtC; simpa only [hCentEq] using this
          rw [← h0, ← h1, hy2_eq, hEtaR3]
        have hLHS := (hSideEdges₀ t ht_mem).2
        rw [hCentEq, ← hy_mk, hEqSet] at hLHS
        have hRHS := (hSideEdges t ht_mem).2
        rw [← hy_mk] at hRHS
        rw [hCentEq, hEqSet, hLHS, hRHS]
        have he₀_sub : ({u, v₀} : Finset (Fin K₁.n)) ⊆ dTriFinset τ₀ := by
          intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact huτ₀
          · exact (Finset.mem_sdiff.mp hv₀_sdiff).1
        have he_sub : ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
          intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact huτ
          · exact hv_mem
        obtain ⟨hW₀_len, _, hW₀_last, _, _, _, _⟩ := hChains u hu v₀ hv₀D huv₀ τ₀ hτ₀ he₀_sub b
        obtain ⟨hW_len, _, hW_last, _, _, _, _⟩ := hChains u hu v hvD huv τ hτ he_sub b
        obtain ⟨t_s0, ht_s0, hsub_s0, hside_s0, hEq_s0, _⟩ := hW₀_last (by omega)
        obtain ⟨t_s, ht_s, hsub_s, hside_s, hEq_s, _⟩ := hW_last (by omega)
        have hts_eq : t_s0 = t_s :=
          (hUniqueSeed τ hτ b).1 t_s0 ht_s0 t_s ht_s (by rwa [← hEqSet]) hside_s0 hsub_s hside_s
        have hget₀ : (edgeHalfChain K₁ DVerts sideOfTet {u, v₀} (dTriFinset τ) b).getD
            ((edgeHalfChain K₁ DVerts sideOfTet {u, v₀} (dTriFinset τ) b).length - 1) ∅ = tetFinset t_s := by
          rw [← hEqSet, List.getD_eq_getElem _ _ (by omega), hEq_s0, hts_eq]
        have hget : (edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b).getD
            ((edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b).length - 1) ∅ = tetFinset t_s := by
          rw [List.getD_eq_getElem _ _ (by omega), hEq_s]
        exact congrArg (fun S => (1 - t) • simpBarycenter K₁.n (dTriFinset τ) + t • simpBarycenter K₁.n S)
          (hget₀.trans hget.symm)
      · have hSetNe : dTriFinset τ₀ ≠ dTriFinset τ := by
          rcases hDiff with hne | hne
          · exact absurd rfl hne
          · exact hne
        let m_e := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₀
        have hy_mk : y = BraidClosure.mkR3 m_e.1 m_e.2 (t * z_b) := by
          have h0 : y 0 = m_e.1 := congrArg Prod.fst hAtM
          have h1 : y 1 = m_e.2 := congrArg Prod.snd hAtM
          rw [← h0, ← h1, hy2_eq, hEtaR3]
        have hLHS := (hSideEdges₀ t ht_mem).1
        rw [← hy_mk] at hLHS
        have hRHS := (hSideEdges t ht_mem).1
        rw [← hy_mk] at hRHS
        rw [hLHS, hRHS]
        have he₀_sub : ({u, v₀} : Finset (Fin K₁.n)) ⊆ dTriFinset τ₀ := by
          intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact huτ₀
          · exact (Finset.mem_sdiff.mp hv₀_sdiff).1
        have he_sub : ({u, v₀} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
          intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact huτ
          · exact hv_mem
        obtain ⟨hW₀_len, _, _, _, _, hW₀_int, hW₀_bdry⟩ := hChains u hu v₀ hv₀D huv₀ τ₀ hτ₀ he₀_sub b
        obtain ⟨hW_len, _, _, _, _, _, _⟩ := hChains u hu v₀ hv₀D huv₀ τ hτ he_sub b
        have hNotBdryEdge : ¬ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ ({u, v₀} : Finset (Fin K₁.n)) ⊆ f := by
          intro hBdryE
          exact hSetNe ((hW₀_bdry hBdryE).1 τ hτ he_sub).symm
        obtain ⟨_, τ', _, _, _, hUniq2, _, hEq0, _, _⟩ := hW₀_int hNotBdryEdge
        have hτ_eq_τ' : dTriFinset τ = dTriFinset τ' := by
          rcases hUniq2 τ hτ he_sub with h1 | h2
          · exact absurd h1.symm hSetNe
          · exact h2
        have hHeadEq : (edgeHalfChain K₁ DVerts sideOfTet {u, v₀} (dTriFinset τ₀) b).headD ∅ =
            (edgeHalfChain K₁ DVerts sideOfTet {u, v₀} (dTriFinset τ) b).headD ∅ := by
          have h0a : 0 < (edgeHalfChain K₁ DVerts sideOfTet {u, v₀} (dTriFinset τ₀) b).length := by omega
          have h0b : 0 < (edgeHalfChain K₁ DVerts sideOfTet {u, v₀} (dTriFinset τ) b).length := by omega
          have hhd : ∀ (L : List (Finset (Fin K₁.n))) (hL : 0 < L.length), L.headD ∅ = L[0]'hL := by
            intro L hL; cases L with | nil => simp at hL | cons a as => rfl
          have h1 := hhd _ h0a
          have h2 := hhd _ h0b
          have h0b' : 0 < (edgeHalfChain K₁ DVerts sideOfTet {u, v₀} (dTriFinset τ') b).length := by
            rwa [← hτ_eq_τ']
          have h12 : (edgeHalfChain K₁ DVerts sideOfTet {u, v₀} (dTriFinset τ₀) b)[0]'h0a =
              (edgeHalfChain K₁ DVerts sideOfTet {u, v₀} (dTriFinset τ) b)[0]'h0b :=
            (hEq0 h0a h0b').trans (hGetElem_congr (by rw [hτ_eq_τ']) rfl h0b' h0b)
          exact h1.trans (h12.trans h2.symm)
        exact congrArg (fun S => (1 - t) • simpBarycenter K₁.n {u, v₀} + t • simpBarycenter K₁.n S) hHeadEq

  have hG1SegFormula : ∀ (u₀ : Fin K₁.n), ∀ τ ∈ dTris, u₀ ∈ dTriFinset τ →
      ∀ v ∈ dTriFinset τ \ {u₀}, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        g₁ ((1 - lam) • ((1 / 2 : ℝ) • qPos u₀ + (1 / 2 : ℝ) • qPos v) +
            lam • dTriCentroid2D qPos τ) =
          (1 - lam) • simpBarycenter K₁.n {u₀, v} +
          lam • simpBarycenter K₁.n (dTriFinset τ) := by
    intro u₀ τ hτ hu₀τ v hv_sdiff lam ⟨hlam0, hlam1⟩
    obtain ⟨h12, h13, h23, hcard_τ, _⟩ := hDTriProps τ hτ
    have hv_mem : v ∈ dTriFinset τ := (Finset.mem_sdiff.mp hv_sdiff).1
    have huv : u₀ ≠ v := fun h => (Finset.mem_sdiff.mp hv_sdiff).2 (Finset.mem_singleton.mpr h.symm)
    have hcard_uv : ({u₀, v} : Finset (Fin K₁.n)).card = 2 := Finset.card_pair huv
    have hgτ := (hDiskTris τ hτ).2.2
    have hmem_d : ∀ i, i ∈ dTriFinset τ ↔ (i = τ.1 ∨ i = τ.2.1 ∨ i = τ.2.2) := by
      intro i; simp [dTriFinset]
    simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu₀τ hv_mem
    rcases hu₀τ with rfl | rfl | rfl <;> rcases hv_mem with rfl | rfl | rfl
    · exact absurd rfl huv
    · have hp_eq : (1 - lam) • ((1 / 2 : ℝ) • qPos τ.1 + (1 / 2 : ℝ) • qPos τ.2.1) +
          lam • dTriCentroid2D qPos τ =
          ((1 - lam) / 2 + lam / 3) • qPos τ.1 + ((1 - lam) / 2 + lam / 3) • qPos τ.2.1 +
            (lam / 3) • qPos τ.2.2 := by
        ext <;> simp [dTriCentroid2D, Prod.smul_fst, Prod.smul_snd] <;> ring
      rw [hp_eq, hgτ ((1 - lam) / 2 + lam / 3) ((1 - lam) / 2 + lam / 3) (lam / 3)
        (by linarith) (by linarith) (by linarith) (by linarith)]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter, hcard_uv, hcard_τ,
        hmem_d, Finset.mem_insert, Finset.mem_singleton]
      by_cases hi1 : i = τ.1
      · subst hi1; simp [h12, h13, h12.symm, h13.symm]; ring
      · by_cases hi2 : i = τ.2.1
        · subst hi2; simp [hi1, h23, h12, h13, h12.symm, h23.symm]; ring
        · by_cases hi3 : i = τ.2.2
          · subst hi3; simp [hi1, hi2, h13.symm, h23.symm]; ring
          · simp [hi1, hi2, hi3]
    · have hp_eq : (1 - lam) • ((1 / 2 : ℝ) • qPos τ.1 + (1 / 2 : ℝ) • qPos τ.2.2) +
          lam • dTriCentroid2D qPos τ =
          ((1 - lam) / 2 + lam / 3) • qPos τ.1 + (lam / 3) • qPos τ.2.1 +
            ((1 - lam) / 2 + lam / 3) • qPos τ.2.2 := by
        ext <;> simp [dTriCentroid2D, Prod.smul_fst, Prod.smul_snd] <;> ring
      rw [hp_eq, hgτ ((1 - lam) / 2 + lam / 3) (lam / 3) ((1 - lam) / 2 + lam / 3)
        (by linarith) (by linarith) (by linarith) (by linarith)]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter, hcard_uv, hcard_τ,
        hmem_d, Finset.mem_insert, Finset.mem_singleton]
      by_cases hi1 : i = τ.1
      · subst hi1; simp [h12, h13, h12.symm, h13.symm]; ring
      · by_cases hi2 : i = τ.2.1
        · subst hi2; simp [hi1, h23, h12.symm]; ring
        · by_cases hi3 : i = τ.2.2
          · subst hi3; simp [hi1, hi2, h13.symm, h23.symm]; ring
          · simp [hi1, hi2, hi3]
    · have hp_eq : (1 - lam) • ((1 / 2 : ℝ) • qPos τ.2.1 + (1 / 2 : ℝ) • qPos τ.1) +
          lam • dTriCentroid2D qPos τ =
          ((1 - lam) / 2 + lam / 3) • qPos τ.1 + ((1 - lam) / 2 + lam / 3) • qPos τ.2.1 +
            (lam / 3) • qPos τ.2.2 := by
        ext <;> simp [dTriCentroid2D, Prod.smul_fst, Prod.smul_snd] <;> ring
      rw [hp_eq, hgτ ((1 - lam) / 2 + lam / 3) ((1 - lam) / 2 + lam / 3) (lam / 3)
        (by linarith) (by linarith) (by linarith) (by linarith)]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter, hcard_uv, hcard_τ,
        hmem_d, Finset.mem_insert, Finset.mem_singleton]
      by_cases hi1 : i = τ.2.1
      · subst hi1; simp [h12, h13, h23, h12.symm, h23.symm]; ring
      · by_cases hi2 : i = τ.1
        · subst hi2; simp [hi1, h12, h13, h12.symm, h13.symm]; ring
        · by_cases hi3 : i = τ.2.2
          · subst hi3; simp [hi1, hi2, h13.symm, h23.symm]; ring
          · simp [hi1, hi2, hi3]
    · exact absurd rfl huv
    · have hp_eq : (1 - lam) • ((1 / 2 : ℝ) • qPos τ.2.1 + (1 / 2 : ℝ) • qPos τ.2.2) +
          lam • dTriCentroid2D qPos τ =
          (lam / 3) • qPos τ.1 + ((1 - lam) / 2 + lam / 3) • qPos τ.2.1 +
            ((1 - lam) / 2 + lam / 3) • qPos τ.2.2 := by
        ext <;> simp [dTriCentroid2D, Prod.smul_fst, Prod.smul_snd] <;> ring
      rw [hp_eq, hgτ (lam / 3) ((1 - lam) / 2 + lam / 3) ((1 - lam) / 2 + lam / 3)
        (by linarith) (by linarith) (by linarith) (by linarith)]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter, hcard_uv, hcard_τ,
        hmem_d, Finset.mem_insert, Finset.mem_singleton]
      by_cases hi1 : i = τ.1
      · subst hi1; simp [h12, h13, h12.symm, h13.symm]; ring
      · by_cases hi2 : i = τ.2.1
        · subst hi2; simp [hi1, h23, h12.symm, h23.symm]; ring
        · by_cases hi3 : i = τ.2.2
          · subst hi3; simp [hi1, hi2, h13.symm, h23.symm]; ring
          · simp [hi1, hi2, hi3]
    · have hp_eq : (1 - lam) • ((1 / 2 : ℝ) • qPos τ.2.2 + (1 / 2 : ℝ) • qPos τ.1) +
          lam • dTriCentroid2D qPos τ =
          ((1 - lam) / 2 + lam / 3) • qPos τ.1 + (lam / 3) • qPos τ.2.1 +
            ((1 - lam) / 2 + lam / 3) • qPos τ.2.2 := by
        ext <;> simp [dTriCentroid2D, Prod.smul_fst, Prod.smul_snd] <;> ring
      rw [hp_eq, hgτ ((1 - lam) / 2 + lam / 3) (lam / 3) ((1 - lam) / 2 + lam / 3)
        (by linarith) (by linarith) (by linarith) (by linarith)]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter, hcard_uv, hcard_τ,
        hmem_d, Finset.mem_insert, Finset.mem_singleton]
      by_cases hi1 : i = τ.2.2
      · subst hi1; simp [h12, h13, h23, h13.symm, h23.symm]; ring
      · by_cases hi2 : i = τ.2.1
        · subst hi2; simp [hi1, h12, h23, h12.symm, h23.symm]; ring
        · by_cases hi3 : i = τ.1
          · subst hi3; simp [hi1, hi2, h12, h13]; ring
          · simp [hi1, hi2, hi3]
    · have hp_eq : (1 - lam) • ((1 / 2 : ℝ) • qPos τ.2.2 + (1 / 2 : ℝ) • qPos τ.2.1) +
          lam • dTriCentroid2D qPos τ =
          (lam / 3) • qPos τ.1 + ((1 - lam) / 2 + lam / 3) • qPos τ.2.1 +
            ((1 - lam) / 2 + lam / 3) • qPos τ.2.2 := by
        ext <;> simp [dTriCentroid2D, Prod.smul_fst, Prod.smul_snd] <;> ring
      rw [hp_eq, hgτ (lam / 3) ((1 - lam) / 2 + lam / 3) ((1 - lam) / 2 + lam / 3)
        (by linarith) (by linarith) (by linarith) (by linarith)]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter, hcard_uv, hcard_τ,
        hmem_d, Finset.mem_insert, Finset.mem_singleton]
      by_cases hi1 : i = τ.1
      · subst hi1; simp [h12, h13, h12.symm, h13.symm]; ring
      · by_cases hi2 : i = τ.2.2
        · subst hi2; simp [hi1, h13.symm, h23, h23.symm]; ring
        · by_cases hi3 : i = τ.2.1
          · subst hi3; simp [hi1, hi2, h12.symm, h23]; ring
          · simp [hi1, hi2, hi3]
    · exact absurd rfl huv

  have hStarMaxG1 : ∀ x ∈ DVerts, ∀ p ∈ dualGammaInt2D qPos dTris x,
      ∀ i : Fin K₁.n, g₁ p i ≤ g₁ p x := by
    rintro x _ p ⟨τ, hτ, hxτ, w, hw_sdiff, ⟨a, c, ha, hc, hac, rfl⟩⟩ i
    have ha_eq : a = 1 - c := by linarith
    have hxw : x ≠ w := fun h => (Finset.mem_sdiff.mp hw_sdiff).2 (Finset.mem_singleton.mpr h.symm)
    have he_sub : ({x, w} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
      intro z hz; simp at hz; rcases hz with rfl | rfl
      · exact hxτ
      · exact (Finset.mem_sdiff.mp hw_sdiff).1
    obtain ⟨t_s, ⟨ht_s, hsub_s, _, _⟩, _⟩ := hSide.1 τ hτ true
    have hcard_d : (dTriFinset τ).card = 3 := (hDTriProps τ hτ).2.2.2.1
    have hcard_ts : (tetFinset t_s).card = 4 := hTetCard4 t_s ht_s
    have hLe := (barycentric_flag_level_set_uniqueness_and_support K₁.n x w
      (dTriFinset τ) (tetFinset t_s) (1 - c) c 0 hxw hcard_d hcard_ts
      (hSsubsetCard he_sub (by rw [Finset.card_pair hxw, hcard_d]; omega))
      (hSsubsetCard hsub_s (by omega))
      (by linarith) hc le_rfl (by ring)).2.2.1 i
    rw [ha_eq, hG1SegFormula x τ hτ hxτ w hw_sdiff c ⟨hc, by linarith⟩]
    simpa only [zero_smul, add_zero] using hLe

  refine ⟨wallTris, Ψ_wall, rimSegs, ?_⟩
  intro u hu b
  let O_u : R3 := BraidClosure.mkR3 (qPos u).1 (qPos u).2 0
  let z_b : ℝ := if b then 1 else -1
  have hMaxLe1 : max (|(qPos u).1|) (|(qPos u).2|) ≤ 1 := by
    obtain ⟨τ_u, hτ_u, hu_τ⟩ := (hMemDVerts u).mp hu
    have hmem_map : (qPos τ_u.1, qPos τ_u.2.1, qPos τ_u.2.2) ∈
        dTris.map (fun t => (qPos t.1, qPos t.2.1, qPos t.2.2)) :=
      List.mem_map.mpr ⟨τ_u, hτ_u, rfl⟩
    have hqu_in : qPos u ∈ triHull2D (qPos τ_u.1, qPos τ_u.2.1, qPos τ_u.2.2) := by
      unfold triHull2D
      apply subset_convexHull ℝ
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu_τ
      rcases hu_τ with rfl | rfl | rfl <;> simp
    have hqu_sq : qPos u ∈ closedSquare2 1 := by
      rw [hSqTri.2.2]
      exact ⟨_, hmem_map, hqu_in⟩
    exact max_le hqu_sq.1 hqu_sq.2
  have hMaxDich : max (|(qPos u).1|) (|(qPos u).2|) < 1 ∨
      max (|(qPos u).1|) (|(qPos u).2|) = 1 := lt_or_eq_of_le hMaxLe1

  obtain ⟨hzs_nd, hu_not_zs, hzs_in_D, hzs_int, hzs_bdry⟩ := hSide.2.1 u hu
  set zs := dStarVerts u
  let num_sec : ℕ := if max (|(qPos u).1|) (|(qPos u).2|) < 1 then zs.length else zs.length - 1

  have hNumSecPos : 0 < num_sec ∧ 2 ≤ zs.length := by
    dsimp only [num_sec]
    rcases hMaxDich with hlt | heq
    · rw [if_pos hlt]
      have h3 : 3 ≤ zs.length := (hzs_int hlt).1
      exact ⟨by omega, by omega⟩
    · have hnot : ¬ (max (|(qPos u).1|) (|(qPos u).2|) < 1) := by linarith
      rw [if_neg hnot]
      have h2 : 2 ≤ zs.length := (hzs_bdry heq).1
      exact ⟨by omega, h2⟩

  have hSecData : ∀ r : ℕ, r < num_sec →
      ∃ (hr : r < zs.length ∧ (r + 1) % zs.length < zs.length),
        let w₁ := zs[r]'hr.1
        let w₂ := zs[(r + 1) % zs.length]'hr.2
        w₁ ∈ DVerts ∧ w₂ ∈ DVerts ∧ w₁ ≠ u ∧ w₂ ≠ u ∧ w₁ ≠ w₂ ∧
        0 < det2D (qPos w₁ - qPos u) (qPos w₂ - qPos u) ∧
        (∃ τ ∈ dTris, dTriFinset τ = {u, w₁, w₂} ∧
          dTriCentroid2D qPos τ =
            (1 / 3 : ℝ) • qPos u + (1 / 3 : ℝ) • qPos w₁ + (1 / 3 : ℝ) • qPos w₂) := by
    intro r hr_lt
    have hr1 : r < zs.length := by
      dsimp only [num_sec] at hr_lt
      split_ifs at hr_lt <;> omega
    have hr2 : (r + 1) % zs.length < zs.length := Nat.mod_lt _ (by omega)
    refine ⟨⟨hr1, hr2⟩, ?_⟩
    set w₁ := zs[r]'hr1
    set w₂ := zs[(r + 1) % zs.length]'hr2
    have hw₁_mem : w₁ ∈ zs := List.getElem_mem _
    have hw₂_mem : w₂ ∈ zs := List.getElem_mem _
    have hw₁D : w₁ ∈ DVerts := hzs_in_D w₁ hw₁_mem
    have hw₂D : w₂ ∈ DVerts := hzs_in_D w₂ hw₂_mem
    have hw₁u : w₁ ≠ u := fun h => by rw [h] at hw₁_mem; exact hu_not_zs hw₁_mem
    have hw₂u : w₂ ≠ u := fun h => by rw [h] at hw₂_mem; exact hu_not_zs hw₂_mem
    have hidx_ne : r ≠ (r + 1) % zs.length := by
      have hL2 := hNumSecPos.2
      by_cases hr_last : r + 1 < zs.length
      · rw [Nat.mod_eq_of_lt hr_last]; omega
      · have hr_eq : r + 1 = zs.length := by omega
        rw [hr_eq, Nat.mod_self]; omega
    have hw₁₂ : w₁ ≠ w₂ := by
      intro heq
      have hinj := List.nodup_iff_injective_getElem.mp hzs_nd
      exact hidx_ne (Fin.mk.inj (@hinj ⟨r, hr1⟩ ⟨(r + 1) % zs.length, hr2⟩ heq))
    have hdet_τ : 0 < det2D (qPos w₁ - qPos u) (qPos w₂ - qPos u) ∧
        ∃ τ ∈ dTris, dTriFinset τ = {u, w₁, w₂} := by
      dsimp only [num_sec] at hr_lt
      rcases hMaxDich with hlt | heq
      · exact (hzs_int hlt).2.2 ⟨r, hr1⟩
      · have hnot : ¬ (max (|(qPos u).1|) (|(qPos u).2|) < 1) := by linarith
        rw [if_neg hnot] at hr_lt
        have hr_next : r + 1 < zs.length := by omega
        have hmod : (r + 1) % zs.length = r + 1 := Nat.mod_eq_of_lt hr_next
        have hw₂_eq : w₂ = zs[r + 1]'hr_next := hGetElem_congr rfl hmod hr2 hr_next
        rw [hw₂_eq]
        exact (hzs_bdry heq).2.2.1 r hr_next
    obtain ⟨hdet_pos, τ, hτ, hτ_set⟩ := hdet_τ
    have hcent : dTriCentroid2D qPos τ =
        (1 / 3 : ℝ) • qPos u + (1 / 3 : ℝ) • qPos w₁ + (1 / 3 : ℝ) • qPos w₂ := by
      rw [← hCentDTri τ hτ, hτ_set]
      exact hCent3 u w₁ w₂ hw₁u.symm hw₂u.symm hw₁₂
    exact ⟨hw₁D, hw₂D, hw₁u, hw₂u, hw₁₂, hdet_pos, τ, hτ, hτ_set, hcent⟩

  have hSecSetNe : ∀ r₁ r₂ : ℕ, r₁ < num_sec → r₂ < num_sec → r₁ ≠ r₂ →
      ∀ (hr₁ : r₁ < zs.length ∧ (r₁ + 1) % zs.length < zs.length)
        (hr₂ : r₂ < zs.length ∧ (r₂ + 1) % zs.length < zs.length),
        ({u, zs[r₁]'hr₁.1, zs[(r₁ + 1) % zs.length]'hr₁.2} : Finset (Fin K₁.n)) ≠
          {u, zs[r₂]'hr₂.1, zs[(r₂ + 1) % zs.length]'hr₂.2} := by
    intro r₁ r₂ hr₁_sec hr₂_sec hne hr₁ hr₂ hEqSet
    have hPairEq : ({zs[r₁]'hr₁.1, zs[(r₁ + 1) % zs.length]'hr₁.2} : Finset (Fin K₁.n)) =
        {zs[r₂]'hr₂.1, zs[(r₂ + 1) % zs.length]'hr₂.2} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        have hxu : x ≠ u := by
          rcases hx with rfl | rfl
          · intro h; have hm : zs[r₁]'hr₁.1 ∈ zs := List.getElem_mem _; rw [h] at hm; exact hu_not_zs hm
          · intro h; have hm : zs[(r₁ + 1) % zs.length]'hr₁.2 ∈ zs := List.getElem_mem _; rw [h] at hm; exact hu_not_zs hm
        have hx_in : x ∈ ({u, zs[r₂]'hr₂.1, zs[(r₂ + 1) % zs.length]'hr₂.2} : Finset (Fin K₁.n)) := by
          rw [← hEqSet]; simp [hx]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
        rcases hx_in with rfl | h1 | h2
        · exact absurd rfl hxu
        · exact Or.inl h1
        · exact Or.inr h2
      · intro hx
        have hxu : x ≠ u := by
          rcases hx with rfl | rfl
          · intro h; have hm : zs[r₂]'hr₂.1 ∈ zs := List.getElem_mem _; rw [h] at hm; exact hu_not_zs hm
          · intro h; have hm : zs[(r₂ + 1) % zs.length]'hr₂.2 ∈ zs := List.getElem_mem _; rw [h] at hm; exact hu_not_zs hm
        have hx_in : x ∈ ({u, zs[r₁]'hr₁.1, zs[(r₁ + 1) % zs.length]'hr₁.2} : Finset (Fin K₁.n)) := by
          rw [hEqSet]; simp [hx]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
        rcases hx_in with rfl | h1 | h2
        · exact absurd rfl hxu
        · exact Or.inl h1
        · exact Or.inr h2
    have h1_in : zs[r₁]'hr₁.1 ∈ ({zs[r₂]'hr₂.1, zs[(r₂ + 1) % zs.length]'hr₂.2} : Finset (Fin K₁.n)) := by
      rw [← hPairEq]; simp
    have h2_in : zs[(r₁ + 1) % zs.length]'hr₁.2 ∈
        ({zs[r₂]'hr₂.1, zs[(r₂ + 1) % zs.length]'hr₂.2} : Finset (Fin K₁.n)) := by
      rw [← hPairEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1_in h2_in
    have hinj := List.nodup_iff_injective_getElem.mp hzs_nd
    rcases h1_in with hA | hB
    · exact hne (Fin.mk.inj (@hinj ⟨r₁, hr₁.1⟩ ⟨r₂, hr₂.1⟩ hA))
    · have hr₁_mod : r₁ = (r₂ + 1) % zs.length :=
        Fin.mk.inj (@hinj ⟨r₁, hr₁.1⟩ ⟨(r₂ + 1) % zs.length, hr₂.2⟩ hB)
      rcases h2_in with hC | hD
      · have hr₂_mod : (r₁ + 1) % zs.length = r₂ :=
          Fin.mk.inj (@hinj ⟨(r₁ + 1) % zs.length, hr₁.2⟩ ⟨r₂, hr₂.1⟩ hC)
        dsimp only [num_sec] at hr₁_sec hr₂_sec
        rcases hMaxDich with hlt | heq
        · rw [if_pos hlt] at hr₁_sec hr₂_sec
          have h3 : 3 ≤ zs.length := (hzs_int hlt).1
          by_cases h1_lt : r₁ + 1 < zs.length <;> by_cases h2_lt : r₂ + 1 < zs.length
          · rw [Nat.mod_eq_of_lt h1_lt] at hr₂_mod
            rw [Nat.mod_eq_of_lt h2_lt] at hr₁_mod
            omega
          · have h2_eq : r₂ + 1 = zs.length := by omega
            rw [h2_eq, Nat.mod_self] at hr₁_mod
            rw [Nat.mod_eq_of_lt h1_lt] at hr₂_mod
            omega
          · have h1_eq : r₁ + 1 = zs.length := by omega
            rw [h1_eq, Nat.mod_self] at hr₂_mod
            rw [Nat.mod_eq_of_lt h2_lt] at hr₁_mod
            omega
          · omega
        · have hnot : ¬ (max (|(qPos u).1|) (|(qPos u).2|) < 1) := by linarith
          rw [if_neg hnot] at hr₁_sec hr₂_sec
          rw [Nat.mod_eq_of_lt (by omega)] at hr₁_mod hr₂_mod
          omega
      · have h_eq_mod : (r₁ + 1) % zs.length = (r₂ + 1) % zs.length :=
          Fin.mk.inj (@hinj ⟨(r₁ + 1) % zs.length, hr₁.2⟩ ⟨(r₂ + 1) % zs.length, hr₂.2⟩ hD)
        rw [← hr₁_mod] at h_eq_mod
        have hL2 := hNumSecPos.2
        by_cases h1_lt : r₁ + 1 < zs.length
        · rw [Nat.mod_eq_of_lt h1_lt] at h_eq_mod; omega
        · have h1_eq : r₁ + 1 = zs.length := by omega
          rw [h1_eq, Nat.mod_self] at h_eq_mod; omega

  have hWallTrisEq : wallTris u b = (List.range num_sec).flatMap (wallSecTris u b) := by
    dsimp only [wallTris, wallTrisDef, wallSecTris, zs]; simp only [hu, ↓reduceIte]; rfl

  have hSecRectUnion : ∀ r < num_sec,
      ∃ (hr : r < zs.length ∧ (r + 1) % zs.length < zs.length) (τ : Fin K₁.n × Fin K₁.n × Fin K₁.n),
        τ ∈ dTris ∧ dTriFinset τ = {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} ∧
        let w₁ := zs[r]'hr.1
        let w₂ := zs[(r + 1) % zs.length]'hr.2
        let m₁ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₁
        let m₂ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₂
        let c_τ := dTriCentroid2D qPos τ
        (⋃ F ∈ wallSecTris u b r, surfTriHull F) =
          {y : R3 | (y 0, y 1) ∈ segment ℝ m₁ c_τ ∧
            (if b then 0 ≤ y 2 ∧ y 2 ≤ 1 else -1 ≤ y 2 ∧ y 2 ≤ 0)} ∪
          {y : R3 | (y 0, y 1) ∈ segment ℝ m₂ c_τ ∧
            (if b then 0 ≤ y 2 ∧ y 2 ≤ 1 else -1 ≤ y 2 ∧ y 2 ≤ 0)} := by
    intro r hr_lt
    obtain ⟨hr, _, _, hw₁u, hw₂u, _, _, τ, hτ, hτ_set, hcent⟩ := hSecData r hr_lt
    have huτ : u ∈ dTriFinset τ := by rw [hτ_set]; simp
    have hw₁_sd : zs[r]'hr.1 ∈ dTriFinset τ \ {u} := by
      rw [hτ_set]; simp [hw₁u]
    have hw₂_sd : zs[(r + 1) % zs.length]'hr.2 ∈ dTriFinset τ \ {u} := by
      rw [hτ_set]; simp [hw₂u]
    have hCar₁ := (hRectInst u hu b τ hτ huτ _ hw₁_sd).1
    have hCar₂ := (hRectInst u hu b τ hτ huτ _ hw₂_sd).1
    refine ⟨hr, τ, hτ, hτ_set, ?_⟩
    dsimp only [wallSecTris, wallSecTrisDef, zs] at hr hCar₁ hCar₂ hτ_set hcent ⊢
    rw [dif_pos hr, ← hτ_set, ← hcent, hUnion_append, ← hCar₁, ← hCar₂]

  have hWallCar : dualWall3D qPos dTris u b = (⋃ F ∈ wallTris u b, surfTriHull F) := by
    let nSubFn : Fin K₁.n → Finset (Fin K₁.n) → ℕ := fun v τ_s =>
      max 1 ((edgeHalfChain K₁ DVerts sideOfTet {u, v} τ_s b).length - 1)
    have hnSub_ge1 : ∀ v τ_s, 1 ≤ nSubFn v τ_s := fun _ _ => le_max_left _ _
    have hStarSegs := (hStar2D u hu).2.2 nSubFn hnSub_ge1
    rw [hWallTrisEq]
    ext y
    simp only [List.mem_flatMap, List.mem_range, Set.mem_iUnion]
    constructor
    · rintro ⟨hy_gam, hy_z⟩
      rw [hStarSegs.2.1] at hy_gam
      obtain ⟨seg, hseg_mem, hy_seg⟩ := Set.mem_iUnion₂.mp hy_gam
      rcases List.mem_flatMap.mp hseg_mem with ⟨r, hr_range, hseg_r⟩
      have hr_lt : r < num_sec := List.mem_range.mp hr_range
      obtain ⟨hr, τ, hτ, hτ_set, hUnion_r⟩ := hSecRectUnion r hr_lt
      have hr_d : r < (dStarVerts u).length ∧ (r + 1) % (dStarVerts u).length < (dStarVerts u).length := hr
      rw [dif_pos hr_d] at hseg_r
      simp only [List.mem_append, List.mem_map, List.mem_reverse, List.mem_range] at hseg_r
      have hSubSeg : ∀ (m c : ℝ × ℝ) (N k : ℕ), 1 ≤ N → k < N →
          segment ℝ (wallFanPt2D m c N k) (wallFanPt2D m c N (k + 1)) ⊆ segment ℝ m c := by
        intro m c N k hN hk
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have hp1 : wallFanPt2D m c N k ∈ segment ℝ m c := by
          refine ⟨1 - (k : ℝ) / (N : ℝ), (k : ℝ) / (N : ℝ), ?_, div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos), by ring, rfl⟩
          rw [sub_nonneg, div_le_one hN_pos]
          exact_mod_cast (Nat.le_of_lt hk)
        have hp2 : wallFanPt2D m c N (k + 1) ∈ segment ℝ m c := by
          refine ⟨1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ), ((k + 1 : ℕ) : ℝ) / (N : ℝ), ?_,
            div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos), by ring, rfl⟩
          rw [sub_nonneg, div_le_one hN_pos]
          exact_mod_cast hk
        exact (convex_segment m c).segment_subset hp1 hp2
      obtain ⟨_, _, _, _, _, _, _, τ', hτ', hτ'_set, hcent'⟩ := hSecData r hr_lt
      have hcent_eq : dTriCentroid2D qPos τ =
          (1 / 3 : ℝ) • qPos u + (1 / 3 : ℝ) • qPos (zs[r]'hr.1) +
            (1 / 3 : ℝ) • qPos (zs[(r + 1) % zs.length]'hr.2) := by
        rw [← hCentDTri τ hτ, hτ_set, ← hτ'_set, hCentDTri τ' hτ', hcent']
      have hy_in_union : y ∈ ⋃ F ∈ wallSecTris u b r, surfTriHull F := by
        rw [hUnion_r]
        rcases hseg_r with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
        · left
          refine ⟨?_, hy_z⟩
          rw [hcent_eq]
          exact hSubSeg _ _ _ k (hnSub_ge1 _ _) hk hy_seg
        · right
          refine ⟨?_, hy_z⟩
          rw [hcent_eq]
          dsimp only at hy_seg
          rw [segment_symm] at hy_seg
          exact hSubSeg _ _ _ k (hnSub_ge1 _ _) hk hy_seg
      obtain ⟨F, hF_r, hyF⟩ := Set.mem_iUnion₂.mp hy_in_union
      exact ⟨F, ⟨r, hr_lt, hF_r⟩, hyF⟩
    · rintro ⟨F, ⟨r, hr_lt, hF_r⟩, hyF⟩
      obtain ⟨hr, τ, hτ, hτ_set, hUnion_r⟩ := hSecRectUnion r hr_lt
      obtain ⟨_, _, _, hw₁u, hw₂u, _, _, _⟩ := hSecData r hr_lt
      have hy_u : y ∈ ⋃ F' ∈ wallSecTris u b r, surfTriHull F' := Set.mem_iUnion₂.mpr ⟨F, hF_r, hyF⟩
      rw [hUnion_r] at hy_u
      have huτ : u ∈ dTriFinset τ := by rw [hτ_set]; simp
      rcases hy_u with ⟨hy_s1, hy_z⟩ | ⟨hy_s2, hy_z⟩
      · exact ⟨⟨τ, hτ, huτ, zs[r]'hr.1, by rw [hτ_set]; simp [hw₁u], hy_s1⟩, hy_z⟩
      · exact ⟨⟨τ, hτ, huτ, zs[(r + 1) % zs.length]'hr.2, by rw [hτ_set]; simp [hw₂u], hy_s2⟩, hy_z⟩

  refine ⟨hWallCar, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · 
    intro F hF
    rw [hWallTrisEq, List.mem_flatMap] at hF
    rcases hF with ⟨r, hr_range, hF_r⟩
    have hr_lt : r < num_sec := List.mem_range.mp hr_range
    obtain ⟨hr, _, _, hw₁u, hw₂u, _, _, τ, hτ, hτ_set, hcent⟩ := hSecData r hr_lt
    have huτ : u ∈ dTriFinset τ := by rw [hτ_set]; simp
    have hw₁_sd : zs[r]'hr.1 ∈ dTriFinset τ \ {u} := by rw [hτ_set]; simp [hw₁u]
    have hw₂_sd : zs[(r + 1) % zs.length]'hr.2 ∈ dTriFinset τ \ {u} := by rw [hτ_set]; simp [hw₂u]
    dsimp only [wallSecTris, wallSecTrisDef, zs] at hr hF_r hτ_set hcent hw₁_sd hw₂_sd
    rw [dif_pos hr, ← hτ_set, ← hcent, List.mem_append] at hF_r
    rcases hF_r with hF1 | hF2
    · obtain ⟨hdet_F, hInt_F, _, _⟩ := (hRectInst u hu b τ hτ huτ _ hw₁_sd).2.2.1 F hF1
      refine ⟨hdet_F, fun x hx => ?_⟩
      obtain ⟨μ₀, μ₁, μ₂, h0, h1, h2, hsum, hxy, hlt⟩ := hInt_F x hx
      exact ⟨τ, hτ, huτ, (dStarVerts u)[r]'hr.1, hw₁_sd, μ₀, μ₁, μ₂, le_of_lt h0, le_of_lt h1, le_of_lt h2, hsum, hxy, hlt⟩
    · obtain ⟨hdet_F, hInt_F, _, _⟩ := (hRectInst u hu b τ hτ huτ _ hw₂_sd).2.2.1 F hF2
      refine ⟨hdet_F, fun x hx => ?_⟩
      obtain ⟨μ₀, μ₁, μ₂, h0, h1, h2, hsum, hxy, hlt⟩ := hInt_F x hx
      exact ⟨τ, hτ, huτ, (dStarVerts u)[(r + 1) % (dStarVerts u).length]'hr.2, hw₂_sd, μ₀, μ₁, μ₂, le_of_lt h0, le_of_lt h1, le_of_lt h2, hsum, hxy, hlt⟩
  · 
    let DisjTet : (R3 × R3 × R3) → (R3 × R3 × R3) → Prop := fun F₁ F₂ =>
      Disjoint (interior (polyCellSet (tetCell (O_u, F₁.1, F₁.2.1, F₁.2.2))))
               (interior (polyCellSet (tetCell (O_u, F₂.1, F₂.2.1, F₂.2.2))))
    have hDisjSym : ∀ x y, DisjTet x y → DisjTet y x := fun _ _ h => h.symm
    have hSecDisj : ∀ r < num_sec,
        ∀ i j : Fin (wallSecTris u b r).length, i ≠ j →
          DisjTet ((wallSecTris u b r)[i.val]'i.isLt) ((wallSecTris u b r)[j.val]'j.isLt) := by
      intro r hr_lt
      obtain ⟨hr, _, _, hw₁u, hw₂u, hw₁₂, _, τ, hτ, hτ_set, hcent⟩ := hSecData r hr_lt
      have huτ : u ∈ dTriFinset τ := by rw [hτ_set]; simp
      have hw₁_sd : zs[r]'hr.1 ∈ dTriFinset τ \ {u} := by rw [hτ_set]; simp [hw₁u]
      have hw₂_sd : zs[(r + 1) % zs.length]'hr.2 ∈ dTriFinset τ \ {u} := by rw [hτ_set]; simp [hw₂u]
      have hTri₁ := (hRectInst u hu b τ hτ huτ _ hw₁_sd).2.2.1
      have hDisj₁ := (hRectInst u hu b τ hτ huτ _ hw₁_sd).2.2.2.1
      have hTri₂ := (hRectInst u hu b τ hτ huτ _ hw₂_sd).2.2.1
      have hDisj₂ := (hRectInst u hu b τ hτ huτ _ hw₂_sd).2.2.2.1
      have hdet₁ := ((hStar2D u hu).1 τ hτ huτ _ hw₁_sd).1
      have hdet₂ := ((hStar2D u hu).1 τ hτ huτ _ hw₂_sd).1
      have hSec2D := ((hStar2D u hu).2.1 τ hτ huτ _ hw₁_sd τ hτ huτ _ hw₂_sd (Or.inl hw₁₂)).1
      dsimp only [zs] at hr hτ_set hcent hw₁_sd hw₂_sd
      have hWallSecEq : wallSecTris u b r =
          rectWallFanTris O_u ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos ((dStarVerts u)[r]'hr.1))
            (dTriCentroid2D qPos τ) z_b
            ((edgeHalfChain K₁ DVerts sideOfTet {u, (dStarVerts u)[r]'hr.1} (dTriFinset τ) b).length - 1) ++
          rectWallFanTris O_u ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos ((dStarVerts u)[(r + 1) % (dStarVerts u).length]'hr.2))
            (dTriCentroid2D qPos τ) z_b
            ((edgeHalfChain K₁ DVerts sideOfTet {u, (dStarVerts u)[(r + 1) % (dStarVerts u).length]'hr.2} (dTriFinset τ) b).length - 1) := by
        dsimp only [wallSecTris, wallSecTrisDef]
        rw [dif_pos hr, ← hτ_set, ← hcent]
      intro i j hij
      have hi_lt := Nat.lt_of_lt_of_eq i.isLt (congrArg List.length hWallSecEq)
      have hj_lt := Nat.lt_of_lt_of_eq j.isLt (congrArg List.length hWallSecEq)
      rw [hGetElem_congr hWallSecEq rfl i.isLt hi_lt, hGetElem_congr hWallSecEq rfl j.isLt hj_lt]
      refine hSymPairwise_append DisjTet hDisjSym _ _ hDisj₁ hDisj₂ ?_ ⟨i.val, hi_lt⟩ ⟨j.val, hj_lt⟩
        (fun h => hij (Fin.ext (Fin.mk.inj h)))
      intro F₁ hF₁ F₂ hF₂
      dsimp only [DisjTet]
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨μ₀, μ₁, μ₂, h0, h1, h2, hsum, hxy₁, _⟩ := (hTri₁ F₁ hF₁).2.1 x hx₁
      obtain ⟨ν₀, ν₁, ν₂, k0, k1, k2, ksum, hxy₂, _⟩ := (hTri₂ F₂ hF₂).2.1 x hx₂
      have hp₁ := hPosToTriInt _ _ _ μ₀ μ₁ μ₂ hdet₁ h0 h1 h2 hsum
      have hp₂ := hPosToTriInt _ _ _ ν₀ ν₁ ν₂ hdet₂ k0 k1 k2 ksum
      rw [← hxy₁] at hp₁
      rw [← hxy₂] at hp₂
      exact Set.disjoint_left.mp hSec2D hp₁ hp₂
    have hCrossDisj : ∀ r₁ < num_sec, ∀ r₂ < num_sec, r₁ ≠ r₂ →
        ∀ F₁ ∈ wallSecTris u b r₁, ∀ F₂ ∈ wallSecTris u b r₂, DisjTet F₁ F₂ := by
      intro r₁ hr₁_lt r₂ hr₂_lt hne F₁ hF₁ F₂ hF₂
      obtain ⟨hr₁, _, _, hw₁u_a, hw₂u_a, _, _, τ₁, hτ₁, hτ₁_set, hcent₁⟩ := hSecData r₁ hr₁_lt
      obtain ⟨hr₂, _, _, hw₁u_b, hw₂u_b, _, _, τ₂, hτ₂, hτ₂_set, hcent₂⟩ := hSecData r₂ hr₂_lt
      have hSetNe : dTriFinset τ₁ ≠ dTriFinset τ₂ := by
        rw [hτ₁_set, hτ₂_set]
        exact hSecSetNe r₁ r₂ hr₁_lt hr₂_lt hne hr₁ hr₂
      have huτ₁ : u ∈ dTriFinset τ₁ := by rw [hτ₁_set]; simp
      have huτ₂ : u ∈ dTriFinset τ₂ := by rw [hτ₂_set]; simp
      dsimp only [wallSecTris, wallSecTrisDef, zs] at hr₁ hr₂ hF₁ hF₂ hτ₁_set hcent₁ hτ₂_set hcent₂ hw₁u_a hw₂u_a hw₁u_b hw₂u_b
      rw [dif_pos hr₁, ← hτ₁_set, ← hcent₁, List.mem_append] at hF₁
      rw [dif_pos hr₂, ← hτ₂_set, ← hcent₂, List.mem_append] at hF₂
      have hHalf : ∀ (τ : Fin K₁.n × Fin K₁.n × Fin K₁.n),
          τ ∈ dTris → u ∈ dTriFinset τ →
          ∀ v ∈ dTriFinset τ \ {u},
          ∀ F ∈ rectWallFanTris O_u ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v)
            (dTriCentroid2D qPos τ) z_b
            ((edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b).length - 1),
          ∀ x ∈ interior (polyCellSet (tetCell (O_u, F.1, F.2.1, F.2.2))),
            (x 0, x 1) ∈ triInt2D (qPos u, (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v,
              dTriCentroid2D qPos τ) := by
        intro τ hτ huτ v hv_sd F hF x hx
        obtain ⟨μ₀, μ₁, μ₂, h0, h1, h2, hsum, hxy, _⟩ :=
          ((hRectInst u hu b τ hτ huτ v hv_sd).2.2.1 F hF).2.1 x hx
        have hdet := ((hStar2D u hu).1 τ hτ huτ v hv_sd).1
        rw [hxy]
        exact hPosToTriInt _ _ _ μ₀ μ₁ μ₂ hdet h0 h1 h2 hsum
      dsimp only [DisjTet]
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      rcases hF₁ with h1a | h1b <;> rcases hF₂ with h2a | h2b
      · have hv₁ : (dStarVerts u)[r₁]'hr₁.1 ∈ dTriFinset τ₁ \ {u} := by rw [hτ₁_set]; simp [hw₁u_a]
        have hv₂ : (dStarVerts u)[r₂]'hr₂.1 ∈ dTriFinset τ₂ \ {u} := by rw [hτ₂_set]; simp [hw₁u_b]
        exact Set.disjoint_left.mp (((hStar2D u hu).2.1 τ₁ hτ₁ huτ₁ _ hv₁ τ₂ hτ₂ huτ₂ _ hv₂ (Or.inr hSetNe)).1)
          (hHalf τ₁ hτ₁ huτ₁ _ hv₁ F₁ h1a x hx₁)
          (hHalf τ₂ hτ₂ huτ₂ _ hv₂ F₂ h2a x hx₂)
      · have hv₁ : (dStarVerts u)[r₁]'hr₁.1 ∈ dTriFinset τ₁ \ {u} := by rw [hτ₁_set]; simp [hw₁u_a]
        have hv₂ : (dStarVerts u)[(r₂ + 1) % (dStarVerts u).length]'hr₂.2 ∈ dTriFinset τ₂ \ {u} := by rw [hτ₂_set]; simp [hw₂u_b]
        exact Set.disjoint_left.mp (((hStar2D u hu).2.1 τ₁ hτ₁ huτ₁ _ hv₁ τ₂ hτ₂ huτ₂ _ hv₂ (Or.inr hSetNe)).1)
          (hHalf τ₁ hτ₁ huτ₁ _ hv₁ F₁ h1a x hx₁)
          (hHalf τ₂ hτ₂ huτ₂ _ hv₂ F₂ h2b x hx₂)
      · have hv₁ : (dStarVerts u)[(r₁ + 1) % (dStarVerts u).length]'hr₁.2 ∈ dTriFinset τ₁ \ {u} := by rw [hτ₁_set]; simp [hw₂u_a]
        have hv₂ : (dStarVerts u)[r₂]'hr₂.1 ∈ dTriFinset τ₂ \ {u} := by rw [hτ₂_set]; simp [hw₁u_b]
        exact Set.disjoint_left.mp (((hStar2D u hu).2.1 τ₁ hτ₁ huτ₁ _ hv₁ τ₂ hτ₂ huτ₂ _ hv₂ (Or.inr hSetNe)).1)
          (hHalf τ₁ hτ₁ huτ₁ _ hv₁ F₁ h1b x hx₁)
          (hHalf τ₂ hτ₂ huτ₂ _ hv₂ F₂ h2a x hx₂)
      · have hv₁ : (dStarVerts u)[(r₁ + 1) % (dStarVerts u).length]'hr₁.2 ∈ dTriFinset τ₁ \ {u} := by rw [hτ₁_set]; simp [hw₂u_a]
        have hv₂ : (dStarVerts u)[(r₂ + 1) % (dStarVerts u).length]'hr₂.2 ∈ dTriFinset τ₂ \ {u} := by rw [hτ₂_set]; simp [hw₂u_b]
        exact Set.disjoint_left.mp (((hStar2D u hu).2.1 τ₁ hτ₁ huτ₁ _ hv₁ τ₂ hτ₂ huτ₂ _ hv₂ (Or.inr hSetNe)).1)
          (hHalf τ₁ hτ₁ huτ₁ _ hv₁ F₁ h1b x hx₁)
          (hHalf τ₂ hτ₂ huτ₂ _ hv₂ F₂ h2b x hx₂)
    intro i j hij
    have hi_lt : i.val < ((List.range num_sec).flatMap (wallSecTris u b)).length :=
      Nat.lt_of_lt_of_eq i.isLt (congrArg List.length hWallTrisEq)
    have hj_lt : j.val < ((List.range num_sec).flatMap (wallSecTris u b)).length :=
      Nat.lt_of_lt_of_eq j.isLt (congrArg List.length hWallTrisEq)
    let i' : Fin ((List.range num_sec).flatMap (wallSecTris u b)).length := ⟨i.val, hi_lt⟩
    let j' : Fin ((List.range num_sec).flatMap (wallSecTris u b)).length := ⟨j.val, hj_lt⟩
    have hij' : i' ≠ j' := fun h => hij (Fin.ext (Fin.mk.inj h))
    change DisjTet ((wallTris u b)[i.val]'i.isLt) ((wallTris u b)[j.val]'j.isLt)
    rw [hGetElem_congr hWallTrisEq rfl i.isLt hi_lt, hGetElem_congr hWallTrisEq rfl j.isLt hj_lt]
    exact hSymPairwise_flatMap DisjTet hDisjSym num_sec (wallSecTris u b) hSecDisj hCrossDisj i' j' hij'
  · 
    rw [hWallCar, hWallTrisEq]
    have hSecCont : ∀ r < num_sec,
        ContinuousOn (Ψ_wall u b) (⋃ F ∈ wallSecTris u b r, surfTriHull F) := by
      intro r hr_lt
      obtain ⟨hr, τ, hτ, hτ_set, hUnion_r⟩ := hSecRectUnion r hr_lt
      obtain ⟨_, _, _, hw₁u, hw₂u, _, _, _⟩ := hSecData r hr_lt
      have huτ : u ∈ dTriFinset τ := by rw [hτ_set]; simp
      have hw₁_sd : zs[r]'hr.1 ∈ dTriFinset τ \ {u} := by rw [hτ_set]; simp [hw₁u]
      have hw₂_sd : zs[(r + 1) % zs.length]'hr.2 ∈ dTriFinset τ \ {u} := by rw [hτ_set]; simp [hw₂u]
      have hCar₁ := (hRectInst u hu b τ hτ huτ _ hw₁_sd).1
      have hCont₁ := (hRectInst u hu b τ hτ huτ _ hw₁_sd).2.1
      have hCar₂ := (hRectInst u hu b τ hτ huτ _ hw₂_sd).1
      have hCont₂ := (hRectInst u hu b τ hτ huτ _ hw₂_sd).2.1
      have hEq₁ := hRectEqOn u hu b τ hτ huτ _ hw₁_sd
      have hEq₂ := hRectEqOn u hu b τ hτ huτ _ hw₂_sd
      rw [hUnion_r]
      refine (hCont₁.continuousOn.congr hEq₁).union_of_isClosed
        (hCont₂.continuousOn.congr hEq₂) ?_ ?_
      · rw [hCar₁]; exact hClosed_list _
      · rw [hCar₂]; exact hClosed_list _
    have hIndCont : ∀ m : ℕ, m ≤ num_sec →
        ContinuousOn (Ψ_wall u b) (⋃ F ∈ (List.range m).flatMap (wallSecTris u b), surfTriHull F) := by
      intro m hm
      induction m with
      | zero => simp
      | succ k ih =>
        have hEqU : (⋃ F ∈ (List.range (k + 1)).flatMap (wallSecTris u b), surfTriHull F) =
            (⋃ F ∈ (List.range k).flatMap (wallSecTris u b), surfTriHull F) ∪
            (⋃ F ∈ wallSecTris u b k, surfTriHull F) := by
          rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          exact hUnion_append _ _
        rw [hEqU]
        exact (ih (by omega)).union_of_isClosed (hSecCont k (by omega)) (hClosed_list _) (hClosed_list _)
    exact hIndCont num_sec le_rfl
  · 
    rintro y₁ ⟨⟨τ₁, hτ₁, huτ₁, v₁, hv₁_sd, hy₁_seg⟩, hy₁_z⟩
           y₂ ⟨⟨τ₂, hτ₂, huτ₂, v₂, hv₂_sd, hy₂_seg⟩, hy₂_z⟩ hΨ_eq
    have huv₁ : u ≠ v₁ := fun h => (Finset.mem_sdiff.mp hv₁_sd).2 (Finset.mem_singleton.mpr h.symm)
    have huv₂ : u ≠ v₂ := fun h => (Finset.mem_sdiff.mp hv₂_sd).2 (Finset.mem_singleton.mpr h.symm)
    have hv₁D : v₁ ∈ DVerts := (hDTriProps τ₁ hτ₁).2.2.2.2 (Finset.mem_sdiff.mp hv₁_sd).1
    have hv₂D : v₂ ∈ DVerts := (hDTriProps τ₂ hτ₂).2.2.2.2 (Finset.mem_sdiff.mp hv₂_sd).1
    have he₁_sub : ({u, v₁} : Finset (Fin K₁.n)) ⊆ dTriFinset τ₁ := by
      intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact huτ₁
      · exact (Finset.mem_sdiff.mp hv₁_sd).1
    have he₂_sub : ({u, v₂} : Finset (Fin K₁.n)) ⊆ dTriFinset τ₂ := by
      intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact huτ₂
      · exact (Finset.mem_sdiff.mp hv₂_sd).1
    rcases hy₁_seg with ⟨a₁, lam₁, ha₁, hlam₁, hsum_l1, hp₁_eq⟩
    rcases hy₂_seg with ⟨a₂, lam₂, ha₂, hlam₂, hsum_l2, hp₂_eq⟩
    have ha₁_eq : a₁ = 1 - lam₁ := by linarith
    have ha₂_eq : a₂ = 1 - lam₂ := by linarith
    have hlam₁_Icc : lam₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hlam₁, by linarith⟩
    have hlam₂_Icc : lam₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hlam₂, by linarith⟩
    let t₁ : ℝ := z_b * y₁ 2
    let t₂ : ℝ := z_b * y₂ 2
    have ht₁_Icc : t₁ ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [t₁, z_b]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy₁_z ⊢
      · exact ⟨by linarith [hy₁_z.2], by linarith [hy₁_z.1]⟩
      · exact ⟨by linarith [hy₁_z.1], by linarith [hy₁_z.2]⟩
    have ht₂_Icc : t₂ ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [t₂, z_b]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy₂_z ⊢
      · exact ⟨by linarith [hy₂_z.2], by linarith [hy₂_z.1]⟩
      · exact ⟨by linarith [hy₂_z.1], by linarith [hy₂_z.2]⟩
    let m₁ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₁
    let c₁ := dTriCentroid2D qPos τ₁
    let m₂ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₂
    let c₂ := dTriCentroid2D qPos τ₂
    have hy₁_mk : y₁ = BraidClosure.mkR3 ((1 - lam₁) • m₁ + lam₁ • c₁).1
        ((1 - lam₁) • m₁ + lam₁ • c₁).2 (t₁ * z_b) := by
      have h01 : (y₁ 0, y₁ 1) = (1 - lam₁) • m₁ + lam₁ • c₁ := by rw [← ha₁_eq]; exact hp₁_eq.symm
      have h2 : t₁ * z_b = y₁ 2 := by dsimp [t₁, z_b]; cases b <;> simp <;> ring
      rw [← congrArg Prod.fst h01, ← congrArg Prod.snd h01, h2, hEtaR3]
    have hy₂_mk : y₂ = BraidClosure.mkR3 ((1 - lam₂) • m₂ + lam₂ • c₂).1
        ((1 - lam₂) • m₂ + lam₂ • c₂).2 (t₂ * z_b) := by
      have h01 : (y₂ 0, y₂ 1) = (1 - lam₂) • m₂ + lam₂ • c₂ := by rw [← ha₂_eq]; exact hp₂_eq.symm
      have h2 : t₂ * z_b = y₂ 2 := by dsimp [t₂, z_b]; cases b <;> simp <;> ring
      rw [← congrArg Prod.fst h01, ← congrArg Prod.snd h01, h2, hEtaR3]
    have hEqOn₁ := hRectEqOn u hu b τ₁ hτ₁ huτ₁ v₁ hv₁_sd
      ⟨by rw [← hp₁_eq]; exact ⟨a₁, lam₁, ha₁, hlam₁, hsum_l1, rfl⟩, hy₁_z⟩
    have hEqOn₂ := hRectEqOn u hu b τ₂ hτ₂ huτ₂ v₂ hv₂_sd
      ⟨by rw [← hp₂_eq]; exact ⟨a₂, lam₂, ha₂, hlam₂, hsum_l2, rfl⟩, hy₂_z⟩
    rw [hEqOn₁, hEqOn₂] at hΨ_eq
    have hEval₁ := (hRectInst u hu b τ₁ hτ₁ huτ₁ v₁ hv₁_sd).2.2.2.2.1
    have hEval₂ := (hRectInst u hu b τ₂ hτ₂ huτ₂ v₂ hv₂_sd).2.2.2.2.1
    clear hStar2D hRectInst hSecRectUnion hWallCar hWallTrisEq hSecData hSecSetNe hRectEqOn
    obtain ⟨hW₁_len, hW₁_nd, hW₁_last, hW₁_adj, hW₁_elt, hW₁_int, hW₁_bdry⟩ :=
      hChains u hu v₁ hv₁D huv₁ τ₁ hτ₁ he₁_sub b
    obtain ⟨hW₂_len, hW₂_nd, hW₂_last, hW₂_adj, hW₂_elt, hW₂_int, hW₂_bdry⟩ :=
      hChains u hu v₂ hv₂D huv₂ τ₂ hτ₂ he₂_sub b
    set W₁ := edgeHalfChain K₁ DVerts sideOfTet {u, v₁} (dTriFinset τ₁) b
    set W₂ := edgeHalfChain K₁ DVerts sideOfTet {u, v₂} (dTriFinset τ₂) b
    obtain ⟨t_s1, ht_s1, hsub_s1, hside_s1, hEq_s1, _⟩ := hW₁_last (by omega)
    obtain ⟨t_s2, ht_s2, hsub_s2, hside_s2, hEq_s2, _⟩ := hW₂_last (by omega)
    have hget_s1 : W₁.getD (W₁.length - 1) ∅ = tetFinset t_s1 := by
      rw [List.getD_eq_getElem _ _ (by omega), hEq_s1]
    have hget_s2 : W₂.getD (W₂.length - 1) ∅ = tetFinset t_s2 := by
      rw [List.getD_eq_getElem _ _ (by omega), hEq_s2]
    have hcard_d1 : (dTriFinset τ₁).card = 3 := (hDTriProps τ₁ hτ₁).2.2.2.1
    have hcard_d2 : (dTriFinset τ₂).card = 3 := (hDTriProps τ₂ hτ₂).2.2.2.1
    have hcard_ts1 : (tetFinset t_s1).card = 4 := hTetCard4 t_s1 ht_s1
    have hcard_ts2 : (tetFinset t_s2).card = 4 := hTetCard4 t_s2 ht_s2
    have hss_e1_d1 : ({u, v₁} : Finset (Fin K₁.n)) ⊂ dTriFinset τ₁ :=
      hSsubsetCard he₁_sub (by rw [Finset.card_pair huv₁, hcard_d1]; omega)
    have hss_d1_t1 : dTriFinset τ₁ ⊂ tetFinset t_s1 :=
      hSsubsetCard hsub_s1 (by omega)
    have hss_e2_d2 : ({u, v₂} : Finset (Fin K₁.n)) ⊂ dTriFinset τ₂ :=
      hSsubsetCard he₂_sub (by rw [Finset.card_pair huv₂, hcard_d2]; omega)
    have hss_d2_t2 : dTriFinset τ₂ ⊂ tetFinset t_s2 :=
      hSsubsetCard hsub_s2 (by omega)

    have hStepFlag : ∀ (v : Fin K₁.n) (huv : u ≠ v) (τ : Fin K₁.n × Fin K₁.n × Fin K₁.n)
        (hτ : τ ∈ dTris) (he_sub : ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ)
        (hvD : v ∈ DVerts)
        (k : ℕ) (hk : k + 1 < (edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b).length)
        (γ δ : ℝ),
        ∃ (s₂ s₃ : Finset (Fin K₁.n)) (α₂ α₃ : ℝ),
          s₂.card = 3 ∧ s₃.card = 4 ∧ ({u, v} : Finset (Fin K₁.n)) ⊂ s₂ ∧ s₂ ⊂ s₃ ∧
          (∃ w ∉ DVerts, s₂ = {u, v, w}) ∧
          ((s₂ = (edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b)[k]'(Nat.lt_of_succ_lt hk) ∧
            s₃ = (edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b)[k + 1]'hk ∧ α₂ = δ ∧ α₃ = γ) ∨
           (s₂ = (edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b)[k + 1]'hk ∧
            s₃ = (edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b)[k]'(Nat.lt_of_succ_lt hk) ∧ α₂ = γ ∧ α₃ = δ)) ∧
          γ • simpBarycenter K₁.n ((edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b)[k + 1]'hk) +
            δ • simpBarycenter K₁.n ((edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b)[k]'(Nat.lt_of_succ_lt hk)) =
            α₂ • simpBarycenter K₁.n s₂ + α₃ • simpBarycenter K₁.n s₃ := by
      intro v huv τ hτ he_sub hvD k hk γ δ
      obtain ⟨_, _, _, hAdj, hElt, _, _⟩ := hChains u hu v hvD huv τ hτ he_sub b
      rcases (hAdj k hk).1 with ⟨hc3, hc4, hss⟩ | ⟨hc4, hc3, hss⟩
      · obtain ⟨w, hwNotD, hw_eq⟩ := (hElt ⟨k, Nat.lt_of_succ_lt hk⟩).1 hc3
        dsimp only at hw_eq
        have he_ss : ({u, v} : Finset (Fin K₁.n)) ⊂
            (edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b)[k]'(Nat.lt_of_succ_lt hk) :=
          hSsubsetCard (hSubPairTriple u v w _ hw_eq) (by rw [Finset.card_pair huv, hc3]; omega)
        refine ⟨_, _, δ, γ, hc3, hc4, he_ss, hss, ⟨w, hwNotD, hw_eq⟩, Or.inl ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
        abel
      · obtain ⟨w, hwNotD, hw_eq⟩ := (hElt ⟨k + 1, hk⟩).1 hc3
        dsimp only at hw_eq
        have he_ss : ({u, v} : Finset (Fin K₁.n)) ⊂
            (edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b)[k + 1]'hk :=
          hSsubsetCard (hSubPairTriple u v w _ hw_eq) (by rw [Finset.card_pair huv, hc3]; omega)
        exact ⟨_, _, γ, δ, hc3, hc4, he_ss, hss, ⟨w, hwNotD, hw_eq⟩, Or.inr ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

    have hNonPeakInterD : ∀ (v : Fin K₁.n) (huv : u ≠ v) (τ : Fin K₁.n × Fin K₁.n × Fin K₁.n)
        (hτ : τ ∈ dTris) (he_sub : ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ)
        (hvD : v ∈ DVerts) (j : ℕ)
        (hj_lt : j + 1 < (edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b).length),
        (edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b)[j]'(Nat.lt_of_succ_lt hj_lt) ∩ DVerts = {u, v} := by
      intro v huv τ hτ he_sub hvD j hj_lt
      obtain ⟨_, _, _, hAdj, hElt, _, _⟩ := hChains u hu v hvD huv τ hτ he_sub b
      rcases (hAdj j hj_lt).1 with ⟨hc3, _, _⟩ | ⟨hc4, _, _⟩
      · obtain ⟨w, hwNotD, hw_eq⟩ := (hElt ⟨j, by omega⟩).1 hc3
        rw [hw_eq]
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hxD⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hxD hwNotD
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hu⟩
          · exact ⟨Or.inr (Or.inl rfl), hvD⟩
      · exact ((hElt ⟨j, by omega⟩).2 hc4).2 hj_lt

    rcases le_or_gt t₁ lam₁ with hF0_1 | hFk_1 <;> rcases le_or_gt t₂ lam₂ with hF0_2 | hFk_2
    · 
      have h1 := (hEval₁ lam₁ hlam₁_Icc t₁ ht₁_Icc).1 hF0_1
      have h2 := (hEval₂ lam₂ hlam₂_Icc t₂ ht₂_Icc).1 hF0_2
      rw [← hy₁_mk, hget_s1] at h1
      rw [← hy₂_mk, hget_s2] at h2
      rw [h1, h2] at hΨ_eq
      obtain ⟨hEq_a1, hEq_a2, hEq_a3, hv_eq, hd_eq, ht_eq⟩ :=
        (barycentric_flag_level_set_uniqueness_and_support K₁.n u v₁ (dTriFinset τ₁) (tetFinset t_s1)
          (1 - lam₁) (lam₁ - t₁) t₁ huv₁ hcard_d1 hcard_ts1 hss_e1_d1 hss_d1_t1
          (by linarith [hlam₁_Icc.2]) (by linarith) ht₁_Icc.1 (by ring)).2.2.2.2.2
          v₂ (dTriFinset τ₂) (tetFinset t_s2) (1 - lam₂) (lam₂ - t₂) t₂
          huv₂ hcard_d2 hcard_ts2 hss_e2_d2 hss_d2_t2
          (by linarith [hlam₂_Icc.2]) (by linarith) ht₂_Icc.1 (by ring) hΨ_eq
      have hlam_eq : lam₁ = lam₂ := by linarith
      have ht_eq' : t₁ = t₂ := hEq_a3
      have hp_eq : (1 - lam₁) • m₁ + lam₁ • c₁ = (1 - lam₂) • m₂ + lam₂ • c₂ := by
        rcases eq_or_lt_of_le hlam₁_Icc.1 with hlam0 | hlam_pos
        · have ht1_0 : t₁ = 0 := by linarith [ht₁_Icc.1]
          have hv12 : v₁ = v₂ := hv_eq (by linarith)
          have hm12 : m₁ = m₂ := by dsimp [m₁, m₂]; rw [hv12]
          rw [← hlam_eq, ← hlam0, hm12]; simp
        · have hd12 : dTriFinset τ₁ = dTriFinset τ₂ := by
            rcases eq_or_lt_of_le (show 0 ≤ lam₁ - t₁ by linarith) with hdiff0 | hdiff_pos
            · have ht1_pos : 0 < t₁ := by linarith
              have hts12 : tetFinset t_s1 = tetFinset t_s2 := ht_eq ht1_pos
              rw [← (hUniqueSeed τ₁ hτ₁ b).2 t_s1 ht_s1 hsub_s1 hside_s1,
                  ← (hUniqueSeed τ₂ hτ₂ b).2 t_s2 ht_s2 hsub_s2 hside_s2, hts12]
            · exact hd_eq hdiff_pos
          have hc12 : c₁ = c₂ := by dsimp [c₁, c₂]; rw [← hCentDTri τ₁ hτ₁, ← hCentDTri τ₂ hτ₂, hd12]
          rcases eq_or_lt_of_le hlam₁_Icc.2 with hlam1 | hlam_lt1
          · rw [← hlam_eq, hlam1, hc12]; simp
          · have hv12 : v₁ = v₂ := hv_eq (by linarith)
            have hm12 : m₁ = m₂ := by dsimp [m₁, m₂]; rw [hv12]
            rw [hlam_eq, hm12, hc12]
      rw [hy₁_mk, hy₂_mk, hp_eq, ht_eq']
    · 
      exfalso
      have h1 := (hEval₁ lam₁ hlam₁_Icc t₁ ht₁_Icc).1 hF0_1
      obtain ⟨k₂, hk₂, hk2_lo, hk2_hi, h2⟩ := (hEval₂ lam₂ hlam₂_Icc t₂ ht₂_Icc).2 hFk_2
      rw [← hy₁_mk, hget_s1] at h1
      rw [← hy₂_mk] at h2
      obtain ⟨s'₂, s'₃, β₂, β₃, hc'3, hc'4, hss'1, hss'2, ⟨w', hw'NotD, hs'₂_eq⟩, hCases₂, hComb₂⟩ :=
        hStepFlag v₂ huv₂ τ₂ hτ₂ he₂_sub hv₂D k₂ hk₂
          (((W₂.length - 1 : ℕ) : ℝ) * lam₂ - (k₂ : ℝ) * t₂)
          (((k₂ + 1 : ℕ) : ℝ) * t₂ - ((W₂.length - 1 : ℕ) : ℝ) * lam₂)
      have hβ_nonneg : 0 ≤ β₂ ∧ 0 ≤ β₃ ∧ (1 - t₂) + β₂ + β₃ = 1 := by
        rcases hCases₂ with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
        · exact ⟨by linarith, by linarith, by push_cast; ring⟩
        · exact ⟨by linarith, by linarith, by push_cast; ring⟩
      rw [add_assoc, hComb₂, ← add_assoc] at h2
      rw [h1, h2] at hΨ_eq
      obtain ⟨hEq_a1, hEq_a2, hEq_a3, _, hd_eq, ht_eq⟩ :=
        (barycentric_flag_level_set_uniqueness_and_support K₁.n u v₁ (dTriFinset τ₁) (tetFinset t_s1)
          (1 - lam₁) (lam₁ - t₁) t₁ huv₁ hcard_d1 hcard_ts1 hss_e1_d1 hss_d1_t1
          (by linarith [hlam₁_Icc.2]) (by linarith) ht₁_Icc.1 (by ring)).2.2.2.2.2
          v₂ s'₂ s'₃ (1 - t₂) β₂ β₃
          huv₂ hc'3 hc'4 hss'1 hss'2
          (by linarith [ht₂_Icc.2]) hβ_nonneg.1 hβ_nonneg.2.1 hβ_nonneg.2.2 hΨ_eq
      have hα₂_zero : lam₁ - t₁ = 0 := by
        by_contra hne
        have hpos : 0 < lam₁ - t₁ := lt_of_le_of_ne (by linarith) (Ne.symm hne)
        have hEqS2 := hd_eq hpos
        have hw'_in : w' ∈ dTriFinset τ₁ := by rw [hEqS2, hs'₂_eq]; simp
        exact hw'NotD ((hDTriProps τ₁ hτ₁).2.2.2.2 hw'_in)
      have ht₁_eq_t₂ : t₁ = t₂ := by linarith
      have ht₂_pos : 0 < t₂ := by linarith [hlam₂_Icc.1]
      have hs'₃_eq : tetFinset t_s1 = s'₃ := ht_eq (by linarith)
      have hCardInter3 : (s'₃ ∩ DVerts).card = 3 := by
        rw [← hs'₃_eq, (hUniqueSeed τ₁ hτ₁ b).2 t_s1 ht_s1 hsub_s1 hside_s1, hcard_d1]
      rcases hCases₂ with ⟨_, hs'₃_W, hβ₂_eq, _⟩ | ⟨_, hs'₃_W, hβ₂_eq, _⟩
      · have hβ₂_0 : β₂ = 0 := by linarith
        have hk2_last : k₂ + 1 = W₂.length - 1 := by
          by_contra hne_last
          have hlt2 : (k₂ + 1) + 1 < W₂.length := by omega
          have hinter := hNonPeakInterD v₂ huv₂ τ₂ hτ₂ he₂_sub hv₂D (k₂ + 1) hlt2
          rw [← hs'₃_W] at hinter
          rw [hinter, Finset.card_pair huv₂] at hCardInter3
          omega
        have hN2_eq : ((k₂ + 1 : ℕ) : ℝ) = ((W₂.length - 1 : ℕ) : ℝ) := by exact_mod_cast hk2_last
        rw [hβ₂_0, hN2_eq] at hβ₂_eq
        have hN2_pos : (0 : ℝ) < ((W₂.length - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        nlinarith
      · exfalso
        have hinter := hNonPeakInterD v₂ huv₂ τ₂ hτ₂ he₂_sub hv₂D k₂ hk₂
        rw [← hs'₃_W] at hinter
        rw [hinter, Finset.card_pair huv₂] at hCardInter3
        omega
    · 
      exfalso
      obtain ⟨k₁, hk₁, hk1_lo, hk1_hi, h1⟩ := (hEval₁ lam₁ hlam₁_Icc t₁ ht₁_Icc).2 hFk_1
      have h2 := (hEval₂ lam₂ hlam₂_Icc t₂ ht₂_Icc).1 hF0_2
      rw [← hy₁_mk] at h1
      rw [← hy₂_mk, hget_s2] at h2
      obtain ⟨s₂, s₃, α₂, α₃, hc3, hc4, hss1, hss2, ⟨w, hwNotD, hs₂_eq⟩, hCases₁, hComb₁⟩ :=
        hStepFlag v₁ huv₁ τ₁ hτ₁ he₁_sub hv₁D k₁ hk₁
          (((W₁.length - 1 : ℕ) : ℝ) * lam₁ - (k₁ : ℝ) * t₁)
          (((k₁ + 1 : ℕ) : ℝ) * t₁ - ((W₁.length - 1 : ℕ) : ℝ) * lam₁)
      have hα_nonneg : 0 ≤ α₂ ∧ 0 ≤ α₃ ∧ (1 - t₁) + α₂ + α₃ = 1 := by
        rcases hCases₁ with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
        · exact ⟨by linarith, by linarith, by push_cast; ring⟩
        · exact ⟨by linarith, by linarith, by push_cast; ring⟩
      rw [h1, add_assoc, hComb₁, ← add_assoc, h2] at hΨ_eq
      obtain ⟨hEq_a1, hEq_a2, hEq_a3, _, hd_eq, ht_eq⟩ :=
        (barycentric_flag_level_set_uniqueness_and_support K₁.n u v₂ (dTriFinset τ₂) (tetFinset t_s2)
          (1 - lam₂) (lam₂ - t₂) t₂ huv₂ hcard_d2 hcard_ts2 hss_e2_d2 hss_d2_t2
          (by linarith [hlam₂_Icc.2]) (by linarith) ht₂_Icc.1 (by ring)).2.2.2.2.2
          v₁ s₂ s₃ (1 - t₁) α₂ α₃
          huv₁ hc3 hc4 hss1 hss2
          (by linarith [ht₁_Icc.2]) hα_nonneg.1 hα_nonneg.2.1 hα_nonneg.2.2 hΨ_eq.symm
      have hβ₂_zero : lam₂ - t₂ = 0 := by
        by_contra hne
        have hpos : 0 < lam₂ - t₂ := lt_of_le_of_ne (by linarith) (Ne.symm hne)
        have hEqS2 := hd_eq hpos
        have hw_in : w ∈ dTriFinset τ₂ := by rw [hEqS2, hs₂_eq]; simp
        exact hwNotD ((hDTriProps τ₂ hτ₂).2.2.2.2 hw_in)
      have ht₁_pos : 0 < t₁ := by linarith [hlam₁_Icc.1]
      have hs₃_eq : tetFinset t_s2 = s₃ := ht_eq (by linarith)
      have hCardInter3 : (s₃ ∩ DVerts).card = 3 := by
        rw [← hs₃_eq, (hUniqueSeed τ₂ hτ₂ b).2 t_s2 ht_s2 hsub_s2 hside_s2, hcard_d2]
      rcases hCases₁ with ⟨_, hs₃_W, hα₂_eq, _⟩ | ⟨_, hs₃_W, hα₂_eq, _⟩
      · have hα₂_0 : α₂ = 0 := by linarith
        have hk1_last : k₁ + 1 = W₁.length - 1 := by
          by_contra hne_last
          have hlt1 : (k₁ + 1) + 1 < W₁.length := by omega
          have hinter := hNonPeakInterD v₁ huv₁ τ₁ hτ₁ he₁_sub hv₁D (k₁ + 1) hlt1
          rw [← hs₃_W] at hinter
          rw [hinter, Finset.card_pair huv₁] at hCardInter3
          omega
        have hN1_eq : ((k₁ + 1 : ℕ) : ℝ) = ((W₁.length - 1 : ℕ) : ℝ) := by exact_mod_cast hk1_last
        rw [hα₂_0, hN1_eq] at hα₂_eq
        have hN1_pos : (0 : ℝ) < ((W₁.length - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        nlinarith
      · exfalso
        have hinter := hNonPeakInterD v₁ huv₁ τ₁ hτ₁ he₁_sub hv₁D k₁ hk₁
        rw [← hs₃_W] at hinter
        rw [hinter, Finset.card_pair huv₁] at hCardInter3
        omega
    · 
      obtain ⟨k₁, hk₁, hk1_lo, hk1_hi, h1⟩ := (hEval₁ lam₁ hlam₁_Icc t₁ ht₁_Icc).2 hFk_1
      obtain ⟨k₂, hk₂, hk2_lo, hk2_hi, h2⟩ := (hEval₂ lam₂ hlam₂_Icc t₂ ht₂_Icc).2 hFk_2
      rw [← hy₁_mk] at h1
      rw [← hy₂_mk] at h2
      let γ₁ : ℝ := ((W₁.length - 1 : ℕ) : ℝ) * lam₁ - (k₁ : ℝ) * t₁
      let δ₁ : ℝ := ((k₁ + 1 : ℕ) : ℝ) * t₁ - ((W₁.length - 1 : ℕ) : ℝ) * lam₁
      let γ₂ : ℝ := ((W₂.length - 1 : ℕ) : ℝ) * lam₂ - (k₂ : ℝ) * t₂
      let δ₂ : ℝ := ((k₂ + 1 : ℕ) : ℝ) * t₂ - ((W₂.length - 1 : ℕ) : ℝ) * lam₂
      obtain ⟨s₂, s₃, α₂, α₃, hc3, hc4, hss1, hss2, _, hCases₁, hComb₁⟩ :=
        hStepFlag v₁ huv₁ τ₁ hτ₁ he₁_sub hv₁D k₁ hk₁ γ₁ δ₁
      obtain ⟨s'₂, s'₃, β₂, β₃, hc'3, hc'4, hss'1, hss'2, _, hCases₂, hComb₂⟩ :=
        hStepFlag v₂ huv₂ τ₂ hτ₂ he₂_sub hv₂D k₂ hk₂ γ₂ δ₂
      have hα_nonneg : 0 ≤ α₂ ∧ 0 ≤ α₃ ∧ (1 - t₁) + α₂ + α₃ = 1 := by
        rcases hCases₁ with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
        · exact ⟨by dsimp [δ₁]; linarith, by dsimp [γ₁]; linarith, by dsimp [γ₁, δ₁]; push_cast; ring⟩
        · exact ⟨by dsimp [γ₁]; linarith, by dsimp [δ₁]; linarith, by dsimp [γ₁, δ₁]; push_cast; ring⟩
      have hβ_nonneg : 0 ≤ β₂ ∧ 0 ≤ β₃ ∧ (1 - t₂) + β₂ + β₃ = 1 := by
        rcases hCases₂ with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
        · exact ⟨by dsimp [δ₂]; linarith, by dsimp [γ₂]; linarith, by dsimp [γ₂, δ₂]; push_cast; ring⟩
        · exact ⟨by dsimp [γ₂]; linarith, by dsimp [δ₂]; linarith, by dsimp [γ₂, δ₂]; push_cast; ring⟩
      rw [add_assoc, hComb₁, ← add_assoc] at h1
      rw [add_assoc, hComb₂, ← add_assoc] at h2
      rw [h1, h2] at hΨ_eq
      obtain ⟨hEq_a1, hEq_a2, hEq_a3, _, hd_eq, ht_eq⟩ :=
        (barycentric_flag_level_set_uniqueness_and_support K₁.n u v₁ s₂ s₃
          (1 - t₁) α₂ α₃ huv₁ hc3 hc4 hss1 hss2
          (by linarith [ht₁_Icc.2]) hα_nonneg.1 hα_nonneg.2.1 hα_nonneg.2.2).2.2.2.2.2
          v₂ s'₂ s'₃ (1 - t₂) β₂ β₃
          huv₂ hc'3 hc'4 hss'1 hss'2
          (by linarith [ht₂_Icc.2]) hβ_nonneg.1 hβ_nonneg.2.1 hβ_nonneg.2.2 hΨ_eq
      have ht_eq' : t₁ = t₂ := by linarith
      have ht₁_pos : 0 < t₁ := by linarith [hlam₁_Icc.1]
      have hSingleOrPair :
          (0 < γ₁ ∧ 0 < δ₁) ∨
          (∃ j₁ : ℕ, ∃ hj₁ : j₁ + 1 < W₁.length, ((W₁.length - 1 : ℕ) : ℝ) * lam₁ = (j₁ : ℝ) * t₁ ∧
            ∃ j₂ : ℕ, ∃ hj₂ : j₂ + 1 < W₂.length, ((W₂.length - 1 : ℕ) : ℝ) * lam₂ = (j₂ : ℝ) * t₂ ∧
              W₁[j₁]'(Nat.lt_of_succ_lt hj₁) = W₂[j₂]'(Nat.lt_of_succ_lt hj₂)) := by
        have hγ₁_nn : 0 ≤ γ₁ := by dsimp [γ₁]; linarith
        have hδ₁_nn : 0 ≤ δ₁ := by dsimp [δ₁]; linarith
        rcases eq_or_lt_of_le hγ₁_nn with hγ₁_0 | hγ₁_pos
        · right
          have hδ₁_t : δ₁ = t₁ := by
            have hsum_gd : γ₁ + δ₁ = t₁ := by dsimp [γ₁, δ₁]; push_cast; ring
            linarith
          have hj₁_eq : ((W₁.length - 1 : ℕ) : ℝ) * lam₁ = (k₁ : ℝ) * t₁ := by
            dsimp [γ₁] at hγ₁_0; linarith
          refine ⟨k₁, hk₁, hj₁_eq, ?_⟩
          have hActive₂ : ∃ j₂ : ℕ, ∃ hj₂ : j₂ + 1 < W₂.length,
              ((W₂.length - 1 : ℕ) : ℝ) * lam₂ = (j₂ : ℝ) * t₂ ∧
              W₁[k₁]'(Nat.lt_of_succ_lt hk₁) = W₂[j₂]'(Nat.lt_of_succ_lt hj₂) := by
            rcases hCases₁ with ⟨hs₂_1, hs₃_1, hα₂_1, hα₃_1⟩ | ⟨hs₂_1, hs₃_1, hα₂_1, hα₃_1⟩
            · have hα₂_pos : 0 < α₂ := by linarith
              have hα₃_0 : α₃ = 0 := by linarith
              have hβ₃_0 : β₃ = 0 := by linarith
              have hs₂_eq' : s₂ = s'₂ := hd_eq hα₂_pos
              rcases hCases₂ with ⟨hs'₂_2, _, _, hβ₃_2⟩ | ⟨hs'₂_2, _, _, hβ₃_2⟩
              · refine ⟨k₂, hk₂, by dsimp [γ₂] at hβ₃_2; linarith, ?_⟩
                rw [← hs₂_1, hs₂_eq', hs'₂_2]
              · have hδ₂_0 : δ₂ = 0 := by linarith
                have hlam₂_k : ((W₂.length - 1 : ℕ) : ℝ) * lam₂ = ((k₂ + 1 : ℕ) : ℝ) * t₂ := by
                  dsimp [δ₂] at hδ₂_0; linarith
                have hk₂_lt_N : (k₂ + 1) + 1 < W₂.length := by
                  by_contra hge
                  have heqN : k₂ + 1 = W₂.length - 1 := by omega
                  have hcast : ((k₂ + 1 : ℕ) : ℝ) = ((W₂.length - 1 : ℕ) : ℝ) := by exact_mod_cast heqN
                  have hN_pos : (0 : ℝ) < ((W₂.length - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
                  nlinarith
                refine ⟨k₂ + 1, hk₂_lt_N, hlam₂_k, ?_⟩
                rw [← hs₂_1, hs₂_eq', hs'₂_2]
            · have hα₃_pos : 0 < α₃ := by linarith
              have hα₂_0 : α₂ = 0 := by linarith
              have hβ₂_0 : β₂ = 0 := by linarith
              have hs₃_eq' : s₃ = s'₃ := ht_eq hα₃_pos
              rcases hCases₂ with ⟨_, hs'₃_2, hβ₂_2, _⟩ | ⟨_, hs'₃_2, hβ₂_2, _⟩
              · have hδ₂_0 : δ₂ = 0 := by linarith
                have hlam₂_k : ((W₂.length - 1 : ℕ) : ℝ) * lam₂ = ((k₂ + 1 : ℕ) : ℝ) * t₂ := by
                  dsimp [δ₂] at hδ₂_0; linarith
                have hk₂_lt_N : (k₂ + 1) + 1 < W₂.length := by
                  by_contra hge
                  have heqN : k₂ + 1 = W₂.length - 1 := by omega
                  have hcast : ((k₂ + 1 : ℕ) : ℝ) = ((W₂.length - 1 : ℕ) : ℝ) := by exact_mod_cast heqN
                  have hN_pos : (0 : ℝ) < ((W₂.length - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
                  nlinarith
                refine ⟨k₂ + 1, hk₂_lt_N, hlam₂_k, ?_⟩
                rw [← hs₃_1, hs₃_eq', hs'₃_2]
              · refine ⟨k₂, hk₂, by dsimp [γ₂] at hβ₂_2; linarith, ?_⟩
                rw [← hs₃_1, hs₃_eq', hs'₃_2]
          exact hActive₂
        · rcases eq_or_lt_of_le hδ₁_nn with hδ₁_0 | hδ₁_pos
          · right
            have hj₁_eq : ((W₁.length - 1 : ℕ) : ℝ) * lam₁ = ((k₁ + 1 : ℕ) : ℝ) * t₁ := by
              dsimp [δ₁] at hδ₁_0; linarith
            have hk₁_lt_N : (k₁ + 1) + 1 < W₁.length := by
              by_contra hge
              have heqN : k₁ + 1 = W₁.length - 1 := by omega
              have hcast : ((k₁ + 1 : ℕ) : ℝ) = ((W₁.length - 1 : ℕ) : ℝ) := by exact_mod_cast heqN
              have hN_pos : (0 : ℝ) < ((W₁.length - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
              nlinarith
            refine ⟨k₁ + 1, hk₁_lt_N, hj₁_eq, ?_⟩
            rcases hCases₁ with ⟨hs₂_1, hs₃_1, hα₂_1, hα₃_1⟩ | ⟨hs₂_1, hs₃_1, hα₂_1, hα₃_1⟩
            · have hα₃_pos : 0 < α₃ := by linarith
              have hβ₂_0 : β₂ = 0 := by linarith
              have hs₃_eq' : s₃ = s'₃ := ht_eq hα₃_pos
              rcases hCases₂ with ⟨_, hs'₃_2, hβ₂_2, _⟩ | ⟨_, hs'₃_2, hβ₂_2, _⟩
              · have hδ₂_0 : δ₂ = 0 := by linarith
                have hlam₂_k : ((W₂.length - 1 : ℕ) : ℝ) * lam₂ = ((k₂ + 1 : ℕ) : ℝ) * t₂ := by
                  dsimp [δ₂] at hδ₂_0; linarith
                have hk₂_lt_N : (k₂ + 1) + 1 < W₂.length := by
                  by_contra hge
                  have heqN : k₂ + 1 = W₂.length - 1 := by omega
                  have hcast : ((k₂ + 1 : ℕ) : ℝ) = ((W₂.length - 1 : ℕ) : ℝ) := by exact_mod_cast heqN
                  have hN_pos : (0 : ℝ) < ((W₂.length - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
                  nlinarith
                refine ⟨k₂ + 1, hk₂_lt_N, hlam₂_k, ?_⟩
                rw [← hs₃_1, hs₃_eq', hs'₃_2]
              · refine ⟨k₂, hk₂, by dsimp [γ₂] at hβ₂_2; linarith, ?_⟩
                rw [← hs₃_1, hs₃_eq', hs'₃_2]
            · have hα₂_pos : 0 < α₂ := by linarith
              have hβ₃_0 : β₃ = 0 := by linarith
              have hs₂_eq' : s₂ = s'₂ := hd_eq hα₂_pos
              rcases hCases₂ with ⟨hs'₂_2, _, _, hβ₃_2⟩ | ⟨hs'₂_2, _, _, hβ₃_2⟩
              · refine ⟨k₂, hk₂, by dsimp [γ₂] at hβ₃_2; linarith, ?_⟩
                rw [← hs₂_1, hs₂_eq', hs'₂_2]
              · have hδ₂_0 : δ₂ = 0 := by linarith
                have hlam₂_k : ((W₂.length - 1 : ℕ) : ℝ) * lam₂ = ((k₂ + 1 : ℕ) : ℝ) * t₂ := by
                  dsimp [δ₂] at hδ₂_0; linarith
                have hk₂_lt_N : (k₂ + 1) + 1 < W₂.length := by
                  by_contra hge
                  have heqN : k₂ + 1 = W₂.length - 1 := by omega
                  have hcast : ((k₂ + 1 : ℕ) : ℝ) = ((W₂.length - 1 : ℕ) : ℝ) := by exact_mod_cast heqN
                  have hN_pos : (0 : ℝ) < ((W₂.length - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
                  nlinarith
                refine ⟨k₂ + 1, hk₂_lt_N, hlam₂_k, ?_⟩
                rw [← hs₂_1, hs₂_eq', hs'₂_2]
          · exact Or.inl ⟨hγ₁_pos, hδ₁_pos⟩

      have hp_eq : (1 - lam₁) • m₁ + lam₁ • c₁ = (1 - lam₂) • m₂ + lam₂ • c₂ := by
        rcases hSingleOrPair with ⟨hγ₁_pos, hδ₁_pos⟩ | ⟨j₁, hj₁_lt, hlam₁_j, j₂, hj₂_lt, hlam₂_j, hWj_eq⟩
        · have hα₂_pos : 0 < α₂ := by
            rcases hCases₁ with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> assumption
          have hα₃_pos : 0 < α₃ := by
            rcases hCases₁ with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> assumption
          have hs₂_eq' : s₂ = s'₂ := hd_eq hα₂_pos
          have hs₃_eq' : s₃ = s'₃ := ht_eq hα₃_pos
          have hv12 : v₁ = v₂ := by
            have hPairD : ({u, v₁} : Finset (Fin K₁.n)) = {u, v₂} := by
              have hI1 : s₂ ∩ DVerts = {u, v₁} := by
                rcases hCases₁ with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩
                · exact hNonPeakInterD v₁ huv₁ τ₁ hτ₁ he₁_sub hv₁D k₁ hk₁
                · obtain ⟨w, hwNotD, hw_eq⟩ := (hW₁_elt ⟨k₁ + 1, hk₁⟩).1 hc3
                  rw [hw_eq]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨fun ⟨h, hD⟩ => by rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact absurd hD hwNotD,
                         fun h => by rcases h with rfl | rfl; exact ⟨Or.inl rfl, hu⟩; exact ⟨Or.inr (Or.inl rfl), hv₁D⟩⟩
              have hI2 : s'₂ ∩ DVerts = {u, v₂} := by
                rcases hCases₂ with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩
                · exact hNonPeakInterD v₂ huv₂ τ₂ hτ₂ he₂_sub hv₂D k₂ hk₂
                · obtain ⟨w', hw'NotD, hw'_eq⟩ := (hW₂_elt ⟨k₂ + 1, hk₂⟩).1 hc'3
                  rw [hw'_eq]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨fun ⟨h, hD⟩ => by rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact absurd hD hw'NotD,
                         fun h => by rcases h with rfl | rfl; exact ⟨Or.inl rfl, hu⟩; exact ⟨Or.inr (Or.inl rfl), hv₂D⟩⟩
              rw [← hI1, hs₂_eq', hI2]
            have hv₁_in : v₁ ∈ ({u, v₂} : Finset (Fin K₁.n)) := by rw [← hPairD]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv₁_in
            rcases hv₁_in with rfl | rfl
            · exact absurd rfl huv₁
            · rfl
          subst hv12
          have hPairW : ({W₁[k₁]'(Nat.lt_of_succ_lt hk₁), W₁[k₁ + 1]'hk₁} : Set (Finset (Fin K₁.n))) =
              {W₂[k₂]'(Nat.lt_of_succ_lt hk₂), W₂[k₂ + 1]'hk₂} := by
            have hL : ({W₁[k₁]'(Nat.lt_of_succ_lt hk₁), W₁[k₁ + 1]'hk₁} : Set _) = {s₂, s₃} := by
              rcases hCases₁ with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩
              · rfl
              · exact Set.pair_comm _ _
            have hR : ({W₂[k₂]'(Nat.lt_of_succ_lt hk₂), W₂[k₂ + 1]'hk₂} : Set _) = {s'₂, s'₃} := by
              rcases hCases₂ with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩
              · rfl
              · exact Set.pair_comm _ _
            rw [hL, hR, hs₂_eq', hs₃_eq']
          have hd12 : dTriFinset τ₁ = dTriFinset τ₂ := by
            by_contra hSetNe
            have hNotBdry : ¬ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ ({u, v₁} : Finset (Fin K₁.n)) ⊆ f :=
              fun hB => hSetNe ((hW₁_bdry hB).1 τ₂ hτ₂ he₂_sub).symm
            obtain ⟨_, τ', _, _, _, hU2, _, hEq0, hDisjDrop, _⟩ := hW₁_int hNotBdry
            have hτ₂_eq : dTriFinset τ₂ = dTriFinset τ' := by
              rcases hU2 τ₂ hτ₂ he₂_sub with hA | hB
              · exact absurd hA.symm hSetNe
              · exact hB
            have hW₂_eq_W' : W₂ = edgeHalfChain K₁ DVerts sideOfTet {u, v₁} (dTriFinset τ') b := by
              dsimp only [W₂]; rw [hτ₂_eq]
            have hMem1 : W₁[k₁ + 1]'hk₁ ∈ W₁.drop 1 :=
              hMemDrop1 W₁ (k₁ + 1) hk₁ (Nat.succ_pos k₁)
            have hIn2 : W₁[k₁ + 1]'hk₁ ∈ ({W₂[k₂]'(Nat.lt_of_succ_lt hk₂), W₂[k₂ + 1]'hk₂} : Set _) := by
              rw [← hPairW]; simp
            have hNotMem2 : W₁[k₁ + 1]'hk₁ ∉ W₂.drop 1 := by
              rw [hW₂_eq_W']; exact hDisjDrop _ hMem1
            have hMem2_succ : W₂[k₂ + 1]'hk₂ ∈ W₂.drop 1 :=
              hMemDrop1 W₂ (k₂ + 1) hk₂ (Nat.succ_pos k₂)
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hIn2
            rcases hIn2 with hEq_k2 | hEq_succ2
            · have hk₂_0 : k₂ = 0 := by
                by_contra hk₂_ne0
                have hk₂_pos : 0 < k₂ := Nat.pos_of_ne_zero hk₂_ne0
                have hMem_k2 : W₂[k₂]'(Nat.lt_of_succ_lt hk₂) ∈ W₂.drop 1 :=
                  hMemDrop1 W₂ k₂ (Nat.lt_of_succ_lt hk₂) hk₂_pos
                exact hNotMem2 (hEq_k2 ▸ hMem_k2)
              subst hk₂_0
              have h0_W1 : 0 < W₁.length := by omega
              have hEq_0 : W₁[k₁ + 1]'hk₁ = W₁[0]'h0_W1 := by
                rw [hEq_k2]
                have h0' : 0 < (edgeHalfChain K₁ DVerts sideOfTet {u, v₁} (dTriFinset τ') b).length := by
                  rw [← hW₂_eq_W']; omega
                have h0_1 : 0 < (edgeHalfChain K₁ DVerts sideOfTet {u, v₁} (dTriFinset τ₁) b).length :=
                  h0_W1
                exact (hGetElem_congr hW₂_eq_W' rfl (by omega) h0').trans (hEq0 h0_1 h0').symm
              have hinj1 := List.nodup_iff_injective_getElem.mp hW₁_nd
              have hk1_eq0 : k₁ + 1 = 0 := Fin.mk.inj (@hinj1 ⟨k₁ + 1, hk₁⟩ ⟨0, h0_W1⟩ hEq_0)
              omega
            · exact hNotMem2 (hEq_succ2 ▸ hMem2_succ)
          have hW_same : W₁ = W₂ := by dsimp only [W₁, W₂]; rw [hd12]
          have hk12 : k₁ = k₂ := by
            have hk₂_W1 : k₂ < W₁.length := Nat.lt_of_lt_of_eq (Nat.lt_of_succ_lt hk₂) (congrArg List.length hW_same.symm)
            have hk₂1_W1 : k₂ + 1 < W₁.length := Nat.lt_of_lt_of_eq hk₂ (congrArg List.length hW_same.symm)
            have hEqSetW : ({W₂[k₂]'(Nat.lt_of_succ_lt hk₂), W₂[k₂ + 1]'hk₂} : Set _) =
                {W₁[k₂]'hk₂_W1, W₁[k₂ + 1]'hk₂1_W1} := by
              rw [hGetElem_congr hW_same.symm rfl (Nat.lt_of_succ_lt hk₂) hk₂_W1,
                  hGetElem_congr hW_same.symm rfl hk₂ hk₂1_W1]
            have hIn : W₁[k₁]'(Nat.lt_of_succ_lt hk₁) ∈ ({W₁[k₂]'hk₂_W1, W₁[k₂ + 1]'hk₂1_W1} : Set _) := by
              rw [← hEqSetW, ← hPairW]; simp
            have hIn' : W₁[k₁ + 1]'hk₁ ∈ ({W₁[k₂]'hk₂_W1, W₁[k₂ + 1]'hk₂1_W1} : Set _) := by
              rw [← hEqSetW, ← hPairW]; simp
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hIn hIn'
            rcases hIn with hA | hB
            · exact hNodupIdxEq hW₁_nd k₁ k₂ (Nat.lt_of_succ_lt hk₁) hk₂_W1 hA
            · rcases hIn' with hC | hD
              · have := hNodupIdxEq hW₁_nd k₁ (k₂ + 1) (Nat.lt_of_succ_lt hk₁) hk₂1_W1 hB
                have := hNodupIdxEq hW₁_nd (k₁ + 1) k₂ hk₁ hk₂_W1 hC
                omega
              · have := hNodupIdxEq hW₁_nd (k₁ + 1) (k₂ + 1) hk₁ hk₂1_W1 hD; omega
          subst hk12
          have hγ_eq : γ₁ = γ₂ := by
            rcases hCases₁ with ⟨h1s2, h1s3, rfl, rfl⟩ | ⟨h1s2, h1s3, rfl, rfl⟩ <;>
              rcases hCases₂ with ⟨h2s2, h2s3, rfl, rfl⟩ | ⟨h2s2, h2s3, rfl, rfl⟩
            · exact hEq_a3
            · exfalso
              have hEqW : W₁[k₁]'(Nat.lt_of_succ_lt hk₁) = W₁[k₁ + 1]'hk₁ := by
                calc W₁[k₁]'(Nat.lt_of_succ_lt hk₁) = s₂ := h1s2.symm
                  _ = s'₂ := hs₂_eq'
                  _ = W₂[k₁ + 1]'hk₂ := h2s2
                  _ = W₁[k₁ + 1]'hk₁ := hGetElem_congr hW_same.symm rfl hk₂ hk₁
              have := hNodupIdxEq hW₁_nd k₁ (k₁ + 1) (Nat.lt_of_succ_lt hk₁) hk₁ hEqW; omega
            · exfalso
              have hEqW : W₁[k₁ + 1]'hk₁ = W₁[k₁]'(Nat.lt_of_succ_lt hk₁) := by
                calc W₁[k₁ + 1]'hk₁ = s₂ := h1s2.symm
                  _ = s'₂ := hs₂_eq'
                  _ = W₂[k₁]'(Nat.lt_of_succ_lt hk₂) := h2s2
                  _ = W₁[k₁]'(Nat.lt_of_succ_lt hk₁) :=
                    hGetElem_congr hW_same.symm rfl (Nat.lt_of_succ_lt hk₂) (Nat.lt_of_succ_lt hk₁)
              have := hNodupIdxEq hW₁_nd (k₁ + 1) k₁ hk₁ (Nat.lt_of_succ_lt hk₁) hEqW; omega
            · exact hEq_a2
          have hN_eq : W₁.length = W₂.length := by rw [hW_same]
          have hN_pos : (0 : ℝ) < ((W₁.length - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hlam_eq : lam₁ = lam₂ := by
            dsimp only [γ₁, γ₂] at hγ_eq
            rw [← hN_eq, ← ht_eq'] at hγ_eq
            nlinarith
          have hc12 : c₁ = c₂ := by dsimp [c₁, c₂]; rw [← hCentDTri τ₁ hτ₁, ← hCentDTri τ₂ hτ₂, hd12]
          rw [hlam_eq, hc12]
        · 
          have hv12 : v₁ = v₂ := by
            have hI1 := hNonPeakInterD v₁ huv₁ τ₁ hτ₁ he₁_sub hv₁D j₁ hj₁_lt
            have hI2 := hNonPeakInterD v₂ huv₂ τ₂ hτ₂ he₂_sub hv₂D j₂ hj₂_lt
            have hPairD : ({u, v₁} : Finset (Fin K₁.n)) = {u, v₂} := by
              rw [← hI1, hWj_eq, hI2]
            have hv₁_in : v₁ ∈ ({u, v₂} : Finset (Fin K₁.n)) := by rw [← hPairD]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv₁_in
            rcases hv₁_in with rfl | rfl
            · exact absurd rfl huv₁
            · rfl
          subst hv12
          have hN1_pos : (0 : ℝ) < ((W₁.length - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hN2_pos : (0 : ℝ) < ((W₂.length - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          by_cases hd12 : dTriFinset τ₁ = dTriFinset τ₂
          · have hW_same : W₁ = W₂ := by dsimp only [W₁, W₂]; rw [hd12]
            have hj₂_W1 : j₂ < W₁.length :=
              Nat.lt_of_lt_of_eq (Nat.lt_of_succ_lt hj₂_lt) (congrArg List.length hW_same.symm)
            have hWj_eq' : W₁[j₁]'(Nat.lt_of_succ_lt hj₁_lt) = W₁[j₂]'hj₂_W1 := by
              rw [hWj_eq]
              exact hGetElem_congr hW_same.symm rfl (Nat.lt_of_succ_lt hj₂_lt) hj₂_W1
            have hj12 : j₁ = j₂ :=
              hNodupIdxEq hW₁_nd j₁ j₂ (Nat.lt_of_succ_lt hj₁_lt) hj₂_W1 hWj_eq'
            subst hj12
            have hN_eq : W₁.length = W₂.length := by rw [hW_same]
            rw [← hN_eq, ← ht_eq'] at hlam₂_j
            have hlam_eq : lam₁ = lam₂ := by nlinarith
            have hc12 : c₁ = c₂ := by dsimp [c₁, c₂]; rw [← hCentDTri τ₁ hτ₁, ← hCentDTri τ₂ hτ₂, hd12]
            rw [hlam_eq, hc12]
          · have hNotBdry : ¬ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ ({u, v₁} : Finset (Fin K₁.n)) ⊆ f :=
              fun hB => hd12 ((hW₁_bdry hB).1 τ₂ hτ₂ he₂_sub).symm
            obtain ⟨_, τ', _, _, _, hU2, _, hEq0, hDisjDrop, _⟩ := hW₁_int hNotBdry
            have hτ₂_eq : dTriFinset τ₂ = dTriFinset τ' := by
              rcases hU2 τ₂ hτ₂ he₂_sub with hA | hB
              · exact absurd hA.symm hd12
              · exact hB
            have hW₂_eq_W' : W₂ = edgeHalfChain K₁ DVerts sideOfTet {u, v₁} (dTriFinset τ') b := by
              dsimp only [W₂]; rw [hτ₂_eq]
            have h0' : 0 < (edgeHalfChain K₁ DVerts sideOfTet {u, v₁} (dTriFinset τ') b).length := by
              rw [← hW₂_eq_W']; omega
            have h0_W1 : 0 < W₁.length := by omega
            have h0_W2 : 0 < W₂.length := by omega
            have h0_1 : 0 < (edgeHalfChain K₁ DVerts sideOfTet {u, v₁} (dTriFinset τ₁) b).length :=
              h0_W1
            have hW0_eq : W₁[0]'h0_W1 = W₂[0]'h0_W2 :=
              (hEq0 h0_1 h0').trans (hGetElem_congr hW₂_eq_W'.symm rfl h0' h0_W2)
            have hj₁_0 : j₁ = 0 := by
              by_contra hj₁_ne0
              have hj₁_pos : 0 < j₁ := Nat.pos_of_ne_zero hj₁_ne0
              have hMem1 : W₁[j₁]'(Nat.lt_of_succ_lt hj₁_lt) ∈ W₁.drop 1 :=
                hMemDrop1 W₁ j₁ (Nat.lt_of_succ_lt hj₁_lt) hj₁_pos
              by_cases hj₂_0 : j₂ = 0
              · subst hj₂_0
                exact hj₁_ne0 (hNodupIdxEq hW₁_nd j₁ 0 (Nat.lt_of_succ_lt hj₁_lt) h0_W1 (hWj_eq.trans hW0_eq.symm))
              · have hj₂_W' : j₂ < (edgeHalfChain K₁ DVerts sideOfTet {u, v₁} (dTriFinset τ') b).length := by
                  rw [← hW₂_eq_W']; omega
                have hMem2' : (edgeHalfChain K₁ DVerts sideOfTet {u, v₁} (dTriFinset τ') b)[j₂]'hj₂_W' ∈
                    (edgeHalfChain K₁ DVerts sideOfTet {u, v₁} (dTriFinset τ') b).drop 1 :=
                  hMemDrop1 _ j₂ hj₂_W' (Nat.pos_of_ne_zero hj₂_0)
                have hElemEq : W₁[j₁]'(Nat.lt_of_succ_lt hj₁_lt) =
                    (edgeHalfChain K₁ DVerts sideOfTet {u, v₁} (dTriFinset τ') b)[j₂]'hj₂_W' :=
                  hWj_eq.trans (hGetElem_congr hW₂_eq_W' rfl (Nat.lt_of_succ_lt hj₂_lt) hj₂_W')
                exact hDisjDrop _ hMem1 (hElemEq ▸ hMem2')
            have hj₂_0 : j₂ = 0 := by
              subst hj₁_0
              exact (hNodupIdxEq hW₂_nd 0 j₂ h0_W2 (Nat.lt_of_succ_lt hj₂_lt) (hW0_eq.symm.trans hWj_eq)).symm
            subst hj₁_0 hj₂_0
            simp only [Nat.cast_zero, zero_mul] at hlam₁_j hlam₂_j
            have hlam₁_0 : lam₁ = 0 := by nlinarith
            have hlam₂_0 : lam₂ = 0 := by nlinarith
            rw [hlam₁_0, hlam₂_0]; simp [m₁, m₂]
      rw [hy₁_mk, hy₂_mk, hp_eq, ht_eq']
  · 
    intro F hF
    rw [hWallTrisEq, List.mem_flatMap] at hF
    rcases hF with ⟨r, hr_range, hF_r⟩
    have hr_lt : r < num_sec := List.mem_range.mp hr_range
    obtain ⟨hr, hw₁D, hw₂D, hw₁u, hw₂u, _, _, τ, hτ, hτ_set, hcent⟩ := hSecData r hr_lt
    have huτ : u ∈ dTriFinset τ := by rw [hτ_set]; simp
    have hw₁_sd : zs[r]'hr.1 ∈ dTriFinset τ \ {u} := by rw [hτ_set]; simp [hw₁u]
    have hw₂_sd : zs[(r + 1) % zs.length]'hr.2 ∈ dTriFinset τ \ {u} := by rw [hτ_set]; simp [hw₂u]
    dsimp only [wallSecTris, wallSecTrisDef, zs] at hr hF_r hτ_set hcent hw₁D hw₂D hw₁u hw₂u hw₁_sd hw₂_sd
    rw [dif_pos hr, ← hτ_set, ← hcent, List.mem_append] at hF_r
    have hHandleHalf : ∀ v ∈ dTriFinset τ \ {u}, v ∈ DVerts → v ≠ u →
        F ∈ rectWallFanTris O_u ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v)
          (dTriCentroid2D qPos τ) z_b
          ((edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b).length - 1) →
        (∃ A : R3 →ᵃ[ℝ] (Fin K₁.n → ℝ), Set.EqOn (Ψ_wall u b) A (surfTriHull F)) ∧
        (∃ (v' : Fin K₁.n) (s₂ : Finset (Fin K₁.n))
            (t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
          v' ∈ DVerts ∧ v' ≠ u ∧ t₁ ∈ K₁.tets ∧ sideOfTet t₁ = b ∧
          ({u, v'} : Finset (Fin K₁.n)) ⊂ s₂ ∧ s₂ ⊂ tetFinset t₁ ∧
          Ψ_wall u b '' (surfTriHull F) ⊆
            convexHull ℝ ({simpBarycenter K₁.n {u, v'}, simpBarycenter K₁.n s₂,
              simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ))) := by
      intro v hv_sd hvD hvu hF_in
      have hCar := (hRectInst u hu b τ hτ huτ v hv_sd).1
      have hTriF := (hRectInst u hu b τ hτ huτ v hv_sd).2.2.1
      have hSubF : surfTriHull F ⊆
          {y : R3 | (y 0, y 1) ∈ segment ℝ ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v)
            (dTriCentroid2D qPos τ) ∧ (if b then 0 ≤ y 2 ∧ y 2 ≤ 1 else -1 ≤ y 2 ∧ y 2 ≤ 0)} := by
        intro y hy; rw [hCar]; exact Set.mem_iUnion₂.mpr ⟨F, hF_in, hy⟩
      have hEqF := (hRectEqOn u hu b τ hτ huτ v hv_sd).mono hSubF
      obtain ⟨_, _, ⟨A, hA⟩, ⟨s₂, s₃, hFlagOr, hs₁_sub, hs₂_sub, hImg⟩⟩ := hTriF F hF_in
      have he_sub : ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
        intro x hx; simp at hx; rcases hx with rfl | rfl
        · exact huτ
        · exact (Finset.mem_sdiff.mp hv_sd).1
      obtain ⟨hW_len, _, hW_last, hW_adj, _, _, _⟩ := hChains u hu v hvD hvu.symm τ hτ he_sub b
      have hFindTet : ∃ t₁ ∈ K₁.tets, sideOfTet t₁ = b ∧ s₃ = tetFinset t₁ := by
        rcases hFlagOr with ⟨_, hs₃_eq⟩ | ⟨k, hk, hPair⟩
        · obtain ⟨t_s, ht_s, _, hside_s, hEq_s, _⟩ := hW_last (by omega)
          refine ⟨t_s, ht_s, hside_s, ?_⟩
          rw [hs₃_eq, List.getD_eq_getElem _ _ (by omega), hEq_s]
        · obtain ⟨h34, t₁, ht₁, hside₁, _, hTetOr, _⟩ := hW_adj k hk
          refine ⟨t₁, ht₁, hside₁, ?_⟩
          have hc_lt : s₂.card < s₃.card := Finset.card_lt_card hs₂_sub
          have ht_card : (tetFinset t₁).card = 4 := hTetCard4 t₁ ht₁
          rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases hTetOr with hEqA | hEqB
            · rw [hEqA, ht_card] at hc_lt
              rcases h34 with ⟨_, hc4, _⟩ | ⟨_, hc3, _⟩ <;> omega
            · exact hEqB
          · rcases hTetOr with hEqA | hEqB
            · exact hEqA
            · rw [hEqB, ht_card] at hc_lt
              rcases h34 with ⟨hc3, _, _⟩ | ⟨hc4, _, _⟩ <;> omega
      obtain ⟨t₁, ht₁, hside₁, rfl⟩ := hFindTet
      refine ⟨⟨A, hEqF.trans hA⟩, v, s₂, t₁, hvD, hvu, ht₁, hside₁, hs₁_sub, hs₂_sub, ?_⟩
      rw [hEqF.image_eq]
      exact hImg
    rcases hF_r with hF1 | hF2
    · exact hHandleHalf _ hw₁_sd hw₁D hw₁u hF1
    · exact hHandleHalf _ hw₂_sd hw₂D hw₂u hF2
  · 
    rintro p ⟨τ, hτ, huτ, v, hv_sd, ⟨a, lam, ha, hlam, hsum_al, hp_eq⟩⟩
    have ha_eq : a = 1 - lam := by linarith
    have hlam_Icc : lam ∈ Set.Icc (0 : ℝ) 1 := ⟨hlam, by linarith⟩
    have hy_rect : BraidClosure.mkR3 p.1 p.2 0 ∈
        {y : R3 | (y 0, y 1) ∈ segment ℝ ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v)
          (dTriCentroid2D qPos τ) ∧ (if b then 0 ≤ y 2 ∧ y 2 ≤ 1 else -1 ≤ y 2 ∧ y 2 ≤ 0)} := by
      refine ⟨?_, ?_⟩
      · rw [hMkR3_0, hMkR3_1, ← hp_eq]
        exact ⟨a, lam, ha, hlam, hsum_al, rfl⟩
      · rw [hMkR3_2]; cases b <;> norm_num
    rw [hRectEqOn u hu b τ hτ huτ v hv_sd hy_rect]
    have hp_lam : p = (1 - lam) • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v) +
        lam • dTriCentroid2D qPos τ := by
      rw [← hp_eq, ha_eq]
    have hEq0 := (hRectInst u hu b τ hτ huτ v hv_sd).2.2.2.2.2.1
    rw [hp_lam, hEq0 lam hlam_Icc, ← hG1SegFormula u τ hτ huτ v hv_sd lam hlam_Icc]
  · 
    rintro y ⟨⟨τ, hτ, huτ, v, hv_sd, ⟨a, lam, ha, hlam, hsum_al, hp_eq⟩⟩, hy_z⟩ hy2_ne
    have huv : u ≠ v := fun h => (Finset.mem_sdiff.mp hv_sd).2 (Finset.mem_singleton.mpr h.symm)
    have hvD : v ∈ DVerts := (hDTriProps τ hτ).2.2.2.2 (Finset.mem_sdiff.mp hv_sd).1
    have he_sub : ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
      intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact huτ
      · exact (Finset.mem_sdiff.mp hv_sd).1
    have hlam_Icc : lam ∈ Set.Icc (0 : ℝ) 1 := ⟨hlam, by linarith⟩
    let t : ℝ := z_b * y 2
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [t, z_b]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy_z ⊢
      · exact ⟨by linarith [hy_z.2], by linarith [hy_z.1]⟩
      · exact ⟨by linarith [hy_z.1], by linarith [hy_z.2]⟩
    have ht_pos : 0 < t := by
      rcases eq_or_lt_of_le ht_Icc.1 with ht0 | hpos
      · exfalso
        have hz_ne : z_b ≠ 0 := by dsimp [z_b]; cases b <;> norm_num
        exact absurd (mul_eq_zero.mp ht0.symm) (by push_neg; exact ⟨hz_ne, hy2_ne⟩)
      · exact hpos
    have hy_mk : y = BraidClosure.mkR3 (((1 - lam) • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v) +
        lam • dTriCentroid2D qPos τ).1)
        (((1 - lam) • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v) +
        lam • dTriCentroid2D qPos τ).2) (t * z_b) := by
      have ha_eq : a = 1 - lam := by linarith
      have h01 : (y 0, y 1) = (1 - lam) • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v) +
          lam • dTriCentroid2D qPos τ := by rw [← ha_eq]; exact hp_eq.symm
      have h2 : t * z_b = y 2 := by dsimp [t, z_b]; cases b <;> simp <;> ring
      rw [← congrArg Prod.fst h01, ← congrArg Prod.snd h01, h2, hEtaR3]
    have hEqOn := hRectEqOn u hu b τ hτ huτ v hv_sd
      ⟨by rw [← hp_eq]; exact ⟨a, lam, ha, hlam, hsum_al, rfl⟩, hy_z⟩
    rw [hEqOn]
    have hEval := (hRectInst u hu b τ hτ huτ v hv_sd).2.2.2.2.1
    clear hStar2D hRectInst hSecRectUnion hWallCar hWallTrisEq hSecData hSecSetNe hRectEqOn
    obtain ⟨hW_len, _, hW_last, hW_adj, hW_elt, _, _⟩ := hChains u hu v hvD huv τ hτ he_sub b
    set W := edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b
    rcases le_or_gt t lam with hF0 | hFk
    · have h1 := (hEval lam hlam_Icc t ht_Icc).1 hF0
      rw [← hy_mk] at h1
      obtain ⟨t_s, ht_s, hsub_s, _, hEq_s, w_s, hw_s_in, hw_s_notD⟩ := hW_last (by omega)
      have hget_s : W.getD (W.length - 1) ∅ = tetFinset t_s := by
        rw [List.getD_eq_getElem _ _ (by omega), hEq_s]
      rw [hget_s] at h1
      have hcard_d : (dTriFinset τ).card = 3 := (hDTriProps τ hτ).2.2.2.1
      have hcard_ts : (tetFinset t_s).card = 4 := hTetCard4 t_s ht_s
      have hSupp := (barycentric_flag_level_set_uniqueness_and_support K₁.n u v
        (dTriFinset τ) (tetFinset t_s) (1 - lam) (lam - t) t huv hcard_d hcard_ts
        (hSsubsetCard he_sub (by rw [Finset.card_pair huv, hcard_d]; omega))
        (hSsubsetCard hsub_s (by omega))
        (by linarith [hlam_Icc.2]) (by linarith) ht_Icc.1 (by ring)).2.1
      refine ⟨w_s, hw_s_notD, ?_⟩
      rw [h1]
      exact (hSupp w_s).mpr (Or.inr (Or.inr ⟨ht_pos, hw_s_in⟩))
    · obtain ⟨k, hk, hk_lo, hk_hi, h1⟩ := (hEval lam hlam_Icc t ht_Icc).2 hFk
      rw [← hy_mk] at h1
      let γ : ℝ := ((W.length - 1 : ℕ) : ℝ) * lam - (k : ℝ) * t
      let δ : ℝ := ((k + 1 : ℕ) : ℝ) * t - ((W.length - 1 : ℕ) : ℝ) * lam
      rcases (hW_adj k hk).1 with ⟨hc3, hc4, hss⟩ | ⟨hc4, hc3, hss⟩
      · obtain ⟨w, hwNotD, hw_eq⟩ := (hW_elt ⟨k, Nat.lt_of_succ_lt hk⟩).1 hc3
        dsimp only at hw_eq
        have he_ss : ({u, v} : Finset (Fin K₁.n)) ⊂ W[k]'(Nat.lt_of_succ_lt hk) :=
          hSsubsetCard (hSubPairTriple u v w _ hw_eq) (by rw [Finset.card_pair huv, hc3]; omega)
        have h1' : rectWallFanEval K₁.n ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v)
            (dTriCentroid2D qPos τ) z_b {u, v} (dTriFinset τ) W y =
            (1 - t) • simpBarycenter K₁.n {u, v} + δ • simpBarycenter K₁.n (W[k]'(Nat.lt_of_succ_lt hk)) +
              γ • simpBarycenter K₁.n (W[k + 1]'hk) := by
          rw [h1]; dsimp [γ, δ]; abel
        have hSupp := (barycentric_flag_level_set_uniqueness_and_support K₁.n u v
          (W[k]'(Nat.lt_of_succ_lt hk)) (W[k + 1]'hk) (1 - t) δ γ huv hc3 hc4 he_ss hss
          (by linarith [ht_Icc.2]) (by dsimp [δ]; linarith) (by dsimp [γ]; linarith)
          (by dsimp [γ, δ]; push_cast; ring)).2.1
        refine ⟨w, hwNotD, ?_⟩
        rw [h1']
        have hw_in2 : w ∈ W[k]'(Nat.lt_of_succ_lt hk) := by rw [hw_eq]; simp
        have hw_in3 : w ∈ W[k + 1]'hk := hss.1 hw_in2
        have hsum_gd : γ + δ = t := by dsimp [γ, δ]; push_cast; ring
        have hpos_or : 0 < δ ∨ 0 < γ := by
          by_contra hno; push_neg at hno; linarith
        rcases hpos_or with hpos_d | hpos_g
        · exact (hSupp w).mpr (Or.inr (Or.inl ⟨hpos_d, hw_in2⟩))
        · exact (hSupp w).mpr (Or.inr (Or.inr ⟨hpos_g, hw_in3⟩))
      · obtain ⟨w, hwNotD, hw_eq⟩ := (hW_elt ⟨k + 1, hk⟩).1 hc3
        dsimp only at hw_eq
        have he_ss : ({u, v} : Finset (Fin K₁.n)) ⊂ W[k + 1]'hk :=
          hSsubsetCard (hSubPairTriple u v w _ hw_eq) (by rw [Finset.card_pair huv, hc3]; omega)
        have hSupp := (barycentric_flag_level_set_uniqueness_and_support K₁.n u v
          (W[k + 1]'hk) (W[k]'(Nat.lt_of_succ_lt hk)) (1 - t) γ δ huv hc3 hc4 he_ss hss
          (by linarith [ht_Icc.2]) (by dsimp [γ]; linarith) (by dsimp [δ]; linarith)
          (by dsimp [γ, δ]; push_cast; ring)).2.1
        refine ⟨w, hwNotD, ?_⟩
        rw [h1]
        have hw_in2 : w ∈ W[k + 1]'hk := by rw [hw_eq]; simp
        have hw_in3 : w ∈ W[k]'(Nat.lt_of_succ_lt hk) := hss.1 hw_in2
        have hsum_gd : γ + δ = t := by dsimp [γ, δ]; push_cast; ring
        have hpos_or : 0 < γ ∨ 0 < δ := by
          by_contra hno; push_neg at hno; linarith
        rcases hpos_or with hpos_g | hpos_d
        · exact (hSupp w).mpr (Or.inr (Or.inl ⟨hpos_g, hw_in2⟩))
        · exact (hSupp w).mpr (Or.inr (Or.inr ⟨hpos_d, hw_in3⟩))
  · 
    intro v₀ hv₀D hv₀u
    refine ⟨?_, ?_⟩
    · rintro y ⟨⟨τ, hτ, huτ, v, hv_sd, ⟨a, lam, ha, hlam, hsum_al, hp_eq⟩⟩, hy_z⟩ ⟨_, hDom⟩
      have huv : u ≠ v := fun h => (Finset.mem_sdiff.mp hv_sd).2 (Finset.mem_singleton.mpr h.symm)
      have hvD : v ∈ DVerts := (hDTriProps τ hτ).2.2.2.2 (Finset.mem_sdiff.mp hv_sd).1
      have he_sub : ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
        intro x hx; simp at hx; rcases hx with rfl | rfl
        · exact huτ
        · exact (Finset.mem_sdiff.mp hv_sd).1
      have hlam_Icc : lam ∈ Set.Icc (0 : ℝ) 1 := ⟨hlam, by linarith⟩
      let t : ℝ := z_b * y 2
      have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp only [t, z_b]
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy_z ⊢
        · exact ⟨by linarith [hy_z.2], by linarith [hy_z.1]⟩
        · exact ⟨by linarith [hy_z.1], by linarith [hy_z.2]⟩
      have ha_eq : a = 1 - lam := by linarith
      have hy_mk : y = BraidClosure.mkR3 (((1 - lam) • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v) +
          lam • dTriCentroid2D qPos τ).1)
          (((1 - lam) • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v) +
          lam • dTriCentroid2D qPos τ).2) (t * z_b) := by
        have h01 : (y 0, y 1) = (1 - lam) • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v) +
            lam • dTriCentroid2D qPos τ := by rw [← ha_eq]; exact hp_eq.symm
        have h2 : t * z_b = y 2 := by dsimp [t, z_b]; cases b <;> simp <;> ring
        rw [← congrArg Prod.fst h01, ← congrArg Prod.snd h01, h2, hEtaR3]
      have hEqOn := hRectEqOn u hu b τ hτ huτ v hv_sd
        ⟨by rw [← hp_eq]; exact ⟨a, lam, ha, hlam, hsum_al, rfl⟩, hy_z⟩
      rw [hEqOn] at hDom
      have hEval := (hRectInst u hu b τ hτ huτ v hv_sd).2.2.2.2.1
      clear hStar2D hRectInst hSecRectUnion hWallCar hWallTrisEq hSecData hSecSetNe hRectEqOn
      obtain ⟨hW_len, _, hW_last, hW_adj, hW_elt, _, _⟩ := hChains u hu v hvD huv τ hτ he_sub b
      set W := edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b
      have hgam_u : (y 0, y 1) ∈ dualGammaInt2D qPos dTris u :=
        ⟨τ, hτ, huτ, v, hv_sd, ⟨a, lam, ha, hlam, hsum_al, hp_eq⟩⟩
      by_cases hv₀_eq_v : v₀ = v
      · subst hv₀_eq_v
        refine ⟨hgam_u, τ, hτ, (Finset.mem_sdiff.mp hv_sd).1, u, ?_, ?_⟩
        · exact Finset.mem_sdiff.mpr ⟨huτ, Finset.notMem_singleton.mpr huv⟩
        · refine ⟨a, lam, ha, hlam, hsum_al, ?_⟩
          rw [show (1 / 2 : ℝ) • qPos v₀ + (1 / 2 : ℝ) • qPos u =
              (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₀ from add_comm _ _, hp_eq]
      · refine ⟨hgam_u, ?_⟩
        rcases le_or_gt t lam with hF0 | hFk
        · have h1 := (hEval lam hlam_Icc t ht_Icc).1 hF0
          rw [← hy_mk] at h1
          obtain ⟨t_s, ht_s, hsub_s, hside_s, hEq_s, _⟩ := hW_last (by omega)
          have hget_s : W.getD (W.length - 1) ∅ = tetFinset t_s := by
            rw [List.getD_eq_getElem _ _ (by omega), hEq_s]
          rw [hget_s] at h1
          rw [h1] at hDom
          have hcard_d : (dTriFinset τ).card = 3 := (hDTriProps τ hτ).2.2.2.1
          have hcard_ts : (tetFinset t_s).card = 4 := hTetCard4 t_s ht_s
          have hCrit := ((barycentric_flag_level_set_uniqueness_and_support K₁.n u v
            (dTriFinset τ) (tetFinset t_s) (1 - lam) (lam - t) t huv hcard_d hcard_ts
            (hSsubsetCard he_sub (by rw [Finset.card_pair huv, hcard_d]; omega))
            (hSsubsetCard hsub_s (by omega))
            (by linarith [hlam_Icc.2]) (by linarith) ht_Icc.1 (by ring)).2.2.2.1 v₀ hv₀u).mp hDom
          rcases hCrit with h_eq | ⟨hlam_1, hIn_d, hIn_ts⟩
          · exact absurd h_eq hv₀_eq_v
          · have hlam_one : lam = 1 := by linarith
            have ha_zero : a = 0 := by linarith
            have hv₀_in_τ : v₀ ∈ dTriFinset τ := by
              rcases eq_or_lt_of_le (show 0 ≤ lam - t by linarith) with hdiff0 | hdiff_pos
              · have ht_one : 0 < t := by linarith
                have hv₀_ts : v₀ ∈ tetFinset t_s := hIn_ts ht_one
                rw [← (hUniqueSeed τ hτ b).2 t_s ht_s hsub_s hside_s]
                exact Finset.mem_inter.mpr ⟨hv₀_ts, hv₀D⟩
              · exact hIn_d hdiff_pos
            refine ⟨τ, hτ, hv₀_in_τ, u, Finset.mem_sdiff.mpr ⟨huτ, Finset.notMem_singleton.mpr hv₀u.symm⟩, ?_⟩
            refine ⟨0, 1, le_rfl, zero_le_one, by ring, ?_⟩
            rw [← hp_eq, ha_zero, hlam_one]; simp
        · exfalso
          obtain ⟨k, hk, hk_lo, hk_hi, h1⟩ := (hEval lam hlam_Icc t ht_Icc).2 hFk
          rw [← hy_mk] at h1
          let γ : ℝ := ((W.length - 1 : ℕ) : ℝ) * lam - (k : ℝ) * t
          let δ : ℝ := ((k + 1 : ℕ) : ℝ) * t - ((W.length - 1 : ℕ) : ℝ) * lam
          rcases (hW_adj k hk).1 with ⟨hc3, hc4, hss⟩ | ⟨hc4, hc3, hss⟩
          · obtain ⟨w, hwNotD, hw_eq⟩ := (hW_elt ⟨k, Nat.lt_of_succ_lt hk⟩).1 hc3
            dsimp only at hw_eq
            have he_ss : ({u, v} : Finset (Fin K₁.n)) ⊂ W[k]'(Nat.lt_of_succ_lt hk) :=
              hSsubsetCard (hSubPairTriple u v w _ hw_eq) (by rw [Finset.card_pair huv, hc3]; omega)
            have h1' : rectWallFanEval K₁.n ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v)
                (dTriCentroid2D qPos τ) z_b {u, v} (dTriFinset τ) W y =
                (1 - t) • simpBarycenter K₁.n {u, v} + δ • simpBarycenter K₁.n (W[k]'(Nat.lt_of_succ_lt hk)) +
                  γ • simpBarycenter K₁.n (W[k + 1]'hk) := by rw [h1]; dsimp [γ, δ]; abel
            rw [h1'] at hDom
            have hCrit := ((barycentric_flag_level_set_uniqueness_and_support K₁.n u v
              (W[k]'(Nat.lt_of_succ_lt hk)) (W[k + 1]'hk) (1 - t) δ γ huv hc3 hc4 he_ss hss
              (by linarith [ht_Icc.2]) (by dsimp [δ]; linarith) (by dsimp [γ]; linarith)
              (by dsimp [γ, δ]; push_cast; ring)).2.2.2.1 v₀ hv₀u).mp hDom
            rcases hCrit with h_eq | ⟨ht_1, hIn2, hIn3⟩
            · exact hv₀_eq_v h_eq
            · have ht_one : t = 1 := by linarith
              have hδ_0 : δ = 0 := by
                by_contra hne
                have hpos : 0 < δ := lt_of_le_of_ne (by dsimp [δ]; linarith) (Ne.symm hne)
                have hv₀_in := hIn2 hpos
                rw [hw_eq] at hv₀_in
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv₀_in
                rcases hv₀_in with rfl | rfl | rfl
                · exact hv₀u rfl
                · exact hv₀_eq_v rfl
                · exact hwNotD hv₀D
              have hγ_1 : 0 < γ := by
                have : γ + δ = t := by dsimp [γ, δ]; push_cast; ring
                linarith
              have hv₀_in3 := hIn3 hγ_1
              have hk1_last : k + 1 = W.length - 1 := by
                by_contra hne_last
                have hlt2 : (k + 1) + 1 < W.length := by omega
                have hinter := ((hW_elt ⟨k + 1, hk⟩).2 hc4).2 hlt2
                have hv₀_uv : v₀ ∈ ({u, v} : Finset (Fin K₁.n)) := by
                  rw [← hinter]; exact Finset.mem_inter.mpr ⟨hv₀_in3, hv₀D⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv₀_uv
                rcases hv₀_uv with rfl | rfl
                · exact hv₀u rfl
                · exact hv₀_eq_v rfl
              have hcast : ((k + 1 : ℕ) : ℝ) = ((W.length - 1 : ℕ) : ℝ) := by exact_mod_cast hk1_last
              dsimp [δ] at hδ_0
              rw [hcast] at hδ_0
              have hN_pos : (0 : ℝ) < ((W.length - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
              nlinarith
          · obtain ⟨w, hwNotD, hw_eq⟩ := (hW_elt ⟨k + 1, hk⟩).1 hc3
            dsimp only at hw_eq
            have he_ss : ({u, v} : Finset (Fin K₁.n)) ⊂ W[k + 1]'hk :=
              hSsubsetCard (hSubPairTriple u v w _ hw_eq) (by rw [Finset.card_pair huv, hc3]; omega)
            rw [h1] at hDom
            have hCrit := ((barycentric_flag_level_set_uniqueness_and_support K₁.n u v
              (W[k + 1]'hk) (W[k]'(Nat.lt_of_succ_lt hk)) (1 - t) γ δ huv hc3 hc4 he_ss hss
              (by linarith [ht_Icc.2]) (by dsimp [γ]; linarith) (by dsimp [δ]; linarith)
              (by dsimp [γ, δ]; push_cast; ring)).2.2.2.1 v₀ hv₀u).mp hDom
            rcases hCrit with h_eq | ⟨ht_1, hIn2, hIn3⟩
            · exact hv₀_eq_v h_eq
            · have ht_one : t = 1 := by linarith
              have hγ_0 : γ = 0 := by
                by_contra hne
                have hpos : 0 < γ := lt_of_le_of_ne (by dsimp [γ]; linarith) (Ne.symm hne)
                have hv₀_in := hIn2 hpos
                rw [hw_eq] at hv₀_in
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv₀_in
                rcases hv₀_in with rfl | rfl | rfl
                · exact hv₀u rfl
                · exact hv₀_eq_v rfl
                · exact hwNotD hv₀D
              have hδ_1 : 0 < δ := by
                have : γ + δ = t := by dsimp [γ, δ]; push_cast; ring
                linarith
              have hv₀_in3 := hIn3 hδ_1
              have hinter := ((hW_elt ⟨k, Nat.lt_of_succ_lt hk⟩).2 hc4).2 hk
              have hv₀_uv : v₀ ∈ ({u, v} : Finset (Fin K₁.n)) := by
                rw [← hinter]; exact Finset.mem_inter.mpr ⟨hv₀_in3, hv₀D⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv₀_uv
              rcases hv₀_uv with rfl | rfl
              · exact hv₀u rfl
              · exact hv₀_eq_v rfl
    · 
      rintro y ⟨⟨hgam_u, hy_zu⟩, ⟨hgam_v, hy_zv⟩⟩
      have hgu_le_gv : g₁ (y 0, y 1) u ≤ g₁ (y 0, y 1) v₀ :=
        hStarMaxG1 v₀ hv₀D (y 0, y 1) hgam_v u
      have hgv_le_gu : g₁ (y 0, y 1) v₀ ≤ g₁ (y 0, y 1) u :=
        hStarMaxG1 u hu (y 0, y 1) hgam_u v₀
      have hg_eq : g₁ (y 0, y 1) v₀ = g₁ (y 0, y 1) u := le_antisymm hgv_le_gu hgu_le_gv
      rcases hgam_u with ⟨τ, hτ, huτ, w, hw_sd, ⟨a, lam, ha, hlam, hsum_al, hp_eq⟩⟩
      have ha_eq : a = 1 - lam := by linarith
      have hlam_Icc : lam ∈ Set.Icc (0 : ℝ) 1 := ⟨hlam, by linarith⟩
      have hp_lam : (y 0, y 1) = (1 - lam) • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w) +
          lam • dTriCentroid2D qPos τ := by rw [← hp_eq, ha_eq]
      have hg_form := hG1SegFormula u τ hτ huτ w hw_sd lam hlam_Icc
      rw [← hp_lam] at hg_form
      have hcard_d : (dTriFinset τ).card = 3 := (hDTriProps τ hτ).2.2.2.1
      have huv_w : u ≠ w := fun h => (Finset.mem_sdiff.mp hw_sd).2 (Finset.mem_singleton.mpr h.symm)
      have hcard_uw : ({u, w} : Finset (Fin K₁.n)).card = 2 := Finset.card_pair huv_w
      have hgu_val : g₁ (y 0, y 1) u = (1 - lam) / 2 + lam / 3 := by
        rw [hg_form]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
          Finset.mem_insert, Finset.mem_singleton, true_or, huτ, ↓reduceIte, hcard_uw, hcard_d]
        ring
      have hCommonSeg : v₀ ∈ dTriFinset τ ∧
          (y 0, y 1) ∈ segment ℝ ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₀)
            (dTriCentroid2D qPos τ) := by
        by_cases hv₀_w : v₀ = w
        · subst hv₀_w
          exact ⟨(Finset.mem_sdiff.mp hw_sd).1, a, lam, ha, hlam, hsum_al, hp_eq⟩
        · have hv₀_in : v₀ ∈ dTriFinset τ := by
            by_contra hv₀_not
            have hgv₀_0 : g₁ (y 0, y 1) v₀ = 0 := by
              rw [hg_form]
              simp [simpBarycenter, hv₀u, hv₀_w, hv₀_not]
            linarith [hlam_Icc.1, hlam_Icc.2]
          have hgv₀_val : g₁ (y 0, y 1) v₀ = lam / 3 := by
            rw [hg_form]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
              Finset.mem_insert, Finset.mem_singleton, hv₀u, hv₀_w, or_self, ↓reduceIte,
              hv₀_in, hcard_d]
            ring
          have hlam_1 : lam = 1 := by linarith
          have ha_0 : a = 0 := by linarith
          refine ⟨hv₀_in, 0, 1, le_rfl, zero_le_one, by ring, ?_⟩
          rw [← hp_eq, ha_0, hlam_1]; simp
      have hv₀_sd_u : v₀ ∈ dTriFinset τ \ {u} :=
        Finset.mem_sdiff.mpr ⟨hCommonSeg.1, Finset.notMem_singleton.mpr hv₀u⟩
      have hu_sd_v₀ : u ∈ dTriFinset τ \ {v₀} :=
        Finset.mem_sdiff.mpr ⟨huτ, Finset.notMem_singleton.mpr hv₀u.symm⟩
      have hy_rect_u := hRectEqOn u hu b τ hτ huτ v₀ hv₀_sd_u ⟨hCommonSeg.2, hy_zu⟩
      have hm_comm : (1 / 2 : ℝ) • qPos v₀ + (1 / 2 : ℝ) • qPos u =
          (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₀ := add_comm _ _
      have hy_rect_v := hRectEqOn v₀ hv₀D b τ hτ hCommonSeg.1 u hu_sd_v₀
        ⟨hm_comm ▸ hCommonSeg.2, hy_zv⟩
      rw [hy_rect_u, hy_rect_v, hm_comm, Finset.pair_comm u v₀]
  · 
    rintro y ⟨⟨τ, hτ, huτ, v, hv_sd, ⟨a, lam, ha, hlam, hsum_al, hp_eq⟩⟩, hy_z⟩
    have huv : u ≠ v := fun h => (Finset.mem_sdiff.mp hv_sd).2 (Finset.mem_singleton.mpr h.symm)
    have hvD : v ∈ DVerts := (hDTriProps τ hτ).2.2.2.2 (Finset.mem_sdiff.mp hv_sd).1
    have he_sub : ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
      intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact huτ
      · exact (Finset.mem_sdiff.mp hv_sd).1
    have hlam_Icc : lam ∈ Set.Icc (0 : ℝ) 1 := ⟨hlam, by linarith⟩
    have ha_eq : a = 1 - lam := by linarith
    let m_e := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v
    let c_τ := dTriCentroid2D qPos τ
    have hp_seg : (y 0, y 1) ∈ segment ℝ m_e c_τ := ⟨a, lam, ha, hlam, hsum_al, hp_eq⟩
    obtain ⟨hdet_mc, hBdry2D⟩ := (hStar2D u hu).1 τ hτ huτ v hv_sd
    have hm_ne_c : m_e ≠ c_τ := by
      intro hEq; apply hdet_mc; dsimp only [m_e, c_τ] at hEq; rw [hEq]; dsimp [det2D]; ring
    have hp_eq_me_iff : (y 0, y 1) = m_e ↔ lam = 0 := by
      constructor
      · intro hEq
        have h1 : (1 - lam) • m_e + lam • c_τ = m_e := by rw [← ha_eq, hp_eq, hEq]
        have h2 : lam • (c_τ - m_e) = 0 := by
          ext <;> [have := congrArg Prod.fst h1; have := congrArg Prod.snd h1] <;>
            dsimp at this ⊢ <;> linarith
        rcases smul_eq_zero.mp h2 with h0 | hsub0
        · exact h0
        · exact absurd (sub_eq_zero.mp hsub0).symm hm_ne_c
      · intro h0
        rw [← hp_eq, ha_eq, h0, sub_zero, one_smul, zero_smul, add_zero]
    let t : ℝ := z_b * y 2
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [t, z_b]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy_z ⊢
      · exact ⟨by linarith [hy_z.2], by linarith [hy_z.1]⟩
      · exact ⟨by linarith [hy_z.1], by linarith [hy_z.2]⟩
    have hy_mk : y = BraidClosure.mkR3 (((1 - lam) • m_e + lam • c_τ).1)
        (((1 - lam) • m_e + lam • c_τ).2) (t * z_b) := by
      have h01 : (y 0, y 1) = (1 - lam) • m_e + lam • c_τ := by rw [← ha_eq]; exact hp_eq.symm
      have h2 : t * z_b = y 2 := by dsimp [t, z_b]; cases b <;> simp <;> ring
      rw [← congrArg Prod.fst h01, ← congrArg Prod.snd h01, h2, hEtaR3]
    rw [hRectEqOn u hu b τ hτ huτ v hv_sd ⟨hp_seg, hy_z⟩,
        show max (|y 0|) (|y 1|) = 1 ↔ max (|(y 0, y 1).1|) (|(y 0, y 1).2|) = 1 from Iff.rfl,
        hBdry2D (y 0, y 1) hp_seg, hp_eq_me_iff]
    have hEval := (hRectInst u hu b τ hτ huτ v hv_sd).2.2.2.2.1
    have hSideE := (hRectInst u hu b τ hτ huτ v hv_sd).2.2.2.2.2.2.1
    clear hStar2D hRectInst hSecRectUnion hWallCar hWallTrisEq hSecData hSecSetNe hRectEqOn hBdry2D
    obtain ⟨hW_len, _, hW_last, hW_adj, hW_elt, _, hW_bdry⟩ := hChains u hu v hvD huv τ hτ he_sub b
    set W := edgeHalfChain K₁ DVerts sideOfTet {u, v} (dTriFinset τ) b
    constructor
    · rintro ⟨f, hf_bdry, hz_f⟩
      have hf_card : f.card = 3 := hf_bdry.1
      rcases le_or_gt t lam with hF0 | hFk
      · have h1 := (hEval lam hlam_Icc t ht_Icc).1 hF0
        rw [← hy_mk] at h1
        obtain ⟨t_s, ht_s, hsub_s, _, hEq_s, _⟩ := hW_last (by omega)
        have hget_s : W.getD (W.length - 1) ∅ = tetFinset t_s := by
          rw [List.getD_eq_getElem _ _ (by omega), hEq_s]
        rw [hget_s] at h1
        rw [h1] at hz_f
        have hcard_d : (dTriFinset τ).card = 3 := (hDTriProps τ hτ).2.2.2.1
        have hcard_ts : (tetFinset t_s).card = 4 := hTetCard4 t_s ht_s
        obtain ⟨ht_0, he_f, hd_f⟩ := ((barycentric_flag_level_set_uniqueness_and_support K₁.n u v
          (dTriFinset τ) (tetFinset t_s) (1 - lam) (lam - t) t huv hcard_d hcard_ts
          (hSsubsetCard he_sub (by rw [Finset.card_pair huv, hcard_d]; omega))
          (hSsubsetCard hsub_s (by omega))
          (by linarith [hlam_Icc.2]) (by linarith) ht_Icc.1 (by ring)).2.2.2.2.1 f hf_card).mp hz_f
        refine ⟨?_, f, hf_bdry, he_f⟩
        by_contra hlam_ne
        have hlam_pos : 0 < lam - t := by
          have : 0 < lam := lt_of_le_of_ne hlam_Icc.1 (Ne.symm hlam_ne)
          linarith
        have hEq_df : dTriFinset τ = f := hd_f hlam_pos
        exact (hDiskTris τ hτ).2.1 (by rwa [hEq_df])
      · obtain ⟨k, hk, hk_lo, hk_hi, h1⟩ := (hEval lam hlam_Icc t ht_Icc).2 hFk
        rw [← hy_mk] at h1
        let γ : ℝ := ((W.length - 1 : ℕ) : ℝ) * lam - (k : ℝ) * t
        let δ : ℝ := ((k + 1 : ℕ) : ℝ) * t - ((W.length - 1 : ℕ) : ℝ) * lam
        have hsum_gd : γ + δ = t := by dsimp [γ, δ]; push_cast; ring
        have ht_pos : 0 < t := by linarith [hlam_Icc.1]
        have hN_pos : (0 : ℝ) < ((W.length - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rcases (hW_adj k hk).1 with ⟨hc3, hc4, hss⟩ | ⟨hc4, hc3, hss⟩
        · obtain ⟨w, _, hw_eq⟩ := (hW_elt ⟨k, Nat.lt_of_succ_lt hk⟩).1 hc3
          dsimp only at hw_eq
          have he_ss : ({u, v} : Finset (Fin K₁.n)) ⊂ W[k]'(Nat.lt_of_succ_lt hk) :=
            hSsubsetCard (hSubPairTriple u v w _ hw_eq) (by rw [Finset.card_pair huv, hc3]; omega)
          have h1' : rectWallFanEval K₁.n m_e c_τ z_b {u, v} (dTriFinset τ) W y =
              (1 - t) • simpBarycenter K₁.n {u, v} + δ • simpBarycenter K₁.n (W[k]'(Nat.lt_of_succ_lt hk)) +
                γ • simpBarycenter K₁.n (W[k + 1]'hk) := by rw [h1]; dsimp [γ, δ]; abel
          rw [h1'] at hz_f
          obtain ⟨hγ_0, he_f, hk_f⟩ := ((barycentric_flag_level_set_uniqueness_and_support K₁.n u v
            (W[k]'(Nat.lt_of_succ_lt hk)) (W[k + 1]'hk) (1 - t) δ γ huv hc3 hc4 he_ss hss
            (by linarith [ht_Icc.2]) (by dsimp [δ]; linarith) (by dsimp [γ]; linarith)
            (by dsimp [γ, δ]; push_cast; ring)).2.2.2.2.1 f hf_card).mp hz_f
          have hBdryE : ∃ f' : Finset (Fin K₁.n), K₁.isBdryFace f' ∧ ({u, v} : Finset (Fin K₁.n)) ⊆ f' :=
            ⟨f, hf_bdry, he_f⟩
          have hWk_eq_f : W[k]'(Nat.lt_of_succ_lt hk) = f := hk_f (by linarith)
          have hk_0 : k = 0 := by
            by_contra hk_ne0
            exact (hW_bdry hBdryE).2.2.1 ⟨k, Nat.lt_of_succ_lt hk⟩ (Nat.pos_of_ne_zero hk_ne0) (by rwa [hWk_eq_f])
          subst hk_0
          dsimp only [γ] at hγ_0
          simp only [Nat.cast_zero, zero_mul, sub_zero] at hγ_0
          exact ⟨(mul_eq_zero.mp hγ_0).resolve_left (ne_of_gt hN_pos), hBdryE⟩
        · obtain ⟨w, _, hw_eq⟩ := (hW_elt ⟨k + 1, hk⟩).1 hc3
          dsimp only at hw_eq
          have he_ss : ({u, v} : Finset (Fin K₁.n)) ⊂ W[k + 1]'hk :=
            hSsubsetCard (hSubPairTriple u v w _ hw_eq) (by rw [Finset.card_pair huv, hc3]; omega)
          rw [h1] at hz_f
          obtain ⟨hδ_0, he_f, hk1_f⟩ := ((barycentric_flag_level_set_uniqueness_and_support K₁.n u v
            (W[k + 1]'hk) (W[k]'(Nat.lt_of_succ_lt hk)) (1 - t) γ δ huv hc3 hc4 he_ss hss
            (by linarith [ht_Icc.2]) (by dsimp [γ]; linarith) (by dsimp [δ]; linarith)
            (by dsimp [γ, δ]; push_cast; ring)).2.2.2.2.1 f hf_card).mp hz_f
          have hBdryE : ∃ f' : Finset (Fin K₁.n), K₁.isBdryFace f' ∧ ({u, v} : Finset (Fin K₁.n)) ⊆ f' :=
            ⟨f, hf_bdry, he_f⟩
          have hWk1_eq_f : W[k + 1]'hk = f := hk1_f (by linarith)
          exfalso
          exact (hW_bdry hBdryE).2.2.1 ⟨k + 1, hk⟩ (Nat.succ_pos k) (by rwa [hWk1_eq_f])
    · rintro ⟨rfl, hBdryE⟩
      obtain ⟨_, hW0_bdry, _, _⟩ := hW_bdry hBdryE
      have h0_lt : 0 < W.length := by omega
      have h1_lt : 0 + 1 < W.length := by omega
      obtain ⟨hf0_bdry, he_sub_W0⟩ := hW0_bdry h0_lt
      have hy_me : y = BraidClosure.mkR3 m_e.1 m_e.2 (t * z_b) := by
        simpa only [sub_zero, one_smul, zero_smul, add_zero] using hy_mk
      have hhd_aux : ∀ (L : List (Finset (Fin K₁.n))) (h : 0 < L.length), L.headD ∅ = L[0]'h := by
        rintro (_ | ⟨x, xs⟩) h
        · simp at h
        · rfl
      rw [hy_me, (hSideE t ht_Icc).1, hhd_aux W h0_lt]
      obtain ⟨t_s, ht_s, _, _, hEq_s, _⟩ := hW_last (by omega)
      have hW1_card : (W[1]'h1_lt).card = 4 := by
        rcases (hW_adj 0 h1_lt).1 with ⟨_, hc4, _⟩ | ⟨hc4, _, _⟩
        · exact hc4
        · exfalso; rw [hf0_bdry.1] at hc4; omega
      have hss_01 : W[0]'h0_lt ⊂ W[1]'h1_lt := by
        rcases (hW_adj 0 h1_lt).1 with ⟨_, _, hss⟩ | ⟨hc4, _, _⟩
        · exact hss
        · exfalso; rw [hf0_bdry.1] at hc4; omega
      have he_ss_W0 : ({u, v} : Finset (Fin K₁.n)) ⊂ W[0]'h0_lt :=
        hSsubsetCard he_sub_W0 (by rw [Finset.card_pair huv, hf0_bdry.1]; omega)
      have hMemF := ((barycentric_flag_level_set_uniqueness_and_support K₁.n u v
        (W[0]'h0_lt) (W[1]'(by omega)) (1 - t) t 0 huv hf0_bdry.1 hW1_card he_ss_W0 hss_01
        (by linarith [ht_Icc.2]) ht_Icc.1 le_rfl (by ring)).2.2.2.2.1 (W[0]'h0_lt) hf0_bdry.1).mpr
        ⟨rfl, he_sub_W0, fun _ => rfl⟩
      refine ⟨W[0]'h0_lt, hf0_bdry, ?_⟩
      simpa only [zero_smul, add_zero] using hMemF
  · 
    clear hWallCar hSecRectUnion hWallTrisEq hG1SegFormula hStarMaxG1
    clear wallSecTris wallTris
    let nSubFn : Fin K₁.n → Finset (Fin K₁.n) → ℕ := fun v τ_s =>
      max 1 ((edgeHalfChain K₁ DVerts sideOfTet {u, v} τ_s b).length - 1)
    have hnSub_ge1 : ∀ v τ_s, 1 ≤ nSubFn v τ_s := fun _ _ => le_max_left _ _
    have hStarSegs := (hStar2D u hu).2.2 nSubFn hnSub_ge1
    clear hStar2D
    have hMapRimSegs : (rimSegs u b).map (fun s => (s.1, s.2.1)) =
        (List.range num_sec).flatMap (fun r =>
          if hr : r < zs.length ∧ (r + 1) % zs.length < zs.length then
            let w₁ := zs[r]'hr.1
            let w₂ := zs[(r + 1) % zs.length]'hr.2
            let τ_s : Finset (Fin K₁.n) := {u, w₁, w₂}
            let m₁ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₁
            let m₂ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₂
            let c_τ := (1 / 3 : ℝ) • qPos u + (1 / 3 : ℝ) • qPos w₁ + (1 / 3 : ℝ) • qPos w₂
            let N₁ := nSubFn w₁ τ_s
            let N₂ := nSubFn w₂ τ_s
            ((List.range N₁).map (fun k =>
              (wallFanPt2D m₁ c_τ N₁ k, wallFanPt2D m₁ c_τ N₁ (k + 1)))) ++
            ((List.range N₂).reverse.map (fun k =>
              (wallFanPt2D m₂ c_τ N₂ (k + 1), wallFanPt2D m₂ c_τ N₂ k)))
          else []) := by
      dsimp only [rimSegs, rimSegsDef, zs]
      simp only [hu, ↓reduceIte, List.map_flatMap]
      refine List.flatMap_congr (fun r hr_mem => ?_)
      have hr_lt : r < num_sec := List.mem_range.mp hr_mem
      obtain ⟨hr, hw₁D, hw₂D, hw₁u, hw₂u, _, _, τ, hτ, hτ_set, _⟩ := hSecData r hr_lt
      have he₁_sub : ({u, zs[r]'hr.1} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
        rw [hτ_set]; exact hSub12_123 _ _ _
      have he₂_sub : ({u, zs[(r + 1) % zs.length]'hr.2} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
        rw [hτ_set]; exact hSub13_123 _ _ _
      have hlen₁ := (hChains u hu _ hw₁D hw₁u.symm τ hτ he₁_sub b).1
      have hlen₂ := (hChains u hu _ hw₂D hw₂u.symm τ hτ he₂_sub b).1
      have hn1_eq : nSubFn (zs[r]'hr.1) {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} =
          (edgeHalfChain K₁ DVerts sideOfTet {u, zs[r]'hr.1}
            {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} b).length - 1 := by
        dsimp only [nSubFn]
        rw [← hτ_set]
        exact max_eq_right (by omega)
      have hn2_eq : nSubFn (zs[(r + 1) % zs.length]'hr.2)
          {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} =
          (edgeHalfChain K₁ DVerts sideOfTet {u, zs[(r + 1) % zs.length]'hr.2}
            {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} b).length - 1 := by
        dsimp only [nSubFn]
        rw [← hτ_set]
        exact max_eq_right (by omega)
      dsimp only [rimSecSegs, rimSecSegsDef, zs] at hr hn1_eq hn2_eq ⊢
      rw [dif_pos hr, dif_pos hr]
      simp only [List.map_append, List.map_map, hn1_eq, hn2_eq]
      rfl
    have hRimEq : rimSegs u b = (List.range num_sec).flatMap (rimSecSegs u b) := by
      dsimp only [rimSegs, rimSegsDef, rimSecSegs, zs]; simp only [hu, ↓reduceIte]; rfl
    have hRimNeNil : rimSegs u b ≠ [] := by
      intro hNil
      apply hStarSegs.1
      rw [← hMapRimSegs, hNil, List.map_nil]
    have hRimPos : 0 < (rimSegs u b).length := List.length_pos_of_ne_nil hRimNeNil
    have hRimGamma : dualGammaInt2D qPos dTris u =
        (⋃ seg ∈ rimSegs u b, segment ℝ seg.1 seg.2.1) := by
      rw [hStarSegs.2.1, ← hMapRimSegs]
      ext p; simp
    have hRimStar : dualStar2D qPos dTris u =
        (⋃ seg ∈ rimSegs u b, triHull2D (qPos u, seg.1, seg.2.1)) := by
      rw [hStarSegs.2.2.1, ← hMapRimSegs]
      ext p; simp
    have hRimDet : ∀ seg ∈ rimSegs u b,
        seg.1 ≠ seg.2.1 ∧ 0 < det2D (seg.1 - qPos u) (seg.2.1 - qPos u) := by
      intro seg hseg
      exact hStarSegs.2.2.2.1 (seg.1, seg.2.1) (by rw [← hMapRimSegs]; exact List.mem_map_of_mem hseg)

    let SegItem := (ℝ × ℝ) × (ℝ × ℝ) × Finset (Fin K₁.n) × Finset (Fin K₁.n)
    let ChainRel : SegItem → SegItem → Prop := fun s₁ s₂ =>
      s₁.2.1 = s₂.1 ∧ s₁.2.2.2 = s₂.2.2.1

    have hWallPt0 : ∀ (m c : ℝ × ℝ) (N : ℕ), wallFanPt2D m c N 0 = m := by
      intro m c N; unfold wallFanPt2D; simp
    have hWallPtN : ∀ (m c : ℝ × ℝ) (N : ℕ), 1 ≤ N → wallFanPt2D m c N N = c := by
      intro m c N hN
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      unfold wallFanPt2D
      rw [div_self hN_ne, sub_self, zero_smul, one_smul, zero_add]

    have hSecEndpointsAndChain : ∀ r < num_sec,
        ∃ (hr : r < zs.length ∧ (r + 1) % zs.length < zs.length),
          let w₁ := zs[r]'hr.1
          let w₂ := zs[(r + 1) % zs.length]'hr.2
          let τ_s : Finset (Fin K₁.n) := {u, w₁, w₂}
          let W₁ := edgeHalfChain K₁ DVerts sideOfTet {u, w₁} τ_s b
          let W₂ := edgeHalfChain K₁ DVerts sideOfTet {u, w₂} τ_s b
          0 < (rimSecSegs u b r).length ∧
          (∀ h0 : 0 < (rimSecSegs u b r).length,
            ((rimSecSegs u b r)[0]'h0).1 = (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₁ ∧
            ((rimSecSegs u b r)[0]'h0).2.2.1 = W₁.getD 0 ∅) ∧
          (∀ hL : (rimSecSegs u b r).length - 1 < (rimSecSegs u b r).length,
            ((rimSecSegs u b r)[(rimSecSegs u b r).length - 1]'hL).2.1 =
              (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₂ ∧
            ((rimSecSegs u b r)[(rimSecSegs u b r).length - 1]'hL).2.2.2 = W₂.getD 0 ∅) ∧
          (∀ k : ℕ, ∀ hk : k + 1 < (rimSecSegs u b r).length,
            ChainRel ((rimSecSegs u b r)[k]'(Nat.lt_of_succ_lt hk)) ((rimSecSegs u b r)[k + 1]'hk)) := by
      intro r hr_lt
      obtain ⟨hr, hw₁D, hw₂D, hw₁u, hw₂u, _, _, τ, hτ, hτ_set, _⟩ := hSecData r hr_lt
      refine ⟨hr, ?_⟩
      set w₁ := zs[r]'hr.1
      set w₂ := zs[(r + 1) % zs.length]'hr.2
      let τ_s : Finset (Fin K₁.n) := {u, w₁, w₂}
      let m₁ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₁
      let m₂ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₂
      let c_τ := (1 / 3 : ℝ) • qPos u + (1 / 3 : ℝ) • qPos w₁ + (1 / 3 : ℝ) • qPos w₂
      let W₁ := edgeHalfChain K₁ DVerts sideOfTet {u, w₁} τ_s b
      let W₂ := edgeHalfChain K₁ DVerts sideOfTet {u, w₂} τ_s b
      let N₁ := W₁.length - 1
      let N₂ := W₂.length - 1
      have he₁_sub : ({u, w₁} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
        rw [hτ_set]; exact hSub12_123 _ _ _
      have he₂_sub : ({u, w₂} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
        rw [hτ_set]; exact hSub13_123 _ _ _
      obtain ⟨hW₁_len, _, hW₁_last, _, _, _, _⟩ := hChains u hu w₁ hw₁D hw₁u.symm τ hτ he₁_sub b
      obtain ⟨hW₂_len, _, hW₂_last, _, _, _, _⟩ := hChains u hu w₂ hw₂D hw₂u.symm τ hτ he₂_sub b
      have hW₁_len' : 2 ≤ W₁.length := by dsimp [W₁, τ_s]; rwa [← hτ_set]
      have hW₂_len' : 2 ≤ W₂.length := by dsimp [W₂, τ_s]; rwa [← hτ_set]
      have hN₁_pos : 0 < N₁ := by dsimp [N₁]; omega
      have hN₂_pos : 0 < N₂ := by dsimp [N₂]; omega
      let L₁ : List SegItem := (List.range N₁).map (fun k =>
        (wallFanPt2D m₁ c_τ N₁ k, wallFanPt2D m₁ c_τ N₁ (k + 1), W₁.getD k ∅, W₁.getD (k + 1) ∅))
      let L₂ : List SegItem := (List.range N₂).reverse.map (fun k =>
        (wallFanPt2D m₂ c_τ N₂ (k + 1), wallFanPt2D m₂ c_τ N₂ k, W₂.getD (k + 1) ∅, W₂.getD k ∅))
      have hSecEq : rimSecSegs u b r = L₁ ++ L₂ := by
        have hr_d : r < (dStarVerts u).length ∧ (r + 1) % (dStarVerts u).length < (dStarVerts u).length := hr
        dsimp only [rimSecSegs, rimSecSegsDef]
        rw [dif_pos hr_d]
      have hL₁_len : L₁.length = N₁ := by simp [L₁]
      have hL₂_len : L₂.length = N₂ := by simp [L₂]
      have hPeakEq : W₁.getD N₁ ∅ = W₂.getD N₂ ∅ := by
        obtain ⟨t_s1, ht_s1, hsub_s1, hside_s1, hEq_s1, _⟩ := hW₁_last (by omega)
        obtain ⟨t_s2, ht_s2, hsub_s2, hside_s2, hEq_s2, _⟩ := hW₂_last (by omega)
        have ht12 := (hUniqueSeed τ hτ b).1 t_s1 ht_s1 t_s2 ht_s2 hsub_s1 hside_s1 hsub_s2 hside_s2
        have hp1 : W₁.getD N₁ ∅ = tetFinset t_s1 := by
          dsimp only [W₁, N₁, τ_s]; rw [← hτ_set, List.getD_eq_getElem _ _ (by omega), hEq_s1]
        have hp2 : W₂.getD N₂ ∅ = tetFinset t_s2 := by
          dsimp only [W₂, N₂, τ_s]; rw [← hτ_set, List.getD_eq_getElem _ _ (by omega), hEq_s2]
        rw [ht12] at hp1
        exact hp1.trans hp2.symm
      have hRevGet : ∀ j : ℕ, ∀ hj : j < N₂,
          L₂[j]'(by rw [hL₂_len]; exact hj) =
            (wallFanPt2D m₂ c_τ N₂ (N₂ - 1 - j + 1), wallFanPt2D m₂ c_τ N₂ (N₂ - 1 - j),
             W₂.getD (N₂ - 1 - j + 1) ∅, W₂.getD (N₂ - 1 - j) ∅) := by
        intro j hj
        dsimp only [L₂]
        rw [List.getElem_map, List.getElem_reverse]
        simp only [List.length_range, List.getElem_range]
      have hLink12 : ChainRel (L₁[L₁.length - 1]'(by omega)) (L₂[0]'(by omega)) := by
        have h1 : L₁[L₁.length - 1]'(by omega) =
            (wallFanPt2D m₁ c_τ N₁ (N₁ - 1), wallFanPt2D m₁ c_τ N₁ N₁,
             W₁.getD (N₁ - 1) ∅, W₁.getD N₁ ∅) := by
          have h1' : L₁[N₁ - 1]'(by rw [hL₁_len]; omega) =
              (wallFanPt2D m₁ c_τ N₁ (N₁ - 1), wallFanPt2D m₁ c_τ N₁ N₁,
               W₁.getD (N₁ - 1) ∅, W₁.getD N₁ ∅) := by
            dsimp only [L₁]
            rw [List.getElem_map, List.getElem_range]
            rw [show N₁ - 1 + 1 = N₁ by omega]
          exact (hGetElem_congr rfl (by rw [hL₁_len]) _ _).trans h1'
        have h2 := hRevGet 0 hN₂_pos
        simp only [Nat.sub_zero, show N₂ - 1 + 1 = N₂ by omega] at h2
        rw [h1, h2]
        dsimp only [ChainRel]
        rw [hWallPtN m₁ c_τ N₁ (by omega), hWallPtN m₂ c_τ N₂ (by omega), hPeakEq]
        exact ⟨rfl, rfl⟩
      have hCh1 : ∀ k : ℕ, ∀ hk : k + 1 < L₁.length,
          ChainRel (L₁[k]'(Nat.lt_of_succ_lt hk)) (L₁[k + 1]'hk) := by
        intro k hk
        dsimp only [L₁, ChainRel]
        simp [List.getElem_map, List.getElem_range]
      have hCh2 : ∀ k : ℕ, ∀ hk : k + 1 < L₂.length,
          ChainRel (L₂[k]'(Nat.lt_of_succ_lt hk)) (L₂[k + 1]'hk) := by
        intro k hk
        have hk_N2 : k + 1 < N₂ := by rwa [← hL₂_len]
        rw [hRevGet k (by omega), hRevGet (k + 1) hk_N2]
        dsimp only [ChainRel]
        have hIdx : N₂ - 1 - (k + 1) + 1 = N₂ - 1 - k := by omega
        rw [hIdx]
        exact ⟨rfl, rfl⟩
      obtain ⟨hApp_pos, hApp_first, hApp_last, hApp_ch⟩ :=
        hChain_append ChainRel L₁ L₂ (by omega) (by omega) hCh1 hCh2 hLink12
      refine ⟨by rwa [hSecEq], ?_, ?_, ?_⟩
      · intro h0
        have h0' : 0 < (L₁ ++ L₂).length := Nat.lt_of_lt_of_eq h0 (congrArg List.length hSecEq)
        rw [hGetElem_congr hSecEq rfl h0 h0', hApp_first h0']
        dsimp only [L₁]
        simp only [List.getElem_map, List.getElem_range, hWallPt0]
        exact ⟨rfl, rfl⟩
      · intro hL
        have hL' : (L₁ ++ L₂).length - 1 < (L₁ ++ L₂).length := by rw [← hSecEq]; exact hL
        rw [hGetElem_congr hSecEq (by rw [hSecEq]) hL hL', hApp_last hL']
        have hlast2 := hRevGet (N₂ - 1) (by omega)
        have hsub0 : N₂ - 1 - (N₂ - 1) = 0 := by omega
        simp only [hL₂_len]
        rw [hlast2]
        simp only [hsub0, Nat.zero_add, hWallPt0]
        exact ⟨rfl, rfl⟩
      · intro k hk
        have hk' : k + 1 < (L₁ ++ L₂).length := Nat.lt_of_lt_of_eq hk (congrArg List.length hSecEq)
        rw [hGetElem_congr hSecEq rfl (Nat.lt_of_succ_lt hk) (Nat.lt_of_succ_lt hk'),
            hGetElem_congr hSecEq rfl hk hk']
        exact hApp_ch k hk'

    have hInteriorRayMidEq : ∀ r₁ r₂ : ℕ, r₁ < num_sec → r₂ < num_sec → r₁ ≠ r₂ →
        (r₁ + 1) % zs.length = r₂ →
        ∀ (hr₁ : r₁ < zs.length ∧ (r₁ + 1) % zs.length < zs.length)
          (hr₂ : r₂ < zs.length ∧ (r₂ + 1) % zs.length < zs.length),
          let w_mid := zs[r₂]'hr₂.1
          let τ_s1 : Finset (Fin K₁.n) := {u, zs[r₁]'hr₁.1, zs[(r₁ + 1) % zs.length]'hr₁.2}
          let τ_s2 : Finset (Fin K₁.n) := {u, zs[r₂]'hr₂.1, zs[(r₂ + 1) % zs.length]'hr₂.2}
          (¬ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ ({u, w_mid} : Finset (Fin K₁.n)) ⊆ f) ∧
          (edgeHalfChain K₁ DVerts sideOfTet {u, w_mid} τ_s1 b).getD 0 ∅ =
            (edgeHalfChain K₁ DVerts sideOfTet {u, w_mid} τ_s2 b).getD 0 ∅ ∧
          (∀ s ∈ (edgeHalfChain K₁ DVerts sideOfTet {u, w_mid} τ_s1 b).drop 1,
            s ∉ (edgeHalfChain K₁ DVerts sideOfTet {u, w_mid} τ_s2 b).drop 1) := by
      intro r₁ r₂ hr₁_lt hr₂_lt hne hmod_eq hr₁ hr₂
      obtain ⟨_, _, hw₂D_1, _, hw₂u_1, _, _, τ₁, hτ₁, hτ₁_set, _⟩ := hSecData r₁ hr₁_lt
      obtain ⟨_, _, _, _, _, _, _, τ₂, hτ₂, hτ₂_set, _⟩ := hSecData r₂ hr₂_lt
      have hw_eq : zs[(r₁ + 1) % zs.length]'hr₁.2 = zs[r₂]'hr₂.1 :=
        hGetElem_congr rfl hmod_eq hr₁.2 hr₂.1
      have hNotBdry : ¬ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧
          ({u, zs[r₂]'hr₂.1} : Finset (Fin K₁.n)) ⊆ f := by
        rcases hMaxDich with hlt | heq
        · rintro ⟨f, hf, hsub⟩
          have hu_f : u ∈ f := hsub (by simp)
          have hmax1 := (hVertProp u hu).mp ⟨f, hf, hu_f⟩
          linarith
        · have hnot : ¬ (max (|(qPos u).1|) (|(qPos u).2|) < 1) := by linarith
          dsimp only [num_sec] at hr₁_lt hr₂_lt
          rw [if_neg hnot] at hr₁_lt hr₂_lt
          rw [Nat.mod_eq_of_lt (by omega)] at hmod_eq
          intro hB
          have hEnd : r₂ = 0 ∨ r₂ + 1 = zs.length := ((hzs_bdry heq).2.2.2 ⟨r₂, hr₂.1⟩).mp hB
          omega
      have he_sub1 : ({u, zs[r₂]'hr₂.1} : Finset (Fin K₁.n)) ⊆ dTriFinset τ₁ := by
        rw [hτ₁_set, hw_eq]; exact hSub13_123 _ _ _
      have he_sub2 : ({u, zs[r₂]'hr₂.1} : Finset (Fin K₁.n)) ⊆ dTriFinset τ₂ := by
        rw [hτ₂_set]; exact hSub12_123 _ _ _
      have hw_mid_D : zs[r₂]'hr₂.1 ∈ DVerts := by rwa [← hw_eq]
      have hu_ne_mid : u ≠ zs[r₂]'hr₂.1 := by rw [← hw_eq]; exact hw₂u_1.symm
      obtain ⟨hW₁_len, _, _, _, _, hW₁_int, _⟩ :=
        hChains u hu _ hw_mid_D hu_ne_mid τ₁ hτ₁ he_sub1 b
      obtain ⟨hW₂_len, _, _, _, _, _, _⟩ :=
        hChains u hu _ hw_mid_D hu_ne_mid τ₂ hτ₂ he_sub2 b
      have hSetNe : dTriFinset τ₁ ≠ dTriFinset τ₂ := by
        rw [hτ₁_set, hτ₂_set]
        exact hSecSetNe r₁ r₂ hr₁_lt hr₂_lt hne hr₁ hr₂
      obtain ⟨_, τ', _, _, _, hU2, _, hEq0, hDisjDrop, _⟩ := hW₁_int hNotBdry
      have hτ₂_eq : dTriFinset τ₂ = dTriFinset τ' := by
        rcases hU2 τ₂ hτ₂ he_sub2 with hA | hB
        · exact absurd hA.symm hSetNe
        · exact hB
      refine ⟨hNotBdry, ?_, ?_⟩
      · have h0' : 0 < (edgeHalfChain K₁ DVerts sideOfTet {u, zs[r₂]'hr₂.1} (dTriFinset τ') b).length := by
          rw [← hτ₂_eq]; omega
        have hL0 : (edgeHalfChain K₁ DVerts sideOfTet {u, zs[r₂]'hr₂.1}
            {u, zs[r₁]'hr₁.1, zs[(r₁ + 1) % zs.length]'hr₁.2} b).getD 0 ∅ =
            (edgeHalfChain K₁ DVerts sideOfTet {u, zs[r₂]'hr₂.1} (dTriFinset τ₁) b)[0]'(by omega) := by
          rw [← hτ₁_set, List.getD_eq_getElem _ _ (by omega)]
        have hR0 : (edgeHalfChain K₁ DVerts sideOfTet {u, zs[r₂]'hr₂.1}
            {u, zs[r₂]'hr₂.1, zs[(r₂ + 1) % zs.length]'hr₂.2} b).getD 0 ∅ =
            (edgeHalfChain K₁ DVerts sideOfTet {u, zs[r₂]'hr₂.1} (dTriFinset τ') b)[0]'h0' := by
          rw [← hτ₂_set, hτ₂_eq, List.getD_eq_getElem _ _ h0']
        exact hL0.trans ((hEq0 (by omega) h0').trans hR0.symm)
      · rw [← hτ₁_set, ← hτ₂_set, hτ₂_eq]
        exact hDisjDrop

    have hSecLink : ∀ r : ℕ, ∀ hr_succ : r + 1 < num_sec,
        ChainRel
          ((rimSecSegs u b r)[(rimSecSegs u b r).length - 1]'(Nat.sub_lt
            ((hSecEndpointsAndChain r (Nat.lt_of_succ_lt hr_succ)).choose_spec.1) Nat.zero_lt_one))
          ((rimSecSegs u b (r + 1))[0]'((hSecEndpointsAndChain (r + 1) hr_succ).choose_spec.1)) := by
      intro r hr_succ
      obtain ⟨hr_a, hp_a, _, hLast_a, _⟩ := hSecEndpointsAndChain r (Nat.lt_of_succ_lt hr_succ)
      obtain ⟨hr_b, hp_b, hFirst_b, _, _⟩ := hSecEndpointsAndChain (r + 1) hr_succ
      have hr1_lt_L : r + 1 < zs.length := by
        dsimp only [num_sec] at hr_succ
        split_ifs at hr_succ <;> omega
      have hmod_eq : (r + 1) % zs.length = r + 1 := Nat.mod_eq_of_lt hr1_lt_L
      have hw_eq : zs[(r + 1) % zs.length]'hr_a.2 = zs[r + 1]'hr_b.1 :=
        hGetElem_congr rfl hmod_eq hr_a.2 hr_b.1
      obtain ⟨_, hMid0, _⟩ := hInteriorRayMidEq r (r + 1) (by omega) hr_succ (by omega) hmod_eq hr_a hr_b
      obtain ⟨hP_last, hS_last⟩ := hLast_a (Nat.sub_lt hp_a Nat.zero_lt_one)
      obtain ⟨hP_first, hS_first⟩ := hFirst_b hp_b
      refine ⟨?_, ?_⟩
      · rw [hP_last, hP_first, hw_eq]
      · rw [hS_last, hS_first]
        exact (congrArg (fun x => (edgeHalfChain K₁ DVerts sideOfTet {u, x}
          {u, zs[r]'hr_a.1, zs[(r + 1) % zs.length]'hr_a.2} b).getD 0 ∅) hw_eq).trans hMid0

    obtain ⟨_, hRimFirst, hRimLast, hRimChain⟩ :=
      hChain_flatMap ChainRel num_sec (rimSecSegs u b) hNumSecPos.1
        (fun r hr => (hSecEndpointsAndChain r hr).choose_spec.1)
        (fun r hr => (hSecEndpointsAndChain r hr).choose_spec.2.2.2)
        hSecLink

    
    let secFirstSimplices : ℕ → List (Finset (Fin K₁.n)) := fun r =>
      (rimSecSegs u b r).map (fun s => s.2.2.1)

    have hSecSimplexInfo : ∀ r < num_sec,
        ∃ (hr : r < zs.length ∧ (r + 1) % zs.length < zs.length),
          let w₁ := zs[r]'hr.1
          let w₂ := zs[(r + 1) % zs.length]'hr.2
          let τ_s : Finset (Fin K₁.n) := {u, w₁, w₂}
          let W₁ := edgeHalfChain K₁ DVerts sideOfTet {u, w₁} τ_s b
          let W₂ := edgeHalfChain K₁ DVerts sideOfTet {u, w₂} τ_s b
          (secFirstSimplices r).Nodup ∧
          (∀ S ∈ secFirstSimplices r,
            (S ∩ DVerts = τ_s ∧ (S ∩ DVerts).card = 3) ∨
            (S ∩ DVerts = {u, w₁} ∧ (S ∩ DVerts).card = 2 ∧
              ∃ k : ℕ, ∃ hk : k + 1 < W₁.length, S = W₁[k]'(Nat.lt_of_succ_lt hk)) ∨
            (S ∩ DVerts = {u, w₂} ∧ (S ∩ DVerts).card = 2 ∧
              ∃ k : ℕ, 0 < k ∧ ∃ hk : k + 1 < W₂.length,
                S = W₂[k]'(Nat.lt_of_succ_lt hk) ∧ S ∈ W₂.drop 1)) := by
      intro r hr_lt
      obtain ⟨hr, hw₁D, hw₂D, hw₁u, hw₂u, hw₁₂, _, τ, hτ, hτ_set, _⟩ := hSecData r hr_lt
      refine ⟨hr, ?_⟩
      set w₁ := zs[r]'hr.1
      set w₂ := zs[(r + 1) % zs.length]'hr.2
      let τ_s : Finset (Fin K₁.n) := {u, w₁, w₂}
      let W₁ := edgeHalfChain K₁ DVerts sideOfTet {u, w₁} τ_s b
      let W₂ := edgeHalfChain K₁ DVerts sideOfTet {u, w₂} τ_s b
      let N₁ := W₁.length - 1
      let N₂ := W₂.length - 1
      have he₁_sub : ({u, w₁} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
        rw [hτ_set]; exact hSub12_123 _ _ _
      have he₂_sub : ({u, w₂} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
        rw [hτ_set]; exact hSub13_123 _ _ _
      obtain ⟨hW₁_len, hW₁_nd, _, hW₁_adj, hW₁_elt, _, _⟩ :=
        hChains u hu w₁ hw₁D hw₁u.symm τ hτ he₁_sub b
      obtain ⟨hW₂_len, hW₂_nd, hW₂_last, hW₂_adj, hW₂_elt, _, _⟩ :=
        hChains u hu w₂ hw₂D hw₂u.symm τ hτ he₂_sub b
      have hW₁_eq : edgeHalfChain K₁ DVerts sideOfTet {u, w₁} (dTriFinset τ) b = W₁ := by
        dsimp [W₁, τ_s]; rw [hτ_set]
      have hW₂_eq : edgeHalfChain K₁ DVerts sideOfTet {u, w₂} (dTriFinset τ) b = W₂ := by
        dsimp [W₂, τ_s]; rw [hτ_set]
      have hListEq : secFirstSimplices r =
          (List.range N₁).map (fun k => W₁.getD k ∅) ++
          (List.range N₂).reverse.map (fun k => W₂.getD (k + 1) ∅) := by
        have hr_d : r < (dStarVerts u).length ∧ (r + 1) % (dStarVerts u).length < (dStarVerts u).length := hr
        dsimp only [secFirstSimplices, rimSecSegs, rimSecSegsDef]
        rw [dif_pos hr_d]
        simp only [List.map_append, List.map_map]
        rfl
      have hW₁_l : 2 ≤ W₁.length := by rwa [← hW₁_eq]
      have hW₂_l : 2 ≤ W₂.length := by rwa [← hW₂_eq]
      have hInter1 : ∀ k < N₁, W₁.getD k ∅ ∩ DVerts = {u, w₁} := by
        intro k hk
        have hk1 : k + 1 < W₁.length := by dsimp only [N₁] at hk; omega
        have hk1_τ : k + 1 < (edgeHalfChain K₁ DVerts sideOfTet {u, w₁} (dTriFinset τ) b).length := by
          rwa [hW₁_eq]
        rw [List.getD_eq_getElem _ _ (by omega)]
        rcases (hW₁_adj k hk1_τ).1 with ⟨hc3, _, _⟩ | ⟨hc4, _, _⟩
        · obtain ⟨w, hwNotD, hw_eq⟩ := (hW₁_elt ⟨k, Nat.lt_of_succ_lt hk1_τ⟩).1 hc3
          have hw_eq' : W₁[k]'(by omega) = {u, w₁, w} :=
            (hGetElem_congr hW₁_eq.symm rfl (by omega) (Nat.lt_of_succ_lt hk1_τ)).trans hw_eq
          rw [hw_eq']; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h, hD⟩ => by rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact absurd hD hwNotD,
                 fun h => by rcases h with rfl | rfl; exact ⟨Or.inl rfl, hu⟩; exact ⟨Or.inr (Or.inl rfl), hw₁D⟩⟩
        · have hinter := ((hW₁_elt ⟨k, Nat.lt_of_succ_lt hk1_τ⟩).2 hc4).2 hk1_τ
          exact (congrArg (· ∩ DVerts)
            (hGetElem_congr hW₁_eq.symm rfl (by omega) (Nat.lt_of_succ_lt hk1_τ))).trans hinter
      have hInter2 : ∀ k < N₂,
          (k + 1 = N₂ → W₂.getD (k + 1) ∅ ∩ DVerts = τ_s) ∧
          (k + 1 < N₂ → W₂.getD (k + 1) ∅ ∩ DVerts = {u, w₂}) := by
        intro k hk
        refine ⟨?_, ?_⟩
        · intro hk_eq
          obtain ⟨t_s2, ht_s2, hsub_s2, hside_s2, hEq_s2, _⟩ := hW₂_last (by omega)
          rw [hk_eq, List.getD_eq_getElem _ _ (by dsimp only [N₂]; omega)]
          have hEq' : W₂[N₂]'(by dsimp only [N₂]; omega) = tetFinset t_s2 := by
            dsimp only [N₂]
            exact (hGetElem_congr hW₂_eq.symm (congrArg (fun L => L.length - 1) hW₂_eq.symm)
              (by omega) (by omega)).trans hEq_s2
          rw [hEq', (hUniqueSeed τ hτ b).2 t_s2 ht_s2 hsub_s2 hside_s2, hτ_set]
        · intro hk_lt
          have hk2 : (k + 1) + 1 < W₂.length := by dsimp only [N₂] at hk_lt; omega
          have hk2_τ : (k + 1) + 1 < (edgeHalfChain K₁ DVerts sideOfTet {u, w₂} (dTriFinset τ) b).length := by
            rwa [hW₂_eq]
          rw [List.getD_eq_getElem _ _ (by omega)]
          rcases (hW₂_adj (k + 1) hk2_τ).1 with ⟨hc3, _, _⟩ | ⟨hc4, _, _⟩
          · obtain ⟨w, hwNotD, hw_eq⟩ := (hW₂_elt ⟨k + 1, Nat.lt_of_succ_lt hk2_τ⟩).1 hc3
            have hw_eq' : W₂[k + 1]'(by omega) = {u, w₂, w} :=
              (hGetElem_congr hW₂_eq.symm rfl (by omega) (Nat.lt_of_succ_lt hk2_τ)).trans hw_eq
            rw [hw_eq']; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h, hD⟩ => by rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact absurd hD hwNotD,
                   fun h => by rcases h with rfl | rfl; exact ⟨Or.inl rfl, hu⟩; exact ⟨Or.inr (Or.inl rfl), hw₂D⟩⟩
          · have hinter := ((hW₂_elt ⟨k + 1, Nat.lt_of_succ_lt hk2_τ⟩).2 hc4).2 hk2_τ
            exact (congrArg (· ∩ DVerts)
              (hGetElem_congr hW₂_eq.symm rfl (by omega) (Nat.lt_of_succ_lt hk2_τ))).trans hinter
      have hCardτ : τ_s.card = 3 := by dsimp only [τ_s]; rw [← hτ_set]; exact (hDTriProps τ hτ).2.2.2.1
      have hCard1 : ({u, w₁} : Finset (Fin K₁.n)).card = 2 := Finset.card_pair hw₁u.symm
      have hCard2 : ({u, w₂} : Finset (Fin K₁.n)).card = 2 := Finset.card_pair hw₂u.symm
      have hPairNe12 : ({u, w₁} : Finset (Fin K₁.n)) ≠ {u, w₂} := by
        intro hEq
        have hw₁_in : w₁ ∈ ({u, w₂} : Finset (Fin K₁.n)) := by rw [← hEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁_in
        rcases hw₁_in with h1 | h2
        · exact hw₁u h1
        · exact hw₁₂ h2
      have hNd1 : ((List.range N₁).map (fun k => W₁.getD k ∅)).Nodup := by
        rw [List.nodup_map_iff_inj_on List.nodup_range]
        intro a ha c hc hEq
        have ha_lt : a < N₁ := List.mem_range.mp ha
        have hc_lt : c < N₁ := List.mem_range.mp hc
        have hW₁_nd' : W₁.Nodup := by rwa [← hW₁_eq]
        have ha_W1 : a < W₁.length := by dsimp only [N₁] at ha_lt; omega
        have hc_W1 : c < W₁.length := by dsimp only [N₁] at hc_lt; omega
        have hEq' : W₁[a]'ha_W1 = W₁[c]'hc_W1 :=
          (List.getD_eq_getElem _ _ ha_W1).symm.trans
            (hEq.trans (List.getD_eq_getElem _ _ hc_W1))
        exact hNodupIdxEq hW₁_nd' a c ha_W1 hc_W1 hEq'
      have hNd2 : ((List.range N₂).reverse.map (fun k => W₂.getD (k + 1) ∅)).Nodup := by
        rw [List.nodup_map_iff_inj_on (List.nodup_reverse.mpr List.nodup_range)]
        intro a ha c hc hEq
        have ha_lt : a < N₂ := List.mem_range.mp (List.mem_reverse.mp ha)
        have hc_lt : c < N₂ := List.mem_range.mp (List.mem_reverse.mp hc)
        have hW₂_nd' : W₂.Nodup := by rwa [← hW₂_eq]
        have ha_W2 : a + 1 < W₂.length := by dsimp only [N₂] at ha_lt; omega
        have hc_W2 : c + 1 < W₂.length := by dsimp only [N₂] at hc_lt; omega
        have hEq' : W₂[a + 1]'ha_W2 = W₂[c + 1]'hc_W2 :=
          (List.getD_eq_getElem _ _ ha_W2).symm.trans
            (hEq.trans (List.getD_eq_getElem _ _ hc_W2))
        have hsucc := hNodupIdxEq hW₂_nd' (a + 1) (c + 1) ha_W2 hc_W2 hEq'
        omega
      refine ⟨?_, ?_⟩
      · rw [hListEq]
        refine List.Nodup.append hNd1 hNd2 ?_
        intro S hS1 hS2
        rcases List.mem_map.mp hS1 with ⟨k₁, hk₁_r, rfl⟩
        rcases List.mem_map.mp hS2 with ⟨k₂, hk₂_r, hEqS⟩
        have hk₁_lt : k₁ < N₁ := List.mem_range.mp hk₁_r
        have hk₂_lt : k₂ < N₂ := List.mem_range.mp (List.mem_reverse.mp hk₂_r)
        have hI1 := hInter1 k₁ hk₁_lt
        by_cases hk₂_end : k₂ + 1 = N₂
        · have hI2 := (hInter2 k₂ hk₂_lt).1 hk₂_end
          rw [hEqS, hI1] at hI2
          have := congrArg Finset.card hI2
          rw [hCard1, hCardτ] at this; omega
        · have hI2 := (hInter2 k₂ hk₂_lt).2 (by omega)
          rw [hEqS, hI1] at hI2
          exact hPairNe12 hI2
      · intro S hS
        rw [hListEq, List.mem_append] at hS
        rcases hS with hS1 | hS2
        · rcases List.mem_map.mp hS1 with ⟨k, hk_r, rfl⟩
          have hk_lt : k < N₁ := List.mem_range.mp hk_r
          have hk_W1 : k + 1 < W₁.length := by dsimp only [N₁] at hk_lt; omega
          right; left
          refine ⟨hInter1 k hk_lt, by rw [hInter1 k hk_lt, hCard1], k, hk_W1, ?_⟩
          exact List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt hk_W1)
        · rcases List.mem_map.mp hS2 with ⟨k, hk_r, rfl⟩
          have hk_lt : k < N₂ := List.mem_range.mp (List.mem_reverse.mp hk_r)
          by_cases hk_end : k + 1 = N₂
          · left
            have hI := (hInter2 k hk_lt).1 hk_end
            exact ⟨hI, by rw [hI, hCardτ]⟩
          · right; right
            have hk_lt2 : k + 1 < N₂ := by omega
            have hk2_W2 : (k + 1) + 1 < W₂.length := by dsimp only [N₂] at hk_lt2; omega
            have hI := (hInter2 k hk_lt).2 hk_lt2
            refine ⟨hI, by rw [hI, hCard2], k + 1, Nat.succ_pos k, hk2_W2,
              List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt hk2_W2), ?_⟩
            rw [List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt hk2_W2)]
            exact hMemDrop1 W₂ (k + 1) (Nat.lt_of_succ_lt hk2_W2) (Nat.succ_pos k)

    have hZsElemNeU : ∀ (idx : ℕ) (hidx : idx < zs.length), zs[idx]'hidx ≠ u := by
      intro idx hidx h
      have hm : zs[idx]'hidx ∈ zs := List.getElem_mem _
      rw [h] at hm
      exact hu_not_zs hm

    have hRimMapFstNodup : ((rimSegs u b).map (fun s => s.2.2.1)).Nodup := by
      have hMapEq : (rimSegs u b).map (fun s => s.2.2.1) =
          (List.range num_sec).flatMap secFirstSimplices := by
        rw [hRimEq, List.map_flatMap]
      rw [hMapEq]
      refine hNodup_flatMap num_sec secFirstSimplices
        (fun r hr => (hSecSimplexInfo r hr).choose_spec.1) ?_
      intro r₁ hr₁_lt r₂ hr₂_lt hne S hS₁ hS₂
      obtain ⟨hr₁, _, hInfo₁⟩ := hSecSimplexInfo r₁ hr₁_lt
      obtain ⟨hr₂, _, hInfo₂⟩ := hSecSimplexInfo r₂ hr₂_lt
      have hPairRayEq : ∀ a c : Fin K₁.n, a ≠ u → c ≠ u →
          ({u, a} : Finset (Fin K₁.n)) = {u, c} → a = c := by
        intro a c hau _ hEq
        have ha_in : a ∈ ({u, c} : Finset (Fin K₁.n)) := by rw [← hEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
        rcases ha_in with rfl | rfl
        · exact absurd rfl hau
        · rfl
      rcases hInfo₁ S hS₁ with ⟨hI1, hc1⟩ | ⟨hI1, hc1, k₁, hk₁_lt, hS_eq1⟩ | ⟨hI1, hc1, k₁, hk₁_pos, hk₁_lt, hS_eq1, hDrop1⟩ <;>
        rcases hInfo₂ S hS₂ with ⟨hI2, hc2⟩ | ⟨hI2, hc2, k₂, hk₂_lt, hS_eq2⟩ | ⟨hI2, hc2, k₂, hk₂_pos, hk₂_lt, hS_eq2, hDrop2⟩
      · rw [hI1] at hI2
        exact hSecSetNe r₁ r₂ hr₁_lt hr₂_lt hne hr₁ hr₂ hI2
      · rw [hc1] at hc2; omega
      · rw [hc1] at hc2; omega
      · rw [hc1] at hc2; omega
      · rw [hI1] at hI2
        have hw_eq := hPairRayEq _ _ (hZsElemNeU _ hr₁.1) (hZsElemNeU _ hr₂.1) hI2
        exact hne (hNodupIdxEq hzs_nd r₁ r₂ hr₁.1 hr₂.1 hw_eq)
      · 
        rw [hI1] at hI2
        have hw_eq := hPairRayEq _ _ (hZsElemNeU _ hr₁.1) (hZsElemNeU _ hr₂.2) hI2
        have hmod_eq : (r₂ + 1) % zs.length = r₁ :=
          hNodupIdxEq hzs_nd ((r₂ + 1) % zs.length) r₁ hr₂.2 hr₁.1 hw_eq.symm
        obtain ⟨_, hMid0, hDisjDrop⟩ := hInteriorRayMidEq r₂ r₁ hr₂_lt hr₁_lt hne.symm hmod_eq hr₂ hr₁
        by_cases hk₁_0 : k₁ = 0
        · subst hk₁_0
          obtain ⟨_, _, hw₂D_2, _, hw₂u_2, _, _, τ₂, hτ₂, hτ₂_set, _⟩ := hSecData r₂ hr₂_lt
          have he₂_sub : ({u, zs[(r₂ + 1) % zs.length]'hr₂.2} : Finset (Fin K₁.n)) ⊆ dTriFinset τ₂ := by
            rw [hτ₂_set]; exact hSub13_123 _ _ _
          obtain ⟨hW₂_len, hW₂_nd, _⟩ := hChains u hu _ hw₂D_2 hw₂u_2.symm τ₂ hτ₂ he₂_sub b
          have hW₂_nd' : (edgeHalfChain K₁ DVerts sideOfTet {u, zs[(r₂ + 1) % zs.length]'hr₂.2}
              {u, zs[r₂]'hr₂.1, zs[(r₂ + 1) % zs.length]'hr₂.2} b).Nodup := by rwa [← hτ₂_set]
          have hW₂_pos : 0 < (edgeHalfChain K₁ DVerts sideOfTet {u, zs[(r₂ + 1) % zs.length]'hr₂.2}
              {u, zs[r₂]'hr₂.1, zs[(r₂ + 1) % zs.length]'hr₂.2} b).length := by
            rw [← hτ₂_set]; omega
          have h0_eq : S = (edgeHalfChain K₁ DVerts sideOfTet {u, zs[(r₂ + 1) % zs.length]'hr₂.2}
              {u, zs[r₂]'hr₂.1, zs[(r₂ + 1) % zs.length]'hr₂.2} b)[0]'hW₂_pos := by
            have hW₂_pos_r1 : 0 < (edgeHalfChain K₁ DVerts sideOfTet {u, zs[r₁]'hr₁.1}
                {u, zs[r₂]'hr₂.1, zs[(r₂ + 1) % zs.length]'hr₂.2} b).length := by
              rwa [hw_eq]
            have hMidElem : (edgeHalfChain K₁ DVerts sideOfTet {u, zs[r₁]'hr₁.1}
                {u, zs[r₂]'hr₂.1, zs[(r₂ + 1) % zs.length]'hr₂.2} b)[0]'hW₂_pos_r1 =
                (edgeHalfChain K₁ DVerts sideOfTet {u, zs[r₁]'hr₁.1}
                  {u, zs[r₁]'hr₁.1, zs[(r₁ + 1) % zs.length]'hr₁.2} b)[0]'(Nat.lt_of_succ_lt hk₁_lt) :=
              (List.getD_eq_getElem _ _ hW₂_pos_r1).symm.trans
                (hMid0.trans (List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt hk₁_lt)))
            exact hS_eq1.trans (hMidElem.symm.trans (hGetElem_congr (by rw [hw_eq]) rfl hW₂_pos_r1 hW₂_pos))
          rw [hS_eq2] at h0_eq
          have := hNodupIdxEq hW₂_nd' k₂ 0 (Nat.lt_of_succ_lt hk₂_lt) hW₂_pos h0_eq
          omega
        · have hMemDrop1' : S ∈ (edgeHalfChain K₁ DVerts sideOfTet {u, zs[r₁]'hr₁.1}
              {u, zs[r₁]'hr₁.1, zs[(r₁ + 1) % zs.length]'hr₁.2} b).drop 1 := by
            rw [hS_eq1]
            exact hMemDrop1 _ k₁ (Nat.lt_of_succ_lt hk₁_lt) (Nat.pos_of_ne_zero hk₁_0)
          have hDrop2' : S ∈ (edgeHalfChain K₁ DVerts sideOfTet {u, zs[r₁]'hr₁.1}
              {u, zs[r₂]'hr₂.1, zs[(r₂ + 1) % zs.length]'hr₂.2} b).drop 1 := by
            rw [congrArg (fun x => edgeHalfChain K₁ DVerts sideOfTet {u, x}
              {u, zs[r₂]'hr₂.1, zs[(r₂ + 1) % zs.length]'hr₂.2} b) hw_eq]
            exact hDrop2
          exact hDisjDrop S hDrop2' hMemDrop1'
      · rw [hc1] at hc2; omega
      · 
        rw [hI1] at hI2
        have hw_eq := hPairRayEq _ _ (hZsElemNeU _ hr₁.2) (hZsElemNeU _ hr₂.1) hI2
        have hmod_eq : (r₁ + 1) % zs.length = r₂ :=
          hNodupIdxEq hzs_nd ((r₁ + 1) % zs.length) r₂ hr₁.2 hr₂.1 hw_eq
        obtain ⟨_, hMid0, hDisjDrop⟩ := hInteriorRayMidEq r₁ r₂ hr₁_lt hr₂_lt hne hmod_eq hr₁ hr₂
        by_cases hk₂_0 : k₂ = 0
        · subst hk₂_0
          obtain ⟨_, _, hw₂D_1, _, hw₂u_1, _, _, τ₁, hτ₁, hτ₁_set, _⟩ := hSecData r₁ hr₁_lt
          have he₁_sub : ({u, zs[(r₁ + 1) % zs.length]'hr₁.2} : Finset (Fin K₁.n)) ⊆ dTriFinset τ₁ := by
            rw [hτ₁_set]; exact hSub13_123 _ _ _
          obtain ⟨hW₁_len, hW₁_nd, _⟩ := hChains u hu _ hw₂D_1 hw₂u_1.symm τ₁ hτ₁ he₁_sub b
          have hW₁_nd' : (edgeHalfChain K₁ DVerts sideOfTet {u, zs[(r₁ + 1) % zs.length]'hr₁.2}
              {u, zs[r₁]'hr₁.1, zs[(r₁ + 1) % zs.length]'hr₁.2} b).Nodup := by rwa [← hτ₁_set]
          have hW₁_pos : 0 < (edgeHalfChain K₁ DVerts sideOfTet {u, zs[(r₁ + 1) % zs.length]'hr₁.2}
              {u, zs[r₁]'hr₁.1, zs[(r₁ + 1) % zs.length]'hr₁.2} b).length := by
            rw [← hτ₁_set]; omega
          have h0_eq : S = (edgeHalfChain K₁ DVerts sideOfTet {u, zs[(r₁ + 1) % zs.length]'hr₁.2}
              {u, zs[r₁]'hr₁.1, zs[(r₁ + 1) % zs.length]'hr₁.2} b)[0]'hW₁_pos := by
            have hW₁_pos_r2 : 0 < (edgeHalfChain K₁ DVerts sideOfTet {u, zs[r₂]'hr₂.1}
                {u, zs[r₁]'hr₁.1, zs[(r₁ + 1) % zs.length]'hr₁.2} b).length := by
              rwa [← hw_eq]
            have hMidElem : (edgeHalfChain K₁ DVerts sideOfTet {u, zs[r₂]'hr₂.1}
                {u, zs[r₁]'hr₁.1, zs[(r₁ + 1) % zs.length]'hr₁.2} b)[0]'hW₁_pos_r2 =
                (edgeHalfChain K₁ DVerts sideOfTet {u, zs[r₂]'hr₂.1}
                  {u, zs[r₂]'hr₂.1, zs[(r₂ + 1) % zs.length]'hr₂.2} b)[0]'(Nat.lt_of_succ_lt hk₂_lt) :=
              (List.getD_eq_getElem _ _ hW₁_pos_r2).symm.trans
                (hMid0.trans (List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt hk₂_lt)))
            exact hS_eq2.trans (hMidElem.symm.trans (hGetElem_congr (by rw [hw_eq]) rfl hW₁_pos_r2 hW₁_pos))
          rw [hS_eq1] at h0_eq
          have := hNodupIdxEq hW₁_nd' k₁ 0 (Nat.lt_of_succ_lt hk₁_lt) hW₁_pos h0_eq
          omega
        · have hMemDrop2 : S ∈ (edgeHalfChain K₁ DVerts sideOfTet {u, zs[r₂]'hr₂.1}
              {u, zs[r₂]'hr₂.1, zs[(r₂ + 1) % zs.length]'hr₂.2} b).drop 1 := by
            rw [hS_eq2]
            exact hMemDrop1 _ k₂ (Nat.lt_of_succ_lt hk₂_lt) (Nat.pos_of_ne_zero hk₂_0)
          have hDrop1' : S ∈ (edgeHalfChain K₁ DVerts sideOfTet {u, zs[r₂]'hr₂.1}
              {u, zs[r₁]'hr₁.1, zs[(r₁ + 1) % zs.length]'hr₁.2} b).drop 1 := by
            rw [congrArg (fun x => edgeHalfChain K₁ DVerts sideOfTet {u, x}
              {u, zs[r₁]'hr₁.1, zs[(r₁ + 1) % zs.length]'hr₁.2} b) hw_eq.symm]
            exact hDrop1
          exact hDisjDrop S hDrop1' hMemDrop2
      · 
        rw [hI1] at hI2
        have hw_eq := hPairRayEq _ _ (hZsElemNeU _ hr₁.2) (hZsElemNeU _ hr₂.2) hI2
        have hmod_eq : (r₁ + 1) % zs.length = (r₂ + 1) % zs.length :=
          hNodupIdxEq hzs_nd ((r₁ + 1) % zs.length) ((r₂ + 1) % zs.length) hr₁.2 hr₂.2 hw_eq
        dsimp only [num_sec] at hr₁_lt hr₂_lt
        rcases hMaxDich with hlt | heq
        · rw [if_pos hlt] at hr₁_lt hr₂_lt
          by_cases h1_lt : r₁ + 1 < zs.length <;> by_cases h2_lt : r₂ + 1 < zs.length
          · rw [Nat.mod_eq_of_lt h1_lt, Nat.mod_eq_of_lt h2_lt] at hmod_eq; omega
          · have h2_eq : r₂ + 1 = zs.length := by omega
            rw [Nat.mod_eq_of_lt h1_lt, h2_eq, Nat.mod_self] at hmod_eq; omega
          · have h1_eq : r₁ + 1 = zs.length := by omega
            rw [h1_eq, Nat.mod_self, Nat.mod_eq_of_lt h2_lt] at hmod_eq; omega
          · omega
        · have hnot : ¬ (max (|(qPos u).1|) (|(qPos u).2|) < 1) := by linarith
          rw [if_neg hnot] at hr₁_lt hr₂_lt
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod_eq
          omega

    refine ⟨hRimNeNil, hRimGamma, hRimStar, fun seg hseg => (hRimDet seg hseg).2, ?_, ?_, ?_, ?_, ?_⟩
    · 
      intro k hk
      have hk' : k + 1 < ((List.range num_sec).flatMap (rimSecSegs u b)).length :=
        Nat.lt_of_lt_of_eq hk (congrArg List.length hRimEq)
      rw [hGetElem_congr hRimEq rfl (Nat.lt_of_succ_lt hk) (Nat.lt_of_succ_lt hk'),
          hGetElem_congr hRimEq rfl hk hk']
      exact hRimChain k hk'
    · 
      intro hlt
      obtain ⟨hLen3, hPolyInt⟩ := hStarSegs.2.2.2.2.1 hlt
      have hMapFst : (rimSegs u b).map (fun s => s.1) =
          ((rimSegs u b).map (fun s => (s.1, s.2.1))).map Prod.fst := by
        rw [List.map_map]; rfl
      have hLenEq : ((rimSegs u b).map (fun s => (s.1, s.2.1))).length = (rimSegs u b).length :=
        List.length_map _
      refine ⟨by rw [← hLenEq, hMapRimSegs]; exact hLen3, hRimMapFstNodup, ?_, ?_⟩
      · rw [hMapFst, hMapRimSegs]; exact hPolyInt
      · intro hne
        have hNumEq : num_sec = zs.length := by dsimp only [num_sec]; exact if_pos hlt
        have h3 : 3 ≤ zs.length := (hzs_int hlt).1
        obtain ⟨hr_0, hp_0, hFirst_0, _, _⟩ := hSecEndpointsAndChain 0 hNumSecPos.1
        obtain ⟨hr_L, hp_L, _, hLast_L, _⟩ := hSecEndpointsAndChain (num_sec - 1) (by omega)
        have hGet0 : (rimSegs u b)[0]'hne = (rimSecSegs u b 0)[0]'hp_0 := by
          have hne' : 0 < ((List.range num_sec).flatMap (rimSecSegs u b)).length :=
            Nat.lt_of_lt_of_eq hne (congrArg List.length hRimEq)
          rw [hGetElem_congr hRimEq rfl hne hne', hRimFirst hne']
        have hGetL : (rimSegs u b)[(rimSegs u b).length - 1]'(Nat.sub_lt hne Nat.zero_lt_one) =
            (rimSecSegs u b (num_sec - 1))[(rimSecSegs u b (num_sec - 1)).length - 1]'(Nat.sub_lt hp_L Nat.zero_lt_one) := by
          have hL' : ((List.range num_sec).flatMap (rimSecSegs u b)).length - 1 <
              ((List.range num_sec).flatMap (rimSecSegs u b)).length := by
            rw [← hRimEq]; exact Nat.sub_lt hne Nat.zero_lt_one
          rw [hGetElem_congr hRimEq (by rw [hRimEq]) (Nat.sub_lt hne Nat.zero_lt_one) hL', hRimLast hL']
        have hmod0 : (num_sec - 1 + 1) % zs.length = 0 := by
          rw [show num_sec - 1 + 1 = zs.length by omega, Nat.mod_self]
        have hw_wrap : zs[(num_sec - 1 + 1) % zs.length]'hr_L.2 = zs[0]'hr_0.1 :=
          hGetElem_congr rfl hmod0 hr_L.2 hr_0.1
        obtain ⟨_, hMidWrap, _⟩ := hInteriorRayMidEq (num_sec - 1) 0 (by omega) hNumSecPos.1
          (by omega) hmod0 hr_L hr_0
        rw [hGet0, hGetL]
        obtain ⟨hP_last, hS_last⟩ := hLast_L (Nat.sub_lt hp_L Nat.zero_lt_one)
        obtain ⟨hP_first, hS_first⟩ := hFirst_0 hp_0
        refine ⟨?_, ?_⟩
        · rw [hP_last, hP_first, hw_wrap]
        · rw [hS_last, hS_first]
          exact (congrArg (fun x => (edgeHalfChain K₁ DVerts sideOfTet {u, x}
            {u, zs[num_sec - 1]'hr_L.1, zs[(num_sec - 1 + 1) % zs.length]'hr_L.2} b).getD 0 ∅) hw_wrap).trans hMidWrap
    · 
      intro heq hne
      have hnot : ¬ (max (|(qPos u).1|) (|(qPos u).2|) < 1) := by linarith
      have hNumEq : num_sec = zs.length - 1 := by dsimp only [num_sec]; exact if_neg hnot
      have h2_zs : 2 ≤ zs.length := (hzs_bdry heq).1
      obtain ⟨hr_0, hp_0, hFirst_0, _, _⟩ := hSecEndpointsAndChain 0 hNumSecPos.1
      obtain ⟨hr_L, hp_L, _, hLast_L, _⟩ := hSecEndpointsAndChain (num_sec - 1) (by omega)
      have hGet0 : (rimSegs u b)[0]'hne = (rimSecSegs u b 0)[0]'hp_0 := by
        have hne' : 0 < ((List.range num_sec).flatMap (rimSecSegs u b)).length :=
          Nat.lt_of_lt_of_eq hne (congrArg List.length hRimEq)
        rw [hGetElem_congr hRimEq rfl hne hne', hRimFirst hne']
      have hGetL : (rimSegs u b)[(rimSegs u b).length - 1]'(Nat.sub_lt hne Nat.zero_lt_one) =
          (rimSecSegs u b (num_sec - 1))[(rimSecSegs u b (num_sec - 1)).length - 1]'(Nat.sub_lt hp_L Nat.zero_lt_one) := by
        have hL' : ((List.range num_sec).flatMap (rimSecSegs u b)).length - 1 <
            ((List.range num_sec).flatMap (rimSecSegs u b)).length := by
          rw [← hRimEq]; exact Nat.sub_lt hne Nat.zero_lt_one
        rw [hGetElem_congr hRimEq (by rw [hRimEq]) (Nat.sub_lt hne Nat.zero_lt_one) hL', hRimLast hL']
      obtain ⟨hP_first, hS_first⟩ := hFirst_0 hp_0
      obtain ⟨hP_last, hS_last⟩ := hLast_L (Nat.sub_lt hp_L Nat.zero_lt_one)
      have hmod_last : (num_sec - 1 + 1) % zs.length = zs.length - 1 := by
        rw [show num_sec - 1 + 1 = zs.length - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      have hw_last_eq : zs[(num_sec - 1 + 1) % zs.length]'hr_L.2 = zs[zs.length - 1]'(by omega) :=
        hGetElem_congr rfl hmod_last hr_L.2 (by omega)

      
      obtain ⟨_, hw₁D_0, _, hw₁u_0, _, _, _, τ_0, hτ_0, hτ_0_set, _⟩ := hSecData 0 hNumSecPos.1
      obtain ⟨_, _, hw₂D_L, _, hw₂u_L, _, _, τ_L, hτ_L, hτ_L_set, _⟩ :=
        hSecData (num_sec - 1) (by omega)
      have hBdryE_first : ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧
          ({u, zs[0]'hr_0.1} : Finset (Fin K₁.n)) ⊆ f :=
        ((hzs_bdry heq).2.2.2 ⟨0, hr_0.1⟩).mpr (Or.inl rfl)
      have hBdryE_last : ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧
          ({u, zs[(num_sec - 1 + 1) % zs.length]'hr_L.2} : Finset (Fin K₁.n)) ⊆ f := by
        rw [hw_last_eq]
        have hzl_pos : zs.length - 1 < (dStarVerts u).length := by dsimp only [zs] at h2_zs ⊢; omega
        exact ((hzs_bdry heq).2.2.2 ⟨zs.length - 1, hzl_pos⟩).mpr (Or.inr (by dsimp only [zs] at h2_zs ⊢; omega))
      have he_sub_0 : ({u, zs[0]'hr_0.1} : Finset (Fin K₁.n)) ⊆ dTriFinset τ_0 := by
        rw [hτ_0_set]; exact hSub12_123 _ _ _
      have he_sub_L : ({u, zs[(num_sec - 1 + 1) % zs.length]'hr_L.2} : Finset (Fin K₁.n)) ⊆ dTriFinset τ_L := by
        rw [hτ_L_set]; exact hSub13_123 _ _ _
      obtain ⟨hW0_len, _, _, _, _, _, hW0_bdry⟩ :=
        hChains u hu _ hw₁D_0 hw₁u_0.symm τ_0 hτ_0 he_sub_0 b
      obtain ⟨hWL_len, hWL_nd, _, _, _, _, hWL_bdry⟩ :=
        hChains u hu _ hw₂D_L hw₂u_L.symm τ_L hτ_L he_sub_L b
      have hs_first_bdry : K₁.isBdryFace (((rimSegs u b)[0]'hne).2.2.1) ∧
          ({u, zs[0]'hr_0.1} : Finset (Fin K₁.n)) ⊆ ((rimSegs u b)[0]'hne).2.2.1 := by
        rw [hGet0, hS_first, ← hτ_0_set, List.getD_eq_getElem _ _ (by omega)]
        exact (hW0_bdry hBdryE_first).2.1 (by omega)
      have hs_last_bdry : K₁.isBdryFace (((rimSegs u b)[(rimSegs u b).length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2.2.2) ∧
          ({u, zs[zs.length - 1]'(by omega)} : Finset (Fin K₁.n)) ⊆
            ((rimSegs u b)[(rimSegs u b).length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2.2.2 := by
        rw [hGetL, hS_last, ← hτ_L_set, List.getD_eq_getElem _ _ (by omega), ← hw_last_eq]
        exact (hWL_bdry hBdryE_last).2.1 (by omega)

      refine ⟨?_, ?_, ?_⟩
      · 
        refine List.Nodup.append hRimMapFstNodup (List.nodup_singleton _) ?_
        intro S hS_in hS_sing
        rw [List.mem_singleton] at hS_sing
        subst hS_sing
        set s_last := ((rimSegs u b)[(rimSegs u b).length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2.2.2
        have hs_last_inter : s_last ∩ DVerts = {u, zs[zs.length - 1]'(by omega)} := by
          have hc3 : s_last.card = 3 := hs_last_bdry.1.1
          have hEqWL : s_last = (edgeHalfChain K₁ DVerts sideOfTet
              {u, zs[(num_sec - 1 + 1) % zs.length]'hr_L.2} (dTriFinset τ_L) b)[0]'(by omega) := by
            dsimp [s_last]; rw [hGetL, hS_last, ← hτ_L_set, List.getD_eq_getElem _ _ (by omega)]
          obtain ⟨w_b, hw_b_notD, hw_b_eq⟩ :=
            ((hChains u hu _ hw₂D_L hw₂u_L.symm τ_L hτ_L he_sub_L b).2.2.2.2.1 ⟨0, by omega⟩).1 (by rwa [← hEqWL])
          rw [hEqWL, hw_b_eq, hw_last_eq]
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h, hD⟩ => by rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact absurd hD hw_b_notD,
                 fun h => by rcases h with rfl | rfl; exact ⟨Or.inl rfl, hu⟩; exact ⟨Or.inr (Or.inl rfl), by rwa [← hw_last_eq]⟩⟩
        have hMapEq : (rimSegs u b).map (fun s => s.2.2.1) =
            (List.range num_sec).flatMap secFirstSimplices := by
          rw [hRimEq, List.map_flatMap]
        rw [hMapEq, List.mem_flatMap] at hS_in
        rcases hS_in with ⟨r, hr_range, hS_r⟩
        have hr_lt : r < num_sec := List.mem_range.mp hr_range
        obtain ⟨hr, _, hInfo_r⟩ := hSecSimplexInfo r hr_lt
        rcases hInfo_r s_last hS_r with ⟨_, hc3_inter⟩ | ⟨hI1, _, _, _, _⟩ | ⟨hI2, _, k, hk_pos, hk_lt, hEq_k, _⟩
        · have hu_ne_last : u ≠ zs[zs.length - 1]'(by omega) := (hZsElemNeU _ (by omega)).symm
          rw [hs_last_inter, Finset.card_pair hu_ne_last] at hc3_inter; omega
        · rw [hs_last_inter] at hI1
          have hlast_zs : zs.length - 1 < zs.length := by omega
          have hw_in : zs[r]'hr.1 ∈ ({u, zs[zs.length - 1]'hlast_zs} : Finset (Fin K₁.n)) := by
            rw [hI1]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
          rcases hw_in with h_eq_u | h_eq_last
          · exact absurd h_eq_u (hZsElemNeU _ hr.1)
          · have := hNodupIdxEq hzs_nd r (zs.length - 1) hr.1 hlast_zs h_eq_last; omega
        · rw [hs_last_inter] at hI2
          have hlast_zs : zs.length - 1 < zs.length := by omega
          have hw_in : zs[(r + 1) % zs.length]'hr.2 ∈ ({u, zs[zs.length - 1]'hlast_zs} : Finset (Fin K₁.n)) := by
            rw [hI2]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
          rcases hw_in with h_eq_u | h_eq_last
          · exact absurd h_eq_u (hZsElemNeU _ hr.2)
          · have hmod_r : (r + 1) % zs.length = zs.length - 1 :=
              hNodupIdxEq hzs_nd ((r + 1) % zs.length) (zs.length - 1) hr.2 hlast_zs h_eq_last
            rw [Nat.mod_eq_of_lt (by omega)] at hmod_r
            have hr_eq : r = num_sec - 1 := by omega
            subst hr_eq
            have hWL0_pos : 0 < (edgeHalfChain K₁ DVerts sideOfTet
                {u, zs[(num_sec - 1 + 1) % zs.length]'hr.2}
                {u, zs[num_sec - 1]'hr.1, zs[(num_sec - 1 + 1) % zs.length]'hr.2} b).length := by
              rw [← hτ_L_set]; omega
            have hEqWL0 : s_last = (edgeHalfChain K₁ DVerts sideOfTet
                {u, zs[(num_sec - 1 + 1) % zs.length]'hr.2}
                {u, zs[num_sec - 1]'hr.1, zs[(num_sec - 1 + 1) % zs.length]'hr.2} b)[0]'hWL0_pos := by
              dsimp [s_last]; rw [hGetL, hS_last, List.getD_eq_getElem _ _ hWL0_pos]
            rw [hEq_k] at hEqWL0
            have hWL_nd' : (edgeHalfChain K₁ DVerts sideOfTet
                {u, zs[(num_sec - 1 + 1) % zs.length]'hr.2}
                {u, zs[num_sec - 1]'hr.1, zs[(num_sec - 1 + 1) % zs.length]'hr.2} b).Nodup := by
              rwa [← hτ_L_set]
            have := hNodupIdxEq hWL_nd' k 0 (Nat.lt_of_succ_lt hk_lt) hWL0_pos hEqWL0
            omega
      · 
        have hLenEq : ((rimSegs u b).map (fun s => (s.1, s.2.1))).length = (rimSegs u b).length :=
          List.length_map _
        have hne_segs : 0 < (((rimSegs u b).map (fun s => (s.1, s.2.1))).length) := by
          rw [hLenEq]; exact hne
        have hne_r := Nat.lt_of_lt_of_eq hne_segs (congrArg List.length hMapRimSegs)
        have hPolyBdry := hStarSegs.2.2.2.2.2 heq hne_r
        have hMapFst : (rimSegs u b).map (fun s => s.1) =
            ((rimSegs u b).map (fun s => (s.1, s.2.1))).map Prod.fst := by
          rw [List.map_map]; rfl
        have hEqLast2 := congrArg Prod.snd (hGetElem_congr hMapRimSegs (by rw [hMapRimSegs])
          (Nat.sub_lt hne_segs Nat.zero_lt_one) (Nat.sub_lt hne_r Nat.zero_lt_one))
        simp only [List.getElem_map, hLenEq] at hEqLast2
        rw [hMapFst, hEqLast2, hMapRimSegs]
        exact hPolyBdry
      · intro _
        refine ⟨?_, ?_, hs_first_bdry.1, hs_first_bdry.2, hs_last_bdry.1, hs_last_bdry.2⟩
        · rw [hGet0, hP_first]
        · rw [hGetL, hP_last, hw_last_eq]
    · 
      clear hRectInst hRectEqOn hStarSegs hMapRimSegs hnSub_ge1 hRimFirst hRimLast hRimChain hRimMapFstNodup hSecLink hSecSimplexInfo
      clear nSubFn hSecEndpointsAndChain secFirstSimplices
      intro t₁ ht₁ hside₁ hu_t₁ v hv_t₁ hv_D hvu w hw_t₁ hw_notD
      let MatchSeg : SegItem → Prop := fun seg =>
        (seg.2.2.1 = {u, v, w} ∧ seg.2.2.2 = tetFinset t₁) ∨
        (seg.2.2.1 = tetFinset t₁ ∧ seg.2.2.2 = {u, v, w})
      have hSimp_uv : K₁.isSimplexOf {u, v} :=
        ⟨⟨u, by simp⟩, t₁, ht₁, by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption⟩
      obtain ⟨τ_uv, hτ_uv, huv_sub_τ⟩ := hOneFull u hu v hv_D hvu.symm hSimp_uv
      have hv_in_zs : v ∈ zs := by
        rcases hMaxDich with hlt | heq
        · exact ((hzs_int hlt).2.1 v hv_D hvu).mpr ⟨τ_uv, hτ_uv, huv_sub_τ⟩
        · exact ((hzs_bdry heq).2.1 v hv_D hvu).mpr ⟨τ_uv, hτ_uv, huv_sub_τ⟩
      obtain ⟨m_idx, hm_idx_lt, hv_eq_zm⟩ := List.getElem_of_mem hv_in_zs

      have hSecMatchCharacterization : ∀ r < num_sec,
          ∃ (hr : r < zs.length ∧ (r + 1) % zs.length < zs.length),
            let w₁ := zs[r]'hr.1
            let w₂ := zs[(r + 1) % zs.length]'hr.2
            let τ_s : Finset (Fin K₁.n) := {u, w₁, w₂}
            let W₁ := edgeHalfChain K₁ DVerts sideOfTet {u, w₁} τ_s b
            let W₂ := edgeHalfChain K₁ DVerts sideOfTet {u, w₂} τ_s b
            (w₁ ≠ v → w₂ ≠ v → ∀ seg ∈ rimSecSegs u b r, ¬ MatchSeg seg) ∧
            (w₁ = v →
              ((∃! k : Fin (W₁.length - 1),
                  let s_a := W₁[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
                  let s_b := W₁[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
                  (s_a = {u, v, w} ∧ s_b = tetFinset t₁) ∨
                  (s_a = tetFinset t₁ ∧ s_b = {u, v, w})) →
                ∃! i : Fin (rimSecSegs u b r).length, MatchSeg ((rimSecSegs u b r)[i.val]'i.isLt)) ∧
              ((∀ k : Fin (W₁.length - 1),
                  let s_a := W₁[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
                  let s_b := W₁[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
                  ¬ ((s_a = {u, v, w} ∧ s_b = tetFinset t₁) ∨
                     (s_a = tetFinset t₁ ∧ s_b = {u, v, w}))) →
                ∀ seg ∈ rimSecSegs u b r, ¬ MatchSeg seg)) ∧
            (w₂ = v →
              ((∃! k : Fin (W₂.length - 1),
                  let s_a := W₂[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
                  let s_b := W₂[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
                  (s_a = {u, v, w} ∧ s_b = tetFinset t₁) ∨
                  (s_a = tetFinset t₁ ∧ s_b = {u, v, w})) →
                ∃! i : Fin (rimSecSegs u b r).length, MatchSeg ((rimSecSegs u b r)[i.val]'i.isLt)) ∧
              ((∀ k : Fin (W₂.length - 1),
                  let s_a := W₂[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
                  let s_b := W₂[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
                  ¬ ((s_a = {u, v, w} ∧ s_b = tetFinset t₁) ∨
                     (s_a = tetFinset t₁ ∧ s_b = {u, v, w}))) →
                ∀ seg ∈ rimSecSegs u b r, ¬ MatchSeg seg)) := by
        intro r hr_lt
        obtain ⟨hr, hw₁D, hw₂D, hw₁u, hw₂u, hw₁₂, _, τ, hτ, hτ_set, _⟩ := hSecData r hr_lt
        refine ⟨hr, ?_⟩
        set w₁ := zs[r]'hr.1
        set w₂ := zs[(r + 1) % zs.length]'hr.2
        let τ_s : Finset (Fin K₁.n) := {u, w₁, w₂}
        let m₁ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₁
        let m₂ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₂
        let c_τ := (1 / 3 : ℝ) • qPos u + (1 / 3 : ℝ) • qPos w₁ + (1 / 3 : ℝ) • qPos w₂
        let W₁ := edgeHalfChain K₁ DVerts sideOfTet {u, w₁} τ_s b
        let W₂ := edgeHalfChain K₁ DVerts sideOfTet {u, w₂} τ_s b
        let N₁ := W₁.length - 1
        let N₂ := W₂.length - 1
        have he₁_sub : ({u, w₁} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
          rw [hτ_set]; exact hSub12_123 _ _ _
        have he₂_sub : ({u, w₂} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
          rw [hτ_set]; exact hSub13_123 _ _ _
        obtain ⟨hW₁_len, _, _, hW₁_adj, _, _, _⟩ := hChains u hu w₁ hw₁D hw₁u.symm τ hτ he₁_sub b
        obtain ⟨hW₂_len, _, _, hW₂_adj, _, _, _⟩ := hChains u hu w₂ hw₂D hw₂u.symm τ hτ he₂_sub b
        have hW₁_eq : edgeHalfChain K₁ DVerts sideOfTet {u, w₁} (dTriFinset τ) b = W₁ := by
          dsimp [W₁, τ_s]; rw [hτ_set]
        have hW₂_eq : edgeHalfChain K₁ DVerts sideOfTet {u, w₂} (dTriFinset τ) b = W₂ := by
          dsimp [W₂, τ_s]; rw [hτ_set]
        have hW₁_l : 2 ≤ W₁.length := by rwa [← hW₁_eq]
        have hW₂_l : 2 ≤ W₂.length := by rwa [← hW₂_eq]
        let L₁ : List SegItem := (List.range N₁).map (fun k =>
          (wallFanPt2D m₁ c_τ N₁ k, wallFanPt2D m₁ c_τ N₁ (k + 1), W₁.getD k ∅, W₁.getD (k + 1) ∅))
        let L₂ : List SegItem := (List.range N₂).reverse.map (fun k =>
          (wallFanPt2D m₂ c_τ N₂ (k + 1), wallFanPt2D m₂ c_τ N₂ k, W₂.getD (k + 1) ∅, W₂.getD k ∅))
        have hSecEq : rimSecSegs u b r = L₁ ++ L₂ := by
          have hr_d : r < (dStarVerts u).length ∧ (r + 1) % (dStarVerts u).length < (dStarVerts u).length := hr
          dsimp only [rimSecSegs, rimSecSegsDef]
          rw [dif_pos hr_d]
        have huvw_sub_t₁ : ({u, v, w} : Finset (Fin K₁.n)) ⊆ tetFinset t₁ := by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
        have hMatchInterD : ∀ seg : SegItem, MatchSeg seg →
            (seg.2.2.1 ∩ seg.2.2.2) ∩ DVerts = {u, v} := by
          intro seg hM
          have hInter3 : seg.2.2.1 ∩ seg.2.2.2 = {u, v, w} := by
            rcases hM with ⟨hA, hB⟩ | ⟨hA, hB⟩
            · rw [hA, hB]; exact Finset.inter_eq_left.mpr huvw_sub_t₁
            · rw [hA, hB]; exact Finset.inter_eq_right.mpr huvw_sub_t₁
          rw [hInter3]
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h, hD⟩ => by rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact absurd hD hw_notD,
                 fun h => by rcases h with rfl | rfl; exact ⟨Or.inl rfl, hu⟩; exact ⟨Or.inr (Or.inl rfl), hv_D⟩⟩
        have hNoL₁ : w₁ ≠ v → ∀ seg ∈ L₁, ¬ MatchSeg seg := by
          intro hne1 seg hseg hM
          rcases List.mem_map.mp hseg with ⟨k, hk_r, rfl⟩
          have hk_lt : k < N₁ := List.mem_range.mp hk_r
          have hk1 : k + 1 < W₁.length := by dsimp [N₁] at hk_lt; omega
          have hk1_τ : k + 1 < (edgeHalfChain K₁ DVerts sideOfTet {u, w₁} (dTriFinset τ) b).length := by
            rwa [hW₁_eq]
          obtain ⟨_, _, _, _, _, _, w', _, hw'NotD, hInt_w1⟩ := hW₁_adj k hk1_τ
          have hEk : W₁[k]'(Nat.lt_of_succ_lt hk1) =
              (edgeHalfChain K₁ DVerts sideOfTet {u, w₁} (dTriFinset τ) b)[k]'(Nat.lt_of_succ_lt hk1_τ) :=
            hGetElem_congr hW₁_eq.symm rfl (Nat.lt_of_succ_lt hk1) (Nat.lt_of_succ_lt hk1_τ)
          have hEk1 : W₁[k + 1]'hk1 =
              (edgeHalfChain K₁ DVerts sideOfTet {u, w₁} (dTriFinset τ) b)[k + 1]'hk1_τ :=
            hGetElem_congr hW₁_eq.symm rfl hk1 hk1_τ
          have hInt_eq : W₁.getD k ∅ ∩ W₁.getD (k + 1) ∅ = {u, w₁, w'} := by
            rw [hGetD_inter W₁ k (k + 1) (Nat.lt_of_succ_lt hk1) hk1, hEk, hEk1]
            exact hInt_w1
          have hPairEq := hMatchInterD _ hM
          dsimp only at hPairEq
          rw [hInt_eq] at hPairEq
          have hw₁_in : w₁ ∈ ({u, v} : Finset (Fin K₁.n)) := by
            rw [← hPairEq]; simp [hw₁D]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁_in
          rcases hw₁_in with h1 | h2
          · exact hw₁u h1
          · exact hne1 h2
        have hNoL₂ : w₂ ≠ v → ∀ seg ∈ L₂, ¬ MatchSeg seg := by
          intro hne2 seg hseg hM
          rcases List.mem_map.mp hseg with ⟨k, hk_r, rfl⟩
          have hk_lt : k < N₂ := List.mem_range.mp (List.mem_reverse.mp hk_r)
          have hk2 : k + 1 < W₂.length := by dsimp [N₂] at hk_lt; omega
          have hk2_τ : k + 1 < (edgeHalfChain K₁ DVerts sideOfTet {u, w₂} (dTriFinset τ) b).length := by
            rwa [hW₂_eq]
          obtain ⟨_, _, _, _, _, _, w', _, hw'NotD, hInt_w2⟩ := hW₂_adj k hk2_τ
          have hEk : W₂[k]'(Nat.lt_of_succ_lt hk2) =
              (edgeHalfChain K₁ DVerts sideOfTet {u, w₂} (dTriFinset τ) b)[k]'(Nat.lt_of_succ_lt hk2_τ) :=
            hGetElem_congr hW₂_eq.symm rfl (Nat.lt_of_succ_lt hk2) (Nat.lt_of_succ_lt hk2_τ)
          have hEk1 : W₂[k + 1]'hk2 =
              (edgeHalfChain K₁ DVerts sideOfTet {u, w₂} (dTriFinset τ) b)[k + 1]'hk2_τ :=
            hGetElem_congr hW₂_eq.symm rfl hk2 hk2_τ
          have hInt_eq : W₂.getD (k + 1) ∅ ∩ W₂.getD k ∅ = {u, w₂, w'} := by
            rw [Finset.inter_comm, hGetD_inter W₂ k (k + 1) (Nat.lt_of_succ_lt hk2) hk2, hEk, hEk1]
            exact hInt_w2
          have hPairEq := hMatchInterD _ hM
          dsimp only at hPairEq
          rw [hInt_eq] at hPairEq
          have hw₂_in : w₂ ∈ ({u, v} : Finset (Fin K₁.n)) := by
            rw [← hPairEq]; simp [hw₂D]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw₂_in
          rcases hw₂_in with h1 | h2
          · exact hw₂u h1
          · exact hne2 h2
        refine ⟨?_, ?_, ?_⟩
        · intro hne1 hne2 seg hseg
          rw [hSecEq, List.mem_append] at hseg
          rcases hseg with h1 | h2
          · exact hNoL₁ hne1 seg h1
          · exact hNoL₂ hne2 seg h2
        · intro hw₁_v
          have hw₂_ne : w₂ ≠ v := fun h => hw₁₂ (hw₁_v.trans h.symm)
          refine ⟨?_, ?_⟩
          · rintro ⟨k₀, hk₀_m, hk₀_u⟩
            have hExL₁ : ∃! i : Fin L₁.length, MatchSeg (L₁[i.val]'i.isLt) := by
              have hL₁_len : L₁.length = N₁ := by simp [L₁]
              refine ⟨⟨k₀.val, by rw [hL₁_len]; exact k₀.isLt⟩, ?_, ?_⟩
              · dsimp only [L₁, MatchSeg]
                simp only [List.getElem_map, List.getElem_range]
                exact (hGetD_or_pair W₁ k₀.val (k₀.val + 1)
                  (Nat.lt_of_lt_of_le k₀.isLt (Nat.sub_le _ _)) (Nat.add_lt_of_lt_sub k₀.isLt) _ _).mpr hk₀_m
              · intro i hi
                have hi_N1 : i.val < N₁ := by rw [← hL₁_len]; exact i.isLt
                dsimp only [L₁, MatchSeg] at hi
                simp only [List.getElem_map, List.getElem_range] at hi
                have hi' := (hGetD_or_pair W₁ i.val (i.val + 1)
                  (Nat.lt_of_lt_of_le hi_N1 (Nat.sub_le _ _)) (Nat.add_lt_of_lt_sub hi_N1) _ _).mp hi
                have heq := hk₀_u ⟨i.val, hi_N1⟩ hi'
                exact Fin.ext (Fin.mk.inj heq)
            obtain ⟨idx, hidx_m, hidx_u⟩ := hExistsUnique_append_left MatchSeg L₁ L₂ hExL₁ (hNoL₂ hw₂_ne)
            have hidx_lt : idx.val < (rimSecSegs u b r).length :=
              Nat.lt_of_lt_of_eq idx.isLt (congrArg List.length hSecEq.symm)
            refine ⟨⟨idx.val, hidx_lt⟩, ?_, ?_⟩
            · dsimp only
              rw [hGetElem_congr hSecEq rfl hidx_lt idx.isLt]
              exact hidx_m
            · intro i hi
              have hi_lt : i.val < (L₁ ++ L₂).length :=
                Nat.lt_of_lt_of_eq i.isLt (congrArg List.length hSecEq)
              rw [hGetElem_congr hSecEq rfl i.isLt hi_lt] at hi
              exact Fin.ext (Fin.mk.inj (hidx_u ⟨i.val, hi_lt⟩ hi))
          · intro hNoneW₁ seg hseg
            rw [hSecEq, List.mem_append] at hseg
            rcases hseg with h1 | h2
            · rcases List.mem_map.mp h1 with ⟨k, hk_r, rfl⟩
              have hk_lt : k < N₁ := List.mem_range.mp hk_r
              intro hM
              dsimp only [MatchSeg] at hM
              exact hNoneW₁ ⟨k, hk_lt⟩ ((hGetD_or_pair W₁ k (k + 1)
                (Nat.lt_of_lt_of_le hk_lt (Nat.sub_le _ _)) (Nat.add_lt_of_lt_sub hk_lt) _ _).mp hM)
            · exact hNoL₂ hw₂_ne seg h2
        · intro hw₂_v
          have hw₁_ne : w₁ ≠ v := fun h => hw₁₂ (h.trans hw₂_v.symm)
          refine ⟨?_, ?_⟩
          · rintro ⟨k₀, hk₀_m, hk₀_u⟩
            have hExL₂ : ∃! j : Fin L₂.length, MatchSeg (L₂[j.val]'j.isLt) := by
              have hL₂_len : L₂.length = N₂ := by simp [L₂]
              have hk₀_lt_N2 : k₀.val < N₂ := k₀.isLt
              let j₀ : ℕ := N₂ - 1 - k₀.val
              have hj₀_lt : j₀ < L₂.length := by rw [hL₂_len]; dsimp only [j₀]; omega
              refine ⟨⟨j₀, hj₀_lt⟩, ?_, ?_⟩
              · dsimp only [L₂, MatchSeg]
                rw [List.getElem_map, List.getElem_reverse]
                simp only [List.length_range, List.getElem_range]
                have hrev_idx : N₂ - 1 - j₀ = k₀.val := by dsimp only [j₀]; omega
                simp only [hrev_idx]
                exact (hGetD_or_pair W₂ (k₀.val + 1) k₀.val
                  (Nat.add_lt_of_lt_sub k₀.isLt) (Nat.lt_of_lt_of_le k₀.isLt (Nat.sub_le _ _)) _ _).mpr
                  (hk₀_m.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm))
              · intro j hj
                have hj_N2 : j.val < N₂ := by rw [← hL₂_len]; exact j.isLt
                dsimp only [L₂, MatchSeg] at hj
                rw [List.getElem_map, List.getElem_reverse] at hj
                simp only [List.length_range, List.getElem_range] at hj
                have hk_j : N₂ - 1 - j.val < N₂ := by omega
                have hj' := (hGetD_or_pair W₂ (N₂ - 1 - j.val + 1) (N₂ - 1 - j.val)
                  (Nat.add_lt_of_lt_sub hk_j) (Nat.lt_of_lt_of_le hk_j (Nat.sub_le _ _)) _ _).mp hj
                have heq := hk₀_u ⟨N₂ - 1 - j.val, hk_j⟩
                  (hj'.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm))
                have hval : N₂ - 1 - j.val = k₀.val := Fin.mk.inj heq
                exact Fin.ext (by dsimp only [j₀]; omega)
            obtain ⟨idx, hidx_m, hidx_u⟩ := hExistsUnique_append_right MatchSeg L₁ L₂ (hNoL₁ hw₁_ne) hExL₂
            have hidx_lt : idx.val < (rimSecSegs u b r).length :=
              Nat.lt_of_lt_of_eq idx.isLt (congrArg List.length hSecEq.symm)
            refine ⟨⟨idx.val, hidx_lt⟩, ?_, ?_⟩
            · dsimp only
              rw [hGetElem_congr hSecEq rfl hidx_lt idx.isLt]
              exact hidx_m
            · intro i hi
              have hi_lt : i.val < (L₁ ++ L₂).length :=
                Nat.lt_of_lt_of_eq i.isLt (congrArg List.length hSecEq)
              rw [hGetElem_congr hSecEq rfl i.isLt hi_lt] at hi
              exact Fin.ext (Fin.mk.inj (hidx_u ⟨i.val, hi_lt⟩ hi))
          · intro hNoneW₂ seg hseg
            rw [hSecEq, List.mem_append] at hseg
            rcases hseg with h1 | h2
            · exact hNoL₁ hw₁_ne seg h1
            · rcases List.mem_map.mp h2 with ⟨k, hk_r, rfl⟩
              have hk_lt : k < N₂ := List.mem_range.mp (List.mem_reverse.mp hk_r)
              intro hM
              dsimp only [MatchSeg] at hM
              have hM' := (hGetD_or_pair W₂ (k + 1) k
                (Nat.add_lt_of_lt_sub hk_lt) (Nat.lt_of_lt_of_le hk_lt (Nat.sub_le _ _)) _ _).mp hM
              exact hNoneW₂ ⟨k, hk_lt⟩ (hM'.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm))

      have he_tet : ({u, v} : Finset (Fin K₁.n)) ⊆ tetFinset t₁ := by
        intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption

      have hActiveSector : ∃ r₀ < num_sec,
          (∃! i : Fin (rimSecSegs u b r₀).length, MatchSeg ((rimSecSegs u b r₀)[i.val]'i.isLt)) ∧
          (∀ r < num_sec, r ≠ r₀ → ∀ seg ∈ rimSecSegs u b r, ¬ MatchSeg seg) := by
        by_cases hBdryEdge : ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ ({u, v} : Finset (Fin K₁.n)) ⊆ f
        · 
          have heq_max : max (|(qPos u).1|) (|(qPos u).2|) = 1 := by
            rcases hBdryEdge with ⟨f, hf, hsub⟩
            exact (hVertProp u hu).mp ⟨f, hf, hsub (by simp)⟩
          have hnot : ¬ (max (|(qPos u).1|) (|(qPos u).2|) < 1) := by linarith
          have hNumEq : num_sec = zs.length - 1 := by dsimp only [num_sec]; exact if_neg hnot
          have hm_end : m_idx = 0 ∨ m_idx + 1 = zs.length :=
            ((hzs_bdry heq_max).2.2.2 ⟨m_idx, hm_idx_lt⟩).mp (by rwa [hv_eq_zm])
          rcases hm_end with rfl | hm_last
          · 
            obtain ⟨hr_0, _, _, _, _, _, _, τ_0, hτ_0, hτ_0_set, _⟩ := hSecData 0 hNumSecPos.1
            obtain ⟨hr_0', hNone0, hW1_0, _⟩ := hSecMatchCharacterization 0 hNumSecPos.1
            have he_sub_0 : ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ_0 := by
              rw [hτ_0_set, hv_eq_zm]; exact hSub12_123 _ _ _
            obtain ⟨_, _, _, _, _, _, hW_bdry_0⟩ :=
              hChains u hu v hv_D hvu.symm τ_0 hτ_0 he_sub_0 b
            have hEx_k := (hW_bdry_0 hBdryEdge).2.2.2 t₁ ht₁ hside₁ he_tet w hw_t₁ hw_notD
            refine ⟨0, hNumSecPos.1, (hW1_0 hv_eq_zm).1 ?_, ?_⟩
            · dsimp only
              rw [← hτ_0_set, hv_eq_zm]
              exact hEx_k
            · intro r hr_lt hr_ne0
              obtain ⟨hr_r, hNone_r, _, _⟩ := hSecMatchCharacterization r hr_lt
              refine hNone_r ?_ ?_
              · intro hEq; rw [← hv_eq_zm] at hEq
                exact hr_ne0 (hNodupIdxEq hzs_nd r 0 hr_r.1 hm_idx_lt hEq)
              · intro hEq; rw [← hv_eq_zm] at hEq
                have hmod : (r + 1) % zs.length = 0 :=
                  hNodupIdxEq hzs_nd ((r + 1) % zs.length) 0 hr_r.2 hm_idx_lt hEq
                rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · 
            have hr₀_lt : num_sec - 1 < num_sec := by omega
            obtain ⟨hr_L, _, _, _, _, _, _, τ_L, hτ_L, hτ_L_set, _⟩ := hSecData (num_sec - 1) hr₀_lt
            obtain ⟨hr_L', _, _, hW2_L⟩ := hSecMatchCharacterization (num_sec - 1) hr₀_lt
            have hw2_eq_v : zs[(num_sec - 1 + 1) % zs.length]'hr_L'.2 = v := by
              rw [← hv_eq_zm]
              exact hGetElem_congr rfl
                (by rw [show num_sec - 1 + 1 = m_idx by omega, Nat.mod_eq_of_lt hm_idx_lt])
                hr_L'.2 hm_idx_lt
            have he_sub_L : ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ_L := by
              rw [hτ_L_set, hw2_eq_v]; exact hSub13_123 _ _ _
            obtain ⟨_, _, _, _, _, _, hW_bdry_L⟩ :=
              hChains u hu v hv_D hvu.symm τ_L hτ_L he_sub_L b
            have hEx_k := (hW_bdry_L hBdryEdge).2.2.2 t₁ ht₁ hside₁ he_tet w hw_t₁ hw_notD
            refine ⟨num_sec - 1, hr₀_lt, (hW2_L hw2_eq_v).1 ?_, ?_⟩
            · dsimp only
              rw [← hτ_L_set, hw2_eq_v]
              exact hEx_k
            · intro r hr_lt hr_neL
              obtain ⟨hr_r, hNone_r, _, _⟩ := hSecMatchCharacterization r hr_lt
              refine hNone_r ?_ ?_
              · intro hEq; rw [← hv_eq_zm] at hEq
                have := hNodupIdxEq hzs_nd r m_idx hr_r.1 hm_idx_lt hEq; omega
              · intro hEq; rw [← hv_eq_zm] at hEq
                have hmod : (r + 1) % zs.length = m_idx :=
                  hNodupIdxEq hzs_nd ((r + 1) % zs.length) m_idx hr_r.2 hm_idx_lt hEq
                rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
        · 
          have hm_lt_sec : m_idx < num_sec := by
            rcases hMaxDich with hlt | heq
            · dsimp only [num_sec]; rw [if_pos hlt]; exact hm_idx_lt
            · have hnot : ¬ (max (|(qPos u).1|) (|(qPos u).2|) < 1) := by linarith
              dsimp only [num_sec]; rw [if_neg hnot]
              have hNotEnd : ¬ (m_idx = 0 ∨ m_idx + 1 = zs.length) := fun hEnd =>
                hBdryEdge (by have hB := ((hzs_bdry heq).2.2.2 ⟨m_idx, hm_idx_lt⟩).mpr hEnd; rwa [hv_eq_zm] at hB)
              omega
          let r_prev : ℕ := (m_idx + zs.length - 1) % zs.length
          have hr_prev_lt : r_prev < num_sec := by
            rcases hMaxDich with hlt | heq
            · dsimp only [num_sec]; rw [if_pos hlt]; exact Nat.mod_lt _ (by omega)
            · have hnot : ¬ (max (|(qPos u).1|) (|(qPos u).2|) < 1) := by linarith
              dsimp only [num_sec]; rw [if_neg hnot]
              have hNotEnd : ¬ (m_idx = 0 ∨ m_idx + 1 = zs.length) := fun hEnd =>
                hBdryEdge (by have hB := ((hzs_bdry heq).2.2.2 ⟨m_idx, hm_idx_lt⟩).mpr hEnd; rwa [hv_eq_zm] at hB)
              have hm_pos : 0 < m_idx := by omega
              have hprev_eq : r_prev = m_idx - 1 := by
                dsimp [r_prev]
                rw [show m_idx + zs.length - 1 = (m_idx - 1) + zs.length by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              omega
          have hmod_prev : (r_prev + 1) % zs.length = m_idx := by
            dsimp [r_prev]
            by_cases hm0 : m_idx = 0
            · subst hm0
              have h1 : (0 + zs.length - 1) % zs.length = zs.length - 1 := by
                rw [Nat.zero_add]
                exact Nat.mod_eq_of_lt (by omega)
              rw [h1, show zs.length - 1 + 1 = zs.length by omega, Nat.mod_self]
            · have h1 : (m_idx + zs.length - 1) % zs.length = m_idx - 1 := by
                rw [show m_idx + zs.length - 1 = (m_idx - 1) + zs.length by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [h1, show m_idx - 1 + 1 = m_idx by omega, Nat.mod_eq_of_lt hm_idx_lt]
          have hr_prev_ne : r_prev ≠ m_idx := by
            intro hEq
            rw [hEq] at hmod_prev
            by_cases h1 : m_idx + 1 < zs.length
            · rw [Nat.mod_eq_of_lt h1] at hmod_prev; omega
            · have h2 : m_idx + 1 = zs.length := by omega
              rw [h2, Nat.mod_self] at hmod_prev
              have := hNumSecPos.2; omega
          obtain ⟨hr_m, _, _, _, _, _, _, τ_m, hτ_m, hτ_m_set, _⟩ := hSecData m_idx hm_lt_sec
          obtain ⟨hr_p, _, _, _, _, _, _, τ_p, hτ_p, hτ_p_set, _⟩ := hSecData r_prev hr_prev_lt
          obtain ⟨hr_m', _, hW1_m, _⟩ := hSecMatchCharacterization m_idx hm_lt_sec
          obtain ⟨hr_p', _, _, hW2_p⟩ := hSecMatchCharacterization r_prev hr_prev_lt
          have hw1_m_eq_v : zs[m_idx]'hr_m'.1 = v := hv_eq_zm
          have hw2_p_eq_v : zs[(r_prev + 1) % zs.length]'hr_p'.2 = v := by
            rw [← hv_eq_zm]
            exact hGetElem_congr rfl hmod_prev hr_p'.2 hm_idx_lt
          have he_sub_m : ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ_m := by
            rw [hτ_m_set, hv_eq_zm]; exact hSub12_123 _ _ _
          have he_sub_p : ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ_p := by
            rw [hτ_p_set, hw2_p_eq_v]; exact hSub13_123 _ _ _
          obtain ⟨_, _, _, _, _, hW_int_m, _⟩ :=
            hChains u hu v hv_D hvu.symm τ_m hτ_m he_sub_m b
          obtain ⟨_, τ', _, _, _, hU2, _, _, _, hXor⟩ := hW_int_m hBdryEdge
          have hSetNe : dTriFinset τ_p ≠ dTriFinset τ_m := by
            rw [hτ_p_set, hτ_m_set]
            exact hSecSetNe r_prev m_idx hr_prev_lt hm_lt_sec hr_prev_ne hr_p hr_m
          have hτ_p_eq : dTriFinset τ_p = dTriFinset τ' := by
            rcases hU2 τ_p hτ_p he_sub_p with hA | hB
            · exact absurd hA hSetNe
            · exact hB
          have hOtherNone : ∀ r < num_sec, r ≠ m_idx → r ≠ r_prev →
              ∀ seg ∈ rimSecSegs u b r, ¬ MatchSeg seg := by
            intro r hr_lt hne_m hne_p
            obtain ⟨hr_r, hNone_r, _, _⟩ := hSecMatchCharacterization r hr_lt
            refine hNone_r ?_ ?_
            · intro hEq; rw [← hv_eq_zm] at hEq
              exact hne_m (hNodupIdxEq hzs_nd r m_idx hr_r.1 hm_idx_lt hEq)
            · intro hEq; rw [← hv_eq_zm] at hEq
              have hmod : (r + 1) % zs.length = m_idx :=
                hNodupIdxEq hzs_nd ((r + 1) % zs.length) m_idx hr_r.2 hm_idx_lt hEq
              apply hne_p
              by_cases hr1_lt : r + 1 < zs.length
              · rw [Nat.mod_eq_of_lt hr1_lt] at hmod
                dsimp [r_prev]
                rw [← hmod, show r + 1 + zs.length - 1 = r + zs.length by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt hr_r.1]
              · have hr1_eq : r + 1 = zs.length := by omega
                rw [hr1_eq, Nat.mod_self] at hmod
                dsimp [r_prev]
                rw [← hmod, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
                omega
          rcases hXor t₁ ht₁ hside₁ he_tet w hw_t₁ hw_notD with ⟨k₀, ⟨hk₀_m, hk₀_no_p⟩, hk₀_u⟩ |
              ⟨k'₀, ⟨hk'₀_m, hk'₀_no_m⟩, hk'₀_u⟩
          · 
            refine ⟨m_idx, hm_lt_sec, (hW1_m hw1_m_eq_v).1 ?_, ?_⟩
            · dsimp only
              rw [← hτ_m_set, hw1_m_eq_v]
              exact ⟨k₀, hk₀_m, fun k hk => hk₀_u k ⟨hk, hk₀_no_p⟩⟩
            · intro r hr_lt hne_m
              by_cases h_eq_p : r = r_prev
              · subst h_eq_p
                refine (hW2_p hw2_p_eq_v).2 ?_
                dsimp only
                rw [← hτ_p_set, hτ_p_eq, hw2_p_eq_v]
                exact hk₀_no_p
              · exact hOtherNone r hr_lt hne_m h_eq_p
          · 
            refine ⟨r_prev, hr_prev_lt, (hW2_p hw2_p_eq_v).1 ?_, ?_⟩
            · dsimp only
              rw [← hτ_p_set, hτ_p_eq, hw2_p_eq_v]
              exact ⟨k'₀, hk'₀_m, fun k' hk' => hk'₀_u k' ⟨hk', hk'₀_no_m⟩⟩
            · intro r hr_lt hne_p
              by_cases h_eq_m : r = m_idx
              · subst h_eq_m
                refine (hW1_m hw1_m_eq_v).2 ?_
                dsimp only
                rw [← hτ_m_set, hw1_m_eq_v]
                exact hk'₀_no_m
              · exact hOtherNone r hr_lt h_eq_m hne_p

      obtain ⟨idx, hidx_m, hidx_u⟩ := hExistsUnique_flatMap MatchSeg num_sec (rimSecSegs u b) hActiveSector
      have hidx_lt : idx.val < (rimSegs u b).length :=
        Nat.lt_of_lt_of_eq idx.isLt (congrArg List.length hRimEq.symm)
      refine ⟨⟨idx.val, hidx_lt⟩, ?_, ?_⟩
      · dsimp only
        rw [hGetElem_congr hRimEq rfl hidx_lt idx.isLt]
        exact hidx_m
      · intro k hk
        have hk_lt : k.val < ((List.range num_sec).flatMap (rimSecSegs u b)).length :=
          Nat.lt_of_lt_of_eq k.isLt (congrArg List.length hRimEq)
        rw [hGetElem_congr hRimEq rfl k.isLt hk_lt] at hk
        exact Fin.ext (Fin.mk.inj (hidx_u ⟨k.val, hk_lt⟩ hk))
    · 
      intro seg hseg
      have hp_ne : seg.1 ≠ seg.2.1 := (hRimDet seg hseg).1
      rw [hRimEq, List.mem_flatMap] at hseg
      rcases hseg with ⟨r, hr_range, hseg_r⟩
      have hr_lt : r < num_sec := List.mem_range.mp hr_range
      obtain ⟨hr, hw₁D, hw₂D, hw₁u, hw₂u, _, _, τ, hτ, hτ_set, hcent⟩ := hSecData r hr_lt
      have huτ : u ∈ dTriFinset τ := by rw [hτ_set]; simp
      have hr_d : r < (dStarVerts u).length ∧ (r + 1) % (dStarVerts u).length < (dStarVerts u).length := hr
      dsimp only [rimSecSegs, rimSecSegsDef] at hseg_r
      rw [dif_pos hr_d] at hseg_r
      simp only [List.mem_append, List.mem_map, List.mem_reverse, List.mem_range] at hseg_r
      dsimp only [zs] at hr hw₁D hw₂D hw₁u hw₂u hτ_set hcent
      have hSubSeg : ∀ (m c : ℝ × ℝ) (N k : ℕ), 1 ≤ N → k < N →
          ∀ α ∈ Set.Icc (0 : ℝ) 1,
            (1 - α) • wallFanPt2D m c N k + α • wallFanPt2D m c N (k + 1) ∈ segment ℝ m c := by
        intro m c N k hN hk α hα
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have hp1 : wallFanPt2D m c N k ∈ segment ℝ m c :=
          ⟨1 - (k : ℝ) / (N : ℝ), (k : ℝ) / (N : ℝ),
            by rw [sub_nonneg, div_le_one hN_pos]; exact_mod_cast (Nat.le_of_lt hk),
            div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos), by ring, rfl⟩
        have hp2 : wallFanPt2D m c N (k + 1) ∈ segment ℝ m c :=
          ⟨1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ), ((k + 1 : ℕ) : ℝ) / (N : ℝ),
            by rw [sub_nonneg, div_le_one hN_pos]; exact_mod_cast hk,
            div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos), by ring, rfl⟩
        exact (convex_segment m c) hp1 hp2 (by linarith [hα.2]) hα.1 (by ring)
      have hz_range : if b then 0 ≤ z_b ∧ z_b ≤ 1 else -1 ≤ z_b ∧ z_b ≤ 0 := by
        dsimp [z_b]; cases b <;> norm_num
      rcases hseg_r with ⟨k, hk_lt, hseg_eq⟩ | ⟨k, hk_lt, hseg_eq⟩
      · 
        set w₁ := (dStarVerts u)[r]'hr_d.1
        have hw₁_sd : w₁ ∈ dTriFinset τ \ {u} := by rw [hτ_set]; simp [hw₁u]
        have he₁_sub : ({u, w₁} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
          rw [hτ_set]; exact hSub12_123 _ _ _
        obtain ⟨hW₁_len, _, _, hW₁_adj, _, _, _⟩ := hChains u hu w₁ hw₁D hw₁u.symm τ hτ he₁_sub b
        have hTopEval := (hRectInst u hu b τ hτ huτ w₁ hw₁_sd).2.2.2.2.2.2.2
        set W₁ := edgeHalfChain K₁ DVerts sideOfTet {u, w₁} (dTriFinset τ) b
        have hW₁_eq : edgeHalfChain K₁ DVerts sideOfTet {u, w₁}
            {u, w₁, (dStarVerts u)[(r + 1) % (dStarVerts u).length]'hr_d.2} b = W₁ := by rw [← hτ_set]
        rw [hW₁_eq] at hk_lt hseg_eq
        have hk1 : k + 1 < W₁.length := by omega
        have hseg_eq' : seg =
            (wallFanPt2D ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₁)
              ((1 / 3 : ℝ) • qPos u + (1 / 3 : ℝ) • qPos w₁ +
                (1 / 3 : ℝ) • qPos ((dStarVerts u)[(r + 1) % (dStarVerts u).length]'hr_d.2))
              (W₁.length - 1) k,
             wallFanPt2D ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₁)
              ((1 / 3 : ℝ) • qPos u + (1 / 3 : ℝ) • qPos w₁ +
                (1 / 3 : ℝ) • qPos ((dStarVerts u)[(r + 1) % (dStarVerts u).length]'hr_d.2))
              (W₁.length - 1) (k + 1),
             W₁[k]'(Nat.lt_of_succ_lt hk1), W₁[k + 1]'hk1) :=
          hseg_eq.symm.trans (Prod.ext rfl (Prod.ext rfl (Prod.ext
            (List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt hk1))
            (List.getD_eq_getElem _ _ hk1))))
        subst hseg_eq'
        obtain ⟨h34, t₁, ht₁, hside₁, he_tet, hTetOr, w_out, hw_in, hw_notD, hInter_eq⟩ := hW₁_adj k hk1
        refine ⟨hp_ne, h34, ⟨t₁, ht₁, hside₁, he_tet (by simp), hTetOr, ⟨w_out, hw_in, hw_notD⟩,
          ⟨w₁, by rw [hInter_eq]; simp, hw₁D, hw₁u⟩⟩, ?_⟩
        intro α hα
        dsimp only
        rw [← hcent]
        let p := (1 - α) • wallFanPt2D ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₁)
            (dTriCentroid2D qPos τ) (W₁.length - 1) k +
          α • wallFanPt2D ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₁)
            (dTriCentroid2D qPos τ) (W₁.length - 1) (k + 1)
        have hy_rect : BraidClosure.mkR3 p.1 p.2 z_b ∈
            {y : R3 | (y 0, y 1) ∈ segment ℝ ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₁)
              (dTriCentroid2D qPos τ) ∧ (if b then 0 ≤ y 2 ∧ y 2 ≤ 1 else -1 ≤ y 2 ∧ y 2 ≤ 0)} := by
          refine ⟨?_, ?_⟩
          · rw [hMkR3_0, hMkR3_1]
            exact hSubSeg _ _ (W₁.length - 1) k (by omega) hk_lt α hα
          · rw [hMkR3_2]; exact hz_range
        exact (hRectEqOn u hu b τ hτ huτ w₁ hw₁_sd hy_rect).trans (hTopEval k hk1 α hα)
      · 
        set w₂ := (dStarVerts u)[(r + 1) % (dStarVerts u).length]'hr_d.2
        have hw₂_sd : w₂ ∈ dTriFinset τ \ {u} := by rw [hτ_set]; simp [hw₂u]
        have he₂_sub : ({u, w₂} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
          rw [hτ_set]; exact hSub13_123 _ _ _
        obtain ⟨hW₂_len, _, _, hW₂_adj, _, _, _⟩ := hChains u hu w₂ hw₂D hw₂u.symm τ hτ he₂_sub b
        have hTopEval := (hRectInst u hu b τ hτ huτ w₂ hw₂_sd).2.2.2.2.2.2.2
        set W₂ := edgeHalfChain K₁ DVerts sideOfTet {u, w₂} (dTriFinset τ) b
        have hW₂_eq : edgeHalfChain K₁ DVerts sideOfTet {u, w₂}
            {u, (dStarVerts u)[r]'hr_d.1, w₂} b = W₂ := by rw [← hτ_set]
        rw [hW₂_eq] at hk_lt hseg_eq
        have hk2 : k + 1 < W₂.length := by omega
        have hseg_eq' : seg =
            (wallFanPt2D ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₂)
              ((1 / 3 : ℝ) • qPos u + (1 / 3 : ℝ) • qPos ((dStarVerts u)[r]'hr_d.1) +
                (1 / 3 : ℝ) • qPos w₂)
              (W₂.length - 1) (k + 1),
             wallFanPt2D ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₂)
              ((1 / 3 : ℝ) • qPos u + (1 / 3 : ℝ) • qPos ((dStarVerts u)[r]'hr_d.1) +
                (1 / 3 : ℝ) • qPos w₂)
              (W₂.length - 1) k,
             W₂[k + 1]'hk2, W₂[k]'(Nat.lt_of_succ_lt hk2)) :=
          hseg_eq.symm.trans (Prod.ext rfl (Prod.ext rfl (Prod.ext
            (List.getD_eq_getElem _ _ hk2)
            (List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt hk2)))))
        subst hseg_eq'
        obtain ⟨h34, t₁, ht₁, hside₁, he_tet, hTetOr, w_out, hw_in, hw_notD, hInter_eq⟩ := hW₂_adj k hk2
        have h34_rev : ((W₂[k + 1]'hk2).card = 3 ∧ (W₂[k]'(Nat.lt_of_succ_lt hk2)).card = 4 ∧
            W₂[k + 1]'hk2 ⊂ W₂[k]'(Nat.lt_of_succ_lt hk2)) ∨
          ((W₂[k + 1]'hk2).card = 4 ∧ (W₂[k]'(Nat.lt_of_succ_lt hk2)).card = 3 ∧
            W₂[k]'(Nat.lt_of_succ_lt hk2) ⊂ W₂[k + 1]'hk2) := by
          rcases h34 with ⟨c3, c4, hss⟩ | ⟨c4, c3, hss⟩
          · exact Or.inr ⟨c4, c3, hss⟩
          · exact Or.inl ⟨c3, c4, hss⟩
        have hInter_comm : W₂[k + 1]'hk2 ∩ W₂[k]'(Nat.lt_of_succ_lt hk2) =
            W₂[k]'(Nat.lt_of_succ_lt hk2) ∩ W₂[k + 1]'hk2 :=
          Finset.inter_comm _ _
        refine ⟨hp_ne, h34_rev, ⟨t₁, ht₁, hside₁, he_tet (by simp), hTetOr.symm,
          ⟨w_out, by rwa [hInter_comm], hw_notD⟩,
          ⟨w₂, by rw [hInter_comm, hInter_eq]; simp, hw₂D, hw₂u⟩⟩, ?_⟩
        intro α hα
        dsimp only
        rw [← hcent]
        have h1α_mem : 1 - α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
        let m₂ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₂
        let c_τ := dTriCentroid2D qPos τ
        have hp_flip : (1 - α) • wallFanPt2D m₂ c_τ (W₂.length - 1) (k + 1) +
            α • wallFanPt2D m₂ c_τ (W₂.length - 1) k =
            (1 - (1 - α)) • wallFanPt2D m₂ c_τ (W₂.length - 1) k +
            (1 - α) • wallFanPt2D m₂ c_τ (W₂.length - 1) (k + 1) := by
          rw [sub_sub_cancel, add_comm]
        rw [hp_flip]
        let p := (1 - (1 - α)) • wallFanPt2D m₂ c_τ (W₂.length - 1) k +
          (1 - α) • wallFanPt2D m₂ c_τ (W₂.length - 1) (k + 1)
        have hy_rect : BraidClosure.mkR3 p.1 p.2 z_b ∈
            {y : R3 | (y 0, y 1) ∈ segment ℝ m₂ c_τ ∧
              (if b then 0 ≤ y 2 ∧ y 2 ≤ 1 else -1 ≤ y 2 ∧ y 2 ≤ 0)} := by
          refine ⟨?_, ?_⟩
          · rw [hMkR3_0, hMkR3_1]
            exact hSubSeg m₂ c_τ (W₂.length - 1) k (by omega) hk_lt (1 - α) h1α_mem
          · rw [hMkR3_2]; exact hz_range
        calc Ψ_wall u b (BraidClosure.mkR3 p.1 p.2 z_b)
            = rectWallFanEval K₁.n m₂ c_τ z_b {u, w₂} (dTriFinset τ) W₂ (BraidClosure.mkR3 p.1 p.2 z_b) :=
              hRectEqOn u hu b τ hτ huτ w₂ hw₂_sd hy_rect
          _ = (1 - (1 - α)) • simpBarycenter K₁.n (W₂[k]'(Nat.lt_of_succ_lt hk2)) +
              (1 - α) • simpBarycenter K₁.n (W₂[k + 1]'hk2) :=
              hTopEval k hk2 (1 - α) h1α_mem
          _ = (1 - α) • simpBarycenter K₁.n (W₂[k + 1]'hk2) +
              α • simpBarycenter K₁.n (W₂[k]'(Nat.lt_of_succ_lt hk2)) := by
              rw [sub_sub_cancel, add_comm]

