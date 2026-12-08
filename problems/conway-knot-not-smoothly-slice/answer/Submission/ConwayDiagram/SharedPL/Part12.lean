import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part11

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem overlay_vertex_table_injectivity_and_local_wedges (M : ℕ)
    (uTris₁ uTris₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (pairs : List (Fin uTris₁.length × Fin uTris₂.length))
    (W_cell : Fin pairs.length → List (ℝ × ℝ))
    (c_cell : Fin pairs.length → ℝ × ℝ)
    (hCCW : StrictConvexCCW (parabolaPoly M))
    (hTri₁ : IsParabolaChordTri M uTris₁)
    (hTri₂ : IsParabolaChordTri M uTris₂)
    (hSys : IsActiveParabolaCellSystem M uTris₁ uTris₂ pairs W_cell c_cell) :
    let intCross := overlayIntCross M pairs.length W_cell
    let centStart := intCross.length
    let intParab := overlayIntParab M pairs.length W_cell c_cell
    let R := intParab.length
    let C := parabolaPoly M
    let convC : Set (ℝ × ℝ) := convexHull ℝ {p : ℝ × ℝ | p ∈ C}
    let V := evalIdxVert2D intParab C
    let idxOf := overlayIdxOf M pairs.length W_cell c_cell
    let idxTris := overlayIdxTris M pairs.length W_cell c_cell
    centStart < R ∧
    R = centStart + pairs.length ∧
    idxTris ≠ [] ∧
    idxTris.Nodup ∧
    (∀ i : ℕ, i < R → intParab.getD i (0, 0) ∈ convC) ∧
    (∀ a : Fin pairs.length,
      V (centStart + a.val) = c_cell a ∧
      ∀ w ∈ W_cell a, V (idxOf w) = w ∧ (idxOf w < centStart ∨ (R ≤ idxOf w ∧ idxOf w < R + M))) ∧
    (∀ k : Fin M, V (R + k.val) = parabolaPt2D k.val ∧ idxOf (parabolaPt2D k.val) = R + k.val) ∧
    Function.Injective (fun i : Fin (R + M) => V i.val) ∧
    (∀ t ∈ idxTris,
      centStart ≤ t.1 ∧ t.1 < R ∧
      (t.2.1 < centStart ∨ (R ≤ t.2.1 ∧ t.2.1 < R + M)) ∧
      (t.2.2 < centStart ∨ (R ≤ t.2.2 ∧ t.2.2 < R + M)) ∧
      t.2.1 ≠ t.2.2) ∧
    (∀ t ∈ idxTris,
      ∃ a : Fin pairs.length, ∃ j : Fin (W_cell a).length,
        t = (centStart + a.val,
             idxOf ((W_cell a)[j.val]'j.isLt),
             idxOf ((W_cell a)[(j.val + 1) % (W_cell a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) ∧
        evalIdxTri2D intParab C t =
          (c_cell a,
           (W_cell a)[j.val]'j.isLt,
           (W_cell a)[(j.val + 1) % (W_cell a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) ∧
    (∀ w : ℕ, w < centStart → ∃ c x : ℕ, (c, w, x) ∈ idxTris) ∧
    (∀ c v_idx : ℕ,
      ((∃ x : ℕ, (c, v_idx, x) ∈ idxTris) ∨ (∃ y : ℕ, (c, y, v_idx) ∈ idxTris)) →
      (∃! x : ℕ, (c, v_idx, x) ∈ idxTris) ∧
      (∃! y : ℕ, (c, y, v_idx) ∈ idxTris) ∧
      ∀ x y : ℕ, (c, v_idx, x) ∈ idxTris → (c, y, v_idx) ∈ idxTris →
        0 < det2D (V x - V v_idx) (V y - V v_idx)) :=
by
  letI : DecidableEq (ℝ × ℝ) := Classical.decEq (ℝ × ℝ)
  intro intCross centStart intParab R C convC V idxOf idxTris
  have hListGetEq : ∀ (L : List (ℝ × ℝ)) {i₁ i₂ : ℕ} (h₁ : i₁ < L.length) (h₂ : i₂ < L.length),
      i₁ = i₂ → L[i₁]'h₁ = L[i₂]'h₂ := by
    intro L i₁ i₂ _ _ h
    subst h
    rfl

  have hChordSep : ∀ (uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      IsParabolaChordTri M uTris →
      (∀ u ∈ uTris, ∀ u' ∈ uTris, Disjoint (triInt2D u) (triEdges2D u')) ∧
      (∀ u ∈ uTris, ∀ p ∈ C, p ∉ triInt2D u) ∧
      (∀ i j : Fin uTris.length, i ≠ j →
        Disjoint (triInt2D (uTris[i.val]'i.isLt)) (triInt2D (uTris[j.val]'j.isLt))) ∧
      (∀ u ∈ uTris, triInt2D u ⊆ convC) := by
    intro uTris hTri
    rcases hTri with ⟨_, _, _, hVertsNe, hUnion, hMemDet, hPWDisj, hInter, hBdry, _⟩
    have hDisjEdge : ∀ u ∈ uTris, ∀ u' ∈ uTris, Disjoint (triInt2D u) (triEdges2D u') := by
      intro u hu u' hu'
      rw [Set.disjoint_left]
      intro x hx_int hx_edge'
      rcases hx_int with ⟨hx_hull, hx_not_edge⟩
      have hx_hull' : x ∈ triHull2D u' := by
        dsimp only [triEdges2D] at hx_edge'
        dsimp only [triHull2D]
        rcases hx_edge' with (hx12 | hx23) | hx31
        · exact segment_subset_convexHull (by simp) (by simp) hx12
        · exact segment_subset_convexHull (by simp) (by simp) hx23
        · exact segment_subset_convexHull (by simp) (by simp) hx31
      let S : Set (ℝ × ℝ) := ({u.1, u.2.1, u.2.2} : Set (ℝ × ℝ)) ∩ {u'.1, u'.2.1, u'.2.2}
      have hxS : x ∈ convexHull ℝ S := by
        dsimp only [S]
        rw [← hInter u hu u' hu']
        exact ⟨hx_hull, hx_hull'⟩
      have hDet : 0 < det2D (u.2.1 - u.1) (u.2.2 - u.1) := (hMemDet u hu).2.2.2
      have h12 : u.1 ≠ u.2.1 := by
        intro hEq
        rw [hEq] at hDet
        simp [det2D] at hDet
      have h13 : u.1 ≠ u.2.2 := by
        intro hEq
        rw [hEq] at hDet
        simp [det2D] at hDet
      have h23 : u.2.1 ≠ u.2.2 := by
        intro hEq
        rw [hEq] at hDet
        have hZero : det2D (u.2.2 - u.1) (u.2.2 - u.1) = 0 := by dsimp [det2D]; ring
        linarith
      have hNotAll : ¬ (u.1 ∈ S ∧ u.2.1 ∈ S ∧ u.2.2 ∈ S) := by
        rintro ⟨hs1, hs2, hs3⟩
        let F₁ : Finset (ℝ × ℝ) := {u.1, u.2.1, u.2.2}
        let F₂ : Finset (ℝ × ℝ) := {u'.1, u'.2.1, u'.2.2}
        have hsub : F₁ ⊆ F₂ := by
          intro z hz
          simp only [F₁, Finset.mem_insert, Finset.mem_singleton] at hz
          simp only [F₂, Finset.mem_insert, Finset.mem_singleton]
          rcases hz with rfl | rfl | rfl
          · simpa using hs1.2
          · simpa using hs2.2
          · simpa using hs3.2
        have hcard₁ : F₁.card = 3 := by
          dsimp only [F₁]
          rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
              Finset.card_insert_of_notMem (by simp [h23]),
              Finset.card_singleton]
        have hcard₂ : F₂.card ≤ 3 := by
          dsimp only [F₂]
          calc (insert u'.1 (insert u'.2.1 ({u'.2.2} : Finset (ℝ × ℝ)))).card
              ≤ (insert u'.2.1 ({u'.2.2} : Finset (ℝ × ℝ))).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({u'.2.2} : Finset (ℝ × ℝ)).card + 1 + 1 :=
                Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ = 3 := by rw [Finset.card_singleton]
        have hFeq : F₁ = F₂ := Finset.eq_of_subset_of_card_le hsub (by omega)
        have hSetEq : ({u.1, u.2.1, u.2.2} : Set (ℝ × ℝ)) = {u'.1, u'.2.1, u'.2.2} := by
          have h := congrArg (fun T : Finset (ℝ × ℝ) => (T : Set (ℝ × ℝ))) hFeq
          simpa [F₁, F₂] using h
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu'
        by_cases hij : i = j
        · subst hij
          exact hx_not_edge hx_edge'
        · exact hVertsNe ⟨i, hi⟩ ⟨j, hj⟩ (fun h => hij (Fin.mk.inj h)) hSetEq
      by_cases hs1 : u.1 ∈ S
      · by_cases hs2 : u.2.1 ∈ S
        · have hs3 : u.2.2 ∉ S := fun hs3 => hNotAll ⟨hs1, hs2, hs3⟩
          have hSub12 : S ⊆ ({u.1, u.2.1} : Set (ℝ × ℝ)) := by
            intro z hz
            rcases hz.1 with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact False.elim (hs3 hz)
          have hxSeg : x ∈ segment ℝ u.1 u.2.1 := by
            rw [← convexHull_pair]
            exact convexHull_mono hSub12 hxS
          exact hx_not_edge (Or.inl (Or.inl hxSeg))
        · have hSub31 : S ⊆ ({u.2.2, u.1} : Set (ℝ × ℝ)) := by
            intro z hz
            rcases hz.1 with rfl | rfl | rfl
            · exact Or.inr rfl
            · exact False.elim (hs2 hz)
            · exact Or.inl rfl
          have hxSeg : x ∈ segment ℝ u.2.2 u.1 := by
            rw [← convexHull_pair]
            exact convexHull_mono hSub31 hxS
          exact hx_not_edge (Or.inr hxSeg)
      · have hSub23 : S ⊆ ({u.2.1, u.2.2} : Set (ℝ × ℝ)) := by
          intro z hz
          rcases hz.1 with rfl | rfl | rfl
          · exact False.elim (hs1 hz)
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hxSeg : x ∈ segment ℝ u.2.1 u.2.2 := by
          rw [← convexHull_pair]
          exact convexHull_mono hSub23 hxS
        exact hx_not_edge (Or.inl (Or.inr hxSeg))
    refine ⟨hDisjEdge, ?_, ?_, ?_⟩
    · intro u hu p hp hx_int
      dsimp only [C, parabolaPoly] at hp
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
      have hp_eq : ((k.val : ℝ), (k.val : ℝ) ^ 2) = parabolaPt2D k.val := rfl
      rw [hp_eq] at hx_int
      obtain ⟨idx, hEdge, _⟩ := (hBdry k).1
      let u' := uTris[idx.val]'idx.isLt
      have hu' : u' ∈ uTris := List.getElem_mem idx.isLt
      have hp_edge' : parabolaPt2D k.val ∈ triEdges2D u' := by
        dsimp only [u'] at hEdge ⊢
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hEdge
        rcases hEdge with h1 | h2 | h3
        · rw [(Prod.mk.inj h1).1]
          exact Or.inl (Or.inl (left_mem_segment ℝ _ _))
        · rw [(Prod.mk.inj h2).1]
          exact Or.inl (Or.inr (left_mem_segment ℝ _ _))
        · rw [(Prod.mk.inj h3).1]
          exact Or.inr (left_mem_segment ℝ _ _)
      exact Set.disjoint_left.mp (hDisjEdge u hu u' hu') hx_int hp_edge'
    · intro i j hij
      have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hpw := List.pairwise_iff_getElem.mp hPWDisj
      rcases lt_or_gt_of_ne hval with hlt | hgt
      · exact hpw i.val j.val i.isLt j.isLt hlt
      · exact (hpw j.val i.val j.isLt i.isLt hgt).symm
    · intro u hu x hx
      dsimp only [convC, C]
      rw [← hUnion]
      exact Set.mem_biUnion hu hx.1

  rcases hSys with ⟨hPairsNe, hPairsNodup, _, hCone⟩
  obtain ⟨hDisjEdge₁, hNotIntC₁, hDisjInt₁, hIntSubConv₁⟩ := hChordSep uTris₁ hTri₁
  obtain ⟨_, _, hDisjInt₂, _⟩ := hChordSep uTris₂ hTri₂

  have hPairsPos : 0 < pairs.length := List.length_pos_of_ne_nil hPairsNe
  have hR_eq : R = centStart + pairs.length := by
    dsimp only [R, intParab, overlayIntParab, centStart, intCross]
    rw [List.length_append, List.length_ofFn]
  have hCentLt : centStart < R := by omega
  have hGetD : ∀ (L : List (ℝ × ℝ)) (i : ℕ) (hi : i < L.length), L.getD i (0, 0) = L[i]'hi :=
    fun L i hi => by simp [List.getD, hi]

  have hC_len : C.length = M := by
    dsimp only [C, parabolaPoly]
    exact List.length_ofFn
  have hC_get : ∀ (k : ℕ) (hk : k < M), C[k]'(hC_len.symm ▸ hk) = parabolaPt2D k := by
    intro k hk
    simp [C, parabolaPoly, parabolaPt2D]
  have hC_nodup : C.Nodup := by
    dsimp only [C, parabolaPoly]
    refine List.nodup_ofFn.mpr ?_
    intro k₁ k₂ hEq
    have h1 : (k₁.val : ℝ) = (k₂.val : ℝ) := congrArg Prod.fst hEq
    exact Fin.ext (Nat.cast_inj.mp h1)

  have hIC_nodup : intCross.Nodup := by
    dsimp only [intCross, overlayIntCross]
    exact List.nodup_dedup _
  have hIC_mem : ∀ z : ℝ × ℝ, z ∈ intCross ↔ (∃ a : Fin pairs.length, z ∈ W_cell a) ∧ z ∉ C := by
    intro z
    dsimp only [intCross, overlayIntCross, C]
    rw [List.mem_dedup, List.mem_flatMap]
    constructor
    · rintro ⟨a, _, hz⟩
      rw [List.mem_filter, decide_eq_true_eq] at hz
      exact ⟨⟨a, hz.1⟩, hz.2⟩
    · rintro ⟨⟨a, hza⟩, hznC⟩
      exact ⟨a, List.mem_finRange a, List.mem_filter.mpr ⟨hza, decide_eq_true_eq.mpr hznC⟩⟩

  have hInj_c : Function.Injective c_cell := by
    intro a₁ a₂ hcEq
    by_contra hne
    have hval_ne : a₁.val ≠ a₂.val := fun h => hne (Fin.ext h)
    have hp_ne : pairs[a₁.val]'a₁.isLt ≠ pairs[a₂.val]'a₂.isLt :=
      fun hp => hval_ne ((List.Nodup.getElem_inj_iff hPairsNodup).mp hp)
    let p₁ := pairs[a₁.val]'a₁.isLt
    let p₂ := pairs[a₂.val]'a₂.isLt
    have hc₁ := (hCone a₁).2.2.2.1
    have hc₂ := (hCone a₂).2.2.2.1
    by_cases hp1 : p₁.1 = p₂.1
    · have hp2 : p₁.2 ≠ p₂.2 := fun h2 => hp_ne (Prod.ext hp1 h2)
      have hd := hDisjInt₂ p₁.2 p₂.2 hp2
      exact Set.disjoint_left.mp hd hc₁.2 (by rw [hcEq]; exact hc₂.2)
    · have hd := hDisjInt₁ p₁.1 p₂.1 hp1
      exact Set.disjoint_left.mp hd hc₁.1 (by rw [hcEq]; exact hc₂.1)

  have hSepCross : ∀ (a b : Fin pairs.length), ∀ w ∈ W_cell b, w ∉ C → c_cell a ≠ w := by
    intro a b w hw hw_notC hcEq
    have hc_int : c_cell a ∈ triInt2D (uTris₁[(pairs[a.val]'a.isLt).1.val]'(pairs[a.val]'a.isLt).1.isLt) :=
      (hCone a).2.2.2.1.1
    have hw_edge : w ∈ triEdges2D (uTris₁[(pairs[b.val]'b.isLt).1.val]'(pairs[b.val]'b.isLt).1.isLt) :=
      ((hCone b).2.2.2.2.2.1 w hw hw_notC).1.1
    rw [hcEq] at hc_int
    exact Set.disjoint_left.mp
      (hDisjEdge₁ _ (List.getElem_mem _) _ (List.getElem_mem _)) hc_int hw_edge

  have hSepC : ∀ a : Fin pairs.length, c_cell a ∉ C := by
    intro a hcC
    exact hNotIntC₁ _ (List.getElem_mem _) (c_cell a) hcC (hCone a).2.2.2.1.1

  have hIP_nodup : intParab.Nodup := by
    dsimp only [intParab, overlayIntParab]
    refine hIC_nodup.append (List.nodup_ofFn.mpr hInj_c) ?_
    intro z hzIC hzc
    obtain ⟨⟨b, hzb⟩, hznC⟩ := (hIC_mem z).mp hzIC
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hzc
    exact hSepCross a b (c_cell a) hzb hznC rfl

  have hFull_nodup : (intParab ++ C).Nodup := by
    refine hIP_nodup.append hC_nodup ?_
    intro z hzIP hzC
    dsimp only [intParab, overlayIntParab] at hzIP
    rcases List.mem_append.mp hzIP with hzIC | hzc
    · exact ((hIC_mem z).mp hzIC).2 hzC
    · obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hzc
      exact hSepC a hzC

  have hFull_len : (intParab ++ C).length = R + M := by
    rw [List.length_append, hC_len]
  have hV_full : ∀ (i : ℕ) (hi : i < R + M),
      V i = (intParab ++ C)[i]'(hFull_len.symm ▸ hi) := by
    intro i hi
    dsimp only [V, evalIdxVert2D]
    by_cases hlt : i < R
    · have hlt' : i < intParab.length := hlt
      simp only [hlt', ↓reduceIte, hGetD intParab i hlt']
      exact (List.getElem_append_left hlt').symm
    · have hlt' : ¬ (i < intParab.length) := hlt
      have hiC : i - intParab.length < C.length := by
        rw [hC_len]
        change ¬ (i < R) at hlt'
        omega
      simp only [hlt', ↓reduceIte, hGetD C (i - intParab.length) hiC]
      exact (List.getElem_append_right (Nat.le_of_not_lt hlt')).symm

  have hInjV : Function.Injective (fun i : Fin (R + M) => V i.val) := by
    intro i₁ i₂ hEq
    dsimp only at hEq
    rw [hV_full i₁.val i₁.isLt, hV_full i₂.val i₂.isLt] at hEq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hFull_nodup).mp hEq)

  have hIP_get_left : ∀ (i : ℕ) (hi : i < intParab.length) (hlt : i < intCross.length),
      intParab[i]'hi = intCross[i]'hlt := by
    intro i hi hlt
    dsimp only [intParab, overlayIntParab, intCross] at hi hlt ⊢
    exact List.getElem_append_left hlt

  have hIP_get_right : ∀ (i : ℕ) (hi : i < intParab.length) (hle : intCross.length ≤ i),
      intParab[i]'hi = c_cell ⟨i - intCross.length, by
        have hi' : i < centStart + pairs.length := by
          change i < R at hi
          omega
        change centStart ≤ i at hle
        omega⟩ := by
    intro i hi hle
    dsimp only [intParab, overlayIntParab, intCross] at hi hle ⊢
    rw [List.getElem_append_right hle, List.getElem_ofFn]

  have hIntInConv : ∀ i : ℕ, i < R → intParab.getD i (0, 0) ∈ convC := by
    intro i hi
    have hi' : i < intParab.length := hi
    rw [hGetD intParab i hi']
    by_cases hlt : i < centStart
    · have hlt' : i < intCross.length := hlt
      rw [hIP_get_left i hi' hlt']
      obtain ⟨⟨b, hwb⟩, hwnC⟩ := (hIC_mem (intCross[i]'hlt')).mp (List.getElem_mem hlt')
      exact ((hCone b).2.2.2.2.2.1 _ hwb hwnC).2
    · have hle' : intCross.length ≤ i := Nat.le_of_not_lt hlt
      rw [hIP_get_right i hi' hle']
      exact hIntSubConv₁ _ (List.getElem_mem _) (hCone _).2.2.2.1.1

  have hV_cell : ∀ a : Fin pairs.length,
      V (centStart + a.val) = c_cell a ∧
      ∀ w ∈ W_cell a, V (idxOf w) = w ∧ (idxOf w < centStart ∨ (R ≤ idxOf w ∧ idxOf w < R + M)) := by
    intro a
    refine ⟨?_, ?_⟩
    · have hltR : centStart + a.val < intParab.length := by change centStart + a.val < R; omega
      dsimp only [V, evalIdxVert2D]
      simp only [hltR, ↓reduceIte, hGetD intParab (centStart + a.val) hltR]
      have hle : intCross.length ≤ centStart + a.val := Nat.le_add_right _ _
      rw [hIP_get_right (centStart + a.val) hltR hle]
      congr 1
      apply Fin.ext
      dsimp only [centStart]
      omega
    · intro w hw
      by_cases hwC : w ∈ C
      · have hIdx : idxOf w = R + C.idxOf w := by
          dsimp only [idxOf, overlayIdxOf, C, R, intParab]
          exact if_pos hwC
        have hkC : C.idxOf w < C.length := List.idxOf_lt_length_of_mem hwC
        have hkM : C.idxOf w < M := hC_len ▸ hkC
        rw [hIdx]
        refine ⟨?_, Or.inr ⟨by omega, by omega⟩⟩
        have hnlt : ¬ (R + C.idxOf w < intParab.length) := by change ¬ (R + C.idxOf w < R); omega
        dsimp only [V, evalIdxVert2D]
        simp only [hnlt, ↓reduceIte]
        have hsub : R + C.idxOf w - intParab.length = C.idxOf w := by
          change R + C.idxOf w - R = C.idxOf w
          omega
        rw [hsub, hGetD C (C.idxOf w) hkC]
        exact List.getElem_idxOf hkC
      · have hwIC : w ∈ intCross := (hIC_mem w).mpr ⟨⟨a, hw⟩, hwC⟩
        have hIdx : idxOf w = intCross.idxOf w := by
          dsimp only [idxOf, overlayIdxOf, C, intCross]
          exact if_neg hwC
        have hiIC : intCross.idxOf w < centStart := List.idxOf_lt_length_of_mem hwIC
        have hiR : intCross.idxOf w < intParab.length := by change intCross.idxOf w < R; omega
        rw [hIdx]
        refine ⟨?_, Or.inl hiIC⟩
        dsimp only [V, evalIdxVert2D]
        simp only [hiR, ↓reduceIte, hGetD intParab (intCross.idxOf w) hiR]
        rw [hIP_get_left (intCross.idxOf w) hiR hiIC]
        exact List.getElem_idxOf hiIC

  have hV_bdry : ∀ k : Fin M,
      V (R + k.val) = parabolaPt2D k.val ∧ idxOf (parabolaPt2D k.val) = R + k.val := by
    intro k
    have hkC : k.val < C.length := hC_len.symm ▸ k.isLt
    have hCk : C[k.val]'hkC = parabolaPt2D k.val := hC_get k.val k.isLt
    have hMemC : parabolaPt2D k.val ∈ C := hCk ▸ List.getElem_mem hkC
    refine ⟨?_, ?_⟩
    · have hnlt : ¬ (R + k.val < intParab.length) := by change ¬ (R + k.val < R); omega
      dsimp only [V, evalIdxVert2D]
      simp only [hnlt, ↓reduceIte]
      have hsub : R + k.val - intParab.length = k.val := by change R + k.val - R = k.val; omega
      rw [hsub, hGetD C k.val hkC, hCk]
    · dsimp only [idxOf, overlayIdxOf, C, R, intParab]
      rw [if_pos hMemC, ← hCk, hC_nodup.idxOf_getElem k.val hkC]

  have hCornerWedge : ∀ (W : List (ℝ × ℝ)), 3 ≤ W.length → StrictConvexCCW W →
      (∀ j : Fin W.length, (j.val + 1) % W.length ≠ j.val) ∧
      (∀ r : Fin W.length, ∃! j : Fin W.length, (j.val + 1) % W.length = r.val) ∧
      (∀ r j : Fin W.length, (j.val + 1) % W.length = r.val →
        0 < det2D
          (W[(r.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) - W[r.val]'r.isLt)
          (W[j.val]'j.isLt - W[r.val]'r.isLt)) := by
    intro W hL3 hCCW_W
    have hCyc₁ : ∀ A B D : ℝ × ℝ, det2D (D - B) (A - B) = det2D (B - A) (D - A) := by
      intro A B D; dsimp [det2D]; ring
    have hCyc₂ : ∀ A B D : ℝ × ℝ, det2D (A - D) (B - D) = det2D (B - A) (D - A) := by
      intro A B D; dsimp [det2D]; ring
    refine ⟨?_, ?_, ?_⟩
    · intro j
      by_cases hlt : j.val + 1 < W.length
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have hEqL : j.val + 1 = W.length := by omega
        rw [hEqL, Nat.mod_self]; omega
    · intro r
      let r_prev : Fin W.length :=
        if hr0 : r.val = 0 then ⟨W.length - 1, by omega⟩ else ⟨r.val - 1, by omega⟩
      refine ⟨r_prev, ?_, ?_⟩
      · dsimp only [r_prev]
        split_ifs with hr0
        · dsimp only
          have h1 : W.length - 1 + 1 = W.length := by omega
          rw [h1, Nat.mod_self, hr0]
        · dsimp only
          have h1 : r.val - 1 + 1 = r.val := by omega
          rw [h1, Nat.mod_eq_of_lt r.isLt]
      · intro j hj_eq
        apply Fin.ext
        dsimp only [r_prev]
        by_cases hlt : j.val + 1 < W.length
        · rw [Nat.mod_eq_of_lt hlt] at hj_eq
          have hr_ne : r.val ≠ 0 := by omega
          rw [dif_neg hr_ne]
          dsimp only
          omega
        · have hEqL : j.val + 1 = W.length := by omega
          rw [hEqL, Nat.mod_self] at hj_eq
          have hr0 : r.val = 0 := hj_eq.symm
          rw [dif_pos hr0]
          dsimp only
          omega
    · intro r j hj_eq
      by_cases hr0 : r.val = 0
      · have hj_val : j.val = W.length - 1 := by
          by_cases hlt : j.val + 1 < W.length
          · rw [Nat.mod_eq_of_lt hlt] at hj_eq; omega
          · omega
        have hr1 : (r.val + 1) % W.length = 1 := by
          rw [hr0]; exact Nat.mod_eq_of_lt (by omega)
        have hg1 : W[(r.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) =
            W[1]'(by omega) := hListGetEq W _ _ hr1
        have hg0 : W[r.val]'r.isLt = W[0]'(by omega) := hListGetEq W _ _ hr0
        have hgj : W[j.val]'j.isLt = W[W.length - 1]'(by omega) := hListGetEq W _ _ hj_val
        rw [hg1, hg0, hgj]
        exact hCCW_W 0 1 (W.length - 1) (by omega) (by omega) (by omega)
      · by_cases hrL : r.val + 1 < W.length
        · have hj_val : j.val = r.val - 1 := by
            by_cases hlt : j.val + 1 < W.length
            · rw [Nat.mod_eq_of_lt hlt] at hj_eq; omega
            · have hEqL : j.val + 1 = W.length := by omega
              rw [hEqL, Nat.mod_self] at hj_eq; omega
          have hr1 : (r.val + 1) % W.length = r.val + 1 := Nat.mod_eq_of_lt hrL
          have hg1 : W[(r.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) =
              W[r.val + 1]'hrL := hListGetEq W _ _ hr1
          have hgj : W[j.val]'j.isLt = W[r.val - 1]'(by omega) := hListGetEq W _ _ hj_val
          rw [hg1, hgj, hCyc₁ (W[r.val - 1]'(by omega)) (W[r.val]'r.isLt) (W[r.val + 1]'hrL)]
          exact hCCW_W (r.val - 1) r.val (r.val + 1) (by omega) (by omega) hrL
        · have hr_val : r.val = W.length - 1 := by omega
          have hj_val : j.val = W.length - 2 := by
            by_cases hlt : j.val + 1 < W.length
            · rw [Nat.mod_eq_of_lt hlt] at hj_eq; omega
            · have hEqL : j.val + 1 = W.length := by omega
              rw [hEqL, Nat.mod_self] at hj_eq; omega
          have hr1 : (r.val + 1) % W.length = 0 := by
            have hEqL : r.val + 1 = W.length := by omega
            rw [hEqL, Nat.mod_self]
          have hg1 : W[(r.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) =
              W[0]'(by omega) := hListGetEq W _ _ hr1
          have hgr : W[r.val]'r.isLt = W[W.length - 1]'(by omega) := hListGetEq W _ _ hr_val
          have hgj : W[j.val]'j.isLt = W[W.length - 2]'(by omega) := hListGetEq W _ _ hj_val
          rw [hg1, hgr, hgj, hCyc₂ (W[0]'(by omega)) (W[W.length - 2]'(by omega)) (W[W.length - 1]'(by omega))]
          exact hCCW_W 0 (W.length - 2) (W.length - 1) (by omega) (by omega) (by omega)

  have hIdxInjCell : ∀ (a : Fin pairs.length) (j₁ j₂ : Fin (W_cell a).length),
      idxOf ((W_cell a)[j₁.val]'j₁.isLt) = idxOf ((W_cell a)[j₂.val]'j₂.isLt) → j₁ = j₂ := by
    intro a j₁ j₂ hEq
    have hVEq : V (idxOf ((W_cell a)[j₁.val]'j₁.isLt)) = V (idxOf ((W_cell a)[j₂.val]'j₂.isLt)) :=
      congrArg V hEq
    rw [((hV_cell a).2 _ (List.getElem_mem j₁.isLt)).1,
        ((hV_cell a).2 _ (List.getElem_mem j₂.isLt)).1] at hVEq
    exact Fin.ext ((List.Nodup.getElem_inj_iff (hCone a).2.1).mp hVEq)

  have hMemIdxTris : ∀ t : ℕ × ℕ × ℕ,
      t ∈ idxTris ↔
        ∃ a : Fin pairs.length, ∃ j : Fin (W_cell a).length,
          t = (centStart + a.val,
               idxOf ((W_cell a)[j.val]'j.isLt),
               idxOf ((W_cell a)[(j.val + 1) % (W_cell a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) := by
    intro t
    dsimp only [idxTris, overlayIdxTris, centStart, intCross, idxOf]
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨a, _, ht⟩
      rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
      exact ⟨a, j, rfl⟩
    · rintro ⟨a, j, rfl⟩
      exact ⟨a, List.mem_finRange a, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩

  have hIdxNe : idxTris ≠ [] := by
    let a₀ : Fin pairs.length := ⟨0, hPairsPos⟩
    let j₀ : Fin (W_cell a₀).length := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 3) (hCone a₀).1⟩
    exact List.ne_nil_of_mem ((hMemIdxTris _).mpr ⟨a₀, j₀, rfl⟩)

  have hIdxNodup : idxTris.Nodup := by
    dsimp only [idxTris, overlayIdxTris]
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro a _
      refine List.Nodup.map ?_ (List.nodup_finRange (W_cell a).length)
      intro j₁ j₂ hEq
      have h21 : idxOf ((W_cell a)[j₁.val]'j₁.isLt) = idxOf ((W_cell a)[j₂.val]'j₂.isLt) :=
        (Prod.mk.inj (Prod.mk.inj hEq).2).1
      exact hIdxInjCell a j₁ j₂ h21
    · refine List.Pairwise.imp ?_ (List.nodup_finRange pairs.length)
      intro a₁ a₂ hne t ht₁ ht₂
      rcases List.mem_map.mp ht₁ with ⟨_, _, rfl⟩
      rcases List.mem_map.mp ht₂ with ⟨_, _, hEq⟩
      have hc := (Prod.mk.inj hEq).1
      exact hne (Fin.ext (by omega))

  have hIdxUnpack : ∀ t ∈ idxTris,
      ∃ a : Fin pairs.length, ∃ j : Fin (W_cell a).length,
        t = (centStart + a.val,
             idxOf ((W_cell a)[j.val]'j.isLt),
             idxOf ((W_cell a)[(j.val + 1) % (W_cell a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) ∧
        evalIdxTri2D intParab C t =
          (c_cell a,
           (W_cell a)[j.val]'j.isLt,
           (W_cell a)[(j.val + 1) % (W_cell a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
    intro t ht
    obtain ⟨a, j, rfl⟩ := (hMemIdxTris t).mp ht
    refine ⟨a, j, rfl, ?_⟩
    dsimp only [evalIdxTri2D]
    change (V (centStart + a.val),
            V (idxOf ((W_cell a)[j.val]'j.isLt)),
            V (idxOf ((W_cell a)[(j.val + 1) % (W_cell a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))))) = _
    rw [(hV_cell a).1,
        ((hV_cell a).2 _ (List.getElem_mem j.isLt)).1,
        ((hV_cell a).2 _ (List.getElem_mem (Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))).1]

  have hTriBounds : ∀ t ∈ idxTris,
      centStart ≤ t.1 ∧ t.1 < R ∧
      (t.2.1 < centStart ∨ (R ≤ t.2.1 ∧ t.2.1 < R + M)) ∧
      (t.2.2 < centStart ∨ (R ≤ t.2.2 ∧ t.2.2 < R + M)) ∧
      t.2.1 ≠ t.2.2 := by
    intro t ht
    obtain ⟨a, j, rfl⟩ := (hMemIdxTris t).mp ht
    let j_next : Fin (W_cell a).length :=
      ⟨(j.val + 1) % (W_cell a).length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
    refine ⟨by omega, by omega,
      ((hV_cell a).2 _ (List.getElem_mem j.isLt)).2,
      ((hV_cell a).2 _ (List.getElem_mem j_next.isLt)).2, ?_⟩
    intro hEq
    have hj_eq : j = j_next := hIdxInjCell a j j_next hEq
    have hval_eq : (j.val + 1) % (W_cell a).length = j.val := (congrArg Fin.val hj_eq).symm
    exact (hCornerWedge (W_cell a) (hCone a).1 (hCone a).2.2.1).1 j hval_eq

  have hCrossInc : ∀ w : ℕ, w < centStart → ∃ c x : ℕ, (c, w, x) ∈ idxTris := by
    intro w hw
    have hwIC : intCross[w]'hw ∈ intCross := List.getElem_mem hw
    obtain ⟨⟨a, hwa⟩, hwnC⟩ := (hIC_mem (intCross[w]'hw)).mp hwIC
    have hw_idx : idxOf (intCross[w]'hw) = w := by
      dsimp only [idxOf, overlayIdxOf, C, intCross]
      rw [if_neg hwnC]
      exact hIC_nodup.idxOf_getElem w hw
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hwa
    refine ⟨centStart + a.val,
            idxOf ((W_cell a)[(j + 1) % (W_cell a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj))),
            ?_⟩
    have ht := (hMemIdxTris _).mpr ⟨a, ⟨j, hj⟩, rfl⟩
    dsimp only at ht
    rwa [hj_eq, hw_idx] at ht

  have hLocalWedge : ∀ c v_idx : ℕ,
      ((∃ x : ℕ, (c, v_idx, x) ∈ idxTris) ∨ (∃ y : ℕ, (c, y, v_idx) ∈ idxTris)) →
      (∃! x : ℕ, (c, v_idx, x) ∈ idxTris) ∧
      (∃! y : ℕ, (c, y, v_idx) ∈ idxTris) ∧
      ∀ x y : ℕ, (c, v_idx, x) ∈ idxTris → (c, y, v_idx) ∈ idxTris →
        0 < det2D (V x - V v_idx) (V y - V v_idx) := by
    intro c v_idx hInc
    have hPin : ∃ a : Fin pairs.length, ∃ r : Fin (W_cell a).length,
        c = centStart + a.val ∧ v_idx = idxOf ((W_cell a)[r.val]'r.isLt) := by
      rcases hInc with ⟨x₀, hx₀⟩ | ⟨y₀, hy₀⟩
      · obtain ⟨a, j, hEq⟩ := (hMemIdxTris _).mp hx₀
        exact ⟨a, j, (Prod.mk.inj hEq).1, (Prod.mk.inj (Prod.mk.inj hEq).2).1⟩
      · obtain ⟨a, j, hEq⟩ := (hMemIdxTris _).mp hy₀
        let r : Fin (W_cell a).length :=
          ⟨(j.val + 1) % (W_cell a).length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
        exact ⟨a, r, (Prod.mk.inj hEq).1, (Prod.mk.inj (Prod.mk.inj hEq).2).2⟩
    obtain ⟨a, r, hc_eq, hv_eq⟩ := hPin
    obtain ⟨_, hPredEx, hWedgeDet⟩ := hCornerWedge (W_cell a) (hCone a).1 (hCone a).2.2.1
    obtain ⟨j_prev, hj_prev_mod, hj_prev_uniq⟩ := hPredEx r
    let r_next : Fin (W_cell a).length :=
      ⟨(r.val + 1) % (W_cell a).length, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩
    let x_star : ℕ := idxOf ((W_cell a)[r_next.val]'r_next.isLt)
    let y_star : ℕ := idxOf ((W_cell a)[j_prev.val]'j_prev.isLt)
    have hx_mem : (c, v_idx, x_star) ∈ idxTris := by
      rw [hc_eq, hv_eq]
      exact (hMemIdxTris _).mpr ⟨a, r, rfl⟩
    have hx_uniq : ∀ x' : ℕ, (c, v_idx, x') ∈ idxTris → x' = x_star := by
      intro x' hx'
      obtain ⟨a', j', hEq'⟩ := (hMemIdxTris _).mp hx'
      have hc' : centStart + a.val = centStart + a'.val := hc_eq.symm.trans (Prod.mk.inj hEq').1
      have ha' : a = a' := Fin.ext (by omega)
      subst a'
      have hv' : idxOf ((W_cell a)[r.val]'r.isLt) = idxOf ((W_cell a)[j'.val]'j'.isLt) :=
        hv_eq.symm.trans (Prod.mk.inj (Prod.mk.inj hEq').2).1
      have hj' : r = j' := hIdxInjCell a r j' hv'
      subst j'
      exact (Prod.mk.inj (Prod.mk.inj hEq').2).2
    have hy_mem : (c, y_star, v_idx) ∈ idxTris := by
      have ht := (hMemIdxTris _).mpr ⟨a, j_prev, rfl⟩
      have hgp : (W_cell a)[(j_prev.val + 1) % (W_cell a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j_prev.isLt)) =
          (W_cell a)[r.val]'r.isLt := hListGetEq (W_cell a) _ _ hj_prev_mod
      rw [hgp, ← hc_eq, ← hv_eq] at ht
      exact ht
    have hy_uniq : ∀ y' : ℕ, (c, y', v_idx) ∈ idxTris → y' = y_star := by
      intro y' hy'
      obtain ⟨a', j', hEq'⟩ := (hMemIdxTris _).mp hy'
      have hc' : centStart + a.val = centStart + a'.val := hc_eq.symm.trans (Prod.mk.inj hEq').1
      have ha' : a = a' := Fin.ext (by omega)
      subst a'
      let j'_next : Fin (W_cell a).length :=
        ⟨(j'.val + 1) % (W_cell a).length, Nat.mod_lt _ (Nat.zero_lt_of_lt j'.isLt)⟩
      have hv' : idxOf ((W_cell a)[r.val]'r.isLt) = idxOf ((W_cell a)[j'_next.val]'j'_next.isLt) :=
        hv_eq.symm.trans (Prod.mk.inj (Prod.mk.inj hEq').2).2
      have hj'_next_eq : j'_next = r := hIdxInjCell a j'_next r hv'.symm
      have hj'_mod : (j'.val + 1) % (W_cell a).length = r.val := congrArg Fin.val hj'_next_eq
      have hj' : j_prev = j' := (hj_prev_uniq j' hj'_mod).symm
      subst j'
      exact (Prod.mk.inj (Prod.mk.inj hEq').2).1
    refine ⟨⟨x_star, hx_mem, hx_uniq⟩, ⟨y_star, hy_mem, hy_uniq⟩, ?_⟩
    intro x y hx hy
    rw [hx_uniq x hx, hy_uniq y hy, hv_eq]
    dsimp only [x_star, y_star, r_next]
    rw [((hV_cell a).2 _ (List.getElem_mem (Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))).1,
        ((hV_cell a).2 _ (List.getElem_mem r.isLt)).1,
        ((hV_cell a).2 _ (List.getElem_mem j_prev.isLt)).1]
    exact hWedgeDet r j_prev hj_prev_mod

  exact ⟨hCentLt, hR_eq, hIdxNe, hIdxNodup, hIntInConv, hV_cell, hV_bdry,
    hInjV, hTriBounds, hIdxUnpack, hCrossInc, hLocalWedge⟩


theorem active_cell_pair_intersection_and_conforming (M : ℕ)
    (uTris₁ uTris₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (hCCW : StrictConvexCCW (parabolaPoly M))
    (hTri₁ : IsParabolaChordTri M uTris₁)
    (hTri₂ : IsParabolaChordTri M uTris₂)
    (hGeom : ParabolaTriGeomSpec M uTris₁ uTris₂)
    (i₁ i₁' : Fin uTris₁.length) (i₂ i₂' : Fin uTris₂.length)
    (hNe : (i₁, i₂) ≠ (i₁', i₂'))
    (W_a W_b : List (ℝ × ℝ)) (c_a c_b : ℝ × ℝ)
    (hCone_a : ParabolaCellConeData M (uTris₁[i₁.val]'i₁.isLt) (uTris₂[i₂.val]'i₂.isLt) W_a c_a)
    (hCone_b : ParabolaCellConeData M (uTris₁[i₁'.val]'i₁'.isLt) (uTris₂[i₂'.val]'i₂'.isLt) W_b c_b)
    (j_a : Fin W_a.length) (j_b : Fin W_b.length) :
    let τ_a := (c_a, W_a[j_a.val]'j_a.isLt,
      W_a[(j_a.val + 1) % W_a.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j_a.isLt)))
    let τ_b := (c_b, W_b[j_b.val]'j_b.isLt,
      W_b[(j_b.val + 1) % W_b.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j_b.isLt)))
    Disjoint (triInt2D τ_a) (triInt2D τ_b) ∧
    triHull2D τ_a ∩ triHull2D τ_b =
      convexHull ℝ (({τ_a.1, τ_a.2.1, τ_a.2.2} : Set (ℝ × ℝ)) ∩ {τ_b.1, τ_b.2.1, τ_b.2.2}) :=
by
  classical
  let _ := hCCW
  dsimp only
  let τ_a := (c_a, W_a[j_a.val]'j_a.isLt,
    W_a[(j_a.val + 1) % W_a.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j_a.isLt)))
  let τ_b := (c_b, W_b[j_b.val]'j_b.isLt,
    W_b[(j_b.val + 1) % W_b.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j_b.isLt)))

  
  have hSub2 : ∀ {w₀ w₁ : ℝ × ℝ} {S : Set (ℝ × ℝ)},
      S ⊆ {w₀, w₁} → S = ∅ ∨ S = {w₀} ∨ S = {w₁} ∨ S = {w₀, w₁} := by
    intro w₀ w₁ S hS
    by_cases h0 : w₀ ∈ S <;> by_cases h1 : w₁ ∈ S
    · right; right; right
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun hx => by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hS hx,
             fun hx => by rcases hx with rfl | rfl <;> assumption⟩
    · right; left
      ext x; simp only [Set.mem_singleton_iff]
      refine ⟨fun hx => ?_, fun hx => hx.symm ▸ h0⟩
      have hx' := hS hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
      rcases hx' with rfl | rfl
      · rfl
      · exact absurd hx h1
    · right; right; left
      ext x; simp only [Set.mem_singleton_iff]
      refine ⟨fun hx => ?_, fun hx => hx.symm ▸ h1⟩
      have hx' := hS hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
      rcases hx' with rfl | rfl
      · exact absurd hx h0
      · rfl
    · left
      ext x; simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have hx' := hS hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
      rcases hx' with rfl | rfl <;> contradiction

  have hHull2Pt : ∀ {w₀ w₁ : ℝ × ℝ} {A B : Set (ℝ × ℝ)},
      A ⊆ {w₀, w₁} → B ⊆ {w₀, w₁} →
      convexHull ℝ A ∩ convexHull ℝ B ⊆ convexHull ℝ (A ∩ B) := by
    intro w₀ w₁ A B hA hB
    rcases hSub2 hA with rfl | rfl | rfl | rfl
    · simp [convexHull_empty]
    · rcases hSub2 hB with rfl | rfl | rfl | rfl
      · simp [convexHull_empty]
      · rw [convexHull_singleton]; exact subset_convexHull ℝ _
      · rw [convexHull_singleton, convexHull_singleton]; exact subset_convexHull ℝ _
      · rw [Set.inter_eq_left.mpr hA]; exact Set.inter_subset_left
    · rcases hSub2 hB with rfl | rfl | rfl | rfl
      · simp [convexHull_empty]
      · rw [convexHull_singleton, convexHull_singleton]; exact subset_convexHull ℝ _
      · rw [convexHull_singleton]; exact subset_convexHull ℝ _
      · rw [Set.inter_eq_left.mpr hA]; exact Set.inter_subset_left
    · rw [Set.inter_eq_right.mpr hB]; exact Set.inter_subset_right

  have hEnd : ∀ a b c d : ℝ × ℝ,
      a ∈ segment ℝ c d → c ∈ segment ℝ a b → d ∈ segment ℝ a b → a = c ∨ a = d := by
    intro a b c d ⟨u, v, hu, hv, huv, hcd⟩ ⟨u₁, v₁, hu₁, hv₁, huv₁, hc⟩
      ⟨u₂, v₂, hu₂, hv₂, huv₂, hd⟩
    by_cases hab : a = b
    · subst hab
      left
      have hc' : (u₁ + v₁) • a = c := by rw [add_smul]; exact hc
      rw [huv₁, one_smul] at hc'
      exact hc'
    · have hu' : u = 1 - v := by linarith
      have hu₁' : u₁ = 1 - v₁ := by linarith
      have hu₂' : u₂ = 1 - v₂ := by linarith
      have hcoef : (u * v₁ + v * v₂) • (b - a) = 0 := by
        ext
        · have h1 := congrArg Prod.fst hcd
          have hc1 := congrArg Prod.fst hc
          have hd1 := congrArg Prod.fst hd
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sub, Prod.fst_zero] at h1 hc1 hd1 ⊢
          rw [← hc1, ← hd1, hu', hu₁', hu₂'] at h1
          rw [hu']
          linear_combination h1
        · have h2 := congrArg Prod.snd hcd
          have hc2 := congrArg Prod.snd hc
          have hd2 := congrArg Prod.snd hd
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_sub, Prod.snd_zero] at h2 hc2 hd2 ⊢
          rw [← hc2, ← hd2, hu', hu₁', hu₂'] at h2
          rw [hu']
          linear_combination h2
      have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
      have hmul0 : u * v₁ + v * v₂ = 0 := (smul_eq_zero.mp hcoef).resolve_right hba
      by_cases hu0 : u = 0
      · right
        have hv1 : v = 1 := by linarith
        rw [hu0, hv1, zero_smul, one_smul, zero_add] at hcd
        exact hcd.symm
      · left
        have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
        have hv₁0 : v₁ = 0 := by nlinarith [mul_nonneg hv hv₂]
        have hu₁1 : u₁ = 1 := by linarith
        rw [hu₁1, hv₁0, one_smul, zero_smul, add_zero] at hc
        exact hc

  have hSegEndEq : ∀ {a b c d : ℝ × ℝ},
      segment ℝ a b = segment ℝ c d → ({a, b} : Set (ℝ × ℝ)) = {c, d} := by
    intro a b c d hEq
    have ha_cd : a ∈ segment ℝ c d := hEq ▸ left_mem_segment ℝ a b
    have hb_cd : b ∈ segment ℝ c d := hEq ▸ right_mem_segment ℝ a b
    have hc_ab : c ∈ segment ℝ a b := hEq.symm ▸ left_mem_segment ℝ c d
    have hd_ab : d ∈ segment ℝ a b := hEq.symm ▸ right_mem_segment ℝ c d
    have ha : a = c ∨ a = d := hEnd a b c d ha_cd hc_ab hd_ab
    have hb : b = c ∨ b = d :=
      hEnd b a c d hb_cd (segment_symm ℝ a b ▸ hc_ab) (segment_symm ℝ a b ▸ hd_ab)
    have hc : c = a ∨ c = b := hEnd c d a b hc_ab ha_cd hb_cd
    have hd : d = a ∨ d = b :=
      hEnd d c a b hd_ab (segment_symm ℝ c d ▸ ha_cd) (segment_symm ℝ c d ▸ hb_cd)
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl) <;> assumption
    · rintro (rfl | rfl) <;> assumption

  
  have hFanIso : ∀ (W : List (ℝ × ℝ)) (c_P : ℝ × ℝ),
      (∀ j : Fin W.length,
        0 < det2D (W[j.val]'j.isLt - c_P)
          (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) - c_P)) →
      (∀ i j : Fin W.length,
        let τ_i := (c_P, W[i.val]'i.isLt,
          W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
        let τ_j := (c_P, W[j.val]'j.isLt,
          W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))
        triHull2D τ_i ∩ triHull2D τ_j =
          convexHull ℝ (({τ_i.1, τ_i.2.1, τ_i.2.2} : Set (ℝ × ℝ)) ∩
            {τ_j.1, τ_j.2.1, τ_j.2.2})) →
      (∀ (i : Fin W.length) (w : ℝ × ℝ),
        let τ_i := (c_P, W[i.val]'i.isLt,
          W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
        w ∈ W → w ∈ triHull2D τ_i → w = τ_i.2.1 ∨ w = τ_i.2.2) ∧
      (∀ i j : Fin W.length,
        let τ_i := (c_P, W[i.val]'i.isLt,
          W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
        let w₀ := W[j.val]'j.isLt
        let w₁ := W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
        triHull2D τ_i ∩ segment ℝ w₀ w₁ ⊆
          convexHull ℝ (({τ_i.2.1, τ_i.2.2} : Set (ℝ × ℝ)) ∩ {w₀, w₁})) := by
    intro W c_P hSpokePos hSpokeInter
    have hc_not_W : c_P ∉ W := by
      intro hc
      obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp hc
      have hpos := hSpokePos ⟨k, hk⟩
      dsimp only at hpos
      rw [hk_eq] at hpos
      simp [det2D] at hpos
    have hc_not_seg : ∀ j : Fin W.length,
        c_P ∉ segment ℝ (W[j.val]'j.isLt)
          (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
      intro j ⟨u, v, _, _, huv, hseg⟩
      have hu' : u = 1 - v := by linarith
      have hpos := hSpokePos j
      have hzero : det2D (W[j.val]'j.isLt - c_P)
          (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) - c_P) = 0 := by
        rw [← hseg, hu']
        dsimp [det2D]
        ring
      linarith
    refine ⟨?_, ?_⟩
    · intro i w τ_i hw hw_hull
      by_contra hnot
      rw [not_or] at hnot
      obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp hw
      let kFin : Fin W.length := ⟨k, hk⟩
      let w_next := W[(k + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk))
      have hw_ne_c : w ≠ c_P := fun h => hc_not_W (h ▸ hw)
      have hw_k : w ∈ triHull2D (c_P, W[kFin.val]'kFin.isLt, w_next) := by
        dsimp only [triHull2D, kFin]
        rw [hk_eq]
        exact subset_convexHull ℝ _ (by simp)
      have hw_inter : w ∈ triHull2D τ_i ∩ triHull2D (c_P, W[kFin.val]'kFin.isLt, w_next) :=
        ⟨hw_hull, hw_k⟩
      rw [hSpokeInter i kFin] at hw_inter
      dsimp only [τ_i, kFin] at hw_inter hnot
      have hSub_cw : ({c_P, W[i.val]'i.isLt,
          W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))} : Set (ℝ × ℝ)) ∩
          {c_P, W[k]'hk, w_next} ⊆ {c_P, w_next} := by
        intro z ⟨hz1, hz2⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 hz2 ⊢
        rcases hz2 with rfl | hzw | rfl
        · exact Or.inl rfl
        · exfalso
          rw [hk_eq] at hzw
          subst hzw
          rcases hz1 with rfl | h1 | h2
          · exact hw_ne_c rfl
          · exact hnot.1 h1
          · exact hnot.2 h2
        · exact Or.inr rfl
      have hw_seg : w ∈ segment ℝ c_P w_next := by
        rw [← convexHull_pair]
        exact convexHull_mono hSub_cw hw_inter
      rcases hw_seg with ⟨u, v, _, _, huv, hseg⟩
      have hu' : u = 1 - v := by linarith
      have hpos := hSpokePos kFin
      dsimp only [kFin] at hpos
      rw [hk_eq] at hpos
      have hzero : det2D (w - c_P) (w_next - c_P) = 0 := by
        dsimp only [w_next]
        rw [← hseg, hu']
        dsimp [det2D]
        ring
      linarith
    · intro i j τ_i w₀ w₁ x ⟨hx_hull, hx_seg⟩
      let τ_j := (c_P, w₀, w₁)
      have hx_hull_j : x ∈ triHull2D τ_j := by
        dsimp only [triHull2D, τ_j]
        have hSub : ({w₀, w₁} : Set (ℝ × ℝ)) ⊆ {c_P, w₀, w₁} := by
          intro z hz; exact Set.mem_insert_of_mem c_P hz
        rw [← convexHull_pair] at hx_seg
        exact convexHull_mono hSub hx_seg
      have hx_inter : x ∈ triHull2D τ_i ∩ triHull2D τ_j := ⟨hx_hull, hx_hull_j⟩
      rw [hSpokeInter i j] at hx_inter
      let K : Set (ℝ × ℝ) := ({τ_i.2.1, τ_i.2.2} : Set (ℝ × ℝ)) ∩ {w₀, w₁}
      have hSetEq : ({τ_i.1, τ_i.2.1, τ_i.2.2} : Set (ℝ × ℝ)) ∩ {τ_j.1, τ_j.2.1, τ_j.2.2} =
          insert c_P K :=
        (Set.insert_inter_distrib c_P {τ_i.2.1, τ_i.2.2} {w₀, w₁}).symm
      rw [hSetEq] at hx_inter
      dsimp only [K] at hx_inter
      rcases hSub2 (Set.inter_subset_right :
          (({τ_i.2.1, τ_i.2.2} : Set (ℝ × ℝ)) ∩ {w₀, w₁}) ⊆ {w₀, w₁}) with
        hK0 | hKw0 | hKw1 | hKboth
      · exfalso
        have hIns0 : insert c_P (∅ : Set (ℝ × ℝ)) = {c_P} := by ext y; simp
        rw [hK0, hIns0, convexHull_singleton, Set.mem_singleton_iff] at hx_inter
        exact hc_not_seg j (hx_inter ▸ hx_seg)
      · rw [hKw0] at hx_inter ⊢
        rw [convexHull_pair] at hx_inter
        rcases hx_inter with ⟨u, v, _, _, huv, hcw⟩
        rcases hx_seg with ⟨α, β, _, _, hαβ, hww⟩
        have hv' : v = 1 - u := by linarith
        have hα' : α = 1 - β := by linarith
        have hpos : 0 < det2D (w₀ - c_P) (w₁ - c_P) := hSpokePos j
        have hdet1 : det2D (w₁ - w₀) (x - w₀) = 0 := by
          rw [← hww, hα']
          dsimp [det2D]
          ring
        have hdet2 : det2D (w₁ - w₀) (x - w₀) = u * det2D (w₀ - c_P) (w₁ - c_P) := by
          rw [← hcw, hv']
          dsimp [det2D]
          ring
        have hu0 : u = 0 := by nlinarith
        have hv1 : v = 1 := by linarith
        rw [hu0, hv1, zero_smul, one_smul, zero_add] at hcw
        rw [← hcw, convexHull_singleton]
        exact Set.mem_singleton w₀
      · rw [hKw1] at hx_inter ⊢
        rw [convexHull_pair] at hx_inter
        rcases hx_inter with ⟨u, v, _, _, huv, hcw⟩
        rcases hx_seg with ⟨α, β, _, _, hαβ, hww⟩
        have hv' : v = 1 - u := by linarith
        have hβ' : β = 1 - α := by linarith
        have hpos : 0 < det2D (w₀ - c_P) (w₁ - c_P) := hSpokePos j
        have hdet1 : det2D (w₁ - w₀) (x - w₁) = 0 := by
          rw [← hww, hβ']
          dsimp [det2D]
          ring
        have hdet2 : det2D (w₁ - w₀) (x - w₁) = u * det2D (w₀ - c_P) (w₁ - c_P) := by
          rw [← hcw, hv']
          dsimp [det2D]
          ring
        have hu0 : u = 0 := by nlinarith
        have hv1 : v = 1 := by linarith
        rw [hu0, hv1, zero_smul, one_smul, zero_add] at hcw
        rw [← hcw, convexHull_singleton]
        exact Set.mem_singleton w₁
      · rw [hKboth, convexHull_pair]
        exact hx_seg

  
  have h3eq : ∀ {a b c x y z : ℝ × ℝ},
      a ≠ b → b ≠ c → c ≠ a →
      a ∈ ({x, y, z} : Set (ℝ × ℝ)) →
      b ∈ ({x, y, z} : Set (ℝ × ℝ)) →
      c ∈ ({x, y, z} : Set (ℝ × ℝ)) →
      ({a, b, c} : Set (ℝ × ℝ)) = {x, y, z} := by
    intro a b c x y z hab hbc hca ha hb hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;>
      first | contradiction | rfl | (ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)

  have hMatchEdge : ∀ {a b x y z : ℝ × ℝ},
      a ≠ b → a ∈ ({x, y, z} : Set (ℝ × ℝ)) → b ∈ ({x, y, z} : Set (ℝ × ℝ)) →
      ∃ e' ∈ [(x, y), (y, z), (z, x)], e' = (a, b) ∨ e' = (b, a) := by
    intro a b x y z hab ha hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | contradiction | simp

  have hTriDichot : ∀ (uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      IsParabolaChordTri M uTris →
      ∀ (i i' : Fin uTris.length), i ≠ i' →
        let U := uTris[i.val]'i.isLt
        let U' := uTris[i'.val]'i'.isLt
        Disjoint (triInt2D U) (triHull2D U') ∧
        ((triHull2D U ∩ triHull2D U' = ∅) ∨
         (∃ q : ℝ × ℝ,
           q ∈ ({U.1, U.2.1, U.2.2} : Set (ℝ × ℝ)) ∧
           q ∈ ({U'.1, U'.2.1, U'.2.2} : Set (ℝ × ℝ)) ∧
           triHull2D U ∩ triHull2D U' = {q}) ∨
         (∃ e ∈ [(U.1, U.2.1), (U.2.1, U.2.2), (U.2.2, U.1)],
          ∃ e' ∈ [(U'.1, U'.2.1), (U'.2.1, U'.2.2), (U'.2.2, U'.1)],
           e.1 ≠ e.2 ∧
           e.1 ∈ parabolaPoly M ∧ e.2 ∈ parabolaPoly M ∧
           e.1 ∈ ({U.1, U.2.1, U.2.2} : Set (ℝ × ℝ)) ∧
           e.1 ∈ ({U'.1, U'.2.1, U'.2.2} : Set (ℝ × ℝ)) ∧
           e.2 ∈ ({U.1, U.2.1, U.2.2} : Set (ℝ × ℝ)) ∧
           e.2 ∈ ({U'.1, U'.2.1, U'.2.2} : Set (ℝ × ℝ)) ∧
           (e' = e ∨ e' = (e.2, e.1)) ∧
           triHull2D U ∩ triHull2D U' = segment ℝ e.1 e.2)) := by
    intro uTris hTri i i' hii'
    dsimp only
    let U := uTris[i.val]'i.isLt
    let U' := uTris[i'.val]'i'.isLt
    let V_U : Set (ℝ × ℝ) := {U.1, U.2.1, U.2.2}
    let V_U' : Set (ℝ × ℝ) := {U'.1, U'.2.1, U'.2.2}
    let S : Set (ℝ × ℝ) := V_U ∩ V_U'
    have hVNe : V_U ≠ V_U' := hTri.2.2.2.1 i i' hii'
    obtain ⟨hU1_C, hU21_C, hU22_C, hU_det⟩ := hTri.2.2.2.2.2.1 U (List.getElem_mem i.isLt)
    have hHullEq : triHull2D U ∩ triHull2D U' = convexHull ℝ S :=
      hTri.2.2.2.2.2.2.2.1 U (List.getElem_mem i.isLt) U' (List.getElem_mem i'.isLt)
    have h12 : U.1 ≠ U.2.1 := fun h => by rw [h] at hU_det; simp [det2D] at hU_det
    have h23 : U.2.1 ≠ U.2.2 := fun h => by
      have hz : det2D (U.2.1 - U.1) (U.2.2 - U.1) = 0 := by rw [h]; dsimp [det2D]; ring
      linarith
    have h31 : U.2.2 ≠ U.1 := fun h => by rw [h] at hU_det; simp [det2D] at hU_det
    have hNotAll : ¬ (U.1 ∈ S ∧ U.2.1 ∈ S ∧ U.2.2 ∈ S) := by
      rintro ⟨hs1, hs2, hs3⟩
      exact hVNe (h3eq h12 h23 h31 hs1.2 hs2.2 hs3.2)
    have hDichot : (triHull2D U ∩ triHull2D U' = ∅) ∨
        (∃ q : ℝ × ℝ, q ∈ V_U ∧ q ∈ V_U' ∧ triHull2D U ∩ triHull2D U' = {q}) ∨
        (∃ e ∈ [(U.1, U.2.1), (U.2.1, U.2.2), (U.2.2, U.1)],
         ∃ e' ∈ [(U'.1, U'.2.1), (U'.2.1, U'.2.2), (U'.2.2, U'.1)],
          e.1 ≠ e.2 ∧ e.1 ∈ parabolaPoly M ∧ e.2 ∈ parabolaPoly M ∧
          e.1 ∈ V_U ∧ e.1 ∈ V_U' ∧ e.2 ∈ V_U ∧ e.2 ∈ V_U' ∧
          (e' = e ∨ e' = (e.2, e.1)) ∧ triHull2D U ∩ triHull2D U' = segment ℝ e.1 e.2) := by
      by_cases hs1 : U.1 ∈ S <;> by_cases hs2 : U.2.1 ∈ S <;> by_cases hs3 : U.2.2 ∈ S
      · exact absurd ⟨hs1, hs2, hs3⟩ hNotAll
      · right; right
        have hS : S = {U.1, U.2.1} := by
          ext x; constructor
          · intro hx
            have hxU : x = U.1 ∨ x = U.2.1 ∨ x = U.2.2 := by
              simpa only [V_U, Set.mem_insert_iff, Set.mem_singleton_iff] using hx.1
            rcases hxU with rfl | rfl | rfl
            · exact Set.mem_insert _ _
            · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
            · exact absurd hx hs3
          · intro hx
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
            rcases hx with rfl | rfl <;> assumption
        obtain ⟨e', he'mem, he'eq⟩ := hMatchEdge h12 hs1.2 hs2.2
        refine ⟨(U.1, U.2.1), List.mem_cons_self, e', he'mem, h12, hU1_C, hU21_C,
          hs1.1, hs1.2, hs2.1, hs2.2, he'eq, ?_⟩
        rw [hHullEq, hS, convexHull_pair]
      · right; right
        have hS : S = {U.2.2, U.1} := by
          ext x; constructor
          · intro hx
            have hxU : x = U.1 ∨ x = U.2.1 ∨ x = U.2.2 := by
              simpa only [V_U, Set.mem_insert_iff, Set.mem_singleton_iff] using hx.1
            rcases hxU with rfl | rfl | rfl
            · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
            · exact absurd hx hs2
            · exact Set.mem_insert _ _
          · intro hx
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
            rcases hx with rfl | rfl <;> assumption
        obtain ⟨e', he'mem, he'eq⟩ := hMatchEdge h31 hs3.2 hs1.2
        refine ⟨(U.2.2, U.1), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
          e', he'mem, h31, hU22_C, hU1_C, hs3.1, hs3.2, hs1.1, hs1.2, he'eq, ?_⟩
        rw [hHullEq, hS, convexHull_pair]
      · right; left
        have hS : S = {U.1} := by
          ext x; simp only [Set.mem_singleton_iff]; constructor
          · intro hx
            have hxU : x = U.1 ∨ x = U.2.1 ∨ x = U.2.2 := by
              simpa only [V_U, Set.mem_insert_iff, Set.mem_singleton_iff] using hx.1
            rcases hxU with rfl | rfl | rfl
            · rfl
            · exact absurd hx hs2
            · exact absurd hx hs3
          · rintro rfl; exact hs1
        exact ⟨U.1, hs1.1, hs1.2, by rw [hHullEq, hS, convexHull_singleton]⟩
      · right; right
        have hS : S = {U.2.1, U.2.2} := by
          ext x; constructor
          · intro hx
            have hxU : x = U.1 ∨ x = U.2.1 ∨ x = U.2.2 := by
              simpa only [V_U, Set.mem_insert_iff, Set.mem_singleton_iff] using hx.1
            rcases hxU with rfl | rfl | rfl
            · exact absurd hx hs1
            · exact Set.mem_insert _ _
            · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
          · intro hx
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
            rcases hx with rfl | rfl <;> assumption
        obtain ⟨e', he'mem, he'eq⟩ := hMatchEdge h23 hs2.2 hs3.2
        refine ⟨(U.2.1, U.2.2), List.mem_cons_of_mem _ List.mem_cons_self,
          e', he'mem, h23, hU21_C, hU22_C, hs2.1, hs2.2, hs3.1, hs3.2, he'eq, ?_⟩
        rw [hHullEq, hS, convexHull_pair]
      · right; left
        have hS : S = {U.2.1} := by
          ext x; simp only [Set.mem_singleton_iff]; constructor
          · intro hx
            have hxU : x = U.1 ∨ x = U.2.1 ∨ x = U.2.2 := by
              simpa only [V_U, Set.mem_insert_iff, Set.mem_singleton_iff] using hx.1
            rcases hxU with rfl | rfl | rfl
            · exact absurd hx hs1
            · rfl
            · exact absurd hx hs3
          · rintro rfl; exact hs2
        exact ⟨U.2.1, hs2.1, hs2.2, by rw [hHullEq, hS, convexHull_singleton]⟩
      · right; left
        have hS : S = {U.2.2} := by
          ext x; simp only [Set.mem_singleton_iff]; constructor
          · intro hx
            have hxU : x = U.1 ∨ x = U.2.1 ∨ x = U.2.2 := by
              simpa only [V_U, Set.mem_insert_iff, Set.mem_singleton_iff] using hx.1
            rcases hxU with rfl | rfl | rfl
            · exact absurd hx hs1
            · exact absurd hx hs2
            · rfl
          · rintro rfl; exact hs3
        exact ⟨U.2.2, hs3.1, hs3.2, by rw [hHullEq, hS, convexHull_singleton]⟩
      · left
        have hS : S = ∅ := by
          ext x; simp only [Set.mem_empty_iff_false, iff_false]
          intro hx
          have hxU : x = U.1 ∨ x = U.2.1 ∨ x = U.2.2 := by
            simpa only [V_U, Set.mem_insert_iff, Set.mem_singleton_iff] using hx.1
          rcases hxU with rfl | rfl | rfl <;> contradiction
        rw [hHullEq, hS, convexHull_empty]
    refine ⟨?_, hDichot⟩
    rw [Set.disjoint_left]
    intro x hx_int hx_hull'
    have hx_both : x ∈ triHull2D U ∩ triHull2D U' := ⟨hx_int.1, hx_hull'⟩
    have hx_not_edge : x ∉ triEdges2D U := hx_int.2
    rcases hDichot with hEmpty | ⟨q, hqU, _, hSingle⟩ | ⟨e, he_mem, _, _, _, _, _, _, _, _, _, _, hSeg⟩
    · rw [hEmpty] at hx_both; exact hx_both
    · rw [hSingle, Set.mem_singleton_iff] at hx_both
      subst hx_both
      simp only [V_U, Set.mem_insert_iff, Set.mem_singleton_iff] at hqU
      rcases hqU with rfl | rfl | rfl
      · exact hx_not_edge (Or.inl (Or.inl (left_mem_segment ℝ _ _)))
      · exact hx_not_edge (Or.inl (Or.inr (left_mem_segment ℝ _ _)))
      · exact hx_not_edge (Or.inr (left_mem_segment ℝ _ _))
    · rw [hSeg] at hx_both
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_mem
      rcases he_mem with rfl | rfl | rfl
      · exact hx_not_edge (Or.inl (Or.inl hx_both))
      · exact hx_not_edge (Or.inl (Or.inr hx_both))
      · exact hx_not_edge (Or.inr hx_both)

  
  have hParabSq : ∀ {p : ℝ × ℝ}, p ∈ parabolaPoly M → p.2 = p.1 ^ 2 := by
    intro p hp
    rcases (List.mem_ofFn' _ p).mp hp with ⟨m, rfl⟩
    rfl

  have hColChordEq : ∀ {a₁ b₁ a₂ b₂ x : ℝ × ℝ},
      a₁ ∈ parabolaPoly M → b₁ ∈ parabolaPoly M → a₁ ≠ b₁ →
      a₂ ∈ parabolaPoly M → b₂ ∈ parabolaPoly M → a₂ ≠ b₂ →
      det2D (b₁ - a₁) (b₂ - a₂) = 0 →
      x ∈ segment ℝ a₁ b₁ ∩ segment ℝ a₂ b₂ →
      segment ℝ a₁ b₁ = segment ℝ a₂ b₂ := by
    intro a₁ b₁ a₂ b₂ x ha₁ hb₁ hne₁ ha₂ hb₂ hne₂ hdet0 ⟨hx1, hx2⟩
    have hsq_a₁ := hParabSq ha₁
    have hsq_b₁ := hParabSq hb₁
    have hsq_a₂ := hParabSq ha₂
    have hsq_b₂ := hParabSq hb₂
    have hfst₁ : b₁.1 - a₁.1 ≠ 0 := by
      intro h0
      have hfst_eq : a₁.1 = b₁.1 := by linarith
      exact hne₁ (Prod.ext hfst_eq (by rw [hsq_a₁, hsq_b₁, hfst_eq]))
    have hVand : ∀ {p : ℝ × ℝ}, p.2 = p.1 ^ 2 → det2D (b₁ - a₁) (p - a₁) = 0 →
        p = a₁ ∨ p = b₁ := by
      intro p hp hdp
      have hfac : (b₁.1 - a₁.1) * ((p.1 - a₁.1) * (p.1 - b₁.1)) = 0 := by
        calc (b₁.1 - a₁.1) * ((p.1 - a₁.1) * (p.1 - b₁.1))
            = (b₁.1 - a₁.1) * (p.1 ^ 2 - a₁.1 ^ 2) - (b₁.1 ^ 2 - a₁.1 ^ 2) * (p.1 - a₁.1) := by ring
          _ = det2D (b₁ - a₁) (p - a₁) := by
              dsimp [det2D]; rw [hsq_a₁, hsq_b₁, hp]
          _ = 0 := hdp
      have hprod0 := (mul_eq_zero.mp hfac).resolve_left hfst₁
      rcases mul_eq_zero.mp hprod0 with hp_a | hp_b
      · left
        have h1 : p.1 = a₁.1 := by linarith
        exact Prod.ext h1 (by rw [hp, hsq_a₁, h1])
      · right
        have h1 : p.1 = b₁.1 := by linarith
        exact Prod.ext h1 (by rw [hp, hsq_b₁, h1])
    rcases hx1 with ⟨u₁, v₁, _, _, huv₁, hx_eq₁⟩
    rcases hx2 with ⟨u₂, v₂, _, _, huv₂, hx_eq₂⟩
    have hu₁' : u₁ = 1 - v₁ := by linarith
    have hu₂' : u₂ = 1 - v₂ := by linarith
    have hda₂ : det2D (b₁ - a₁) (a₂ - a₁) = 0 := by
      have hxa : x = (1 - v₁) • a₁ + v₁ • b₁ := by rw [← hu₁']; exact hx_eq₁.symm
      have hxb : (1 - v₂) • a₂ + v₂ • b₂ = x := by rw [← hu₂']; exact hx_eq₂
      have hrel : det2D (b₁ - a₁) (a₂ - a₁) = -v₂ * det2D (b₁ - a₁) (b₂ - a₂) +
          det2D (b₁ - a₁) (((1 - v₂) • a₂ + v₂ • b₂) - ((1 - v₁) • a₁ + v₁ • b₁)) := by
        dsimp [det2D]; ring
      rw [hxb, hxa, sub_self, hdet0] at hrel
      dsimp [det2D] at hrel ⊢
      linarith
    have hdb₂ : det2D (b₁ - a₁) (b₂ - a₁) = 0 := by
      have hrel : det2D (b₁ - a₁) (b₂ - a₁) =
          det2D (b₁ - a₁) (a₂ - a₁) + det2D (b₁ - a₁) (b₂ - a₂) := by
        dsimp [det2D]; ring
      rw [hrel, hda₂, hdet0, add_zero]
    rcases hVand hsq_a₂ hda₂ with rfl | rfl <;> rcases hVand hsq_b₂ hdb₂ with rfl | rfl
    · exact absurd rfl hne₂
    · rfl
    · exact (segment_symm ℝ _ _).symm
    · exact absurd rfl hne₂

  have hChordMult : ∀ {a₁ b₁ a₂ b₂ p q : ℝ × ℝ},
      a₁ ∈ parabolaPoly M → b₁ ∈ parabolaPoly M → a₁ ≠ b₁ →
      a₂ ∈ parabolaPoly M → b₂ ∈ parabolaPoly M → a₂ ≠ b₂ →
      p ≠ q →
      p ∈ segment ℝ a₁ b₁ ∩ segment ℝ a₂ b₂ →
      q ∈ segment ℝ a₁ b₁ ∩ segment ℝ a₂ b₂ →
      segment ℝ a₁ b₁ = segment ℝ a₂ b₂ := by
    intro a₁ b₁ a₂ b₂ p q ha₁ hb₁ hne₁ ha₂ hb₂ hne₂ hpq ⟨hp1, hp2⟩ ⟨hq1, hq2⟩
    rcases hp1 with ⟨u₁, v₁, _, _, huv₁, hp_eq1⟩
    rcases hq1 with ⟨u₁', v₁', _, _, huv₁', hq_eq1⟩
    rcases hp2 with ⟨u₂, v₂, _, _, huv₂, hp_eq2⟩
    rcases hq2 with ⟨u₂', v₂', _, _, huv₂', hq_eq2⟩
    have hu₁_eq : u₁ = 1 - v₁ := by linarith
    have hu₁'_eq : u₁' = 1 - v₁' := by linarith
    have hu₂_eq : u₂ = 1 - v₂ := by linarith
    have hu₂'_eq : u₂' = 1 - v₂' := by linarith
    have hqp1 : q - p = (v₁' - v₁) • (b₁ - a₁) := by
      rw [← hp_eq1, ← hq_eq1, hu₁_eq, hu₁'_eq]
      ext <;> dsimp <;> ring
    have hqp2 : q - p = (v₂' - v₂) • (b₂ - a₂) := by
      rw [← hp_eq2, ← hq_eq2, hu₂_eq, hu₂'_eq]
      ext <;> dsimp <;> ring
    have hqp_ne : q - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq)
    have hv₁_ne : v₁' - v₁ ≠ 0 := fun h => hqp_ne (by rw [hqp1, h, zero_smul])
    have hv₂_ne : v₂' - v₂ ≠ 0 := fun h => hqp_ne (by rw [hqp2, h, zero_smul])
    have hdet0 : det2D (b₁ - a₁) (b₂ - a₂) = 0 := by
      have hexp : det2D ((v₁' - v₁) • (b₁ - a₁)) ((v₂' - v₂) • (b₂ - a₂)) =
          ((v₁' - v₁) * (v₂' - v₂)) * det2D (b₁ - a₁) (b₂ - a₂) := by
        dsimp [det2D]; ring
      have hzero : det2D ((v₁' - v₁) • (b₁ - a₁)) ((v₂' - v₂) • (b₂ - a₂)) = 0 := by
        rw [← hqp1, ← hqp2]; dsimp [det2D]; ring
      rw [hzero] at hexp
      exact (mul_eq_zero.mp hexp.symm).resolve_left (mul_ne_zero hv₁_ne hv₂_ne)
    exact hColChordEq ha₁ hb₁ hne₁ ha₂ hb₂ hne₂ hdet0
      ⟨⟨u₁, v₁, by linarith, by linarith, huv₁, hp_eq1⟩,
       ⟨u₂, v₂, by linarith, by linarith, huv₂, hp_eq2⟩⟩

  have hChordSing : ∀ {a₁ b₁ a₂ b₂ z : ℝ × ℝ},
      a₁ ∈ parabolaPoly M → b₁ ∈ parabolaPoly M → a₁ ≠ b₁ →
      a₂ ∈ parabolaPoly M → b₂ ∈ parabolaPoly M → a₂ ≠ b₂ →
      z ∈ segment ℝ a₁ b₁ ∩ segment ℝ a₂ b₂ →
      (∀ w ∈ segment ℝ a₁ b₁ ∩ segment ℝ a₂ b₂, w = z) →
      (z = a₁ ∨ z = b₁) ∨ (z = a₂ ∨ z = b₂) ∨
      (det2D (b₁ - a₁) (b₂ - a₂) ≠ 0 ∧ z ∈ openSegment ℝ a₁ b₁ ∩ openSegment ℝ a₂ b₂) := by
    intro a₁ b₁ a₂ b₂ z ha₁ hb₁ hne₁ ha₂ hb₂ hne₂ hz hUniq
    by_cases hz1 : z = a₁ ∨ z = b₁
    · exact Or.inl hz1
    · by_cases hz2 : z = a₂ ∨ z = b₂
      · exact Or.inr (Or.inl hz2)
      · right; right
        rw [not_or] at hz1 hz2
        have hz_open1 : z ∈ openSegment ℝ a₁ b₁ := by
          have hm := hz.1
          rw [← insert_endpoints_openSegment ℝ a₁ b₁] at hm
          rcases hm with rfl | rfl | hm'
          · exact absurd rfl hz1.1
          · exact absurd rfl hz1.2
          · exact hm'
        have hz_open2 : z ∈ openSegment ℝ a₂ b₂ := by
          have hm := hz.2
          rw [← insert_endpoints_openSegment ℝ a₂ b₂] at hm
          rcases hm with rfl | rfl | hm'
          · exact absurd rfl hz2.1
          · exact absurd rfl hz2.2
          · exact hm'
        refine ⟨?_, hz_open1, hz_open2⟩
        intro hdet0
        have hEq := hColChordEq ha₁ hb₁ hne₁ ha₂ hb₂ hne₂ hdet0 hz
        have ha_mem : a₁ ∈ segment ℝ a₁ b₁ ∩ segment ℝ a₂ b₂ :=
          ⟨left_mem_segment ℝ a₁ b₁, hEq ▸ left_mem_segment ℝ a₁ b₁⟩
        exact hz1.1 (hUniq a₁ ha_mem).symm

  have hChordTriSing : ∀ {a b z : ℝ × ℝ} {U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)},
      a ∈ parabolaPoly M → b ∈ parabolaPoly M → a ≠ b →
      U.1 ∈ parabolaPoly M → U.2.1 ∈ parabolaPoly M → U.2.2 ∈ parabolaPoly M →
      0 < det2D (U.2.1 - U.1) (U.2.2 - U.1) →
      IsOpen (triInt2D U) →
      z ∈ segment ℝ a b ∩ triHull2D U →
      (∀ w ∈ segment ℝ a b ∩ triHull2D U, w = z) →
      (z = a ∨ z = b) ∨ z ∈ ({U.1, U.2.1, U.2.2} : Set (ℝ × ℝ)) ∨
      ∃ e₂ ∈ [(U.1, U.2.1), (U.2.1, U.2.2), (U.2.2, U.1)],
        det2D (b - a) (e₂.2 - e₂.1) ≠ 0 ∧ z ∈ openSegment ℝ a b ∩ openSegment ℝ e₂.1 e₂.2 := by
    intro a b z U ha hb hab hU1 hU21 hU22 hUdet hOpen hz hUniq
    by_cases hzab : z = a ∨ z = b
    · exact Or.inl hzab
    · rw [not_or] at hzab
      have hz_open : z ∈ openSegment ℝ a b := by
        have hm := hz.1
        rw [← insert_endpoints_openSegment ℝ a b] at hm
        rcases hm with rfl | rfl | hm'
        · exact absurd rfl hzab.1
        · exact absurd rfl hzab.2
        · exact hm'
      have hz_not_int : z ∉ triInt2D U := by
        intro hz_int
        rcases (openSegment_eq_image ℝ a b ▸ hz_open) with ⟨θ, ⟨hθ0, hθ1⟩, hθ_eq⟩
        let f : ℝ → ℝ × ℝ := fun t => (1 - t) • a + t • b
        have hfθ : f θ = z := hθ_eq
        have hCont_f : Continuous f :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        have hOpenPre : IsOpen (f ⁻¹' triInt2D U) := hOpen.preimage hCont_f
        have hθ_mem : θ ∈ f ⁻¹' triInt2D U := by
          change f θ ∈ triInt2D U
          rwa [hfθ]
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hOpenPre θ hθ_mem
        let δ : ℝ := min ((1 - θ) / 2) (ε / 2)
        have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
        have hδ_le1 : δ ≤ (1 - θ) / 2 := min_le_left _ _
        have hδ_le2 : δ ≤ ε / 2 := min_le_right _ _
        let t' : ℝ := θ + δ
        have ht'_ball : t' ∈ Metric.ball θ ε := by
          rw [Metric.mem_ball, Real.dist_eq]
          have hsub : t' - θ = δ := by dsimp [t']; ring
          rw [hsub, abs_of_pos hδ_pos]
          linarith
        have hft'_int : f t' ∈ triInt2D U := hBall ht'_ball
        have hft'_seg : f t' ∈ segment ℝ a b := by
          rw [segment_eq_image]
          exact ⟨t', ⟨by dsimp [t']; linarith, by dsimp [t']; linarith⟩, rfl⟩
        have hft'_eq_z : f t' = z := hUniq (f t') ⟨hft'_seg, hft'_int.1⟩
        have hdiff : δ • (b - a) = 0 := by
          have h1 : f t' - f θ = δ • (b - a) := by
            dsimp [f, t']
            ext <;> dsimp <;> ring
          rw [← h1, hft'_eq_z, hfθ, sub_self]
        exact absurd ((smul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr (Ne.symm hab)))
          (ne_of_gt hδ_pos)
      have hz_edges : z ∈ triEdges2D U := by
        by_contra hne_edge
        exact hz_not_int ⟨hz.2, hne_edge⟩
      have hU12 : U.1 ≠ U.2.1 := fun h => by rw [h] at hUdet; simp [det2D] at hUdet
      have hU23 : U.2.1 ≠ U.2.2 := fun h => by
        have hz0 : det2D (U.2.1 - U.1) (U.2.2 - U.1) = 0 := by rw [h]; dsimp [det2D]; ring
        linarith
      have hU31 : U.2.2 ≠ U.1 := fun h => by rw [h] at hUdet; simp [det2D] at hUdet
      have hEdgeEx : ∃ e₂ ∈ [(U.1, U.2.1), (U.2.1, U.2.2), (U.2.2, U.1)],
          e₂.1 ∈ parabolaPoly M ∧ e₂.2 ∈ parabolaPoly M ∧ e₂.1 ≠ e₂.2 ∧
          e₂.1 ∈ ({U.1, U.2.1, U.2.2} : Set (ℝ × ℝ)) ∧
          e₂.2 ∈ ({U.1, U.2.1, U.2.2} : Set (ℝ × ℝ)) ∧
          z ∈ segment ℝ e₂.1 e₂.2 := by
        rcases hz_edges with (hz12 | hz23) | hz31
        · exact ⟨(U.1, U.2.1), List.mem_cons_self, hU1, hU21, hU12,
            by simp, by simp, hz12⟩
        · exact ⟨(U.2.1, U.2.2), List.mem_cons_of_mem _ List.mem_cons_self, hU21, hU22, hU23,
            by simp, by simp, hz23⟩
        · exact ⟨(U.2.2, U.1), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
            hU22, hU1, hU31, by simp, by simp, hz31⟩
      obtain ⟨e₂, he₂_mem, he₂1_C, he₂2_C, he₂_ne, he₂1_U, he₂2_U, hz_e₂⟩ := hEdgeEx
      by_cases hze₂ : z = e₂.1 ∨ z = e₂.2
      · right; left
        rcases hze₂ with rfl | rfl <;> assumption
      · right; right
        rw [not_or] at hze₂
        have hz_open2 : z ∈ openSegment ℝ e₂.1 e₂.2 := by
          rw [← insert_endpoints_openSegment ℝ e₂.1 e₂.2] at hz_e₂
          rcases hz_e₂ with rfl | rfl | hm'
          · exact absurd rfl hze₂.1
          · exact absurd rfl hze₂.2
          · exact hm'
        refine ⟨e₂, he₂_mem, ?_, hz_open, hz_open2⟩
        intro hdet0
        have hEqSeg := hColChordEq ha hb hab he₂1_C he₂2_C he₂_ne hdet0 ⟨hz.1, hz_e₂⟩
        have hSubU : segment ℝ e₂.1 e₂.2 ⊆ triHull2D U :=
          (convex_convexHull ℝ _).segment_subset
            (subset_convexHull ℝ _ he₂1_U) (subset_convexHull ℝ _ he₂2_U)
        have ha_mem : a ∈ segment ℝ a b ∩ triHull2D U :=
          ⟨left_mem_segment ℝ a b, hSubU (hEqSeg ▸ left_mem_segment ℝ a b)⟩
        exact hzab.1 (hUniq a ha_mem).symm

  
  let U₁ := uTris₁[i₁.val]'i₁.isLt
  let U₂ := uTris₂[i₂.val]'i₂.isLt
  let U₁' := uTris₁[i₁'.val]'i₁'.isLt
  let U₂' := uTris₂[i₂'.val]'i₂'.isLt
  let P_a : Set (ℝ × ℝ) := triHull2D U₁ ∩ triHull2D U₂
  let P_b : Set (ℝ × ℝ) := triHull2D U₁' ∩ triHull2D U₂'

  obtain ⟨hU₁_1, hU₁_21, hU₁_22, hDet_U₁⟩ := hTri₁.2.2.2.2.2.1 U₁ (List.getElem_mem i₁.isLt)
  obtain ⟨hU₂_1, hU₂_21, hU₂_22, hDet_U₂⟩ := hTri₂.2.2.2.2.2.1 U₂ (List.getElem_mem i₂.isLt)
  obtain ⟨_, _, _, hDet_U₁'⟩ := hTri₁.2.2.2.2.2.1 U₁' (List.getElem_mem i₁'.isLt)
  obtain ⟨_, _, _, hDet_U₂'⟩ := hTri₂.2.2.2.2.2.1 U₂' (List.getElem_mem i₂'.isLt)

  have hOpen_U₁ : IsOpen (triInt2D U₁) := (hGeom.1 U₁ hDet_U₁).1
  have hOpen_U₂ : IsOpen (triInt2D U₂) := (hGeom.1 U₂ hDet_U₂).1

  obtain ⟨_, _, _, hc_a_int, hW_a_iff, _, _, hEdgeUniq_a, hSpokeDet_a, _, _, hSpokeInter_a⟩ :=
    hCone_a
  obtain ⟨_, _, _, hc_b_int, hW_b_iff, _, _, hEdgeUniq_b, hSpokeDet_b, _, _, hSpokeInter_b⟩ :=
    hCone_b

  have hPos_a : ∀ j : Fin W_a.length,
      0 < det2D (W_a[j.val]'j.isLt - c_a)
        (W_a[(j.val + 1) % W_a.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) - c_a) :=
    fun j => hSpokeDet_a _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
  have hPos_b : ∀ j : Fin W_b.length,
      0 < det2D (W_b[j.val]'j.isLt - c_b)
        (W_b[(j.val + 1) % W_b.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) - c_b) :=
    fun j => hSpokeDet_b _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)

  obtain ⟨hVertIso_a, hEdgeIso_a⟩ := hFanIso W_a c_a hPos_a hSpokeInter_a
  obtain ⟨hVertIso_b, hEdgeIso_b⟩ := hFanIso W_b c_b hPos_b hSpokeInter_b

  have hw_a0_Pa : τ_a.2.1 ∈ P_a := (hW_a_iff _).mp (List.getElem_mem j_a.isLt) |>.1
  have hw_a1_Pa : τ_a.2.2 ∈ P_a :=
    (hW_a_iff _).mp (List.getElem_mem (Nat.mod_lt _ (Nat.zero_lt_of_lt j_a.isLt))) |>.1
  have hc_a_Pa : c_a ∈ P_a := ⟨hc_a_int.1.1, hc_a_int.2.1⟩
  have hHull_a_sub : triHull2D τ_a ⊆ P_a := by
    refine convexHull_min ?_ ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _))
    rintro x (rfl | rfl | rfl)
    · exact hc_a_Pa
    · exact hw_a0_Pa
    · exact hw_a1_Pa

  have hw_b0_Pb : τ_b.2.1 ∈ P_b := (hW_b_iff _).mp (List.getElem_mem j_b.isLt) |>.1
  have hw_b1_Pb : τ_b.2.2 ∈ P_b :=
    (hW_b_iff _).mp (List.getElem_mem (Nat.mod_lt _ (Nat.zero_lt_of_lt j_b.isLt))) |>.1
  have hc_b_Pb : c_b ∈ P_b := ⟨hc_b_int.1.1, hc_b_int.2.1⟩
  have hHull_b_sub : triHull2D τ_b ⊆ P_b := by
    refine convexHull_min ?_ ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _))
    rintro x (rfl | rfl | rfl)
    · exact hc_b_Pb
    · exact hw_b0_Pb
    · exact hw_b1_Pb

  have hInt_a_U₁ : triInt2D τ_a ⊆ triInt2D U₁ :=
    (hGeom.1 U₁ hDet_U₁).2.2 c_a hc_a_int.1 τ_a.2.1 hw_a0_Pa.1 τ_a.2.2 hw_a1_Pa.1 (hPos_a j_a)
  have hInt_a_U₂ : triInt2D τ_a ⊆ triInt2D U₂ :=
    (hGeom.1 U₂ hDet_U₂).2.2 c_a hc_a_int.2 τ_a.2.1 hw_a0_Pa.2 τ_a.2.2 hw_a1_Pa.2 (hPos_a j_a)
  have hInt_b_Pb : triInt2D τ_b ⊆ P_b := fun _ hx => hHull_b_sub hx.1

  have hDisjInt : Disjoint (triInt2D τ_a) (triInt2D τ_b) := by
    by_cases hi₁ : i₁ = i₁'
    · have hi₂ : i₂ ≠ i₂' := fun h => hNe (Prod.ext hi₁ h)
      exact (hTriDichot uTris₂ hTri₂ i₂ i₂' hi₂).1.mono hInt_a_U₂
        (fun _ hx => (hInt_b_Pb hx).2)
    · exact (hTriDichot uTris₁ hTri₁ i₁ i₁' hi₁).1.mono hInt_a_U₁
        (fun _ hx => (hInt_b_Pb hx).1)

  refine ⟨hDisjInt, Set.Subset.antisymm ?_
    (Set.subset_inter (convexHull_mono Set.inter_subset_left)
      (convexHull_mono Set.inter_subset_right))⟩

  have hFlipCross : ∀ {e₁ e₁' e₂ e₂' : (ℝ × ℝ) × (ℝ × ℝ)} {z : ℝ × ℝ},
      (e₁' = e₁ ∨ e₁' = (e₁.2, e₁.1)) →
      (e₂' = e₂ ∨ e₂' = (e₂.2, e₂.1)) →
      det2D (e₁.2 - e₁.1) (e₂.2 - e₂.1) ≠ 0 →
      z ∈ openSegment ℝ e₁.1 e₁.2 ∩ openSegment ℝ e₂.1 e₂.2 →
      det2D (e₁'.2 - e₁'.1) (e₂'.2 - e₂'.1) ≠ 0 ∧
      z ∈ openSegment ℝ e₁'.1 e₁'.2 ∩ openSegment ℝ e₂'.1 e₂'.2 := by
    intro e₁ e₁' e₂ e₂' z he₁' he₂' hdet ⟨hz1, hz2⟩
    rcases he₁' with h1 | h1 <;> rcases he₂' with h2 | h2
    · rw [h1, h2]
      exact ⟨hdet, hz1, hz2⟩
    · rw [h1, h2]; dsimp only
      refine ⟨fun h0 => hdet ?_, hz1, openSegment_symm ℝ e₂.1 e₂.2 ▸ hz2⟩
      have hneg : det2D (e₁.2 - e₁.1) (e₂.1 - e₂.2) = -det2D (e₁.2 - e₁.1) (e₂.2 - e₂.1) := by
        dsimp [det2D]; ring
      linarith
    · rw [h1, h2]; dsimp only
      refine ⟨fun h0 => hdet ?_, openSegment_symm ℝ e₁.1 e₁.2 ▸ hz1, hz2⟩
      have hneg : det2D (e₁.1 - e₁.2) (e₂.2 - e₂.1) = -det2D (e₁.2 - e₁.1) (e₂.2 - e₂.1) := by
        dsimp [det2D]; ring
      linarith
    · rw [h1, h2]; dsimp only
      refine ⟨fun h0 => hdet ?_,
        openSegment_symm ℝ e₁.1 e₁.2 ▸ hz1, openSegment_symm ℝ e₂.1 e₂.2 ▸ hz2⟩
      have hpos : det2D (e₁.1 - e₁.2) (e₂.1 - e₂.2) = det2D (e₁.2 - e₁.1) (e₂.2 - e₂.1) := by
        dsimp [det2D]; ring
      linarith

  have hFlipSeg : ∀ {e e' : (ℝ × ℝ) × (ℝ × ℝ)},
      (e' = e ∨ e' = (e.2, e.1)) → segment ℝ e'.1 e'.2 = segment ℝ e.1 e.2 := by
    intro e e' h
    rcases h with h1 | h1
    · rw [h1]
    · rw [h1]
      exact segment_symm ℝ e.2 e.1

  by_cases hNonempty : (P_a ∩ P_b).Nonempty
  · obtain ⟨z, hz⟩ := hNonempty
    by_cases hMult : ∃ p q : ℝ × ℝ, p ≠ q ∧ p ∈ P_a ∩ P_b ∧ q ∈ P_a ∩ P_b
    · 
      obtain ⟨p, q, hpq, hp, hq⟩ := hMult
      have hNoEmptySing : ∀ {X : Set (ℝ × ℝ)}, p ∈ X → q ∈ X →
          X ≠ ∅ ∧ ∀ q₀ : ℝ × ℝ, X ≠ {q₀} := by
        intro X hpX hqX
        refine ⟨fun h => by rw [h] at hpX; exact hpX, fun q₀ h => ?_⟩
        rw [h] at hpX hqX
        exact hpq (hpX.trans hqX.symm)
      have hEdgesEx : ∃ e_a ∈ [(U₁.1, U₁.2.1), (U₁.2.1, U₁.2.2), (U₁.2.2, U₁.1)] ++
            [(U₂.1, U₂.2.1), (U₂.2.1, U₂.2.2), (U₂.2.2, U₂.1)],
          ∃ e_b ∈ [(U₁'.1, U₁'.2.1), (U₁'.2.1, U₁'.2.2), (U₁'.2.2, U₁'.1)] ++
            [(U₂'.1, U₂'.2.1), (U₂'.2.1, U₂'.2.2), (U₂'.2.2, U₂'.1)],
          P_a ∩ segment ℝ e_a.1 e_a.2 = P_a ∩ P_b ∧
          P_b ∩ segment ℝ e_b.1 e_b.2 = P_a ∩ P_b := by
        by_cases hi₁ : i₁ = i₁' <;> by_cases hi₂ : i₂ = i₂'
        · exact absurd (Prod.ext hi₁ hi₂) hNe
        · subst hi₁
          have hU₁_eq : U₁' = U₁ := rfl
          obtain ⟨hNe2_0, hNe2_1⟩ := hNoEmptySing (X := triHull2D U₂ ∩ triHull2D U₂')
            ⟨hp.1.2, hp.2.2⟩ ⟨hq.1.2, hq.2.2⟩
          rcases (hTriDichot uTris₂ hTri₂ i₂ i₂' hi₂).2 with h0 | ⟨q₀, _, _, h1⟩ |
            ⟨e₂, he₂, e₂', he₂', _, _, _, _, _, _, _, he₂_flip, hSeg2⟩
          · exact absurd h0 hNe2_0
          · exact absurd h1 (hNe2_1 q₀)
          · have hSeg2' : segment ℝ e₂'.1 e₂'.2 = segment ℝ e₂.1 e₂.2 := hFlipSeg he₂_flip
            refine ⟨e₂, List.mem_append_right _ he₂, e₂', List.mem_append_right _ he₂', ?_, ?_⟩
            · rw [← hSeg2]; ext y; simp only [P_a, P_b, hU₁_eq, Set.mem_inter_iff]; tauto
            · rw [hSeg2', ← hSeg2]; ext y; simp only [P_a, P_b, hU₁_eq, Set.mem_inter_iff]; tauto
        · subst hi₂
          have hU₂_eq : U₂' = U₂ := rfl
          obtain ⟨hNe1_0, hNe1_1⟩ := hNoEmptySing (X := triHull2D U₁ ∩ triHull2D U₁')
            ⟨hp.1.1, hp.2.1⟩ ⟨hq.1.1, hq.2.1⟩
          rcases (hTriDichot uTris₁ hTri₁ i₁ i₁' hi₁).2 with h0 | ⟨q₀, _, _, h1⟩ |
            ⟨e₁, he₁, e₁', he₁', _, _, _, _, _, _, _, he₁_flip, hSeg1⟩
          · exact absurd h0 hNe1_0
          · exact absurd h1 (hNe1_1 q₀)
          · have hSeg1' : segment ℝ e₁'.1 e₁'.2 = segment ℝ e₁.1 e₁.2 := hFlipSeg he₁_flip
            refine ⟨e₁, List.mem_append_left _ he₁, e₁', List.mem_append_left _ he₁', ?_, ?_⟩
            · rw [← hSeg1]; ext y; simp only [P_a, P_b, hU₂_eq, Set.mem_inter_iff]; tauto
            · rw [hSeg1', ← hSeg1]; ext y; simp only [P_a, P_b, hU₂_eq, Set.mem_inter_iff]; tauto
        · obtain ⟨hNe1_0, hNe1_1⟩ := hNoEmptySing (X := triHull2D U₁ ∩ triHull2D U₁')
            ⟨hp.1.1, hp.2.1⟩ ⟨hq.1.1, hq.2.1⟩
          obtain ⟨hNe2_0, hNe2_1⟩ := hNoEmptySing (X := triHull2D U₂ ∩ triHull2D U₂')
            ⟨hp.1.2, hp.2.2⟩ ⟨hq.1.2, hq.2.2⟩
          rcases (hTriDichot uTris₁ hTri₁ i₁ i₁' hi₁).2 with h0 | ⟨q₀, _, _, h1⟩ |
            ⟨e₁, he₁, e₁', he₁', he₁_ne, he₁1_C, he₁2_C, _, _, _, _, he₁_flip, hSeg1⟩
          · exact absurd h0 hNe1_0
          · exact absurd h1 (hNe1_1 q₀)
          · rcases (hTriDichot uTris₂ hTri₂ i₂ i₂' hi₂).2 with h0' | ⟨q₀, _, _, h1'⟩ |
              ⟨e₂, _, _, _, he₂_ne, he₂1_C, he₂2_C, _, _, _, _, _, hSeg2⟩
            · exact absurd h0' hNe2_0
            · exact absurd h1' (hNe2_1 q₀)
            · have hp_seg1 : p ∈ segment ℝ e₁.1 e₁.2 := hSeg1 ▸ ⟨hp.1.1, hp.2.1⟩
              have hq_seg1 : q ∈ segment ℝ e₁.1 e₁.2 := hSeg1 ▸ ⟨hq.1.1, hq.2.1⟩
              have hp_seg2 : p ∈ segment ℝ e₂.1 e₂.2 := hSeg2 ▸ ⟨hp.1.2, hp.2.2⟩
              have hq_seg2 : q ∈ segment ℝ e₂.1 e₂.2 := hSeg2 ▸ ⟨hq.1.2, hq.2.2⟩
              have hSegEq : segment ℝ e₁.1 e₁.2 = segment ℝ e₂.1 e₂.2 :=
                hChordMult he₁1_C he₁2_C he₁_ne he₂1_C he₂2_C he₂_ne hpq
                  ⟨hp_seg1, hp_seg2⟩ ⟨hq_seg1, hq_seg2⟩
              have hSeg1' : segment ℝ e₁'.1 e₁'.2 = segment ℝ e₁.1 e₁.2 := hFlipSeg he₁_flip
              have hSeg2_eq : triHull2D U₂ ∩ triHull2D U₂' = segment ℝ e₁.1 e₁.2 :=
                hSeg2.trans hSegEq.symm
              refine ⟨e₁, List.mem_append_left _ he₁, e₁', List.mem_append_left _ he₁', ?_, ?_⟩
              · ext y
                have hy1 : y ∈ segment ℝ e₁.1 e₁.2 ↔ y ∈ triHull2D U₁ ∧ y ∈ triHull2D U₁' := by
                  rw [← hSeg1]; rfl
                have hy2 : y ∈ segment ℝ e₁.1 e₁.2 ↔ y ∈ triHull2D U₂ ∧ y ∈ triHull2D U₂' := by
                  rw [← hSeg2_eq]; rfl
                simp only [P_a, P_b, Set.mem_inter_iff, hy1]
                tauto
              · rw [hSeg1']
                ext y
                have hy1 : y ∈ segment ℝ e₁.1 e₁.2 ↔ y ∈ triHull2D U₁ ∧ y ∈ triHull2D U₁' := by
                  rw [← hSeg1]; rfl
                have hy2 : y ∈ segment ℝ e₁.1 e₁.2 ↔ y ∈ triHull2D U₂ ∧ y ∈ triHull2D U₂' := by
                  rw [← hSeg2_eq]; rfl
                simp only [P_a, P_b, Set.mem_inter_iff, hy1]
                tauto
      obtain ⟨e_a, he_a, e_b, he_b, hEq_ea, hEq_eb⟩ := hEdgesEx
      obtain ⟨r_a, ⟨hSeg_ra, _⟩, _⟩ :=
        hEdgeUniq_a e_a he_a ⟨p, q, hpq, hEq_ea.symm ▸ hp, hEq_ea.symm ▸ hq⟩
      obtain ⟨r_b, ⟨hSeg_rb, _⟩, _⟩ :=
        hEdgeUniq_b e_b he_b ⟨p, q, hpq, hEq_eb.symm ▸ hp, hEq_eb.symm ▸ hq⟩
      let w₀ := W_a[r_a.val]'r_a.isLt
      let w₁ := W_a[(r_a.val + 1) % W_a.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r_a.isLt))
      let w₀' := W_b[r_b.val]'r_b.isLt
      let w₁' := W_b[(r_b.val + 1) % W_b.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r_b.isLt))
      have hPaPb_a : P_a ∩ P_b = segment ℝ w₀ w₁ := hEq_ea.symm.trans hSeg_ra
      have hPaPb_b : P_a ∩ P_b = segment ℝ w₀' w₁' := hEq_eb.symm.trans hSeg_rb
      have hPairEq : ({w₀, w₁} : Set (ℝ × ℝ)) = {w₀', w₁'} :=
        hSegEndEq (hPaPb_a.symm.trans hPaPb_b)
      intro x ⟨hx_a, hx_b⟩
      have hx_PaPb : x ∈ P_a ∩ P_b := ⟨hHull_a_sub hx_a, hHull_b_sub hx_b⟩
      have hx_A : x ∈ convexHull ℝ (({τ_a.2.1, τ_a.2.2} : Set (ℝ × ℝ)) ∩ {w₀, w₁}) :=
        hEdgeIso_a j_a r_a ⟨hx_a, hPaPb_a ▸ hx_PaPb⟩
      have hx_B' : x ∈ convexHull ℝ (({τ_b.2.1, τ_b.2.2} : Set (ℝ × ℝ)) ∩ {w₀', w₁'}) :=
        hEdgeIso_b j_b r_b ⟨hx_b, hPaPb_b ▸ hx_PaPb⟩
      rw [← hPairEq] at hx_B'
      have hx_AB := hHull2Pt Set.inter_subset_right Set.inter_subset_right ⟨hx_A, hx_B'⟩
      refine convexHull_mono ?_ hx_AB
      intro v ⟨hvA, hvB⟩
      exact ⟨Set.mem_insert_of_mem _ hvA.1, Set.mem_insert_of_mem _ hvB.1⟩
    · 
      have hSing : ∀ w ∈ P_a ∩ P_b, w = z := by
        intro w hw
        by_contra hwz
        exact hMult ⟨w, z, hwz, hw, hz⟩
      have hz_W : z ∈ W_a ∧ z ∈ W_b := by
        by_cases hi₁ : i₁ = i₁' <;> by_cases hi₂ : i₂ = i₂'
        · exact absurd (Prod.ext hi₁ hi₂) hNe
        · subst hi₁
          rcases (hTriDichot uTris₂ hTri₂ i₂ i₂' hi₂).2 with h0 | ⟨q₀, hq₀_U2, hq₀_U2', hSing2⟩ |
            ⟨e₂, he₂, e₂', he₂', he₂_ne, he₂1_C, he₂2_C, he₂1_U2, he₂1_U2', he₂2_U2, he₂2_U2',
              he₂_flip, hSeg2⟩
          · exfalso
            have hz2 : z ∈ triHull2D U₂ ∩ triHull2D U₂' := ⟨hz.1.2, hz.2.2⟩
            rw [h0] at hz2; exact hz2
          · have hzq : z = q₀ := by
              have hz2 : z ∈ triHull2D U₂ ∩ triHull2D U₂' := ⟨hz.1.2, hz.2.2⟩
              rwa [hSing2, Set.mem_singleton_iff] at hz2
            subst hzq
            exact ⟨(hW_a_iff z).mpr ⟨hz.1, Or.inr (Or.inl hq₀_U2)⟩,
                   (hW_b_iff z).mpr ⟨hz.2, Or.inr (Or.inl hq₀_U2')⟩⟩
          · have hz_seg2 : z ∈ segment ℝ e₂.1 e₂.2 ∩ triHull2D U₁ :=
              ⟨hSeg2 ▸ ⟨hz.1.2, hz.2.2⟩, hz.1.1⟩
            have hUniq2 : ∀ w ∈ segment ℝ e₂.1 e₂.2 ∩ triHull2D U₁, w = z := by
              intro w ⟨hw_seg, hw_U1⟩
              have hw2 : w ∈ triHull2D U₂ ∩ triHull2D U₂' := hSeg2.symm ▸ hw_seg
              exact hSing w ⟨⟨hw_U1, hw2.1⟩, ⟨hw_U1, hw2.2⟩⟩
            rcases hChordTriSing he₂1_C he₂2_C he₂_ne hU₁_1 hU₁_21 hU₁_22 hDet_U₁ hOpen_U₁
                hz_seg2 hUniq2 with (rfl | rfl) | hz_V1 | ⟨e₁, he₁, hdet21, hz_open2, hz_open1⟩
            · exact ⟨(hW_a_iff _).mpr ⟨hz.1, Or.inr (Or.inl he₂1_U2)⟩,
                     (hW_b_iff _).mpr ⟨hz.2, Or.inr (Or.inl he₂1_U2')⟩⟩
            · exact ⟨(hW_a_iff _).mpr ⟨hz.1, Or.inr (Or.inl he₂2_U2)⟩,
                     (hW_b_iff _).mpr ⟨hz.2, Or.inr (Or.inl he₂2_U2')⟩⟩
            · exact ⟨(hW_a_iff _).mpr ⟨hz.1, Or.inl hz_V1⟩,
                     (hW_b_iff _).mpr ⟨hz.2, Or.inl hz_V1⟩⟩
            · have hdet12 : det2D (e₁.2 - e₁.1) (e₂.2 - e₂.1) ≠ 0 := fun h0 => hdet21 (by
                have hanti : det2D (e₂.2 - e₂.1) (e₁.2 - e₁.1) =
                    -det2D (e₁.2 - e₁.1) (e₂.2 - e₂.1) := by dsimp [det2D]; ring
                linarith)
              obtain ⟨hdet12', hz_open_b⟩ :=
                hFlipCross (Or.inl rfl) he₂_flip hdet12 ⟨hz_open1, hz_open2⟩
              exact ⟨(hW_a_iff _).mpr ⟨hz.1, Or.inr (Or.inr ⟨e₁, he₁, e₂, he₂, hdet12,
                       hz_open1, hz_open2⟩)⟩,
                     (hW_b_iff _).mpr ⟨hz.2, Or.inr (Or.inr ⟨e₁, he₁, e₂', he₂',
                       hdet12', hz_open_b⟩)⟩⟩
        · subst hi₂
          rcases (hTriDichot uTris₁ hTri₁ i₁ i₁' hi₁).2 with h0 | ⟨q₀, hq₀_U1, hq₀_U1', hSing1⟩ |
            ⟨e₁, he₁, e₁', he₁', he₁_ne, he₁1_C, he₁2_C, he₁1_U1, he₁1_U1', he₁2_U1, he₁2_U1',
              he₁_flip, hSeg1⟩
          · exfalso
            have hz1 : z ∈ triHull2D U₁ ∩ triHull2D U₁' := ⟨hz.1.1, hz.2.1⟩
            rw [h0] at hz1; exact hz1
          · have hzq : z = q₀ := by
              have hz1 : z ∈ triHull2D U₁ ∩ triHull2D U₁' := ⟨hz.1.1, hz.2.1⟩
              rwa [hSing1, Set.mem_singleton_iff] at hz1
            subst hzq
            exact ⟨(hW_a_iff z).mpr ⟨hz.1, Or.inl hq₀_U1⟩,
                   (hW_b_iff z).mpr ⟨hz.2, Or.inl hq₀_U1'⟩⟩
          · have hz_seg1 : z ∈ segment ℝ e₁.1 e₁.2 ∩ triHull2D U₂ :=
              ⟨hSeg1 ▸ ⟨hz.1.1, hz.2.1⟩, hz.1.2⟩
            have hUniq1 : ∀ w ∈ segment ℝ e₁.1 e₁.2 ∩ triHull2D U₂, w = z := by
              intro w ⟨hw_seg, hw_U2⟩
              have hw1 : w ∈ triHull2D U₁ ∩ triHull2D U₁' := hSeg1.symm ▸ hw_seg
              exact hSing w ⟨⟨hw1.1, hw_U2⟩, ⟨hw1.2, hw_U2⟩⟩
            rcases hChordTriSing he₁1_C he₁2_C he₁_ne hU₂_1 hU₂_21 hU₂_22 hDet_U₂ hOpen_U₂
                hz_seg1 hUniq1 with (rfl | rfl) | hz_V2 | ⟨e₂, he₂, hdet12, hz_open1, hz_open2⟩
            · exact ⟨(hW_a_iff _).mpr ⟨hz.1, Or.inl he₁1_U1⟩,
                     (hW_b_iff _).mpr ⟨hz.2, Or.inl he₁1_U1'⟩⟩
            · exact ⟨(hW_a_iff _).mpr ⟨hz.1, Or.inl he₁2_U1⟩,
                     (hW_b_iff _).mpr ⟨hz.2, Or.inl he₁2_U1'⟩⟩
            · exact ⟨(hW_a_iff _).mpr ⟨hz.1, Or.inr (Or.inl hz_V2)⟩,
                     (hW_b_iff _).mpr ⟨hz.2, Or.inr (Or.inl hz_V2)⟩⟩
            · obtain ⟨hdet12', hz_open_b⟩ :=
                hFlipCross he₁_flip (Or.inl rfl) hdet12 ⟨hz_open1, hz_open2⟩
              exact ⟨(hW_a_iff _).mpr ⟨hz.1, Or.inr (Or.inr ⟨e₁, he₁, e₂, he₂, hdet12,
                       hz_open1, hz_open2⟩)⟩,
                     (hW_b_iff _).mpr ⟨hz.2, Or.inr (Or.inr ⟨e₁', he₁', e₂, he₂,
                       hdet12', hz_open_b⟩)⟩⟩
        · rcases (hTriDichot uTris₁ hTri₁ i₁ i₁' hi₁).2 with h0 | ⟨q₀, hq₀_U1, hq₀_U1', hSing1⟩ |
            ⟨e₁, he₁, e₁', he₁', he₁_ne, he₁1_C, he₁2_C, he₁1_U1, he₁1_U1', he₁2_U1, he₁2_U1',
              he₁_flip, hSeg1⟩
          · exfalso
            have hz1 : z ∈ triHull2D U₁ ∩ triHull2D U₁' := ⟨hz.1.1, hz.2.1⟩
            rw [h0] at hz1; exact hz1
          · have hzq : z = q₀ := by
              have hz1 : z ∈ triHull2D U₁ ∩ triHull2D U₁' := ⟨hz.1.1, hz.2.1⟩
              rwa [hSing1, Set.mem_singleton_iff] at hz1
            subst hzq
            exact ⟨(hW_a_iff z).mpr ⟨hz.1, Or.inl hq₀_U1⟩,
                   (hW_b_iff z).mpr ⟨hz.2, Or.inl hq₀_U1'⟩⟩
          · rcases (hTriDichot uTris₂ hTri₂ i₂ i₂' hi₂).2 with h0' | ⟨q₀, hq₀_U2, hq₀_U2', hSing2⟩ |
              ⟨e₂, he₂, e₂', he₂', he₂_ne, he₂1_C, he₂2_C, he₂1_U2, he₂1_U2', he₂2_U2, he₂2_U2',
                he₂_flip, hSeg2⟩
            · exfalso
              have hz2 : z ∈ triHull2D U₂ ∩ triHull2D U₂' := ⟨hz.1.2, hz.2.2⟩
              rw [h0'] at hz2; exact hz2
            · have hzq : z = q₀ := by
                have hz2 : z ∈ triHull2D U₂ ∩ triHull2D U₂' := ⟨hz.1.2, hz.2.2⟩
                rwa [hSing2, Set.mem_singleton_iff] at hz2
              subst hzq
              exact ⟨(hW_a_iff z).mpr ⟨hz.1, Or.inr (Or.inl hq₀_U2)⟩,
                     (hW_b_iff z).mpr ⟨hz.2, Or.inr (Or.inl hq₀_U2')⟩⟩
            · have hz_segs : z ∈ segment ℝ e₁.1 e₁.2 ∩ segment ℝ e₂.1 e₂.2 :=
                ⟨hSeg1 ▸ ⟨hz.1.1, hz.2.1⟩, hSeg2 ▸ ⟨hz.1.2, hz.2.2⟩⟩
              have hUniqSegs : ∀ w ∈ segment ℝ e₁.1 e₁.2 ∩ segment ℝ e₂.1 e₂.2, w = z := by
                intro w ⟨hw1, hw2⟩
                have hw1' : w ∈ triHull2D U₁ ∩ triHull2D U₁' := hSeg1.symm ▸ hw1
                have hw2' : w ∈ triHull2D U₂ ∩ triHull2D U₂' := hSeg2.symm ▸ hw2
                exact hSing w ⟨⟨hw1'.1, hw2'.1⟩, ⟨hw1'.2, hw2'.2⟩⟩
              rcases hChordSing he₁1_C he₁2_C he₁_ne he₂1_C he₂2_C he₂_ne hz_segs hUniqSegs with
                (rfl | rfl) | (rfl | rfl) | ⟨hdet12, hz_open1, hz_open2⟩
              · exact ⟨(hW_a_iff _).mpr ⟨hz.1, Or.inl he₁1_U1⟩,
                       (hW_b_iff _).mpr ⟨hz.2, Or.inl he₁1_U1'⟩⟩
              · exact ⟨(hW_a_iff _).mpr ⟨hz.1, Or.inl he₁2_U1⟩,
                       (hW_b_iff _).mpr ⟨hz.2, Or.inl he₁2_U1'⟩⟩
              · exact ⟨(hW_a_iff _).mpr ⟨hz.1, Or.inr (Or.inl he₂1_U2)⟩,
                       (hW_b_iff _).mpr ⟨hz.2, Or.inr (Or.inl he₂1_U2')⟩⟩
              · exact ⟨(hW_a_iff _).mpr ⟨hz.1, Or.inr (Or.inl he₂2_U2)⟩,
                       (hW_b_iff _).mpr ⟨hz.2, Or.inr (Or.inl he₂2_U2')⟩⟩
              · obtain ⟨hdet12', hz_open_b⟩ :=
                  hFlipCross he₁_flip he₂_flip hdet12 ⟨hz_open1, hz_open2⟩
                exact ⟨(hW_a_iff _).mpr ⟨hz.1, Or.inr (Or.inr ⟨e₁, he₁, e₂, he₂, hdet12,
                         hz_open1, hz_open2⟩)⟩,
                       (hW_b_iff _).mpr ⟨hz.2, Or.inr (Or.inr ⟨e₁', he₁', e₂', he₂',
                         hdet12', hz_open_b⟩)⟩⟩
      intro x ⟨hx_a, hx_b⟩
      have hxz : x = z := hSing x ⟨hHull_a_sub hx_a, hHull_b_sub hx_b⟩
      subst hxz
      have hz_Sa : x ∈ ({τ_a.1, τ_a.2.1, τ_a.2.2} : Set (ℝ × ℝ)) := by
        rcases hVertIso_a j_a x hz_W.1 hx_a with h1 | h2
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_iff.mpr (Or.inl h1))
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr h2)))
      have hz_Sb : x ∈ ({τ_b.1, τ_b.2.1, τ_b.2.2} : Set (ℝ × ℝ)) := by
        rcases hVertIso_b j_b x hz_W.2 hx_b with h1 | h2
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_iff.mpr (Or.inl h1))
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr h2)))
      exact subset_convexHull ℝ _ ⟨hz_Sa, hz_Sb⟩
  · 
    intro x ⟨hx_a, hx_b⟩
    exact absurd ⟨x, hHull_a_sub hx_a, hHull_b_sub hx_b⟩ hNonempty


theorem parabola_overlay_boundary_and_interior_edge_twins (M : ℕ)
    (uTris₁ uTris₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (pairs : List (Fin uTris₁.length × Fin uTris₂.length))
    (W_cell : Fin pairs.length → List (ℝ × ℝ))
    (c_cell : Fin pairs.length → ℝ × ℝ)
    (hCCW : StrictConvexCCW (parabolaPoly M))
    (hTri₁ : IsParabolaChordTri M uTris₁)
    (hTri₂ : IsParabolaChordTri M uTris₂)
    (hGeom : ParabolaTriGeomSpec M uTris₁ uTris₂)
    (hSys : IsActiveParabolaCellSystem M uTris₁ uTris₂ pairs W_cell c_cell) :
    (∀ k : Fin M,
      ∃ a : Fin pairs.length, ∃ j : Fin (W_cell a).length,
        (W_cell a)[j.val]'j.isLt = parabolaPt2D k.val ∧
        (W_cell a)[(j.val + 1) % (W_cell a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
          parabolaPt2D ((k.val + 1) % M)) ∧
    (∀ a : Fin pairs.length, ∀ j : Fin (W_cell a).length,
      let w₀ := (W_cell a)[j.val]'j.isLt
      let w₁ := (W_cell a)[(j.val + 1) % (W_cell a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
      (¬ ∃ k : Fin M, w₀ = parabolaPt2D k.val ∧ w₁ = parabolaPt2D ((k.val + 1) % M)) →
      ∃ a' : Fin pairs.length, ∃ j' : Fin (W_cell a').length,
        (W_cell a')[j'.val]'j'.isLt = w₁ ∧
        (W_cell a')[(j'.val + 1) % (W_cell a').length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j'.isLt)) = w₀) :=
by
  classical
  have _ := hCCW

  
  have hEdgeSegSub : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (a b : ℝ × ℝ),
      (a, b) ∈ [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] →
      segment ℝ a b ⊆ triHull2D T := by
    intro T a b he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · exact segment_subset_convexHull (by simp) (by simp)
    · exact segment_subset_convexHull (by simp) (by simp)
    · exact segment_subset_convexHull (by simp) (by simp)

  have hEdgeInEdges : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (a b : ℝ × ℝ),
      (a, b) ∈ [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] →
      segment ℝ a b ⊆ triEdges2D T := by
    intro T a b he p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    dsimp only [triEdges2D]
    rcases he with h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · exact Or.inl (Or.inl hp)
    · exact Or.inl (Or.inr hp)
    · exact Or.inr hp

  have hEdgeVerts : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (a b : ℝ × ℝ),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      (a, b) ∈ [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] →
      ∃ q : ℝ × ℝ,
        ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) = {a, b, q} ∧
        0 < det2D (b - a) (q - a) := by
    intro T a b hDet he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · exact ⟨T.2.2, rfl, hDet⟩
    · refine ⟨T.1, ?_, ?_⟩
      · ext x; simp; tauto
      · have hEq : det2D (T.2.2 - T.2.1) (T.1 - T.2.1) = det2D (T.2.1 - T.1) (T.2.2 - T.1) := by
          dsimp [det2D]; ring
        linarith
    · refine ⟨T.2.1, ?_, ?_⟩
      · ext x; simp; tauto
      · have hEq : det2D (T.1 - T.2.2) (T.2.1 - T.2.2) = det2D (T.2.1 - T.1) (T.2.2 - T.1) := by
          dsimp [det2D]; ring
        linarith

  have hLeftNormalPos : ∀ {a b : ℝ × ℝ}, a ≠ b →
      0 < det2D (b - a) (-(b.2 - a.2), b.1 - a.1) := by
    intro a b hab
    have hsq : det2D (b - a) (-(b.2 - a.2), b.1 - a.1) =
        (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by
      dsimp [det2D]; ring
    rw [hsq]
    by_cases hx : a.1 = b.1
    · have hy : a.2 ≠ b.2 := fun h2 => hab (Prod.ext hx h2)
      have hpos : 0 < (b.2 - a.2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hy.symm)
      linarith [sq_nonneg (b.1 - a.1)]
    · have hpos : 0 < (b.1 - a.1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hx))
      linarith [sq_nonneg (b.2 - a.2)]

  
  have hPinSeg : ∀ {x₀ x₁ y₀ y₁ : ℝ × ℝ} {α : ℝ},
      x₀ ≠ x₁ → segment ℝ x₀ x₁ = segment ℝ y₀ y₁ → 0 < α →
      y₁ - y₀ = α • (x₁ - x₀) → y₀ = x₀ ∧ y₁ = x₁ := by
    intro x₀ x₁ y₀ y₁ α hx_ne hSeg hα hα_eq
    have hx_diff : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx_ne.symm
    have hy₀_seg : y₀ ∈ segment ℝ x₀ x₁ := hSeg ▸ left_mem_segment ℝ y₀ y₁
    have hy₁_seg : y₁ ∈ segment ℝ x₀ x₁ := hSeg ▸ right_mem_segment ℝ y₀ y₁
    rcases hy₀_seg with ⟨u₀, s₀, hu₀, hs₀, hus₀, hy₀_eq⟩
    rcases hy₁_seg with ⟨u₁, s₁, hu₁, hs₁, hus₁, hy₁_eq⟩
    have hu₀_eq : u₀ = 1 - s₀ := by linarith
    have hu₁_eq : u₁ = 1 - s₁ := by linarith
    have hdiff_y : y₁ - y₀ = (s₁ - s₀) • (x₁ - x₀) := by
      rw [← hy₀_eq, ← hy₁_eq, hu₀_eq, hu₁_eq]
      ext <;> simp <;> ring
    have hsmul_s : (s₁ - s₀ - α) • (x₁ - x₀) = 0 := by
      rw [sub_smul, ← hdiff_y, hα_eq, sub_self]
    have hs_rel : s₁ - s₀ - α = 0 := (smul_eq_zero.mp hsmul_s).resolve_right hx_diff
    have hs₁_pos : 0 < s₁ := by linarith
    have hx₀_seg : x₀ ∈ segment ℝ y₀ y₁ := hSeg ▸ left_mem_segment ℝ x₀ x₁
    rcases hx₀_seg with ⟨v₀, t₀, hv₀, ht₀, hvt₀, hx₀_eq⟩
    have hv₀_eq : v₀ = 1 - t₀ := by linarith
    have hsmul_t₀ : ((1 - t₀) * s₀ + t₀ * s₁) • (x₁ - x₀) = 0 := by
      have hcalc : ((1 - t₀) * s₀ + t₀ * s₁) • (x₁ - x₀) = (v₀ • y₀ + t₀ • y₁) - x₀ := by
        rw [← hy₀_eq, ← hy₁_eq, hu₀_eq, hu₁_eq, hv₀_eq]
        ext <;> simp <;> ring
      rw [hcalc, hx₀_eq, sub_self]
    have ht₀_rel : (1 - t₀) * s₀ + t₀ * s₁ = 0 :=
      (smul_eq_zero.mp hsmul_t₀).resolve_right hx_diff
    have ht₀_zero : t₀ = 0 := by nlinarith
    have hy₀_eq_x₀ : y₀ = x₀ := by
      have hv₀_one : v₀ = 1 := by linarith
      simpa [hv₀_one, ht₀_zero] using hx₀_eq
    have hx₁_seg : x₁ ∈ segment ℝ y₀ y₁ := hSeg ▸ right_mem_segment ℝ x₀ x₁
    rcases hx₁_seg with ⟨v₁, t₁, hv₁, ht₁, hvt₁, hx₁_eq⟩
    have hv₁_eq : v₁ = 1 - t₁ := by linarith
    have hsmul_t₁ : (t₁ * s₁ - 1) • (x₁ - x₀) = 0 := by
      have hcalc : (t₁ * s₁ - 1) • (x₁ - x₀) = (v₁ • y₀ + t₁ • y₁) - x₁ := by
        rw [hy₀_eq_x₀, ← hy₁_eq, hu₁_eq, hv₁_eq]
        ext <;> simp <;> ring
      rw [hcalc, hx₁_eq, sub_self]
    have ht₁_rel : t₁ * s₁ - 1 = 0 :=
      (smul_eq_zero.mp hsmul_t₁).resolve_right hx_diff
    have hs₁_one : s₁ = 1 := by nlinarith
    have hy₁_eq_x₁ : y₁ = x₁ := by
      have hu₁_zero : u₁ = 0 := by linarith
      simpa [hu₁_zero, hs₁_one] using hy₁_eq.symm
    exact ⟨hy₀_eq_x₀, hy₁_eq_x₁⟩

  have hCellPin : ∀ {u₁ u₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)}
      {W : List (ℝ × ℝ)} {c_P x₀ x₁ a_e b_e : ℝ × ℝ},
      ParabolaCellConeData M u₁ u₂ W c_P →
      (a_e, b_e) ∈ [(u₁.1, u₁.2.1), (u₁.2.1, u₁.2.2), (u₁.2.2, u₁.1)] ++
                   [(u₂.1, u₂.2.1), (u₂.2.1, u₂.2.2), (u₂.2.2, u₂.1)] →
      x₀ ≠ x₁ →
      (triHull2D u₁ ∩ triHull2D u₂) ∩ segment ℝ a_e b_e = segment ℝ x₀ x₁ →
      (∃ ρ : ℝ, 0 < ρ ∧ x₁ - x₀ = ρ • (b_e - a_e)) →
      ∃ j : Fin W.length,
        W[j.val]'j.isLt = x₀ ∧
        W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) = x₁ := by
    intro u₁ u₂ W c_P x₀ x₁ a_e b_e hCone he hx_ne hInter ⟨ρ, hρ_pos, hρ_eq⟩
    have hx₀_mem : x₀ ∈ (triHull2D u₁ ∩ triHull2D u₂) ∩ segment ℝ a_e b_e :=
      hInter.symm ▸ left_mem_segment ℝ x₀ x₁
    have hx₁_mem : x₁ ∈ (triHull2D u₁ ∩ triHull2D u₂) ∩ segment ℝ a_e b_e :=
      hInter.symm ▸ right_mem_segment ℝ x₀ x₁
    obtain ⟨j, ⟨hInter_j, κ, hκ_pos, hκ_eq⟩, _⟩ :=
      hCone.2.2.2.2.2.2.2.1 (a_e, b_e) he ⟨x₀, x₁, hx_ne, hx₀_mem, hx₁_mem⟩
    have hSeg_eq : segment ℝ x₀ x₁ =
        segment ℝ (W[j.val]'j.isLt)
          (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) :=
      hInter.symm.trans hInter_j
    have hScale :
        W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) -
          W[j.val]'j.isLt = (κ / ρ) • (x₁ - x₀) := by
      rw [hρ_eq, smul_smul, div_mul_cancel₀ _ (ne_of_gt hρ_pos), ← hκ_eq]
    exact ⟨j, hPinSeg hx_ne hSeg_eq (div_pos hκ_pos hρ_pos) hScale⟩

  
  have hMidUniq : ∀ {u₁ u₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)}
      {W : List (ℝ × ℝ)} {c_P : ℝ × ℝ},
      ParabolaCellConeData M u₁ u₂ W c_P →
      ∀ j j₁ : Fin W.length,
        let w₀ := W[j.val]'j.isLt
        let w₁ := W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
        (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₁ ∈
          triHull2D (c_P, W[j₁.val]'j₁.isLt,
            W[(j₁.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₁.isLt))) →
        j = j₁ := by
    intro u₁ u₂ W c_P hCone j j₁
    dsimp only
    intro hm_j1
    by_contra hne
    have hne_val : j.val ≠ j₁.val := fun h => hne (Fin.ext h)
    let L := W.length
    have hL3 : 3 ≤ L := hCone.1
    have hNodup : W.Nodup := hCone.2.1
    let w₀ := W[j.val]'j.isLt
    let w₁ := W[(j.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
    let w₀' := W[j₁.val]'j₁.isLt
    let w₁' := W[(j₁.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₁.isLt))
    let m : ℝ × ℝ := (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₁
    have hm_j : m ∈ triHull2D (c_P, w₀, w₁) :=
      (convex_convexHull ℝ ({c_P, w₀, w₁} : Set (ℝ × ℝ)))
        (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp))
        (by norm_num) (by norm_num) (by norm_num)
    have hDet_j : 0 < det2D (w₀ - c_P) (w₁ - c_P) :=
      hCone.2.2.2.2.2.2.2.2.1 (c_P, w₀, w₁)
        (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
    have hm_inter : m ∈ convexHull ℝ (({c_P, w₀, w₁} : Set (ℝ × ℝ)) ∩ {c_P, w₀', w₁'}) := by
      rw [← hCone.2.2.2.2.2.2.2.2.2.2.2 j j₁]
      exact ⟨hm_j, hm_j1⟩
    have hNotBoth : ¬ (w₀ ∈ ({w₀', w₁'} : Set (ℝ × ℝ)) ∧ w₁ ∈ ({w₀', w₁'} : Set (ℝ × ℝ))) := by
      rintro ⟨hw₀_in, hw₁_in⟩
      have hj_eq : j.val = (j₁.val + 1) % L := by
        rcases hw₀_in with h00 | h01
        · exact absurd ((List.Nodup.getElem_inj_iff hNodup).mp h00) hne_val
        · exact (List.Nodup.getElem_inj_iff hNodup).mp h01
      have hj₁_eq : (j.val + 1) % L = j₁.val := by
        rcases hw₁_in with h10 | h11
        · exact (List.Nodup.getElem_inj_iff hNodup).mp h10
        · exfalso
          have hmod_eq : (j.val + 1) % L = (j₁.val + 1) % L :=
            (List.Nodup.getElem_inj_iff hNodup).mp h11
          have hj_lt : j.val < L := j.isLt
          have hj₁_lt : j₁.val < L := j₁.isLt
          by_cases hb1 : j.val + 1 < L <;> by_cases hb2 : j₁.val + 1 < L
          · rw [Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hmod_eq
            omega
          · have hb2' : j₁.val + 1 = L := by omega
            rw [Nat.mod_eq_of_lt hb1, hb2', Nat.mod_self] at hmod_eq
            omega
          · have hb1' : j.val + 1 = L := by omega
            rw [hb1', Nat.mod_self, Nat.mod_eq_of_lt hb2] at hmod_eq
            omega
          · omega
      have hj_lt : j.val < L := j.isLt
      have hj₁_lt : j₁.val < L := j₁.isLt
      by_cases hb1 : j.val + 1 < L <;> by_cases hb2 : j₁.val + 1 < L
      · rw [Nat.mod_eq_of_lt hb2] at hj_eq
        rw [Nat.mod_eq_of_lt hb1] at hj₁_eq
        omega
      · have hb2' : j₁.val + 1 = L := by omega
        rw [hb2', Nat.mod_self] at hj_eq
        rw [Nat.mod_eq_of_lt hb1] at hj₁_eq
        omega
      · have hb1' : j.val + 1 = L := by omega
        rw [Nat.mod_eq_of_lt hb2] at hj_eq
        rw [hb1', Nat.mod_self] at hj₁_eq
        omega
      · omega
    by_cases hw₀_in : w₀ ∈ ({w₀', w₁'} : Set (ℝ × ℝ))
    · have hw₁_not : w₁ ∉ ({w₀', w₁'} : Set (ℝ × ℝ)) := fun h => hNotBoth ⟨hw₀_in, h⟩
      have hSub : (({c_P, w₀, w₁} : Set (ℝ × ℝ)) ∩ {c_P, w₀', w₁'}) ⊆ {c_P, w₀} := by
        rintro x ⟨hx1, hx2⟩
        rcases hx1 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rcases hx2 with rfl | h0 | h1
          · exact Or.inl rfl
          · exact absurd (Or.inl h0) hw₁_not
          · exact absurd (Or.inr h1) hw₁_not
      have hm_seg : m ∈ segment ℝ c_P w₀ := by
        rw [← convexHull_pair]
        exact convexHull_mono hSub hm_inter
      rcases hm_seg with ⟨u, v, _, _, huv, hm_eq⟩
      have hu_eq : u = 1 - v := by linarith
      have hdet0 : det2D (w₀ - c_P) (m - c_P) = 0 := by
        rw [← hm_eq, hu_eq]
        dsimp [det2D]; ring
      have hdet_half : det2D (w₀ - c_P) (m - c_P) = (1 / 2) * det2D (w₀ - c_P) (w₁ - c_P) := by
        dsimp [m, det2D]; ring
      linarith
    · have hSub : (({c_P, w₀, w₁} : Set (ℝ × ℝ)) ∩ {c_P, w₀', w₁'}) ⊆ {c_P, w₁} := by
        rintro x ⟨hx1, hx2⟩
        rcases hx1 with rfl | rfl | rfl
        · exact Or.inl rfl
        · rcases hx2 with rfl | h0 | h1
          · exact Or.inl rfl
          · exact absurd (Or.inl h0) hw₀_in
          · exact absurd (Or.inr h1) hw₀_in
        · exact Or.inr rfl
      have hm_seg : m ∈ segment ℝ c_P w₁ := by
        rw [← convexHull_pair]
        exact convexHull_mono hSub hm_inter
      rcases hm_seg with ⟨u, v, _, _, huv, hm_eq⟩
      have hu_eq : u = 1 - v := by linarith
      have hdet0 : det2D (m - c_P) (w₁ - c_P) = 0 := by
        rw [← hm_eq, hu_eq]
        dsimp [det2D]; ring
      have hdet_half : det2D (m - c_P) (w₁ - c_P) = (1 / 2) * det2D (w₀ - c_P) (w₁ - c_P) := by
        dsimp [m, det2D]; ring
      linarith

  
  have hParabSq : ∀ {q : ℝ × ℝ}, q ∈ parabolaPoly M → q.2 = q.1 ^ 2 := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    simp [parabolaPoly]

  have hParChordEq : ∀ {a₁ b₁ a₂ b₂ m : ℝ × ℝ},
      a₁ ∈ parabolaPoly M → b₁ ∈ parabolaPoly M →
      a₂ ∈ parabolaPoly M → b₂ ∈ parabolaPoly M →
      a₁ ≠ b₁ →
      m ∈ segment ℝ a₁ b₁ → m ∈ segment ℝ a₂ b₂ →
      (∃ ρ : ℝ, 0 < ρ ∧ b₂ - a₂ = ρ • (b₁ - a₁)) →
      a₂ = a₁ ∧ b₂ = b₁ := by
    intro a₁ b₁ a₂ b₂ m ha₁ hb₁ ha₂ hb₂ hab₁ hm₁ hm₂ ⟨ρ, hρ_pos, hρ_eq⟩
    have ha₁_sq := hParabSq ha₁
    have hb₁_sq := hParabSq hb₁
    have hdx_ne : b₁.1 - a₁.1 ≠ 0 := by
      intro hdx
      have hx : a₁.1 = b₁.1 := by linarith
      have hy : a₁.2 = b₁.2 := by rw [ha₁_sq, hb₁_sq, hx]
      exact hab₁ (Prod.ext hx hy)
    rcases hm₁ with ⟨u₁, θ₁, _, _, huθ₁, hm₁_eq⟩
    rcases hm₂ with ⟨u₂, θ₂, _, _, huθ₂, hm₂_eq⟩
    have hu₁_eq : u₁ = 1 - θ₁ := by linarith
    have hu₂_eq : u₂ = 1 - θ₂ := by linarith
    have hColPt : ∀ {q : ℝ × ℝ}, q ∈ parabolaPoly M →
        (∃ t : ℝ, q - a₁ = t • (b₁ - a₁)) → q = a₁ ∨ q = b₁ := by
      intro q hq ⟨t, ht⟩
      have hq_sq := hParabSq hq
      have hdet_zero : det2D (b₁ - a₁) (q - a₁) = 0 := by
        rw [ht]
        dsimp [det2D]; ring
      have hdet_vand : det2D (b₁ - a₁) (q - a₁) =
          (b₁.1 - a₁.1) * (q.1 - a₁.1) * (q.1 - b₁.1) := by
        dsimp [det2D]
        rw [ha₁_sq, hb₁_sq, hq_sq]
        ring
      rw [hdet_vand] at hdet_zero
      rcases mul_eq_zero.mp hdet_zero with hprod | hqb
      · rcases mul_eq_zero.mp hprod with hdx0 | hqa
        · exact absurd hdx0 hdx_ne
        · have hx : q.1 = a₁.1 := by linarith
          exact Or.inl (Prod.ext hx (by rw [hq_sq, ha₁_sq, hx]))
      · have hx : q.1 = b₁.1 := by linarith
        exact Or.inr (Prod.ext hx (by rw [hq_sq, hb₁_sq, hx]))
    have ha₂_col : ∃ t : ℝ, a₂ - a₁ = t • (b₁ - a₁) := by
      refine ⟨θ₁ - θ₂ * ρ, ?_⟩
      have h1 : m - a₁ = θ₁ • (b₁ - a₁) := by
        rw [← hm₁_eq, hu₁_eq]; ext <;> simp <;> ring
      have h2 : m - a₂ = (θ₂ * ρ) • (b₁ - a₁) := by
        have hm2' : m - a₂ = θ₂ • (b₂ - a₂) := by
          rw [← hm₂_eq, hu₂_eq]; ext <;> simp <;> ring
        rw [hm2', hρ_eq, smul_smul]
      calc a₂ - a₁ = (m - a₁) - (m - a₂) := by abel
        _ = θ₁ • (b₁ - a₁) - (θ₂ * ρ) • (b₁ - a₁) := by rw [h1, h2]
        _ = (θ₁ - θ₂ * ρ) • (b₁ - a₁) := (sub_smul _ _ _).symm
    have hb₂_col : ∃ t : ℝ, b₂ - a₁ = t • (b₁ - a₁) := by
      obtain ⟨t, ht⟩ := ha₂_col
      refine ⟨t + ρ, ?_⟩
      calc b₂ - a₁ = (a₂ - a₁) + (b₂ - a₂) := by abel
        _ = t • (b₁ - a₁) + ρ • (b₁ - a₁) := by rw [ht, hρ_eq]
        _ = (t + ρ) • (b₁ - a₁) := (add_smul _ _ _).symm
    have hρ_x : b₂.1 - a₂.1 = ρ * (b₁.1 - a₁.1) := by
      simpa using congrArg Prod.fst hρ_eq
    rcases hColPt ha₂ ha₂_col with ha2_eq | ha2_eq <;>
      rcases hColPt hb₂ hb₂_col with hb2_eq | hb2_eq
    · exfalso
      rw [ha2_eq, hb2_eq, sub_self] at hρ_x
      exact mul_ne_zero (ne_of_gt hρ_pos) hdx_ne hρ_x.symm
    · exact ⟨ha2_eq, hb2_eq⟩
    · exfalso
      rw [ha2_eq, hb2_eq] at hρ_x
      have hsum : (1 + ρ) * (b₁.1 - a₁.1) = 0 := by linarith
      exact mul_ne_zero (by linarith) hdx_ne hsum
    · exfalso
      rw [ha2_eq, hb2_eq, sub_self] at hρ_x
      exact mul_ne_zero (ne_of_gt hρ_pos) hdx_ne hρ_x.symm

  
  have hBdryAbsorb : ∀ {uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))},
      IsParabolaChordTri M uTris →
      ∀ U ∈ uTris, ∀ k : Fin M, ∀ w₀ w₁ : ℝ × ℝ,
        let p₀ := parabolaPt2D k.val
        let p₁ := parabolaPt2D ((k.val + 1) % M)
        w₀ ≠ w₁ →
        w₀ ∈ triHull2D U ∩ segment ℝ p₀ p₁ →
        w₁ ∈ triHull2D U ∩ segment ℝ p₀ p₁ →
        segment ℝ p₀ p₁ ⊆ triHull2D U := by
    intro uTris hTri U hU k w₀ w₁
    dsimp only
    intro hw_ne hw₀ hw₁
    let p₀ := parabolaPt2D k.val
    let p₁ := parabolaPt2D ((k.val + 1) % M)
    obtain ⟨idx_star, he_star, _⟩ := (hTri.2.2.2.2.2.2.2.2.1 k).1
    let U_star := uTris[idx_star.val]'idx_star.isLt
    have hU_star : U_star ∈ uTris := List.getElem_mem idx_star.isLt
    have hDet_Ustar : 0 < det2D (U_star.2.1 - U_star.1) (U_star.2.2 - U_star.1) :=
      (hTri.2.2.2.2.2.1 U_star hU_star).2.2.2
    obtain ⟨q_star, hVerts_star, hDet_star⟩ := hEdgeVerts U_star p₀ p₁ hDet_Ustar he_star
    have hSub_star : segment ℝ p₀ p₁ ⊆ triHull2D U_star := hEdgeSegSub U_star p₀ p₁ he_star
    let S : Set (ℝ × ℝ) :=
      ({U.1, U.2.1, U.2.2} : Set (ℝ × ℝ)) ∩ {U_star.1, U_star.2.1, U_star.2.2}
    have hw₀_S : w₀ ∈ convexHull ℝ S := by
      rw [← hTri.2.2.2.2.2.2.2.1 U hU U_star hU_star]
      exact ⟨hw₀.1, hSub_star hw₀.2⟩
    have hw₁_S : w₁ ∈ convexHull ℝ S := by
      rw [← hTri.2.2.2.2.2.2.2.1 U hU U_star hU_star]
      exact ⟨hw₁.1, hSub_star hw₁.2⟩
    have hDetOnSeg : ∀ {x : ℝ × ℝ}, x ∈ segment ℝ p₀ p₁ → det2D (p₁ - p₀) (x - p₀) = 0 := by
      rintro x ⟨u, v, _, _, huv, rfl⟩
      rw [show u = 1 - v by linarith]
      dsimp [det2D]; ring
    have hp₀_in : p₀ ∈ ({U.1, U.2.1, U.2.2} : Set (ℝ × ℝ)) := by
      by_contra hp₀_not
      have hS_sub : S ⊆ {p₁, q_star} := by
        rintro x ⟨hxU, hxS⟩
        rw [hVerts_star] at hxS
        rcases hxS with rfl | rfl | rfl
        · exact absurd hxU hp₀_not
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hPinP1 : ∀ {x : ℝ × ℝ}, x ∈ segment ℝ p₀ p₁ → x ∈ convexHull ℝ S → x = p₁ := by
        intro x hx_p hx_S
        have hx_pair : x ∈ segment ℝ p₁ q_star := by
          rw [← convexHull_pair]
          exact convexHull_mono hS_sub hx_S
        rcases hx_pair with ⟨u, v, _, _, huv, hx_eq⟩
        have h0 := hDetOnSeg hx_p
        have hv_det : det2D (p₁ - p₀) (x - p₀) = v * det2D (p₁ - p₀) (q_star - p₀) := by
          rw [← hx_eq, show u = 1 - v by linarith]
          dsimp [det2D]; ring
        have hv0 : v = 0 := by nlinarith
        have hu1 : u = 1 := by linarith
        simpa [hu1, hv0] using hx_eq.symm
      exact hw_ne ((hPinP1 hw₀.2 hw₀_S).trans (hPinP1 hw₁.2 hw₁_S).symm)
    have hp₁_in : p₁ ∈ ({U.1, U.2.1, U.2.2} : Set (ℝ × ℝ)) := by
      by_contra hp₁_not
      have hS_sub : S ⊆ {p₀, q_star} := by
        rintro x ⟨hxU, hxS⟩
        rw [hVerts_star] at hxS
        rcases hxS with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hxU hp₁_not
        · exact Or.inr rfl
      have hPinP0 : ∀ {x : ℝ × ℝ}, x ∈ segment ℝ p₀ p₁ → x ∈ convexHull ℝ S → x = p₀ := by
        intro x hx_p hx_S
        have hx_pair : x ∈ segment ℝ p₀ q_star := by
          rw [← convexHull_pair]
          exact convexHull_mono hS_sub hx_S
        rcases hx_pair with ⟨u, v, _, _, huv, hx_eq⟩
        have h0 := hDetOnSeg hx_p
        have hv_det : det2D (p₁ - p₀) (x - p₀) = v * det2D (p₁ - p₀) (q_star - p₀) := by
          rw [← hx_eq, show u = 1 - v by linarith]
          dsimp [det2D]; ring
        have hv0 : v = 0 := by nlinarith
        have hu1 : u = 1 := by linarith
        simpa [hu1, hv0] using hx_eq.symm
      exact hw_ne ((hPinP0 hw₀.2 hw₀_S).trans (hPinP0 hw₁.2 hw₁_S).symm)
    exact segment_subset_convexHull hp₀_in hp₁_in

  have hBdryActPair : ∀ k : Fin M,
      let p₀ := parabolaPt2D k.val
      let p₁ := parabolaPt2D ((k.val + 1) % M)
      p₀ ≠ p₁ ∧
      ∃ (i₁ : Fin uTris₁.length) (i₂ : Fin uTris₂.length),
        let U₁ := uTris₁[i₁.val]'i₁.isLt
        let U₂ := uTris₂[i₂.val]'i₂.isLt
        (p₀, p₁) ∈ [(U₁.1, U₁.2.1), (U₁.2.1, U₁.2.2), (U₁.2.2, U₁.1)] ∧
        (triInt2D U₁ ∩ triInt2D U₂).Nonempty ∧
        (triHull2D U₁ ∩ triHull2D U₂) ∩ segment ℝ p₀ p₁ = segment ℝ p₀ p₁ := by
    intro k
    dsimp only
    let p₀ := parabolaPt2D k.val
    let p₁ := parabolaPt2D ((k.val + 1) % M)
    have hM3 : 3 ≤ M := hTri₁.1
    have hk_lt : k.val < M := k.isLt
    have hkp1_ne : (k.val + 1) % M ≠ k.val := by
      by_cases hk1 : k.val + 1 < M
      · rw [Nat.mod_eq_of_lt hk1]; omega
      · have hk_eq : k.val + 1 = M := by omega
        rw [hk_eq, Nat.mod_self]; omega
    have hp_ne : p₀ ≠ p₁ := by
      intro hEq
      have hx : (k.val : ℝ) = (((k.val + 1) % M : ℕ) : ℝ) := congrArg Prod.fst hEq
      exact hkp1_ne (Nat.cast_inj.mp hx).symm
    obtain ⟨i₁, he₁, _⟩ := (hTri₁.2.2.2.2.2.2.2.2.1 k).1
    obtain ⟨i₂, he₂, _⟩ := (hTri₂.2.2.2.2.2.2.2.2.1 k).1
    let U₁ := uTris₁[i₁.val]'i₁.isLt
    let U₂ := uTris₂[i₂.val]'i₂.isLt
    have hDet₁ : 0 < det2D (U₁.2.1 - U₁.1) (U₁.2.2 - U₁.1) :=
      (hTri₁.2.2.2.2.2.1 U₁ (List.getElem_mem i₁.isLt)).2.2.2
    have hDet₂ : 0 < det2D (U₂.2.1 - U₂.1) (U₂.2.2 - U₂.1) :=
      (hTri₂.2.2.2.2.2.1 U₂ (List.getElem_mem i₂.isLt)).2.2.2
    let m_k : ℝ × ℝ := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • p₁
    have hm_open : m_k ∈ openSegment ℝ p₀ p₁ :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    let n_L : ℝ × ℝ := (-(p₁.2 - p₀.2), p₁.1 - p₀.1)
    have hnL_pos : 0 < det2D (p₁ - p₀) n_L := hLeftNormalPos hp_ne
    obtain ⟨δ₁, hδ₁_pos, hNudge₁⟩ := hGeom.2.1 U₁ hDet₁ p₀ p₁ he₁ m_k hm_open n_L hnL_pos
    obtain ⟨δ₂, hδ₂_pos, hNudge₂⟩ := hGeom.2.1 U₂ hDet₂ p₀ p₁ he₂ m_k hm_open n_L hnL_pos
    let δ : ℝ := min δ₁ δ₂ / 2
    have hδ_pos : 0 < δ := half_pos (lt_min hδ₁_pos hδ₂_pos)
    have hδ_lt₁ : δ < δ₁ := lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hδ₂_pos)) (min_le_left _ _)
    have hδ_lt₂ : δ < δ₂ := lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hδ₂_pos)) (min_le_right _ _)
    have hNonempty : (triInt2D U₁ ∩ triInt2D U₂).Nonempty :=
      ⟨m_k + δ • n_L, hNudge₁ δ hδ_pos hδ_lt₁, hNudge₂ δ hδ_pos hδ_lt₂⟩
    have hSegEq : (triHull2D U₁ ∩ triHull2D U₂) ∩ segment ℝ p₀ p₁ = segment ℝ p₀ p₁ :=
      Set.inter_eq_right.mpr
        (Set.subset_inter (hEdgeSegSub U₁ p₀ p₁ he₁) (hEdgeSegSub U₂ p₀ p₁ he₂))
    exact ⟨hp_ne, i₁, i₂, he₁, hNonempty, hSegEq⟩

  
  have hMidOnEdges : ∀ (U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (w₀ w₁ : ℝ × ℝ),
      U.1 ∈ parabolaPoly M → U.2.1 ∈ parabolaPoly M → U.2.2 ∈ parabolaPoly M →
      0 < det2D (U.2.1 - U.1) (U.2.2 - U.1) →
      w₀ ∈ triHull2D U → w₁ ∈ triHull2D U →
      let m := (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₁
      m ∉ parabolaPoly M →
      m ∈ triEdges2D U →
      ∃ a_e b_e : ℝ × ℝ,
        (a_e, b_e) ∈ [(U.1, U.2.1), (U.2.1, U.2.2), (U.2.2, U.1)] ∧
        a_e ∈ parabolaPoly M ∧ b_e ∈ parabolaPoly M ∧
        m ∈ openSegment ℝ a_e b_e ∧
        w₀ ∈ segment ℝ a_e b_e ∧
        w₁ ∈ segment ℝ a_e b_e := by
    intro U w₀ w₁ hU1 hU21 hU22 hDetU hw₀ hw₁
    dsimp only
    intro hm_not_C hm_edges
    let m : ℝ × ℝ := (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₁
    have hex_edge : ∃ a_e b_e : ℝ × ℝ,
        (a_e, b_e) ∈ [(U.1, U.2.1), (U.2.1, U.2.2), (U.2.2, U.1)] ∧
        a_e ∈ parabolaPoly M ∧ b_e ∈ parabolaPoly M ∧ m ∈ segment ℝ a_e b_e := by
      rcases hm_edges with (h12 | h23) | h31
      · exact ⟨U.1, U.2.1, List.mem_cons_self, hU1, hU21, h12⟩
      · exact ⟨U.2.1, U.2.2, List.mem_cons_of_mem _ List.mem_cons_self, hU21, hU22, h23⟩
      · exact ⟨U.2.2, U.1,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hU22, hU1, h31⟩
    obtain ⟨a_e, b_e, he, ha_e, hb_e, hm_seg⟩ := hex_edge
    have hm_open : m ∈ openSegment ℝ a_e b_e := by
      rcases hm_seg with ⟨u, v, hu, hv, huv, hm_eq⟩
      have hu_ne : u ≠ 0 := by
        intro hu0
        have hv1 : v = 1 := by linarith
        have hm_b : m = b_e := by simpa [hu0, hv1] using hm_eq.symm
        rw [← hm_b] at hb_e
        exact hm_not_C hb_e
      have hv_ne : v ≠ 0 := by
        intro hv0
        have hu1 : u = 1 := by linarith
        have hm_a : m = a_e := by simpa [hu1, hv0] using hm_eq.symm
        rw [← hm_a] at ha_e
        exact hm_not_C ha_e
      exact ⟨u, v, lt_of_le_of_ne hu hu_ne.symm, lt_of_le_of_ne hv hv_ne.symm, huv, hm_eq⟩
    have hm_hull : m ∈ triHull2D U :=
      (convex_convexHull ℝ ({U.1, U.2.1, U.2.2} : Set (ℝ × ℝ)))
        hw₀ hw₁ (by norm_num) (by norm_num) (by norm_num)
    have hw₀_half := (hGeom.1 U hDetU).2.1 w₀ hw₀ a_e b_e he
    have hw₁_half := (hGeom.1 U hDetU).2.1 w₁ hw₁ a_e b_e he
    have hm_half := (hGeom.1 U hDetU).2.1 m hm_hull a_e b_e he
    have hm_det0 : det2D (b_e - a_e) (m - a_e) = 0 := hm_half.2.mpr hm_seg
    have havg : det2D (b_e - a_e) (m - a_e) =
        (1 / 2) * det2D (b_e - a_e) (w₀ - a_e) + (1 / 2) * det2D (b_e - a_e) (w₁ - a_e) := by
      dsimp [m, det2D]; ring
    have hw₀_det0 : det2D (b_e - a_e) (w₀ - a_e) = 0 := by
      linarith [hw₀_half.1, hw₁_half.1]
    have hw₁_det0 : det2D (b_e - a_e) (w₁ - a_e) = 0 := by
      linarith [hw₀_half.1, hw₁_half.1]
    exact ⟨a_e, b_e, he, ha_e, hb_e, hm_open, hw₀_half.2.mp hw₀_det0, hw₁_half.2.mp hw₁_det0⟩

  have hNudgeOne : ∀ (U_edge U_twin U_int : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))
      (a_e b_e w₀ w₁ : ℝ × ℝ),
      0 < det2D (U_twin.2.1 - U_twin.1) (U_twin.2.2 - U_twin.1) →
      0 < det2D (U_int.2.1 - U_int.1) (U_int.2.2 - U_int.1) →
      (a_e, b_e) ∈ [(U_edge.1, U_edge.2.1), (U_edge.2.1, U_edge.2.2), (U_edge.2.2, U_edge.1)] →
      (b_e, a_e) ∈ [(U_twin.1, U_twin.2.1), (U_twin.2.1, U_twin.2.2), (U_twin.2.2, U_twin.1)] →
      w₀ ≠ w₁ →
      (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₁ ∈ openSegment ℝ a_e b_e →
      (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₁ ∈ triInt2D U_int →
      (triHull2D U_edge ∩ triHull2D U_int) ∩ segment ℝ a_e b_e = segment ℝ w₀ w₁ →
      (∃ κ : ℝ, 0 < κ ∧ w₁ - w₀ = κ • (b_e - a_e)) →
      (triInt2D U_twin ∩ triInt2D U_int).Nonempty ∧
      (triHull2D U_twin ∩ triHull2D U_int) ∩ segment ℝ b_e a_e = segment ℝ w₁ w₀ ∧
      (∃ ρ : ℝ, 0 < ρ ∧ w₀ - w₁ = ρ • (a_e - b_e)) := by
    intro U_edge U_twin U_int a_e b_e w₀ w₁ hDet_twin hDet_int he_edge he_twin hw_ne
      hm_open hm_int hSeg_inter ⟨κ, hκ_pos, hκ_eq⟩
    let m : ℝ × ℝ := (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₁
    have hRev_vec : w₀ - w₁ = κ • (a_e - b_e) := by
      calc w₀ - w₁ = -(w₁ - w₀) := (neg_sub w₁ w₀).symm
        _ = -(κ • (b_e - a_e)) := by rw [hκ_eq]
        _ = κ • -(b_e - a_e) := (smul_neg κ _).symm
        _ = κ • (a_e - b_e) := by rw [neg_sub]
    let n_R : ℝ × ℝ := (-(w₀.2 - w₁.2), w₀.1 - w₁.1)
    have hnR_w : 0 < det2D (w₀ - w₁) n_R := hLeftNormalPos hw_ne.symm
    have hnR_scale : det2D (w₀ - w₁) n_R = κ * det2D (a_e - b_e) n_R := by
      rw [hRev_vec]; dsimp [det2D]; ring
    have hnR_pos : 0 < det2D (a_e - b_e) n_R := by nlinarith
    have hm_open_rev : m ∈ openSegment ℝ b_e a_e := openSegment_symm ℝ a_e b_e ▸ hm_open
    obtain ⟨δ₁, hδ₁_pos, hNudge₁⟩ :=
      hGeom.2.1 U_twin hDet_twin b_e a_e he_twin m hm_open_rev n_R hnR_pos
    have hOpen_int : IsOpen (triInt2D U_int) := (hGeom.1 U_int hDet_int).1
    let ray : ℝ → ℝ × ℝ := fun δ => m + δ • n_R
    have hCont_ray : Continuous ray :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h0_mem : (0 : ℝ) ∈ ray ⁻¹' triInt2D U_int := by
      change m + (0 : ℝ) • n_R ∈ triInt2D U_int
      rw [zero_smul, add_zero]
      exact hm_int
    obtain ⟨δ₂, hδ₂_pos, hBall₂⟩ :=
      Metric.isOpen_iff.mp (hOpen_int.preimage hCont_ray) 0 h0_mem
    let δ : ℝ := min δ₁ δ₂ / 2
    have hδ_pos : 0 < δ := half_pos (lt_min hδ₁_pos hδ₂_pos)
    have hδ_lt₁ : δ < δ₁ := lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hδ₂_pos)) (min_le_left _ _)
    have hδ_lt₂ : δ < δ₂ := lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hδ₂_pos)) (min_le_right _ _)
    have hδ_ball : δ ∈ Metric.ball (0 : ℝ) δ₂ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact hδ_lt₂
    have hNonempty : (triInt2D U_twin ∩ triInt2D U_int).Nonempty :=
      ⟨m + δ • n_R, hNudge₁ δ hδ_pos hδ_lt₁, hBall₂ hδ_ball⟩
    have hSub_edge : segment ℝ a_e b_e ⊆ triHull2D U_edge := hEdgeSegSub U_edge a_e b_e he_edge
    have hSub_twin : segment ℝ b_e a_e ⊆ triHull2D U_twin := hEdgeSegSub U_twin b_e a_e he_twin
    have hSeg_twin : (triHull2D U_twin ∩ triHull2D U_int) ∩ segment ℝ b_e a_e =
        segment ℝ w₁ w₀ := by
      rw [segment_symm ℝ b_e a_e, segment_symm ℝ w₁ w₀, ← hSeg_inter]
      ext x
      constructor
      · rintro ⟨⟨_, hx_int⟩, hx_ab⟩
        exact ⟨⟨hSub_edge hx_ab, hx_int⟩, hx_ab⟩
      · rintro ⟨⟨_, hx_int⟩, hx_ab⟩
        have hx_ba : x ∈ segment ℝ b_e a_e := by rwa [segment_symm ℝ b_e a_e]
        exact ⟨⟨hSub_twin hx_ba, hx_int⟩, hx_ab⟩
    exact ⟨hNonempty, hSeg_twin, κ, hκ_pos, hRev_vec⟩

  have hNudgeTwo : ∀ (U₁_twin U₂_twin : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))
      (a_e b_e w₀ w₁ : ℝ × ℝ),
      0 < det2D (U₁_twin.2.1 - U₁_twin.1) (U₁_twin.2.2 - U₁_twin.1) →
      0 < det2D (U₂_twin.2.1 - U₂_twin.1) (U₂_twin.2.2 - U₂_twin.1) →
      (b_e, a_e) ∈ [(U₁_twin.1, U₁_twin.2.1), (U₁_twin.2.1, U₁_twin.2.2), (U₁_twin.2.2, U₁_twin.1)] →
      (b_e, a_e) ∈ [(U₂_twin.1, U₂_twin.2.1), (U₂_twin.2.1, U₂_twin.2.2), (U₂_twin.2.2, U₂_twin.1)] →
      w₀ ≠ w₁ →
      (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₁ ∈ openSegment ℝ a_e b_e →
      segment ℝ a_e b_e = segment ℝ w₀ w₁ →
      (∃ κ : ℝ, 0 < κ ∧ w₁ - w₀ = κ • (b_e - a_e)) →
      (triInt2D U₁_twin ∩ triInt2D U₂_twin).Nonempty ∧
      (triHull2D U₁_twin ∩ triHull2D U₂_twin) ∩ segment ℝ b_e a_e = segment ℝ w₁ w₀ ∧
      (∃ ρ : ℝ, 0 < ρ ∧ w₀ - w₁ = ρ • (a_e - b_e)) := by
    intro U₁_twin U₂_twin a_e b_e w₀ w₁ hDet₁ hDet₂ he₁ he₂ hw_ne hm_open hSeg_eq
      ⟨κ, hκ_pos, hκ_eq⟩
    let m : ℝ × ℝ := (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₁
    have hRev_vec : w₀ - w₁ = κ • (a_e - b_e) := by
      calc w₀ - w₁ = -(w₁ - w₀) := (neg_sub w₁ w₀).symm
        _ = -(κ • (b_e - a_e)) := by rw [hκ_eq]
        _ = κ • -(b_e - a_e) := (smul_neg κ _).symm
        _ = κ • (a_e - b_e) := by rw [neg_sub]
    let n_R : ℝ × ℝ := (-(w₀.2 - w₁.2), w₀.1 - w₁.1)
    have hnR_w : 0 < det2D (w₀ - w₁) n_R := hLeftNormalPos hw_ne.symm
    have hnR_scale : det2D (w₀ - w₁) n_R = κ * det2D (a_e - b_e) n_R := by
      rw [hRev_vec]; dsimp [det2D]; ring
    have hnR_pos : 0 < det2D (a_e - b_e) n_R := by nlinarith
    have hm_open_rev : m ∈ openSegment ℝ b_e a_e := openSegment_symm ℝ a_e b_e ▸ hm_open
    obtain ⟨δ₁, hδ₁_pos, hNudge₁⟩ :=
      hGeom.2.1 U₁_twin hDet₁ b_e a_e he₁ m hm_open_rev n_R hnR_pos
    obtain ⟨δ₂, hδ₂_pos, hNudge₂⟩ :=
      hGeom.2.1 U₂_twin hDet₂ b_e a_e he₂ m hm_open_rev n_R hnR_pos
    let δ : ℝ := min δ₁ δ₂ / 2
    have hδ_pos : 0 < δ := half_pos (lt_min hδ₁_pos hδ₂_pos)
    have hδ_lt₁ : δ < δ₁ := lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hδ₂_pos)) (min_le_left _ _)
    have hδ_lt₂ : δ < δ₂ := lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hδ₂_pos)) (min_le_right _ _)
    have hNonempty : (triInt2D U₁_twin ∩ triInt2D U₂_twin).Nonempty :=
      ⟨m + δ • n_R, hNudge₁ δ hδ_pos hδ_lt₁, hNudge₂ δ hδ_pos hδ_lt₂⟩
    have hSeg_twin : (triHull2D U₁_twin ∩ triHull2D U₂_twin) ∩ segment ℝ b_e a_e =
        segment ℝ w₁ w₀ := by
      have hInterEq : (triHull2D U₁_twin ∩ triHull2D U₂_twin) ∩ segment ℝ b_e a_e =
          segment ℝ b_e a_e :=
        Set.inter_eq_right.mpr
          (Set.subset_inter (hEdgeSegSub U₁_twin b_e a_e he₁) (hEdgeSegSub U₂_twin b_e a_e he₂))
      rw [hInterEq, segment_symm ℝ b_e a_e, hSeg_eq, segment_symm ℝ w₀ w₁]
    exact ⟨hNonempty, hSeg_twin, κ, hκ_pos, hRev_vec⟩

  
  have hFindPair : ∀ (i₁ : Fin uTris₁.length) (i₂ : Fin uTris₂.length),
      (triInt2D (uTris₁[i₁.val]'i₁.isLt) ∩ triInt2D (uTris₂[i₂.val]'i₂.isLt)).Nonempty →
      ∃ a : Fin pairs.length,
        ParabolaCellConeData M (uTris₁[i₁.val]'i₁.isLt) (uTris₂[i₂.val]'i₂.isLt)
          (W_cell a) (c_cell a) := by
    intro i₁ i₂ hne
    have hmem : (i₁, i₂) ∈ pairs := (hSys.2.2.1 i₁ i₂).mpr hne
    obtain ⟨k_a, hk_a, hk_eq⟩ := List.mem_iff_getElem.mp hmem
    let a : Fin pairs.length := ⟨k_a, hk_a⟩
    have hCone_a := hSys.2.2.2 a
    dsimp only at hCone_a
    have hp1 : uTris₁[(pairs[a.val]'a.isLt).1.val]'(pairs[a.val]'a.isLt).1.isLt =
        uTris₁[i₁.val]'i₁.isLt :=
      congrArg (fun idx : Fin uTris₁.length => uTris₁[idx.val]'idx.isLt)
        (congrArg Prod.fst hk_eq)
    have hp2 : uTris₂[(pairs[a.val]'a.isLt).2.val]'(pairs[a.val]'a.isLt).2.isLt =
        uTris₂[i₂.val]'i₂.isLt :=
      congrArg (fun idx : Fin uTris₂.length => uTris₂[idx.val]'idx.isLt)
        (congrArg Prod.snd hk_eq)
    rw [hp1, hp2] at hCone_a
    exact ⟨a, hCone_a⟩

  refine ⟨?_, ?_⟩
  · 
    intro k
    obtain ⟨hp_ne, i₁, i₂, he₁, hNonempty, hSegEq⟩ := hBdryActPair k
    obtain ⟨a, hCone_a⟩ := hFindPair i₁ i₂ hNonempty
    obtain ⟨j, hj₀, hj₁⟩ := hCellPin hCone_a (List.mem_append_left _ he₁) hp_ne hSegEq
      ⟨1, zero_lt_one, (one_smul ℝ _).symm⟩
    exact ⟨a, j, hj₀, hj₁⟩
  · 
    intro a j
    dsimp only
    intro hNotBdry
    let i₁ : Fin uTris₁.length := (pairs[a.val]'a.isLt).1
    let i₂ : Fin uTris₂.length := (pairs[a.val]'a.isLt).2
    let U₁ := uTris₁[i₁.val]'i₁.isLt
    let U₂ := uTris₂[i₂.val]'i₂.isLt
    have hU₁_mem : U₁ ∈ uTris₁ := List.getElem_mem i₁.isLt
    have hU₂_mem : U₂ ∈ uTris₂ := List.getElem_mem i₂.isLt
    have hVerts₁ := hTri₁.2.2.2.2.2.1 U₁ hU₁_mem
    have hVerts₂ := hTri₂.2.2.2.2.2.1 U₂ hU₂_mem
    have hCone_a : ParabolaCellConeData M U₁ U₂ (W_cell a) (c_cell a) := hSys.2.2.2 a
    let L := (W_cell a).length
    let w₀ := (W_cell a)[j.val]'j.isLt
    let w₁ := (W_cell a)[(j.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
    have hw_ne : w₀ ≠ w₁ := by
      intro hEq
      have hL3 : 3 ≤ L := hCone_a.1
      have hj_lt : j.val < L := j.isLt
      have hj_idx : j.val = (j.val + 1) % L :=
        (List.Nodup.getElem_inj_iff hCone_a.2.1).mp hEq
      by_cases hb : j.val + 1 < L
      · rw [Nat.mod_eq_of_lt hb] at hj_idx; omega
      · have hb' : j.val + 1 = L := by omega
        rw [hb', Nat.mod_self] at hj_idx; omega
    let P_a : Set (ℝ × ℝ) := triHull2D U₁ ∩ triHull2D U₂
    have hw₀_P : w₀ ∈ P_a := (hCone_a.2.2.2.2.1 w₀).mp (List.getElem_mem j.isLt) |>.1
    have hw₁_P : w₁ ∈ P_a :=
      (hCone_a.2.2.2.2.1 w₁).mp (List.getElem_mem (Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) |>.1
    have hw₀_conv : w₀ ∈ convexHull ℝ {p : ℝ × ℝ | p ∈ parabolaPoly M} := by
      rw [← hTri₁.2.2.2.2.1]
      exact Set.mem_biUnion hU₁_mem hw₀_P.1
    have hw₁_conv : w₁ ∈ convexHull ℝ {p : ℝ × ℝ | p ∈ parabolaPoly M} := by
      rw [← hTri₁.2.2.2.2.1]
      exact Set.mem_biUnion hU₁_mem hw₁_P.1
    let m : ℝ × ℝ := (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₁
    have hm_not_C : m ∉ parabolaPoly M := hGeom.2.2.1 w₀ hw₀_conv w₁ hw₁_conv hw_ne
    have hm_seg_w : m ∈ segment ℝ w₀ w₁ :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hm_P : m ∈ P_a :=
      ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _))
        hw₀_P hw₁_P (by norm_num) (by norm_num) (by norm_num)
    have hSubsegAndNotBdry : ∀ {a_e b_e : ℝ × ℝ},
        (a_e, b_e) ∈ [(U₁.1, U₁.2.1), (U₁.2.1, U₁.2.2), (U₁.2.2, U₁.1)] ++
                     [(U₂.1, U₂.2.1), (U₂.2.1, U₂.2.2), (U₂.2.2, U₂.1)] →
        w₀ ∈ segment ℝ a_e b_e → w₁ ∈ segment ℝ a_e b_e →
        (P_a ∩ segment ℝ a_e b_e = segment ℝ w₀ w₁) ∧
        (∃ κ : ℝ, 0 < κ ∧ w₁ - w₀ = κ • (b_e - a_e)) ∧
        (¬ ∃ k : Fin M, a_e = parabolaPt2D k.val ∧ b_e = parabolaPt2D ((k.val + 1) % M)) := by
      intro a_e b_e he hw₀_ab hw₁_ab
      obtain ⟨j₁, ⟨hInter_j1, κ, hκ_pos, hκ_eq⟩, _⟩ :=
        hCone_a.2.2.2.2.2.2.2.1 (a_e, b_e) he
          ⟨w₀, w₁, hw_ne, ⟨hw₀_P, hw₀_ab⟩, ⟨hw₁_P, hw₁_ab⟩⟩
      have hm_ab : m ∈ segment ℝ a_e b_e :=
        (convex_segment a_e b_e) hw₀_ab hw₁_ab (by norm_num) (by norm_num) (by norm_num)
      have hm_j1_seg : m ∈ segment ℝ ((W_cell a)[j₁.val]'j₁.isLt)
          ((W_cell a)[(j₁.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₁.isLt))) := by
        rw [← hInter_j1]
        exact ⟨hm_P, hm_ab⟩
      have hm_j1_hull : m ∈ triHull2D (c_cell a, (W_cell a)[j₁.val]'j₁.isLt,
          (W_cell a)[(j₁.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₁.isLt))) :=
        segment_subset_convexHull (by simp) (by simp) hm_j1_seg
      have hj_eq : j = j₁ := hMidUniq hCone_a j j₁ hm_j1_hull
      subst hj_eq
      refine ⟨hInter_j1, ⟨κ, hκ_pos, hκ_eq⟩, ?_⟩
      rintro ⟨k, rfl, rfl⟩
      have hSub₁ : segment ℝ (parabolaPt2D k.val) (parabolaPt2D ((k.val + 1) % M)) ⊆
          triHull2D U₁ :=
        hBdryAbsorb hTri₁ U₁ hU₁_mem k w₀ w₁ hw_ne ⟨hw₀_P.1, hw₀_ab⟩ ⟨hw₁_P.1, hw₁_ab⟩
      have hSub₂ : segment ℝ (parabolaPt2D k.val) (parabolaPt2D ((k.val + 1) % M)) ⊆
          triHull2D U₂ :=
        hBdryAbsorb hTri₂ U₂ hU₂_mem k w₀ w₁ hw_ne ⟨hw₀_P.2, hw₀_ab⟩ ⟨hw₁_P.2, hw₁_ab⟩
      have hSeg_pw : segment ℝ (parabolaPt2D k.val) (parabolaPt2D ((k.val + 1) % M)) =
          segment ℝ w₀ w₁ := by
        calc segment ℝ (parabolaPt2D k.val) (parabolaPt2D ((k.val + 1) % M))
            = P_a ∩ segment ℝ (parabolaPt2D k.val) (parabolaPt2D ((k.val + 1) % M)) :=
              (Set.inter_eq_right.mpr (Set.subset_inter hSub₁ hSub₂)).symm
          _ = segment ℝ w₀ w₁ := hInter_j1
      obtain ⟨hw₀_eq, hw₁_eq⟩ := hPinSeg (hBdryActPair k).1 hSeg_pw hκ_pos hκ_eq
      exact hNotBdry ⟨k, hw₀_eq, hw₁_eq⟩
    have hm_either : m ∈ triEdges2D U₁ ∨ m ∈ triEdges2D U₂ := by
      obtain ⟨e₀, he₀, hInter_e0, _⟩ := hCone_a.2.2.2.2.2.2.1 j
      have hm_e0 : m ∈ segment ℝ e₀.1 e₀.2 := by
        have hm_both : m ∈ P_a ∩ segment ℝ e₀.1 e₀.2 := hInter_e0.symm ▸ hm_seg_w
        exact hm_both.2
      rcases List.mem_append.mp he₀ with he₁ | he₂
      · exact Or.inl (hEdgeInEdges U₁ e₀.1 e₀.2 he₁ hm_e0)
      · exact Or.inr (hEdgeInEdges U₂ e₀.1 e₀.2 he₂ hm_e0)
    by_cases hm1 : m ∈ triEdges2D U₁
    · by_cases hm2 : m ∈ triEdges2D U₂
      · 
        obtain ⟨a₁, b₁, he₁, ha₁_C, hb₁_C, hm_open₁, hw₀_s1, hw₁_s1⟩ :=
          hMidOnEdges U₁ w₀ w₁ hVerts₁.1 hVerts₁.2.1 hVerts₁.2.2.1 hVerts₁.2.2.2
            hw₀_P.1 hw₁_P.1 hm_not_C hm1
        obtain ⟨a₂, b₂, he₂, ha₂_C, hb₂_C, hm_open₂, hw₀_s2, hw₁_s2⟩ :=
          hMidOnEdges U₂ w₀ w₁ hVerts₂.1 hVerts₂.2.1 hVerts₂.2.2.1 hVerts₂.2.2.2
            hw₀_P.2 hw₁_P.2 hm_not_C hm2
        obtain ⟨hInter₁, ⟨κ₁, hκ₁_pos, hκ₁_eq⟩, hNotBdry₁⟩ :=
          hSubsegAndNotBdry (List.mem_append_left _ he₁) hw₀_s1 hw₁_s1
        obtain ⟨_, ⟨κ₂, hκ₂_pos, hκ₂_eq⟩, _⟩ :=
          hSubsegAndNotBdry (List.mem_append_right _ he₂) hw₀_s2 hw₁_s2
        have hab₁_ne : a₁ ≠ b₁ := by
          intro hEq
          have h0 : w₁ - w₀ = 0 := by rw [hκ₁_eq, hEq, sub_self, smul_zero]
          exact hw_ne (sub_eq_zero.mp h0).symm
        have hPar : b₂ - a₂ = (κ₁ / κ₂) • (b₁ - a₁) := by
          calc b₂ - a₂ = κ₂⁻¹ • (κ₂ • (b₂ - a₂)) := by
                rw [inv_smul_smul₀ (ne_of_gt hκ₂_pos)]
            _ = κ₂⁻¹ • (w₁ - w₀) := by rw [← hκ₂_eq]
            _ = κ₂⁻¹ • (κ₁ • (b₁ - a₁)) := by rw [hκ₁_eq]
            _ = (κ₁ / κ₂) • (b₁ - a₁) := by rw [smul_smul, div_eq_inv_mul]
        obtain ⟨ha_eq, hb_eq⟩ := hParChordEq ha₁_C hb₁_C ha₂_C hb₂_C hab₁_ne
          (openSegment_subset_segment ℝ a₁ b₁ hm_open₁)
          (openSegment_subset_segment ℝ a₂ b₂ hm_open₂)
          ⟨κ₁ / κ₂, div_pos hκ₁_pos hκ₂_pos, hPar⟩
        rw [ha_eq, hb_eq] at he₂
        have hSeg_full : segment ℝ a₁ b₁ = segment ℝ w₀ w₁ := by
          calc segment ℝ a₁ b₁ = P_a ∩ segment ℝ a₁ b₁ :=
                (Set.inter_eq_right.mpr
                  (Set.subset_inter (hEdgeSegSub U₁ a₁ b₁ he₁)
                    (hEdgeSegSub U₂ a₁ b₁ he₂))).symm
            _ = segment ℝ w₀ w₁ := hInter₁
        obtain ⟨i₁', he₁', _⟩ := hTri₁.2.2.2.2.2.2.2.2.2 i₁ a₁ b₁ he₁ hNotBdry₁
        obtain ⟨i₂', he₂', _⟩ := hTri₂.2.2.2.2.2.2.2.2.2 i₂ a₁ b₁ he₂ hNotBdry₁
        let U₁' := uTris₁[i₁'.val]'i₁'.isLt
        let U₂' := uTris₂[i₂'.val]'i₂'.isLt
        have hDet₁' : 0 < det2D (U₁'.2.1 - U₁'.1) (U₁'.2.2 - U₁'.1) :=
          (hTri₁.2.2.2.2.2.1 U₁' (List.getElem_mem i₁'.isLt)).2.2.2
        have hDet₂' : 0 < det2D (U₂'.2.1 - U₂'.1) (U₂'.2.2 - U₂'.1) :=
          (hTri₂.2.2.2.2.2.1 U₂' (List.getElem_mem i₂'.isLt)).2.2.2
        obtain ⟨hNonempty', hSeg', hAlign'⟩ :=
          hNudgeTwo U₁' U₂' a₁ b₁ w₀ w₁ hDet₁' hDet₂' he₁' he₂' hw_ne hm_open₁
            hSeg_full ⟨κ₁, hκ₁_pos, hκ₁_eq⟩
        obtain ⟨a', hCone'⟩ := hFindPair i₁' i₂' hNonempty'
        obtain ⟨j', hj₀', hj₁'⟩ :=
          hCellPin hCone' (List.mem_append_left _ he₁') hw_ne.symm hSeg' hAlign'
        exact ⟨a', j', hj₀', hj₁'⟩
      · 
        have hm_int2 : m ∈ triInt2D U₂ := ⟨hm_P.2, hm2⟩
        obtain ⟨a₁, b₁, he₁, _, _, hm_open₁, hw₀_s1, hw₁_s1⟩ :=
          hMidOnEdges U₁ w₀ w₁ hVerts₁.1 hVerts₁.2.1 hVerts₁.2.2.1 hVerts₁.2.2.2
            hw₀_P.1 hw₁_P.1 hm_not_C hm1
        obtain ⟨hInter₁, hAlign₁, hNotBdry₁⟩ :=
          hSubsegAndNotBdry (List.mem_append_left _ he₁) hw₀_s1 hw₁_s1
        obtain ⟨i₁', he₁', _⟩ := hTri₁.2.2.2.2.2.2.2.2.2 i₁ a₁ b₁ he₁ hNotBdry₁
        let U₁' := uTris₁[i₁'.val]'i₁'.isLt
        have hDet₁' : 0 < det2D (U₁'.2.1 - U₁'.1) (U₁'.2.2 - U₁'.1) :=
          (hTri₁.2.2.2.2.2.1 U₁' (List.getElem_mem i₁'.isLt)).2.2.2
        obtain ⟨hNonempty', hSeg', hAlign'⟩ :=
          hNudgeOne U₁ U₁' U₂ a₁ b₁ w₀ w₁ hDet₁' hVerts₂.2.2.2 he₁ he₁' hw_ne
            hm_open₁ hm_int2 hInter₁ hAlign₁
        obtain ⟨a', hCone'⟩ := hFindPair i₁' i₂ hNonempty'
        obtain ⟨j', hj₀', hj₁'⟩ :=
          hCellPin hCone' (List.mem_append_left _ he₁') hw_ne.symm hSeg' hAlign'
        exact ⟨a', j', hj₀', hj₁'⟩
    · 
      have hm2 : m ∈ triEdges2D U₂ := hm_either.resolve_left hm1
      have hm_int1 : m ∈ triInt2D U₁ := ⟨hm_P.1, hm1⟩
      obtain ⟨a₂, b₂, he₂, _, _, hm_open₂, hw₀_s2, hw₁_s2⟩ :=
        hMidOnEdges U₂ w₀ w₁ hVerts₂.1 hVerts₂.2.1 hVerts₂.2.2.1 hVerts₂.2.2.2
          hw₀_P.2 hw₁_P.2 hm_not_C hm2
      obtain ⟨hInter₂, hAlign₂, hNotBdry₂⟩ :=
        hSubsegAndNotBdry (List.mem_append_right _ he₂) hw₀_s2 hw₁_s2
      have hInter₂_swap : (triHull2D U₂ ∩ triHull2D U₁) ∩ segment ℝ a₂ b₂ = segment ℝ w₀ w₁ := by
        rwa [Set.inter_comm (triHull2D U₂) (triHull2D U₁)]
      obtain ⟨i₂', he₂', _⟩ := hTri₂.2.2.2.2.2.2.2.2.2 i₂ a₂ b₂ he₂ hNotBdry₂
      let U₂' := uTris₂[i₂'.val]'i₂'.isLt
      have hDet₂' : 0 < det2D (U₂'.2.1 - U₂'.1) (U₂'.2.2 - U₂'.1) :=
        (hTri₂.2.2.2.2.2.1 U₂' (List.getElem_mem i₂'.isLt)).2.2.2
      obtain ⟨hNonempty_swap, hSeg_swap, hAlign'⟩ :=
        hNudgeOne U₂ U₂' U₁ a₂ b₂ w₀ w₁ hDet₂' hVerts₁.2.2.2 he₂ he₂' hw_ne
          hm_open₂ hm_int1 hInter₂_swap hAlign₂
      have hNonempty' : (triInt2D U₁ ∩ triInt2D U₂').Nonempty := by
        rwa [Set.inter_comm (triInt2D U₁) (triInt2D U₂')]
      have hSeg' : (triHull2D U₁ ∩ triHull2D U₂') ∩ segment ℝ b₂ a₂ = segment ℝ w₁ w₀ := by
        rwa [Set.inter_comm (triHull2D U₁) (triHull2D U₂')]
      obtain ⟨a', hCone'⟩ := hFindPair i₁ i₂' hNonempty'
      obtain ⟨j', hj₀', hj₁'⟩ :=
        hCellPin hCone' (List.mem_append_right _ he₂') hw_ne.symm hSeg' hAlign'
      exact ⟨a', j', hj₀', hj₁'⟩


theorem parabola_overlay_mesh_and_edge_twins (hCell : ParabolaCellConeSpec)
    (M : ℕ)
    (uTris₁ uTris₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (hCCW : StrictConvexCCW (parabolaPoly M))
    (hTri₁ : IsParabolaChordTri M uTris₁)
    (hTri₂ : IsParabolaChordTri M uTris₂) :
    ∃ (centStart : ℕ) (intParab : List (ℝ × ℝ)) (idxTris : List (ℕ × ℕ × ℕ)),
      ParabolaOverlayMesh M centStart intParab idxTris uTris₁ uTris₂ :=
by
  classical
  have hGeom : ParabolaTriGeomSpec M uTris₁ uTris₂ :=
    parabola_chord_barycentric_nudge_and_active_union M uTris₁ uTris₂ hCCW hTri₁ hTri₂
  have ⟨_, hLeftNudge, _, hBdryHalf, hActNe, hActUnion⟩ := hGeom

  let allPairs : List (Fin uTris₁.length × Fin uTris₂.length) :=
    (List.finRange uTris₁.length).flatMap (fun i₁ =>
      (List.finRange uTris₂.length).map (fun i₂ => (i₁, i₂)))
  let pairs : List (Fin uTris₁.length × Fin uTris₂.length) :=
    allPairs.filter (fun p =>
      decide (triInt2D (uTris₁[p.1.val]'p.1.isLt) ∩
              triInt2D (uTris₂[p.2.val]'p.2.isLt)).Nonempty)

  have hAllPairsMem : ∀ p : Fin uTris₁.length × Fin uTris₂.length, p ∈ allPairs := by
    intro ⟨i₁, i₂⟩
    exact List.mem_flatMap.mpr ⟨i₁, List.mem_finRange i₁,
      List.mem_map.mpr ⟨i₂, List.mem_finRange i₂, rfl⟩⟩

  have hPairsMem : ∀ i₁ : Fin uTris₁.length, ∀ i₂ : Fin uTris₂.length,
      (i₁, i₂) ∈ pairs ↔
        (triInt2D (uTris₁[i₁.val]'i₁.isLt) ∩ triInt2D (uTris₂[i₂.val]'i₂.isLt)).Nonempty := by
    intro i₁ i₂
    simp only [pairs, List.mem_filter, hAllPairsMem (i₁, i₂), true_and, decide_eq_true_eq]

  have hPairsNe : pairs ≠ [] := by
    obtain ⟨i₁, i₂, hne⟩ := hActNe
    exact List.ne_nil_of_mem ((hPairsMem i₁ i₂).mpr hne)

  have hAllPairsNodup : allPairs.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro i₁ _
      exact List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) (List.nodup_finRange uTris₂.length)
    · refine List.Pairwise.imp ?_ (List.nodup_finRange uTris₁.length)
      intro i₁ i₁' hne p hp₁ hp₂
      rcases List.mem_map.mp hp₁ with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hp₂ with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm

  have hPairsNodup : pairs.Nodup := hAllPairsNodup.filter _

  have hCellEx : ∀ a : Fin pairs.length,
      let p := pairs[a.val]'a.isLt
      ∃ (W : List (ℝ × ℝ)) (c_P : ℝ × ℝ),
        ParabolaCellConeData M (uTris₁[p.1.val]'p.1.isLt) (uTris₂[p.2.val]'p.2.isLt) W c_P := by
    intro a
    dsimp only
    let p := pairs[a.val]'a.isLt
    have hp_mem : (p.1, p.2) ∈ pairs := List.getElem_mem a.isLt
    have hne : (triInt2D (uTris₁[p.1.val]'p.1.isLt) ∩
                triInt2D (uTris₂[p.2.val]'p.2.isLt)).Nonempty :=
      (hPairsMem p.1 p.2).mp hp_mem
    obtain ⟨hu1_1, hu1_2, hu1_3, hu1_det⟩ := hTri₁.2.2.2.2.2.1 _ (List.getElem_mem p.1.isLt)
    obtain ⟨hu2_1, hu2_2, hu2_3, hu2_det⟩ := hTri₂.2.2.2.2.2.1 _ (List.getElem_mem p.2.isLt)
    exact hCell M _ _ hTri₁.1 hCCW hu1_1 hu1_2 hu1_3 hu1_det hu2_1 hu2_2 hu2_3 hu2_det hne

  let W_cell : Fin pairs.length → List (ℝ × ℝ) := fun a => Classical.choose (hCellEx a)
  let c_cell : Fin pairs.length → ℝ × ℝ :=
    fun a => Classical.choose (Classical.choose_spec (hCellEx a))
  have hCone : ∀ a : Fin pairs.length,
      let p := pairs[a.val]'a.isLt
      ParabolaCellConeData M (uTris₁[p.1.val]'p.1.isLt) (uTris₂[p.2.val]'p.2.isLt)
        (W_cell a) (c_cell a) :=
    fun a => Classical.choose_spec (Classical.choose_spec (hCellEx a))

  have hSys : IsActiveParabolaCellSystem M uTris₁ uTris₂ pairs W_cell c_cell :=
    ⟨hPairsNe, hPairsNodup, hPairsMem, hCone⟩

  let intCross := overlayIntCross M pairs.length W_cell
  let centStart := intCross.length
  let intParab := overlayIntParab M pairs.length W_cell c_cell
  let R := intParab.length
  let C := parabolaPoly M
  let convC : Set (ℝ × ℝ) := convexHull ℝ {p : ℝ × ℝ | p ∈ C}
  let V := evalIdxVert2D intParab C
  let idxOf := overlayIdxOf M pairs.length W_cell c_cell
  let idxTris := overlayIdxTris M pairs.length W_cell c_cell
  let parabTris := idxTris.map (evalIdxTri2D intParab C)

  obtain ⟨hCentLt, _hR_eq, hIdxNe, hIdxNodup, hIntInConv, hV_cell, hV_bdry,
      hInjV, hTriBounds, hIdxUnpack, hCrossInc, hLocalWedge⟩ :=
    overlay_vertex_table_injectivity_and_local_wedges M uTris₁ uTris₂ pairs W_cell c_cell
      hCCW hTri₁ hTri₂ hSys

  obtain ⟨hBdryExPt, hIntTwinPt⟩ :=
    parabola_overlay_boundary_and_interior_edge_twins M uTris₁ uTris₂ pairs W_cell c_cell
      hCCW hTri₁ hTri₂ hGeom hSys

  have hInjV_nat : ∀ {i j : ℕ}, i < R + M → j < R + M → V i = V j → i = j := by
    intro i j hi hj hEq
    exact congrArg Fin.val (hInjV (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hEq)

  have hTriIdxLt : ∀ t ∈ idxTris, t.1 < R + M ∧ t.2.1 < R + M ∧ t.2.2 < R + M := by
    intro t ht
    obtain ⟨_, ht1, ht21, ht22, _⟩ := hTriBounds t ht
    dsimp only [R, intParab, centStart, intCross]
    refine ⟨by omega, ?_, ?_⟩
    · rcases ht21 with h | h <;> omega
    · rcases ht22 with h | h <;> omega

  have hCellTriMem : ∀ (a : Fin pairs.length) (j : Fin (W_cell a).length),
      let w₀ := (W_cell a)[j.val]'j.isLt
      let w₁ := (W_cell a)[(j.val + 1) % (W_cell a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
      let t : ℕ × ℕ × ℕ := (centStart + a.val, idxOf w₀, idxOf w₁)
      t ∈ idxTris ∧
      evalIdxTri2D intParab C t = (c_cell a, w₀, w₁) ∧
      (c_cell a, w₀, w₁) ∈ (List.finRange (W_cell a).length).map (fun r =>
        (c_cell a, (W_cell a)[r.val]'r.isLt,
         (W_cell a)[(r.val + 1) % (W_cell a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) := by
    intro a j w₀ w₁ t
    have hw₀ : w₀ ∈ W_cell a := List.getElem_mem j.isLt
    have hw₁ : w₁ ∈ W_cell a := List.getElem_mem (Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [idxTris, overlayIdxTris, centStart, intCross, idxOf, w₀, w₁, t]
      exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a,
        List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
    · dsimp only [evalIdxTri2D, t, intParab, C, centStart, intCross, idxOf]
      rw [(hV_cell a).1, ((hV_cell a).2 w₀ hw₀).1, ((hV_cell a).2 w₁ hw₁).1]
    · exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩

  have hSubCell : ∀ t ∈ idxTris,
      ∃ u₁ ∈ uTris₁, ∃ u₂ ∈ uTris₂,
        triHull2D (evalIdxTri2D intParab C t) ⊆ triHull2D u₁ ∩ triHull2D u₂ := by
    intro t ht
    obtain ⟨a, j, _, hEval⟩ := hIdxUnpack t ht
    let p := pairs[a.val]'a.isLt
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hCellUnion, _⟩ := hCone a
    refine ⟨uTris₁[p.1.val]'p.1.isLt, List.getElem_mem p.1.isLt,
            uTris₂[p.2.val]'p.2.isLt, List.getElem_mem p.2.isLt, ?_⟩
    rw [hEval, ← hCellUnion]
    exact Set.subset_biUnion_of_mem (hCellTriMem a j).2.2

  have hTriDet : ∀ t ∈ idxTris,
      let τ := evalIdxTri2D intParab C t
      0 < det2D (τ.2.1 - τ.1) (τ.2.2 - τ.1) := by
    intro t ht
    dsimp only
    obtain ⟨a, j, _, hEval⟩ := hIdxUnpack t ht
    obtain ⟨_, _, _, _, _, _, _, _, hCellDet, _, _, _⟩ := hCone a
    rw [hEval]
    exact hCellDet _ (hCellTriMem a j).2.2

  have hDisjIdx : ∀ {t₁ t₂ : ℕ × ℕ × ℕ}, t₁ ∈ idxTris → t₂ ∈ idxTris → t₁ ≠ t₂ →
      Disjoint (triInt2D (evalIdxTri2D intParab C t₁))
               (triInt2D (evalIdxTri2D intParab C t₂)) := by
    intro t₁ t₂ ht₁ ht₂ hne
    obtain ⟨a₁, j₁, hEq₁, hEval₁⟩ := hIdxUnpack t₁ ht₁
    obtain ⟨a₂, j₂, hEq₂, hEval₂⟩ := hIdxUnpack t₂ ht₂
    rw [hEval₁, hEval₂]
    by_cases ha : a₁ = a₂
    · subst ha
      have hj_ne : j₁ ≠ j₂ := by
        intro hj
        subst hj
        exact hne (hEq₁.trans hEq₂.symm)
      obtain ⟨_, _, _, _, _, _, _, _, _, hCellPW, _, _⟩ := hCone a₁
      rw [List.pairwise_map] at hCellPW
      let i₁' : Fin (List.finRange (W_cell a₁).length).length :=
        ⟨j₁.val, by simpa only [List.length_finRange] using j₁.isLt⟩
      let i₂' : Fin (List.finRange (W_cell a₁).length).length :=
        ⟨j₂.val, by simpa only [List.length_finRange] using j₂.isLt⟩
      have hi_ne : i₁' ≠ i₂' := fun h => hj_ne (Fin.ext (Fin.mk.inj h))
      have hget₁ : (List.finRange (W_cell a₁).length).get i₁' = j₁ := by
        simp [i₁']
      have hget₂ : (List.finRange (W_cell a₁).length).get i₂' = j₂ := by
        simp [i₂']
      rcases lt_or_gt_of_ne hi_ne with hlt | hgt
      · have hd := hCellPW.rel_get_of_lt hlt
        rwa [hget₁, hget₂] at hd
      · have hd := (hCellPW.rel_get_of_lt hgt).symm
        rwa [hget₂, hget₁] at hd
    · have hp_ne : pairs[a₁.val]'a₁.isLt ≠ pairs[a₂.val]'a₂.isLt := by
        intro hp
        have hval : a₁.val = a₂.val := (List.Nodup.getElem_inj_iff hPairsNodup).mp hp
        exact ha (Fin.ext hval)
      let p₁ := pairs[a₁.val]'a₁.isLt
      let p₂ := pairs[a₂.val]'a₂.isLt
      have hp_pair_ne : (p₁.1, p₁.2) ≠ (p₂.1, p₂.2) := hp_ne
      exact (active_cell_pair_intersection_and_conforming M uTris₁ uTris₂ hCCW hTri₁ hTri₂ hGeom
        p₁.1 p₂.1 p₁.2 p₂.2 hp_pair_ne (W_cell a₁) (W_cell a₂) (c_cell a₁) (c_cell a₂)
        (hCone a₁) (hCone a₂) j₁ j₂).1

  have hInterPt : ∀ {t₁ t₂ : ℕ × ℕ × ℕ}, t₁ ∈ idxTris → t₂ ∈ idxTris →
      let τ₁ := evalIdxTri2D intParab C t₁
      let τ₂ := evalIdxTri2D intParab C t₂
      triHull2D τ₁ ∩ triHull2D τ₂ =
        convexHull ℝ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set (ℝ × ℝ)) ∩ {τ₂.1, τ₂.2.1, τ₂.2.2}) := by
    intro t₁ t₂ ht₁ ht₂
    dsimp only
    obtain ⟨a₁, j₁, _, hEval₁⟩ := hIdxUnpack t₁ ht₁
    obtain ⟨a₂, j₂, _, hEval₂⟩ := hIdxUnpack t₂ ht₂
    rw [hEval₁, hEval₂]
    by_cases ha : a₁ = a₂
    · subst ha
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hCellInter⟩ := hCone a₁
      exact hCellInter j₁ j₂
    · have hp_ne : pairs[a₁.val]'a₁.isLt ≠ pairs[a₂.val]'a₂.isLt := by
        intro hp
        have hval : a₁.val = a₂.val := (List.Nodup.getElem_inj_iff hPairsNodup).mp hp
        exact ha (Fin.ext hval)
      let p₁ := pairs[a₁.val]'a₁.isLt
      let p₂ := pairs[a₂.val]'a₂.isLt
      have hp_pair_ne : (p₁.1, p₁.2) ≠ (p₂.1, p₂.2) := hp_ne
      exact (active_cell_pair_intersection_and_conforming M uTris₁ uTris₂ hCCW hTri₁ hTri₂ hGeom
        p₁.1 p₂.1 p₁.2 p₂.2 hp_pair_ne (W_cell a₁) (W_cell a₂) (c_cell a₁) (c_cell a₂)
        (hCone a₁) (hCone a₂) j₁ j₂).2

  have hInterIdx : ∀ t₁ ∈ idxTris, ∀ t₂ ∈ idxTris,
      triHull2D (evalIdxTri2D intParab C t₁) ∩ triHull2D (evalIdxTri2D intParab C t₂) =
        convexHull ℝ (V '' (({t₁.1, t₁.2.1, t₁.2.2} : Set ℕ) ∩ {t₂.1, t₂.2.1, t₂.2.2})) := by
    intro t₁ ht₁ t₂ ht₂
    rw [hInterPt ht₁ ht₂]
    congr 1
    let S₁ : Set ℕ := {t₁.1, t₁.2.1, t₁.2.2}
    let S₂ : Set ℕ := {t₂.1, t₂.2.1, t₂.2.2}
    have hS₁_lt : ∀ idx ∈ S₁, idx < R + M := by
      obtain ⟨h1, h21, h22⟩ := hTriIdxLt t₁ ht₁
      rintro idx (rfl | rfl | rfl) <;> assumption
    have hS₂_lt : ∀ idx ∈ S₂, idx < R + M := by
      obtain ⟨h1, h21, h22⟩ := hTriIdxLt t₂ ht₂
      rintro idx (rfl | rfl | rfl) <;> assumption
    have hImgEq : V '' (S₁ ∩ S₂) = (V '' S₁) ∩ (V '' S₂) := by
      ext p
      constructor
      · rintro ⟨idx, ⟨h1, h2⟩, rfl⟩
        exact ⟨Set.mem_image_of_mem V h1, Set.mem_image_of_mem V h2⟩
      · rintro ⟨⟨idx₁, h1, rfl⟩, ⟨idx₂, h2, hEq⟩⟩
        have h12 : idx₂ = idx₁ := hInjV_nat (hS₂_lt idx₂ h2) (hS₁_lt idx₁ h1) hEq
        exact ⟨idx₁, ⟨h1, h12 ▸ h2⟩, rfl⟩
    rw [hImgEq]
    simp [S₁, S₂, evalIdxTri2D, V]

  have hConfParab : IsConforming2DTriList parabTris := by
    refine ⟨fun h => hIdxNe (List.map_eq_nil_iff.mp h), ?_, ?_, ?_⟩
    · intro τ hτ
      rcases List.mem_map.mp hτ with ⟨t, ht, rfl⟩
      exact hTriDet t ht
    · rw [List.pairwise_map]
      exact List.Pairwise.imp_of_mem (fun {t₁ t₂} ht₁ ht₂ hne => hDisjIdx ht₁ ht₂ hne) hIdxNodup
    · intro τ₁ hτ₁ τ₂ hτ₂
      rcases List.mem_map.mp hτ₁ with ⟨t₁, ht₁, rfl⟩
      rcases List.mem_map.mp hτ₂ with ⟨t₂, ht₂, rfl⟩
      exact hInterPt ht₁ ht₂

  have hUnionParab : (⋃ τ ∈ parabTris, triHull2D τ) = convC := by
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨τ, hτ, hxτ⟩
      rcases List.mem_map.mp hτ with ⟨t, ht, rfl⟩
      obtain ⟨u₁, hu₁, _, _, hSub⟩ := hSubCell t ht
      have hxu₁ : x ∈ triHull2D u₁ := (hSub hxτ).1
      dsimp only [convC, C]
      rw [← hTri₁.2.2.2.2.1]
      exact Set.mem_biUnion hu₁ hxu₁
    · intro x hx
      dsimp only [convC, C] at hx
      rw [← hActUnion] at hx
      rcases Set.mem_iUnion₂.mp hx with ⟨q, hq_act, hxq⟩
      have hq_mem : (q.1, q.2) ∈ pairs := (hPairsMem q.1 q.2).mpr hq_act
      obtain ⟨k_a, hk_a, hk_eq⟩ := List.mem_iff_getElem.mp hq_mem
      let a : Fin pairs.length := ⟨k_a, hk_a⟩
      have hpa : pairs[a.val]'a.isLt = q := hk_eq
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hCellUnion, _⟩ := hCone a
      have hxq' : x ∈ triHull2D (uTris₁[(pairs[a.val]'a.isLt).1.val]'(pairs[a.val]'a.isLt).1.isLt) ∩
                      triHull2D (uTris₂[(pairs[a.val]'a.isLt).2.val]'(pairs[a.val]'a.isLt).2.isLt) := by
        simpa only [hpa] using hxq
      rw [← hCellUnion] at hxq'
      rcases Set.mem_iUnion₂.mp hxq' with ⟨τ, hτ_cell, hxτ⟩
      rcases List.mem_map.mp hτ_cell with ⟨j, _, rfl⟩
      obtain ⟨ht_mem, ht_eval, _⟩ := hCellTriMem a j
      rw [← ht_eval] at hxτ
      exact Set.mem_biUnion (List.mem_map_of_mem ht_mem) hxτ

  have hSameUniq : ∀ {c₁ c₂ u v : ℕ},
      (c₁, u, v) ∈ idxTris → (c₂, u, v) ∈ idxTris → c₁ = c₂ := by
    intro c₁ c₂ u v ht₁ ht₂
    by_contra hc_ne
    have ht_ne : (c₁, u, v) ≠ (c₂, u, v) := fun h => hc_ne (Prod.mk.inj h).1
    have hDisj := hDisjIdx ht₁ ht₂ ht_ne
    obtain ⟨_, hu_lt, hv_lt⟩ := hTriIdxLt (c₁, u, v) ht₁
    have huv_ne : u ≠ v := (hTriBounds (c₁, u, v) ht₁).2.2.2.2
    let x := V u
    let y := V v
    have hxy_ne : x ≠ y := fun h => huv_ne (hInjV_nat hu_lt hv_lt h)
    let m : ℝ × ℝ := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
    have hm_open : m ∈ openSegment ℝ x y :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    let n_L : ℝ × ℝ := (-(y.2 - x.2), y.1 - x.1)
    have hn_pos : 0 < det2D (y - x) n_L := by
      have hsq : det2D (y - x) n_L = (y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2 := by
        dsimp [det2D, n_L]
        ring
      rw [hsq]
      by_cases hx1 : x.1 = y.1
      · have hx2 : x.2 ≠ y.2 := fun h2 => hxy_ne (Prod.ext hx1 h2)
        have hpos2 : 0 < (y.2 - x.2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hx2))
        linarith [sq_nonneg (y.1 - x.1)]
      · have hpos1 : 0 < (y.1 - x.1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hx1))
        linarith [sq_nonneg (y.2 - x.2)]
    let τ₁ := evalIdxTri2D intParab C (c₁, u, v)
    let τ₂ := evalIdxTri2D intParab C (c₂, u, v)
    have hxy_edge₁ : (x, y) ∈ [(τ₁.1, τ₁.2.1), (τ₁.2.1, τ₁.2.2), (τ₁.2.2, τ₁.1)] :=
      List.mem_cons_of_mem _ List.mem_cons_self
    have hxy_edge₂ : (x, y) ∈ [(τ₂.1, τ₂.2.1), (τ₂.2.1, τ₂.2.2), (τ₂.2.2, τ₂.1)] :=
      List.mem_cons_of_mem _ List.mem_cons_self
    obtain ⟨δ₁, hδ₁_pos, hNudge₁⟩ :=
      hLeftNudge τ₁ (hTriDet (c₁, u, v) ht₁) x y hxy_edge₁ m hm_open n_L hn_pos
    obtain ⟨δ₂, hδ₂_pos, hNudge₂⟩ :=
      hLeftNudge τ₂ (hTriDet (c₂, u, v) ht₂) x y hxy_edge₂ m hm_open n_L hn_pos
    let δ := min δ₁ δ₂ / 2
    have hδ_pos : 0 < δ := half_pos (lt_min hδ₁_pos hδ₂_pos)
    have hδ_lt₁ : δ < δ₁ := lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hδ₂_pos)) (min_le_left _ _)
    have hδ_lt₂ : δ < δ₂ := lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hδ₂_pos)) (min_le_right _ _)
    exact Set.disjoint_left.mp hDisj (hNudge₁ δ hδ_pos hδ_lt₁) (hNudge₂ δ hδ_pos hδ_lt₂)

  have hBdryUniq : ∀ k : Fin M,
      (∃! c : ℕ, (c, R + k.val, R + (k.val + 1) % M) ∈ idxTris) ∧
      ∀ c : ℕ, (c, R + (k.val + 1) % M, R + k.val) ∉ idxTris := by
    intro k
    have hM_pos : 0 < M := Nat.zero_lt_of_lt k.isLt
    let kp1 : Fin M := ⟨(k.val + 1) % M, Nat.mod_lt _ hM_pos⟩
    have hIdx_k : idxOf (parabolaPt2D k.val) = R + k.val := (hV_bdry k).2
    have hIdx_kp1 : idxOf (parabolaPt2D ((k.val + 1) % M)) = R + (k.val + 1) % M :=
      (hV_bdry kp1).2
    refine ⟨?_, ?_⟩
    · obtain ⟨a, j, hw₀_eq, hw₁_eq⟩ := hBdryExPt k
      have ht_mem :
          (centStart + a.val,
           idxOf ((W_cell a)[j.val]'j.isLt),
           idxOf ((W_cell a)[(j.val + 1) % (W_cell a).length]'(Nat.mod_lt _
             (Nat.zero_lt_of_lt j.isLt)))) ∈ idxTris :=
        (hCellTriMem a j).1
      rw [hw₀_eq, hw₁_eq, hIdx_k, hIdx_kp1] at ht_mem
      exact ⟨centStart + a.val, ht_mem, fun c' hc' => hSameUniq hc' ht_mem⟩
    · intro c ht_rev
      have hc_lt : c < intParab.length := (hTriBounds _ ht_rev).2.1
      have hVc_eq : V c = intParab.getD c (0, 0) := by
        dsimp only [V, evalIdxVert2D]
        simp only [hc_lt, ↓reduceIte]
      have hVc_conv : V c ∈ convC := by
        rw [hVc_eq]
        exact hIntInConv c hc_lt
      let p₀ := parabolaPt2D k.val
      let p₁ := parabolaPt2D kp1.val
      have hV_k : V (R + k.val) = p₀ := (hV_bdry k).1
      have hV_kp1 : V (R + kp1.val) = p₁ := (hV_bdry kp1).1
      have hHalf : 0 ≤ det2D (p₁ - p₀) (V c - p₀) := hBdryHalf k (V c) hVc_conv
      have hDetPos := hTriDet _ ht_rev
      change 0 < det2D (V (R + kp1.val) - V c) (V (R + k.val) - V c) at hDetPos
      rw [hV_kp1, hV_k] at hDetPos
      have hSumZero : det2D (p₁ - V c) (p₀ - V c) + det2D (p₁ - p₀) (V c - p₀) = 0 := by
        dsimp [det2D, p₀, p₁]
        ring
      linarith

  have hIntTwin : ∀ c u v : ℕ, (c, u, v) ∈ idxTris →
      (¬ ∃ k : Fin M, u = R + k.val ∧ v = R + (k.val + 1) % M) →
      ∃! c' : ℕ, (c', v, u) ∈ idxTris := by
    intro c u v ht hNotBdry
    obtain ⟨a, j, hEq, _⟩ := hIdxUnpack (c, u, v) ht
    have hu_eq : u = idxOf ((W_cell a)[j.val]'j.isLt) := (Prod.mk.inj (Prod.mk.inj hEq).2).1
    have hv_eq : v = idxOf ((W_cell a)[(j.val + 1) % (W_cell a).length]'(Nat.mod_lt _
        (Nat.zero_lt_of_lt j.isLt))) := (Prod.mk.inj (Prod.mk.inj hEq).2).2
    have hNotBdryPt : ¬ ∃ k : Fin M,
        (W_cell a)[j.val]'j.isLt = parabolaPt2D k.val ∧
        (W_cell a)[(j.val + 1) % (W_cell a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
          parabolaPt2D ((k.val + 1) % M) := by
      rintro ⟨k, hk₀, hk₁⟩
      let kp1 : Fin M := ⟨(k.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      have hIdx_k : idxOf (parabolaPt2D k.val) = R + k.val := (hV_bdry k).2
      have hIdx_kp1 : idxOf (parabolaPt2D ((k.val + 1) % M)) = R + (k.val + 1) % M :=
        (hV_bdry kp1).2
      apply hNotBdry
      refine ⟨k, ?_, ?_⟩
      · rw [hu_eq, hk₀, hIdx_k]
      · rw [hv_eq, hk₁, hIdx_kp1]
    obtain ⟨a', j', hw₀', hw₁'⟩ := hIntTwinPt a j hNotBdryPt
    have ht'_mem :
        (centStart + a'.val,
         idxOf ((W_cell a')[j'.val]'j'.isLt),
         idxOf ((W_cell a')[(j'.val + 1) % (W_cell a').length]'(Nat.mod_lt _
           (Nat.zero_lt_of_lt j'.isLt)))) ∈ idxTris :=
      (hCellTriMem a' j').1
    rw [hw₀', hw₁', ← hv_eq, ← hu_eq] at ht'_mem
    exact ⟨centStart + a'.val, ht'_mem, fun c'' hc'' => hSameUniq hc'' ht'_mem⟩

  exact ⟨centStart, intParab, idxTris,
    hTri₁.1, hCentLt, hIdxNe, hIdxNodup, hIntInConv, hTriBounds,
    hSubCell, hInjV, hConfParab, hInterIdx, hUnionParab,
    hBdryUniq, hIntTwin, hCrossInc, hLocalWedge⟩


theorem parabola_overlay_vertex_link_fans (M centStart : ℕ)
    (intParab : List (ℝ × ℝ))
    (idxTris : List (ℕ × ℕ × ℕ))
    (uTris₁ uTris₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (hCCW : StrictConvexCCW (parabolaPoly M))
    (hMesh : ParabolaOverlayMesh M centStart intParab idxTris uTris₁ uTris₂) :
    let R := intParab.length
    (∀ w : ℕ, w < centStart →
      ∃ (fanV fanC : List ℕ) (hlen : fanV.length = fanC.length),
        3 ≤ fanC.length ∧ fanV.Nodup ∧ fanC.Nodup ∧
        ∀ c a b : ℕ, ((c, a, b) ∈ idxTris ∧ (a = w ∨ b = w)) ↔
          ∃ j : Fin fanC.length,
            let x := fanV[j.val]'(Nat.lt_of_lt_of_eq j.isLt hlen.symm)
            let y := fanV[(j.val + 1) % fanC.length]'(Nat.lt_of_lt_of_eq
              (Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) hlen.symm)
            let cj := fanC[j.val]'j.isLt
            (c = cj ∧ a = w ∧ b = x) ∨ (c = cj ∧ a = y ∧ b = w)) ∧
    (∀ k : Fin M,
      ∃ (fanV fanC : List ℕ) (hlen : fanV.length = fanC.length + 1),
        1 ≤ fanC.length ∧ fanV.Nodup ∧ fanC.Nodup ∧
        fanV[0]'(Nat.lt_of_lt_of_eq (Nat.zero_lt_succ _) hlen.symm) =
          R + (k.val + 1) % M ∧
        fanV[fanC.length]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) hlen.symm) =
          R + (k.val + M - 1) % M ∧
        ∀ c a b : ℕ, ((c, a, b) ∈ idxTris ∧ (a = R + k.val ∨ b = R + k.val)) ↔
          ∃ j : Fin fanC.length,
            let x := fanV[j.val]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt j.isLt) hlen.symm)
            let y := fanV[j.val + 1]'(Nat.lt_of_lt_of_eq (Nat.succ_lt_succ j.isLt) hlen.symm)
            let cj := fanC[j.val]'j.isLt
            (c = cj ∧ a = R + k.val ∧ b = x) ∨ (c = cj ∧ a = y ∧ b = R + k.val)) :=
by
  classical
  let _ := hCCW
  intro R

  
  have hBaryMemHull : ∀ (a b c : ℝ × ℝ) (α β γ : ℝ),
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      α • a + β • b + γ • c ∈ triHull2D (a, b, c) := by
    intro a b c α β γ hα hβ hγ hsum
    have ha : a ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
    have hb : b ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
    have hc : c ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
    have hConv : Convex ℝ (triHull2D (a, b, c)) := convex_convexHull ℝ _
    by_cases hbc : β + γ = 0
    · have hβ0 : β = 0 := by linarith
      have hγ0 : γ = 0 := by linarith
      have hα1 : α = 1 := by linarith
      simpa [hα1, hβ0, hγ0] using ha
    · have hbc_pos : 0 < β + γ := lt_of_le_of_ne (by linarith) (Ne.symm hbc)
      let q_bc : ℝ × ℝ := (β / (β + γ)) • b + (γ / (β + γ)) • c
      have hq_mem : q_bc ∈ triHull2D (a, b, c) :=
        hConv hb hc (div_nonneg hβ hbc_pos.le) (div_nonneg hγ hbc_pos.le)
          (by field_simp [hbc_pos.ne'])
      have hcomb : α • a + β • b + γ • c = α • a + (β + γ) • q_bc := by
        dsimp only [q_bc]
        rw [smul_add, smul_smul, smul_smul,
            mul_div_cancel₀ _ hbc_pos.ne', mul_div_cancel₀ _ hbc_pos.ne', add_assoc]
      rw [hcomb]
      exact hConv ha hq_mem hα hbc_pos.le (by linarith)

  
  have hCycleCover : ∀ (L : ℕ) (hL : 0 < L) (p₀ : ℝ × ℝ) (u m : Fin L → ℝ × ℝ),
      (∀ j : Fin L, 0 < det2D (u j - p₀) (u ⟨(j.val + 1) % L, Nat.mod_lt _ hL⟩ - p₀)) →
      (∀ j : Fin L, 0 < det2D (u j - p₀) (m j - p₀)) →
      (∀ j : Fin L, 0 < det2D (m j - p₀) (u ⟨(j.val + 1) % L, Nat.mod_lt _ hL⟩ - p₀)) →
      3 ≤ L ∧
      ∀ z : ℝ × ℝ, z ≠ 0 →
        ∃ (j : Fin L) (δ₀ : ℝ), 0 < δ₀ ∧
          ((∀ δ ∈ Set.Ioc (0 : ℝ) δ₀, p₀ + δ • z ∈ triHull2D (m j, p₀, u j)) ∨
           (∀ δ ∈ Set.Ioc (0 : ℝ) δ₀,
              p₀ + δ • z ∈ triHull2D (m j, u ⟨(j.val + 1) % L, Nat.mod_lt _ hL⟩, p₀))) := by
    intro L hL p₀ u m hTurn hMid₁ hMid₂
    let v : Fin L → ℝ × ℝ := fun j => u j - p₀
    let w : Fin L → ℝ × ℝ := fun j => m j - p₀
    let nxt : Fin L → Fin L := fun j => ⟨(j.val + 1) % L, Nat.mod_lt _ hL⟩
    have hDetSelf : ∀ a : ℝ × ℝ, det2D a a = 0 := fun a => by simp [det2D]; ring
    have hDetSkew : ∀ a b : ℝ × ℝ, det2D b a = -det2D a b := fun a b => by simp [det2D]; ring
    have hL3 : 3 ≤ L := by
      by_contra hlt3
      rcases (show L = 1 ∨ L = 2 by omega) with rfl | rfl
      · let j₀ : Fin 1 := ⟨0, by omega⟩
        have hnxt0 : nxt j₀ = j₀ := Subsingleton.elim _ _
        have ht : 0 < det2D (v j₀) (v (nxt j₀)) := hTurn j₀
        rw [hnxt0, hDetSelf] at ht
        linarith
      · let j₀ : Fin 2 := ⟨0, by omega⟩
        let j₁ : Fin 2 := ⟨1, by omega⟩
        have hnxt0 : nxt j₀ = j₁ := by apply Fin.ext; norm_num [nxt, j₀, j₁]
        have hnxt1 : nxt j₁ = j₀ := by apply Fin.ext; norm_num [nxt, j₀, j₁]
        have ht0 : 0 < det2D (v j₀) (v (nxt j₀)) := hTurn j₀
        have ht1 : 0 < det2D (v j₁) (v (nxt j₁)) := hTurn j₁
        rw [hnxt0] at ht0
        rw [hnxt1, hDetSkew] at ht1
        linarith
    have hGP : ∀ z a b c : ℝ × ℝ,
        det2D z b * det2D a c = det2D z a * det2D b c + det2D z c * det2D a b :=
      fun z a b c => by simp [det2D]; ring
    have hAddOneMod : ∀ a : ℕ, (a % L + 1) % L = (a + 1) % L := fun a => by
      rw [Nat.add_mod a 1 L, Nat.mod_eq_of_lt (show 1 < L by omega)]
    have hPosHalfImp : ∀ z : ℝ × ℝ, ¬ (∀ j : Fin L, 0 < det2D z (v j)) := by
      intro z hAllPos
      let idx : ℕ → Fin L := fun k => ⟨k % L, Nat.mod_lt _ hL⟩
      have hIdxSucc : ∀ k : ℕ, nxt (idx k) = idx (k + 1) := fun k => Fin.ext (hAddOneMod k)
      have hInd : ∀ n : ℕ, 0 < det2D (v (idx 0)) (v (idx (n + 1))) := by
        intro n
        induction n with
        | zero =>
          rw [← hIdxSucc 0]
          exact hTurn (idx 0)
        | succ r ih =>
          have hStep : 0 < det2D (v (idx (r + 1))) (v (idx (r + 2))) := by
            rw [← hIdxSucc (r + 1)]
            exact hTurn (idx (r + 1))
          have hgp := hGP z (v (idx 0)) (v (idx (r + 1))) (v (idx (r + 2)))
          have hz0 := hAllPos (idx 0)
          have hz1 := hAllPos (idx (r + 1))
          have hz2 := hAllPos (idx (r + 2))
          nlinarith
      have hL_ind := hInd (L - 1)
      rw [show L - 1 + 1 = L by omega] at hL_ind
      have hIdxL : idx L = idx 0 := by apply Fin.ext; simp [idx]
      rw [hIdxL, hDetSelf] at hL_ind
      linarith
    have hNonnegImp : ∀ z : ℝ × ℝ, z ≠ 0 → ¬ (∀ j : Fin L, 0 ≤ det2D z (v j)) := by
      intro z hz hAllNonneg
      have hNotAllPos := hPosHalfImp z
      push Not at hNotAllPos
      obtain ⟨j₀, hj₀_le⟩ := hNotAllPos
      have hj₀_zero : det2D z (v j₀) = 0 := le_antisymm hj₀_le (hAllNonneg j₀)
      have hv0_ne : v j₀ ≠ 0 := by
        intro hv0
        have ht : 0 < det2D (v j₀) (v (nxt j₀)) := hTurn j₀
        rw [hv0] at ht
        simp [det2D] at ht
      have hCollin : ∃ κ : ℝ, z = κ • v j₀ := by
        by_cases hx : (v j₀).1 ≠ 0
        · refine ⟨z.1 / (v j₀).1, ?_⟩
          ext
          · simp [div_mul_cancel₀ _ hx]
          · dsimp [det2D] at hj₀_zero
            simp only [Prod.smul_snd, smul_eq_mul]
            field_simp [hx]
            linarith
        · push Not at hx
          have hy : (v j₀).2 ≠ 0 := fun hy0 => hv0_ne (Prod.ext hx hy0)
          refine ⟨z.2 / (v j₀).2, ?_⟩
          dsimp [det2D] at hj₀_zero
          rw [hx, mul_zero, sub_zero] at hj₀_zero
          have hz1 : z.1 = 0 := (mul_eq_zero.mp hj₀_zero).resolve_right hy
          ext
          · simp [hz1, hx]
          · simp [div_mul_cancel₀ _ hy]
      obtain ⟨κ, hκ_eq⟩ := hCollin
      have hκ_ne : κ ≠ 0 := by
        intro hκ0
        apply hz
        rw [hκ_eq, hκ0, zero_smul]
      let j_prev : Fin L := ⟨(j₀.val + L - 1) % L, Nat.mod_lt _ hL⟩
      have hnxt_prev : nxt j_prev = j₀ := by
        apply Fin.ext
        dsimp [nxt, j_prev]
        rw [hAddOneMod, show j₀.val + L - 1 + 1 = j₀.val + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt j₀.isLt]
      have hDetSmul : ∀ (c : ℝ) (a b : ℝ × ℝ), det2D (c • a) b = c * det2D a b :=
        fun c a b => by simp [det2D]; ring
      have h1 : 0 ≤ κ * det2D (v j₀) (v (nxt j₀)) := by
        rw [← hDetSmul, ← hκ_eq]
        exact hAllNonneg (nxt j₀)
      have hTurn0 : 0 < det2D (v j₀) (v (nxt j₀)) := hTurn j₀
      have h2 : 0 ≤ -κ * det2D (v j_prev) (v j₀) := by
        have hprev := hAllNonneg j_prev
        rw [hκ_eq, hDetSmul, hDetSkew (v j_prev) (v j₀)] at hprev
        linarith
      have hTurnPrev : 0 < det2D (v j_prev) (v j₀) := by
        have ht : 0 < det2D (v j_prev) (v (nxt j_prev)) := hTurn j_prev
        rwa [hnxt_prev] at ht
      have hκ_zero : κ = 0 := by nlinarith
      exact hκ_ne hκ_zero
    refine ⟨hL3, fun z hz => ?_⟩
    have hExNeg : ∃ j_neg : Fin L, det2D z (v j_neg) < 0 := by
      have h := hNonnegImp z hz; push Not at h; exact h
    have hExPos : ∃ j_pos : Fin L, 0 < det2D z (v j_pos) := by
      have h := hNonnegImp (-z) (neg_ne_zero.mpr hz)
      push Not at h
      obtain ⟨j_pos, hj⟩ := h
      refine ⟨j_pos, ?_⟩
      have hneg : det2D (-z) (v j_pos) = -det2D z (v j_pos) := by simp [det2D]; ring
      linarith
    obtain ⟨j_neg, hj_neg⟩ := hExNeg
    obtain ⟨j_pos, hj_pos⟩ := hExPos
    let sh : ℕ → Fin L := fun r => ⟨(j_neg.val + r) % L, Nat.mod_lt _ hL⟩
    have hsh0 : sh 0 = j_neg := by apply Fin.ext; simp [sh, Nat.mod_eq_of_lt j_neg.isLt]
    have hsh_pos : sh (j_pos.val + L - j_neg.val) = j_pos := by
      apply Fin.ext
      dsimp [sh]
      rw [show j_neg.val + (j_pos.val + L - j_neg.val) = j_pos.val + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j_pos.isLt]
    have hExR : ∃ r : ℕ, 0 ≤ det2D z (v (sh r)) :=
      ⟨j_pos.val + L - j_neg.val, by rw [hsh_pos]; exact le_of_lt hj_pos⟩
    let r₀ : ℕ := Nat.find hExR
    have hr₀_spec : 0 ≤ det2D z (v (sh r₀)) := Nat.find_spec hExR
    have hr₀_pos : 0 < r₀ := by
      by_contra hr0
      have hr0_eq : r₀ = 0 := by omega
      rw [hr0_eq, hsh0] at hr₀_spec
      linarith
    let j : Fin L := sh (r₀ - 1)
    have hj_lt : det2D z (v j) < 0 :=
      not_le.mp (Nat.find_min hExR (Nat.sub_lt hr₀_pos Nat.zero_lt_one))
    have hnxt_j : nxt j = sh r₀ := by
      apply Fin.ext
      dsimp [nxt, j, sh]
      rw [hAddOneMod, show j_neg.val + (r₀ - 1) + 1 = j_neg.val + r₀ by omega]
    have hj_nxt_ge : 0 ≤ det2D z (v (nxt j)) := by rwa [hnxt_j]
    have hCramer : ∀ a b z : ℝ × ℝ, det2D a b • z = det2D z b • a + det2D a z • b :=
      fun a b z => by ext <;> simp [det2D] <;> ring
    rcases le_or_gt (0 : ℝ) (det2D z (w j)) with hzw_ge | hzw_lt
    · let Δ₁ : ℝ := det2D (v j) (w j)
      have hΔ₁ : 0 < Δ₁ := hMid₁ j
      let α : ℝ := det2D z (w j) / Δ₁
      let β : ℝ := det2D (v j) z / Δ₁
      have hα_nonneg : 0 ≤ α := div_nonneg hzw_ge hΔ₁.le
      have hβ_pos : 0 < β := div_pos (by rw [hDetSkew z (v j)]; linarith) hΔ₁
      have hz_eq : z = α • v j + β • w j := by
        calc z = Δ₁⁻¹ • (Δ₁ • z) := by rw [inv_smul_smul₀ hΔ₁.ne']
          _ = Δ₁⁻¹ • (det2D z (w j) • v j + det2D (v j) z • w j) := by dsimp [Δ₁]; rw [hCramer]
          _ = α • v j + β • w j := by
              rw [smul_add, smul_smul, smul_smul, ← div_eq_inv_mul, ← div_eq_inv_mul]
      let δ₀ : ℝ := 1 / (α + β + 1)
      have hden_pos : 0 < α + β + 1 := by linarith
      have hδ₀_pos : 0 < δ₀ := div_pos one_pos hden_pos
      refine ⟨j, δ₀, hδ₀_pos, Or.inl ?_⟩
      intro δ hδ
      have hδ_mul : δ * (α + β + 1) ≤ 1 := (le_div_iff₀ hden_pos).mp hδ.2
      have hpt_eq : p₀ + δ • z = (δ * β) • m j + (1 - δ * α - δ * β) • p₀ + (δ * α) • u j := by
        rw [hz_eq]; ext <;> simp [v, w] <;> ring
      rw [hpt_eq]
      exact hBaryMemHull (m j) p₀ (u j) (δ * β) (1 - δ * α - δ * β) (δ * α)
        (mul_nonneg hδ.1.le hβ_pos.le) (by nlinarith [hδ.1]) (mul_nonneg hδ.1.le hα_nonneg) (by ring)
    · let Δ₂ : ℝ := det2D (w j) (v (nxt j))
      have hΔ₂ : 0 < Δ₂ := hMid₂ j
      let α : ℝ := det2D z (v (nxt j)) / Δ₂
      let β : ℝ := det2D (w j) z / Δ₂
      have hα_nonneg : 0 ≤ α := div_nonneg hj_nxt_ge hΔ₂.le
      have hβ_pos : 0 < β := div_pos (by rw [hDetSkew z (w j)]; linarith) hΔ₂
      have hz_eq : z = α • w j + β • v (nxt j) := by
        calc z = Δ₂⁻¹ • (Δ₂ • z) := by rw [inv_smul_smul₀ hΔ₂.ne']
          _ = Δ₂⁻¹ • (det2D z (v (nxt j)) • w j + det2D (w j) z • v (nxt j)) := by
              dsimp [Δ₂]; rw [hCramer]
          _ = α • w j + β • v (nxt j) := by
              rw [smul_add, smul_smul, smul_smul, ← div_eq_inv_mul, ← div_eq_inv_mul]
      let δ₀ : ℝ := 1 / (α + β + 1)
      have hden_pos : 0 < α + β + 1 := by linarith
      have hδ₀_pos : 0 < δ₀ := div_pos one_pos hden_pos
      refine ⟨j, δ₀, hδ₀_pos, Or.inr ?_⟩
      intro δ hδ
      have hδ_mul : δ * (α + β + 1) ≤ 1 := (le_div_iff₀ hden_pos).mp hδ.2
      have hpt_eq : p₀ + δ • z = (δ * α) • m j + (δ * β) • u (nxt j) + (1 - δ * α - δ * β) • p₀ := by
        rw [hz_eq]; ext <;> simp [v, w] <;> ring
      rw [hpt_eq]
      exact hBaryMemHull (m j) (u (nxt j)) p₀ (δ * α) (δ * β) (1 - δ * α - δ * β)
        (mul_nonneg hδ.1.le hα_nonneg) (mul_nonneg hδ.1.le hβ_pos.le) (by nlinarith [hδ.1]) (by ring)

  
  have hMinOrbit : ∀ (S : Finset ℕ) (g : ℕ → ℕ) (d : ℕ),
      (∀ c ∈ S, g c ∈ S) →
      Set.InjOn g (S : Set ℕ) →
      d ∈ S →
      ∃ (orb : List ℕ) (hPos : 0 < orb.length),
        orb.Nodup ∧
        (∀ c ∈ orb, c ∈ S) ∧
        orb[0]'hPos = d ∧
        (g^[orb.length]) d = d ∧
        (∀ m : ℕ, ∀ hm : m < orb.length, orb[m]'hm = (g^[m]) d) ∧
        (∀ j : Fin orb.length,
          orb[(j.val + 1) % orb.length]'(Nat.mod_lt _ hPos) = g (orb[j.val]'j.isLt)) ∧
        (∀ c ∈ orb, ∀ n : ℕ, (g^[n]) c ∈ orb) := by
    intro S g d hMaps hInj hd
    have hMapsSet : Set.MapsTo g (S : Set ℕ) (S : Set ℕ) := fun c hc => hMaps c hc
    have hIterMem : ∀ n : ℕ, (g^[n]) d ∈ S := fun n => (hMapsSet.iterate n) hd
    have hIterInj : ∀ n : ℕ, Set.InjOn (g^[n]) (S : Set ℕ) := fun n => hInj.iterate hMapsSet n
    have hCancel : ∀ a b : ℕ, a < b → (g^[a]) d = (g^[b]) d → (g^[b - a]) d = d := by
      intro a b hab heq
      have hadd : (g^[a]) ((g^[b - a]) d) = (g^[a]) d := by
        rw [← Function.iterate_add_apply, show a + (b - a) = b by omega, heq]
      exact hIterInj a (hIterMem (b - a)) hd hadd
    obtain ⟨x, _, y, _, hxy, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (s := Finset.range (S.card + 1)) (t := S)
        (by rw [Finset.card_range]; omega)
        (f := fun n => (g^[n]) d) (fun n _ => hIterMem n)
    have hEx : ∃ k : ℕ, 0 < k ∧ (g^[k]) d = d := by
      rcases Nat.lt_or_gt_of_ne hxy with hlt | hgt
      · exact ⟨y - x, by omega, hCancel x y hlt heq⟩
      · exact ⟨x - y, by omega, hCancel y x hgt heq.symm⟩
    let K : ℕ := Nat.find hEx
    obtain ⟨hK_pos, hK_ret⟩ := Nat.find_spec hEx
    let orb : List ℕ := (List.range K).map (fun m => (g^[m]) d)
    have hLen : orb.length = K := by simp [orb]
    have hPos : 0 < orb.length := by rw [hLen]; exact hK_pos
    have hGet : ∀ (m : ℕ) (hm : m < orb.length), orb[m]'hm = (g^[m]) d := by
      intro m hm; simp [orb]
    have hStep : ∀ j : Fin orb.length,
        orb[(j.val + 1) % orb.length]'(Nat.mod_lt _ hPos) = g (orb[j.val]'j.isLt) := by
      intro j
      rw [hGet, hGet]
      by_cases hj1 : j.val + 1 < orb.length
      · rw [Nat.mod_eq_of_lt hj1, Function.iterate_succ_apply']
      · have hj_eq : j.val + 1 = orb.length := by omega
        simp only [hj_eq, Nat.mod_self, Function.iterate_zero_apply]
        rw [← Function.iterate_succ_apply' g j.val d]
        change d = (g^[j.val + 1]) d
        rw [hj_eq, hLen, hK_ret]
    have hStepMem : ∀ x ∈ orb, g x ∈ orb := by
      intro x hx
      rcases List.mem_iff_getElem.mp hx with ⟨m, hm, rfl⟩
      have hs := hStep ⟨m, hm⟩
      dsimp at hs
      rw [← hs]
      exact List.getElem_mem _
    refine ⟨orb, hPos, ?_, ?_, ?_, ?_, hGet, hStep, ?_⟩
    · rw [List.nodup_iff_injective_getElem]
      intro i j hij
      dsimp at hij
      rw [hGet, hGet] at hij
      by_contra hne
      have hval_ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
      · exact Nat.find_min hEx (show j.val - i.val < K by omega)
          ⟨by omega, hCancel i.val j.val hlt hij⟩
      · exact Nat.find_min hEx (show i.val - j.val < K by omega)
          ⟨by omega, hCancel j.val i.val hgt hij.symm⟩
    · intro c hc
      rcases List.mem_map.mp hc with ⟨m, _, rfl⟩
      exact hIterMem m
    · rw [hGet]; rfl
    · rw [hLen]; exact hK_ret
    · intro c hc n
      induction n with
      | zero => simpa using hc
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact hStepMem _ ih

  
  have hTriRay : ∀ c_pt p₀ x_pt : ℝ × ℝ,
      0 < det2D (p₀ - c_pt) (x_pt - c_pt) →
      let τ := (c_pt, p₀, x_pt)
      let z := (1 / 2 : ℝ) • (c_pt - p₀) + (1 / 4 : ℝ) • (x_pt - p₀)
      z ≠ 0 ∧
      (∀ δ ∈ Set.Ioc (0 : ℝ) 1, p₀ + δ • z ∈ triInt2D τ) ∧
      (∀ q ∈ triInt2D τ, ∀ A : Set (ℝ × ℝ),
        A ⊆ ({c_pt, p₀, x_pt} : Set (ℝ × ℝ)) →
        q ∈ convexHull ℝ A →
        ({c_pt, p₀, x_pt} : Set (ℝ × ℝ)) ⊆ A) := by
    intro c_pt p₀ x_pt hDet τ z
    refine ⟨?_, ?_, ?_⟩
    · intro hz
      have hdz : det2D (x_pt - p₀) z = (1 / 2 : ℝ) * det2D (p₀ - c_pt) (x_pt - c_pt) := by
        dsimp [z, det2D]; ring
      have hdz0 : det2D (x_pt - p₀) z = 0 := by rw [hz]; simp [det2D]
      linarith
    · intro δ hδ
      let q : ℝ × ℝ := p₀ + δ • z
      let α : ℝ := δ / 2
      let β : ℝ := 1 - (3 / 4 : ℝ) * δ
      let γ : ℝ := δ / 4
      have hα : 0 < α := by dsimp [α]; linarith [hδ.1]
      have hβ : 0 < β := by dsimp [β]; linarith [hδ.2]
      have hγ : 0 < γ := by dsimp [γ]; linarith [hδ.1]
      have hsum : α + β + γ = 1 := by dsimp [α, β, γ]; ring
      have hq_bary : q = α • c_pt + β • p₀ + γ • x_pt := by
        dsimp [q, z, α, β, γ]; ext <;> simp <;> ring
      refine ⟨?_, ?_⟩
      · change q ∈ triHull2D τ
        rw [hq_bary]
        exact hBaryMemHull c_pt p₀ x_pt α β γ hα.le hβ.le hγ.le hsum
      · intro hEdge
        rcases hEdge with (h12 | h23) | h31
        · rw [segment_eq_image ℝ] at h12
          rcases h12 with ⟨θ, _, hθ_eq⟩
          have h0 : det2D (p₀ - c_pt) (q - c_pt) = 0 := by
            dsimp only [q, τ] at hθ_eq ⊢
            rw [← hθ_eq]; simp [det2D]; ring
          have hpos : det2D (p₀ - c_pt) (q - c_pt) = γ * det2D (p₀ - c_pt) (x_pt - c_pt) := by
            have hα_eq : α = 1 - β - γ := by linarith
            rw [hq_bary, hα_eq]; simp [det2D]; ring
          nlinarith
        · rw [segment_eq_image ℝ] at h23
          rcases h23 with ⟨θ, _, hθ_eq⟩
          have h0 : det2D (x_pt - p₀) (q - p₀) = 0 := by
            dsimp only [q, τ] at hθ_eq ⊢
            rw [← hθ_eq]; simp [det2D]; ring
          have hpos : det2D (x_pt - p₀) (q - p₀) = α * det2D (p₀ - c_pt) (x_pt - c_pt) := by
            have hβ_eq : β = 1 - α - γ := by linarith
            rw [hq_bary, hβ_eq]; simp [det2D]; ring
          nlinarith
        · rw [segment_eq_image ℝ] at h31
          rcases h31 with ⟨θ, _, hθ_eq⟩
          have h0 : det2D (c_pt - x_pt) (q - x_pt) = 0 := by
            dsimp only [q, τ] at hθ_eq ⊢
            rw [← hθ_eq]; simp [det2D]; ring
          have hpos : det2D (c_pt - x_pt) (q - x_pt) = β * det2D (p₀ - c_pt) (x_pt - c_pt) := by
            have hγ_eq : γ = 1 - α - β := by linarith
            rw [hq_bary, hγ_eq]; simp [det2D]; ring
          nlinarith
    · intro q hq A hSub hqA v hv_mem
      by_contra hv_not
      rcases hv_mem with rfl | rfl | rfl
      · have hA2 : A ⊆ ({p₀, x_pt} : Set (ℝ × ℝ)) := by
          intro y hy
          rcases hSub hy with rfl | hrest
          · exact absurd hy hv_not
          · exact hrest
        have hseg : q ∈ segment ℝ p₀ x_pt := by
          rw [← convexHull_pair (𝕜 := ℝ)]
          exact convexHull_mono hA2 hqA
        exact hq.2 (Or.inl (Or.inr hseg))
      · have hA2 : A ⊆ ({x_pt, c_pt} : Set (ℝ × ℝ)) := by
          intro y hy
          rcases hSub hy with rfl | rfl | rfl
          · exact Or.inr rfl
          · exact absurd hy hv_not
          · exact Or.inl rfl
        have hseg : q ∈ segment ℝ x_pt c_pt := by
          rw [← convexHull_pair (𝕜 := ℝ)]
          exact convexHull_mono hA2 hqA
        exact hq.2 (Or.inr hseg)
      · have hA2 : A ⊆ ({c_pt, p₀} : Set (ℝ × ℝ)) := by
          intro y hy
          rcases hSub hy with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hy hv_not
        have hseg : q ∈ segment ℝ c_pt p₀ := by
          rw [← convexHull_pair (𝕜 := ℝ)]
          exact convexHull_mono hA2 hqA
        exact hq.2 (Or.inl (Or.inl hseg))

  
  have hParabSep : ∀ (k : Fin M) (δ : ℝ), 0 < δ →
      ((k.val : ℝ), (k.val : ℝ) ^ 2) + δ • ((0 : ℝ), (-1 : ℝ)) ∉
        convexHull ℝ {p : ℝ × ℝ | p ∈ parabolaPoly M} := by
    intro k δ hδ hmem
    let H_k : Set (ℝ × ℝ) :=
      {p : ℝ × ℝ | 0 ≤ p.2 - 2 * (k.val : ℝ) * p.1 + (k.val : ℝ) ^ 2}
    have hSub_Hk : {p : ℝ × ℝ | p ∈ parabolaPoly M} ⊆ H_k := by
      intro p hp
      dsimp [parabolaPoly] at hp
      rcases List.mem_ofFn.mp hp with ⟨m, rfl⟩
      change 0 ≤ (m.val : ℝ) ^ 2 - 2 * (k.val : ℝ) * (m.val : ℝ) + (k.val : ℝ) ^ 2
      have hsq : (m.val : ℝ) ^ 2 - 2 * (k.val : ℝ) * (m.val : ℝ) + (k.val : ℝ) ^ 2 =
          ((m.val : ℝ) - (k.val : ℝ)) ^ 2 := by ring
      rw [hsq]
      exact sq_nonneg _
    have hConv_Hk : Convex ℝ H_k := by
      intro p hp q hq a b ha hb hab
      change 0 ≤ p.2 - 2 * (k.val : ℝ) * p.1 + (k.val : ℝ) ^ 2 at hp
      change 0 ≤ q.2 - 2 * (k.val : ℝ) * q.1 + (k.val : ℝ) ^ 2 at hq
      change 0 ≤ (a • p + b • q).2 - 2 * (k.val : ℝ) * (a • p + b • q).1 + (k.val : ℝ) ^ 2
      have hlin : (a • p + b • q).2 - 2 * (k.val : ℝ) * (a • p + b • q).1 + (k.val : ℝ) ^ 2 =
          a * (p.2 - 2 * (k.val : ℝ) * p.1 + (k.val : ℝ) ^ 2) +
          b * (q.2 - 2 * (k.val : ℝ) * q.1 + (k.val : ℝ) ^ 2) := by
        calc (a • p + b • q).2 - 2 * (k.val : ℝ) * (a • p + b • q).1 + (k.val : ℝ) ^ 2
            = a * (p.2 - 2 * (k.val : ℝ) * p.1) + b * (q.2 - 2 * (k.val : ℝ) * q.1) +
                1 * (k.val : ℝ) ^ 2 := by simp; ring
          _ = a * (p.2 - 2 * (k.val : ℝ) * p.1 + (k.val : ℝ) ^ 2) +
                b * (q.2 - 2 * (k.val : ℝ) * q.1 + (k.val : ℝ) ^ 2) := by rw [← hab]; ring
      rw [hlin]
      exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)
    have hInHk : ((k.val : ℝ), (k.val : ℝ) ^ 2) + δ • ((0 : ℝ), (-1 : ℝ)) ∈ H_k :=
      convexHull_min hSub_Hk hConv_Hk hmem
    dsimp [H_k] at hInHk
    linarith

  
  rcases hMesh with ⟨hM3, hCentLt, _hIdxNe, _hIdxNodup, _hIntInConv, hTriBounds,
    _hSubCell, hInjV, hConfParab, hInterParab, hUnionParab, hBdryUniq, hIntTwin,
    hIntNonempty, hWedge⟩
  let C : List (ℝ × ℝ) := parabolaPoly M
  let convC : Set (ℝ × ℝ) := convexHull ℝ {p : ℝ × ℝ | p ∈ C}
  let V : ℕ → ℝ × ℝ := evalIdxVert2D intParab C

  have hTriVertsLt : ∀ t ∈ idxTris, t.1 < R + M ∧ t.2.1 < R + M ∧ t.2.2 < R + M := by
    intro t ht
    obtain ⟨_, ht1, ht21, ht22, _⟩ := hTriBounds t ht
    refine ⟨by omega, ?_, ?_⟩
    · rcases ht21 with h | h <;> omega
    · rcases ht22 with h | h <;> omega

  have hEdgeUniqCell : ∀ c₁ c₂ u v : ℕ,
      (c₁, u, v) ∈ idxTris → (c₂, u, v) ∈ idxTris → c₁ = c₂ := by
    intro c₁ c₂ u v hc₁ hc₂
    by_cases hB : ∃ k : Fin M, u = R + k.val ∧ v = R + (k.val + 1) % M
    · rcases hB with ⟨k, rfl, rfl⟩
      exact (hBdryUniq k).1.unique hc₁ hc₂
    · obtain ⟨c', hc'_mem, _⟩ := hIntTwin c₁ u v hc₁ hB
      have hB_rev : ¬ ∃ k : Fin M, v = R + k.val ∧ u = R + (k.val + 1) % M := by
        rintro ⟨k, rfl, rfl⟩
        exact (hBdryUniq k).2 c₁ hc₁
      exact (hIntTwin c' v u hc'_mem hB_rev).unique hc₁ hc₂

  let IsIncCell : ℕ → ℕ → Prop := fun v₀ c => ∃ x : ℕ, (c, v₀, x) ∈ idxTris
  let outV : ℕ → ℕ → ℕ := fun v₀ c =>
    if h : ∃ x : ℕ, (c, v₀, x) ∈ idxTris then Classical.choose h else 0
  let inV : ℕ → ℕ → ℕ := fun v₀ c =>
    if h : ∃ y : ℕ, (c, y, v₀) ∈ idxTris then Classical.choose h else 0

  have hIncFromTri : ∀ v₀ c a b : ℕ,
      (c, a, b) ∈ idxTris → (a = v₀ ∨ b = v₀) → IsIncCell v₀ c := by
    intro v₀ c a b hmem hab
    rcases hab with ha | hb
    · rw [ha] at hmem
      exact ⟨b, hmem⟩
    · rw [hb] at hmem
      exact (hWedge c v₀ (Or.inr ⟨a, hmem⟩)).1.exists

  have hOut_mem : ∀ v₀ c : ℕ, IsIncCell v₀ c → (c, v₀, outV v₀ c) ∈ idxTris := by
    intro v₀ c hc
    dsimp only [outV, IsIncCell] at hc ⊢
    simp only [hc, ↓reduceDIte]
    exact Classical.choose_spec hc

  have hIn_mem : ∀ v₀ c : ℕ, IsIncCell v₀ c → (c, inV v₀ c, v₀) ∈ idxTris := by
    intro v₀ c hc
    have hy : ∃ y : ℕ, (c, y, v₀) ∈ idxTris := (hWedge c v₀ (Or.inl hc)).2.1.exists
    dsimp only [inV]
    simp only [hy, ↓reduceDIte]
    exact Classical.choose_spec hy

  have hOut_uniq : ∀ v₀ c x : ℕ, IsIncCell v₀ c → ((c, v₀, x) ∈ idxTris ↔ x = outV v₀ c) := by
    intro v₀ c x hc
    constructor
    · intro hx
      exact (hWedge c v₀ (Or.inl hc)).1.unique hx (hOut_mem v₀ c hc)
    · rintro rfl
      exact hOut_mem v₀ c hc

  have hIn_uniq : ∀ v₀ c y : ℕ, IsIncCell v₀ c → ((c, y, v₀) ∈ idxTris ↔ y = inV v₀ c) := by
    intro v₀ c y hc
    constructor
    · intro hy
      exact (hWedge c v₀ (Or.inl hc)).2.1.unique hy (hIn_mem v₀ c hc)
    · rintro rfl
      exact hIn_mem v₀ c hc

  have hOut_inj : ∀ v₀ c₁ c₂ : ℕ,
      IsIncCell v₀ c₁ → IsIncCell v₀ c₂ → outV v₀ c₁ = outV v₀ c₂ → c₁ = c₂ := by
    intro v₀ c₁ c₂ hc₁ hc₂ heq
    have h1 := hOut_mem v₀ c₁ hc₁
    have h2 := hOut_mem v₀ c₂ hc₂
    rw [heq] at h1
    exact hEdgeUniqCell c₁ c₂ v₀ (outV v₀ c₂) h1 h2

  have hIn_inj : ∀ v₀ c₁ c₂ : ℕ,
      IsIncCell v₀ c₁ → IsIncCell v₀ c₂ → inV v₀ c₁ = inV v₀ c₂ → c₁ = c₂ := by
    intro v₀ c₁ c₂ hc₁ hc₂ heq
    have h1 := hIn_mem v₀ c₁ hc₁
    have h2 := hIn_mem v₀ c₂ hc₂
    rw [heq] at h1
    exact hEdgeUniqCell c₁ c₂ (inV v₀ c₂) v₀ h1 h2

  have hCycleCoverMesh : ∀ (v₀ : ℕ) (cyc : List ℕ) (hPos : 0 < cyc.length),
      (∀ c ∈ cyc, IsIncCell v₀ c) →
      (∀ j : Fin cyc.length,
        outV v₀ (cyc[(j.val + 1) % cyc.length]'(Nat.mod_lt _ hPos)) =
          inV v₀ (cyc[j.val]'j.isLt)) →
      3 ≤ cyc.length ∧
      ∀ z : ℝ × ℝ, z ≠ 0 →
        ∃ (j : Fin cyc.length) (δ₀ : ℝ) (t_j : ℕ × ℕ × ℕ),
          0 < δ₀ ∧ t_j ∈ idxTris ∧ t_j.1 = cyc[j.val]'j.isLt ∧
          ∀ δ ∈ Set.Ioc (0 : ℝ) δ₀,
            V v₀ + δ • z ∈ triHull2D (evalIdxTri2D intParab C t_j) := by
    intro v₀ cyc hPos hIncCyc hLinkCyc
    let u_cyc : Fin cyc.length → ℝ × ℝ := fun j => V (outV v₀ (cyc[j.val]'j.isLt))
    let m_cyc : Fin cyc.length → ℝ × ℝ := fun j => V (cyc[j.val]'j.isLt)
    have hU_nxt : ∀ j : Fin cyc.length,
        u_cyc ⟨(j.val + 1) % cyc.length, Nat.mod_lt _ hPos⟩ =
          V (inV v₀ (cyc[j.val]'j.isLt)) := by
      intro j
      dsimp only [u_cyc]
      rw [hLinkCyc j]
    have hCov := hCycleCover cyc.length hPos (V v₀) u_cyc m_cyc
      (fun j => by
        rw [hU_nxt j]
        have hcj : IsIncCell v₀ (cyc[j.val]'j.isLt) := hIncCyc _ (List.getElem_mem _)
        exact (hWedge _ v₀ (Or.inl hcj)).2.2 _ _ (hOut_mem _ _ hcj) (hIn_mem _ _ hcj))
      (fun j => by
        have hcj : IsIncCell v₀ (cyc[j.val]'j.isLt) := hIncCyc _ (List.getElem_mem _)
        have hdet := hConfParab.2.1 (evalIdxTri2D intParab C (cyc[j.val]'j.isLt, v₀, outV v₀ (cyc[j.val]'j.isLt)))
          (List.mem_map_of_mem (hOut_mem _ _ hcj))
        dsimp only [evalIdxTri2D, u_cyc, m_cyc, V] at hdet ⊢
        have heq : det2D (V (outV v₀ (cyc[j.val]'j.isLt)) - V v₀) (V (cyc[j.val]'j.isLt) - V v₀) =
            det2D (V v₀ - V (cyc[j.val]'j.isLt)) (V (outV v₀ (cyc[j.val]'j.isLt)) - V (cyc[j.val]'j.isLt)) := by
          simp [det2D]; ring
        linarith)
      (fun j => by
        rw [hU_nxt j]
        have hcj : IsIncCell v₀ (cyc[j.val]'j.isLt) := hIncCyc _ (List.getElem_mem _)
        have hdet := hConfParab.2.1 (evalIdxTri2D intParab C (cyc[j.val]'j.isLt, inV v₀ (cyc[j.val]'j.isLt), v₀))
          (List.mem_map_of_mem (hIn_mem _ _ hcj))
        dsimp only [evalIdxTri2D, m_cyc, V] at hdet ⊢
        have heq : det2D (V (cyc[j.val]'j.isLt) - V v₀) (V (inV v₀ (cyc[j.val]'j.isLt)) - V v₀) =
            det2D (V (inV v₀ (cyc[j.val]'j.isLt)) - V (cyc[j.val]'j.isLt)) (V v₀ - V (cyc[j.val]'j.isLt)) := by
          simp [det2D]; ring
        linarith)
    refine ⟨hCov.1, fun z hz => ?_⟩
    obtain ⟨j, δ₀, hδ₀, hCases⟩ := hCov.2 z hz
    have hcj : IsIncCell v₀ (cyc[j.val]'j.isLt) := hIncCyc _ (List.getElem_mem _)
    rcases hCases with hLeft | hRight
    · refine ⟨j, δ₀, (cyc[j.val]'j.isLt, v₀, outV v₀ (cyc[j.val]'j.isLt)),
        hδ₀, hOut_mem _ _ hcj, rfl, hLeft⟩
    · refine ⟨j, δ₀, (cyc[j.val]'j.isLt, inV v₀ (cyc[j.val]'j.isLt), v₀),
        hδ₀, hIn_mem _ _ hcj, rfl, ?_⟩
      intro δ hδ
      have hr := hRight δ hδ
      rw [hU_nxt j] at hr
      exact hr

  constructor
  · 
    intro w hw
    let S_w : Finset ℕ := (Finset.Ico centStart R).filter (fun c => IsIncCell w c)
    have hMem_Sw : ∀ c : ℕ, c ∈ S_w ↔ IsIncCell w c := by
      intro c
      simp only [S_w, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · exact fun h => h.2
      · intro hc
        obtain ⟨h1, h2, _⟩ := hTriBounds _ (hOut_mem w c hc)
        exact ⟨⟨h1, h2⟩, hc⟩
    obtain ⟨c₀, x₀, hc₀_tri⟩ := hIntNonempty w hw
    have hc₀_Sw : c₀ ∈ S_w := (hMem_Sw c₀).mpr ⟨x₀, hc₀_tri⟩
    let next_w : ℕ → ℕ := fun c =>
      if h : ∃ c' : ℕ, (c', w, inV w c) ∈ idxTris then Classical.choose h else c
    have hNext_w_props : ∀ c ∈ S_w,
        (next_w c, w, inV w c) ∈ idxTris ∧
        next_w c ∈ S_w ∧
        outV w (next_w c) = inV w c := by
      intro c hc_Sw
      have hc : IsIncCell w c := (hMem_Sw c).mp hc_Sw
      have hNotBdry : ¬ ∃ k : Fin M, inV w c = R + k.val ∧ w = R + (k.val + 1) % M := by
        rintro ⟨k, _, hwk⟩
        omega
      have hex : ∃ c' : ℕ, (c', w, inV w c) ∈ idxTris :=
        (hIntTwin c (inV w c) w (hIn_mem w c hc) hNotBdry).exists
      have hmem : (next_w c, w, inV w c) ∈ idxTris := by
        dsimp only [next_w]
        simp only [hex, ↓reduceDIte]
        exact Classical.choose_spec hex
      have hinc_nxt : IsIncCell w (next_w c) := ⟨inV w c, hmem⟩
      exact ⟨hmem, (hMem_Sw _).mpr hinc_nxt, ((hOut_uniq w (next_w c) (inV w c) hinc_nxt).mp hmem).symm⟩
    have hInj_next_w : Set.InjOn next_w (S_w : Set ℕ) := by
      intro c₁ hc₁ c₂ hc₂ heq
      have h1 := (hNext_w_props c₁ hc₁).2.2
      have h2 := (hNext_w_props c₂ hc₂).2.2
      have hin_eq : inV w c₁ = inV w c₂ := by rw [← h1, ← h2, heq]
      exact hIn_inj w c₁ c₂ ((hMem_Sw c₁).mp hc₁) ((hMem_Sw c₂).mp hc₂) hin_eq
    obtain ⟨fanC, hPos, hNodupC, hSubC, _, _, _, hStepC, _⟩ :=
      hMinOrbit S_w next_w c₀ (fun c hc => (hNext_w_props c hc).2.1) hInj_next_w hc₀_Sw
    have hInc_fanC : ∀ c ∈ fanC, IsIncCell w c :=
      fun c hc => (hMem_Sw c).mp (hSubC c hc)
    have hLink_fanC : ∀ j : Fin fanC.length,
        outV w (fanC[(j.val + 1) % fanC.length]'(Nat.mod_lt _ hPos)) =
          inV w (fanC[j.val]'j.isLt) := by
      intro j
      rw [hStepC j]
      exact (hNext_w_props _ (hSubC _ (List.getElem_mem _))).2.2
    obtain ⟨hLen3, hCov_w⟩ := hCycleCoverMesh w fanC hPos hInc_fanC hLink_fanC
    have hExhaust_w : ∀ c' : ℕ, IsIncCell w c' → c' ∈ fanC := by
      intro c' hc'
      let t' : ℕ × ℕ × ℕ := (c', w, outV w c')
      have ht' : t' ∈ idxTris := hOut_mem w c' hc'
      let τ' := evalIdxTri2D intParab C t'
      have hDet_τ' : 0 < det2D (V w - V c') (V (outV w c') - V c') :=
        hConfParab.2.1 τ' (List.mem_map_of_mem ht')
      obtain ⟨hz, hRayInt, hFullSimp⟩ := hTriRay (V c') (V w) (V (outV w c')) hDet_τ'
      let z : ℝ × ℝ := (1 / 2 : ℝ) • (V c' - V w) + (1 / 4 : ℝ) • (V (outV w c') - V w)
      obtain ⟨j, δ₀, t_j, hδ₀, ht_j_mem, ht_j_1, hHull_j⟩ := hCov_w z hz
      let δ : ℝ := min 1 δ₀
      have hδ_pos : 0 < δ := lt_min one_pos hδ₀
      let q : ℝ × ℝ := V w + δ • z
      have hq_int : q ∈ triInt2D τ' := hRayInt δ ⟨hδ_pos, min_le_left _ _⟩
      have hq_j : q ∈ triHull2D (evalIdxTri2D intParab C t_j) :=
        hHull_j δ ⟨hδ_pos, min_le_right _ _⟩
      have hq_inter : q ∈ triHull2D τ' ∩ triHull2D (evalIdxTri2D intParab C t_j) :=
        ⟨hq_int.1, hq_j⟩
      rw [hInterParab t' ht' t_j ht_j_mem] at hq_inter
      let S₁ : Set ℕ := {t'.1, t'.2.1, t'.2.2}
      let S₂ : Set ℕ := {t_j.1, t_j.2.1, t_j.2.2}
      have hImgSub : V '' (S₁ ∩ S₂) ⊆ ({V c', V w, V (outV w c')} : Set (ℝ × ℝ)) := by
        rintro _ ⟨idx, ⟨h1, _⟩, rfl⟩
        rcases h1 with rfl | rfl | rfl <;> simp [t']
      have hMemVc' : V c' ∈ V '' (S₁ ∩ S₂) :=
        hFullSimp q hq_int (V '' (S₁ ∩ S₂)) hImgSub hq_inter (by simp)
      rcases hMemVc' with ⟨idx, ⟨hidx₁, hidx₂⟩, hVeq⟩
      obtain ⟨ht'1_lt, ht'21_lt, ht'22_lt⟩ := hTriVertsLt t' ht'
      have hidx_lt : idx < R + M := by
        rcases hidx₁ with rfl | rfl | rfl <;> assumption
      have hidx_eq : idx = c' :=
        congrArg Fin.val (hInjV (a₁ := ⟨idx, hidx_lt⟩) (a₂ := ⟨c', ht'1_lt⟩) hVeq)
      rw [hidx_eq] at hidx₂
      obtain ⟨hc'_lo, hc'_hi, _⟩ := hTriBounds t' ht'
      dsimp only [t'] at hc'_lo hc'_hi
      obtain ⟨_, _, htj_21, htj_22, _⟩ := hTriBounds t_j ht_j_mem
      have hc'_cases : c' = t_j.1 ∨ c' = t_j.2.1 ∨ c' = t_j.2.2 := by
        simpa [S₂] using hidx₂
      have hc'_eq_tj1 : c' = t_j.1 := by
        rcases hc'_cases with h1 | h2 | h3
        · exact h1
        · exfalso; rcases htj_21 with h | h <;> omega
        · exfalso; rcases htj_22 with h | h <;> omega
      rw [hc'_eq_tj1, ht_j_1]
      exact List.getElem_mem _

    let fanV : List ℕ := fanC.map (outV w)
    have hlen : fanV.length = fanC.length := List.length_map (outV w)
    have hNodupV : fanV.Nodup :=
      hNodupC.map_on (fun c₁ hc₁ c₂ hc₂ heq =>
        hOut_inj w c₁ c₂ (hInc_fanC c₁ hc₁) (hInc_fanC c₂ hc₂) heq)
    refine ⟨fanV, fanC, hlen, hLen3, hNodupV, hNodupC, ?_⟩
    intro c a b
    constructor
    · rintro ⟨hmem, hab⟩
      have hc_inc : IsIncCell w c := hIncFromTri w c a b hmem hab
      have hc_in : c ∈ fanC := hExhaust_w c hc_inc
      rcases List.mem_iff_getElem.mp hc_in with ⟨m, hm, rfl⟩
      let j : Fin fanC.length := ⟨m, hm⟩
      refine ⟨j, ?_⟩
      dsimp only [fanV, j]
      rcases hab with ha | hb
      · left
        rw [ha] at hmem
        refine ⟨rfl, ha, ?_⟩
        rw [List.getElem_map]
        exact (hOut_uniq w (fanC[m]'hm) b hc_inc).mp hmem
      · right
        rw [hb] at hmem
        refine ⟨rfl, ?_, hb⟩
        rw [List.getElem_map, hLink_fanC ⟨m, hm⟩]
        exact (hIn_uniq w (fanC[m]'hm) a hc_inc).mp hmem
    · rintro ⟨j, hcases⟩
      have hcj : IsIncCell w (fanC[j.val]'j.isLt) := hInc_fanC _ (List.getElem_mem _)
      dsimp only [fanV] at hcases
      rcases hcases with ⟨hc_eq, ha_eq, hb_eq⟩ | ⟨hc_eq, ha_eq, hb_eq⟩
      · rw [hc_eq, ha_eq, hb_eq, List.getElem_map]
        exact ⟨hOut_mem w _ hcj, Or.inl rfl⟩
      · rw [hc_eq, ha_eq, hb_eq, List.getElem_map, hLink_fanC j]
        exact ⟨hIn_mem w _ hcj, Or.inr rfl⟩

  · 
    intro k
    let v₀ : ℕ := R + k.val
    let v_next : ℕ := R + (k.val + 1) % M
    let v_prev : ℕ := R + (k.val + M - 1) % M
    let k_prev : Fin M := ⟨(k.val + M - 1) % M, Nat.mod_lt _ (by omega)⟩
    have hAddOneModM : ∀ a : ℕ, (a % M + 1) % M = (a + 1) % M := fun a => by
      rw [Nat.add_mod a 1 M, Nat.mod_eq_of_lt (show 1 < M by omega)]
    have hk_prev_succ : (k_prev.val + 1) % M = k.val := by
      dsimp only [k_prev]
      rw [hAddOneModM, show k.val + M - 1 + 1 = k.val + M by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    have hk_prev_uniq : ∀ m : Fin M, (m.val + 1) % M = k.val → m = k_prev := by
      intro m hm
      apply Fin.ext
      dsimp only [k_prev]
      by_cases hm1 : m.val + 1 < M
      · have hmk : m.val + 1 = k.val := by rwa [Nat.mod_eq_of_lt hm1] at hm
        rw [show k.val + M - 1 = m.val + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt m.isLt]
      · have hm_eq : m.val + 1 = M := by omega
        have hk0 : k.val = 0 := by rw [← hm, hm_eq, Nat.mod_self]
        rw [hk0, show 0 + M - 1 = M - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        omega

    let S_k : Finset ℕ := (Finset.Ico centStart R).filter (fun c => IsIncCell v₀ c)
    have hMem_Sk : ∀ c : ℕ, c ∈ S_k ↔ IsIncCell v₀ c := by
      intro c
      simp only [S_k, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · exact fun h => h.2
      · intro hc
        obtain ⟨h1, h2, _⟩ := hTriBounds _ (hOut_mem v₀ c hc)
        exact ⟨⟨h1, h2⟩, hc⟩

    obtain ⟨c_start, hc_start_mem, _hc_start_uniq⟩ := (hBdryUniq k).1
    have hc_start_inc : IsIncCell v₀ c_start := ⟨v_next, hc_start_mem⟩
    have hc_start_Sk : c_start ∈ S_k := (hMem_Sk c_start).mpr hc_start_inc
    have hout_start : outV v₀ c_start = v_next :=
      ((hOut_uniq v₀ c_start v_next hc_start_inc).mp hc_start_mem).symm
    have hNoRevNext : ∀ c : ℕ, (c, v_next, v₀) ∉ idxTris := (hBdryUniq k).2

    have hPrevBdry : (∃! c : ℕ, (c, v_prev, v₀) ∈ idxTris) ∧ ∀ c : ℕ, (c, v₀, v_prev) ∉ idxTris := by
      have hp := hBdryUniq k_prev
      dsimp only [v_prev, v₀]
      rwa [hk_prev_succ] at hp
    obtain ⟨⟨c_end, hc_end_mem, hc_end_uniq⟩, hNoOutPrev⟩ := hPrevBdry
    have hc_end_inc : IsIncCell v₀ c_end := hIncFromTri v₀ c_end v_prev v₀ hc_end_mem (Or.inr rfl)
    have hc_end_Sk : c_end ∈ S_k := (hMem_Sk c_end).mpr hc_end_inc
    have hin_end : inV v₀ c_end = v_prev :=
      ((hIn_uniq v₀ c_end v_prev hc_end_inc).mp hc_end_mem).symm

    let next_k : ℕ → ℕ := fun c =>
      if h : ∃ c' : ℕ, (c', v₀, inV v₀ c) ∈ idxTris then Classical.choose h else c
    have hNext_k_props : ∀ c ∈ S_k, c ≠ c_end →
        (next_k c, v₀, inV v₀ c) ∈ idxTris ∧
        next_k c ∈ S_k ∧
        outV v₀ (next_k c) = inV v₀ c ∧
        next_k c ≠ c_start := by
      intro c hc_Sk hne_end
      have hc : IsIncCell v₀ c := (hMem_Sk c).mp hc_Sk
      have hNotBdry : ¬ ∃ m : Fin M, inV v₀ c = R + m.val ∧ v₀ = R + (m.val + 1) % M := by
        rintro ⟨m, hm_in, hm_v0⟩
        have hmk : (m.val + 1) % M = k.val := by dsimp [v₀] at hm_v0; omega
        have hm_eq : m = k_prev := hk_prev_uniq m hmk
        have hin_prev : inV v₀ c = v_prev := by rw [hm_in, hm_eq]
        have hc_mem_prev : (c, v_prev, v₀) ∈ idxTris := hin_prev ▸ hIn_mem v₀ c hc
        exact hne_end (hc_end_uniq c hc_mem_prev)
      have hex : ∃ c' : ℕ, (c', v₀, inV v₀ c) ∈ idxTris :=
        (hIntTwin c (inV v₀ c) v₀ (hIn_mem v₀ c hc) hNotBdry).exists
      have hmem : (next_k c, v₀, inV v₀ c) ∈ idxTris := by
        dsimp only [next_k]
        simp only [hex, ↓reduceDIte]
        exact Classical.choose_spec hex
      have hinc_nxt : IsIncCell v₀ (next_k c) := ⟨inV v₀ c, hmem⟩
      have hout_nxt : outV v₀ (next_k c) = inV v₀ c :=
        ((hOut_uniq v₀ (next_k c) (inV v₀ c) hinc_nxt).mp hmem).symm
      refine ⟨hmem, (hMem_Sk _).mpr hinc_nxt, hout_nxt, ?_⟩
      intro h_eq_start
      have hin_next : inV v₀ c = v_next := by
        rw [← hout_nxt, h_eq_start, hout_start]
      exact hNoRevNext c (hin_next ▸ hIn_mem v₀ c hc)

    let g : ℕ → ℕ := fun c => if c = c_end then c_start else next_k c
    have hMaps_g : ∀ c ∈ S_k, g c ∈ S_k := by
      intro c hc
      dsimp only [g]
      split_ifs with hce
      · exact hc_start_Sk
      · exact (hNext_k_props c hc hce).2.1
    have hInj_g : Set.InjOn g (S_k : Set ℕ) := by
      intro c₁ hc₁ c₂ hc₂ hgeq
      dsimp only [g] at hgeq
      by_cases h1 : c₁ = c_end <;> by_cases h2 : c₂ = c_end
      · rw [h1, h2]
      · simp only [h1, h2, ↓reduceIte] at hgeq
        exact absurd hgeq.symm (hNext_k_props c₂ hc₂ h2).2.2.2
      · simp only [h1, h2, ↓reduceIte] at hgeq
        exact absurd hgeq (hNext_k_props c₁ hc₁ h1).2.2.2
      · simp only [h1, h2, ↓reduceIte] at hgeq
        have hin_eq : inV v₀ c₁ = inV v₀ c₂ := by
          rw [← (hNext_k_props c₁ hc₁ h1).2.2.1, ← (hNext_k_props c₂ hc₂ h2).2.2.1, hgeq]
        exact hIn_inj v₀ c₁ c₂ ((hMem_Sk c₁).mp hc₁) ((hMem_Sk c₂).mp hc₂) hin_eq

    obtain ⟨fanC, hPos, hNodupC, hSubC, hFirstC, _, _, hStepC, hIterC⟩ :=
      hMinOrbit S_k g c_start hMaps_g hInj_g hc_start_Sk
    have hInc_fanC : ∀ c ∈ fanC, IsIncCell v₀ c :=
      fun c hc => (hMem_Sk c).mp (hSubC c hc)
    have hLastC : fanC[fanC.length - 1]'(Nat.sub_lt hPos Nat.zero_lt_one) = c_end := by
      have hs := hStepC ⟨fanC.length - 1, Nat.sub_lt hPos Nat.zero_lt_one⟩
      dsimp at hs
      have hmod0 : (fanC.length - 1 + 1) % fanC.length = 0 := by
        rw [show fanC.length - 1 + 1 = fanC.length by omega, Nat.mod_self]
      have hgeq : g (fanC[fanC.length - 1]'(Nat.sub_lt hPos Nat.zero_lt_one)) = g c_end := by
        rw [← hs]
        simp only [hmod0, hFirstC]
        dsimp only [g]
        simp only [↓reduceIte]
      exact hInj_g (hSubC _ (List.getElem_mem _)) hc_end_Sk hgeq
    have hInternalLink : ∀ (m : ℕ) (hm1 : m + 1 < fanC.length),
        outV v₀ (fanC[m + 1]'hm1) = inV v₀ (fanC[m]'(Nat.lt_of_succ_lt hm1)) := by
      intro m hm1
      have hm_lt : m < fanC.length := Nat.lt_of_succ_lt hm1
      have hne_end : fanC[m]'hm_lt ≠ c_end := by
        intro heq
        rw [← hLastC, hNodupC.getElem_inj_iff] at heq
        omega
      have hs := hStepC ⟨m, hm_lt⟩
      dsimp at hs
      have hm_mod : (m + 1) % fanC.length = m + 1 := Nat.mod_eq_of_lt hm1
      have hget_m1 : fanC[m + 1]'hm1 = g (fanC[m]'hm_lt) := by
        simpa [hm_mod] using hs
      rw [hget_m1]
      dsimp only [g]
      simp only [hne_end, ↓reduceIte]
      exact (hNext_k_props _ (hSubC _ (List.getElem_mem _)) hne_end).2.2.1

    have hExhaust_k : ∀ c' : ℕ, IsIncCell v₀ c' → c' ∈ fanC := by
      intro c' hc'
      by_contra hc'_not
      obtain ⟨cyc, hPos_cyc, _, hSub_cyc, _, hRet_cyc, hGet_cyc, hStep_cyc, _⟩ :=
        hMinOrbit S_k g c' hMaps_g hInj_g ((hMem_Sk c').mpr hc')
      have hc_end_not_cyc : c_end ∉ cyc := by
        intro hc_end_in
        rcases List.mem_iff_getElem.mp hc_end_in with ⟨m, hm, hm_eq⟩
        rw [hGet_cyc m hm] at hm_eq
        have hreach : (g^[cyc.length - m]) c_end = c' := by
          rw [← hm_eq, ← Function.iterate_add_apply,
              show cyc.length - m + m = cyc.length by omega, hRet_cyc]
        have hc_end_fanC : c_end ∈ fanC := by
          rw [← hLastC]
          exact List.getElem_mem _
        exact hc'_not (hreach ▸ hIterC c_end hc_end_fanC (cyc.length - m))
      have hInc_cyc : ∀ c ∈ cyc, IsIncCell v₀ c :=
        fun c hc => (hMem_Sk c).mp (hSub_cyc c hc)
      have hLink_cyc : ∀ j : Fin cyc.length,
          outV v₀ (cyc[(j.val + 1) % cyc.length]'(Nat.mod_lt _ hPos_cyc)) =
            inV v₀ (cyc[j.val]'j.isLt) := by
        intro j
        have hne : cyc[j.val]'j.isLt ≠ c_end :=
          fun heq => hc_end_not_cyc (heq ▸ List.getElem_mem _)
        rw [hStep_cyc j]
        dsimp only [g]
        simp only [hne, ↓reduceIte]
        exact (hNext_k_props _ (hSub_cyc _ (List.getElem_mem _)) hne).2.2.1
      obtain ⟨_, hCov_cyc⟩ := hCycleCoverMesh v₀ cyc hPos_cyc hInc_cyc hLink_cyc
      have hz_ne : ((0 : ℝ), (-1 : ℝ)) ≠ 0 := by
        intro h
        have h2 := congrArg Prod.snd h
        norm_num at h2
      obtain ⟨_, δ₀, t_j, hδ₀, ht_j_mem, _, hHull_j⟩ := hCov_cyc ((0 : ℝ), (-1 : ℝ)) hz_ne
      have hInHull : V v₀ + δ₀ • ((0 : ℝ), (-1 : ℝ)) ∈ triHull2D (evalIdxTri2D intParab C t_j) :=
        hHull_j δ₀ ⟨hδ₀, le_rfl⟩
      have hInConv : V v₀ + δ₀ • ((0 : ℝ), (-1 : ℝ)) ∈ convC := by
        dsimp only [convC]
        rw [← hUnionParab]
        exact Set.mem_biUnion (List.mem_map_of_mem ht_j_mem) hInHull
      have hVv0 : V v₀ = ((k.val : ℝ), (k.val : ℝ) ^ 2) := by
        dsimp only [V, evalIdxVert2D, v₀]
        have hnot_lt : ¬ (R + k.val < intParab.length) := by omega
        have hsub : R + k.val - intParab.length = k.val := by omega
        simp only [hnot_lt, ↓reduceIte, hsub, C, parabolaPoly, List.getD,
          List.getElem?_ofFn, k.isLt, ↓reduceDIte, Option.getD_some]
      rw [hVv0] at hInConv
      exact hParabSep k δ₀ hδ₀ hInConv

    let fanV : List ℕ := fanC.map (outV v₀) ++ [v_prev]
    have hlen : fanV.length = fanC.length + 1 := by simp [fanV]
    have hNodupV : fanV.Nodup := by
      rw [List.nodup_append]
      refine ⟨?_, List.nodup_singleton v_prev, ?_⟩
      · exact hNodupC.map_on (fun c₁ hc₁ c₂ hc₂ heq =>
          hOut_inj v₀ c₁ c₂ (hInc_fanC c₁ hc₁) (hInc_fanC c₂ hc₂) heq)
      · intro x hx y hy hxy
        rw [List.mem_singleton] at hy
        rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
        have hmem := hOut_mem v₀ c (hInc_fanC c hc)
        rw [hxy, hy] at hmem
        exact hNoOutPrev c hmem
    have hfanV_curr : ∀ j : Fin fanC.length,
        fanV[j.val]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt j.isLt) hlen.symm) =
          outV v₀ (fanC[j.val]'j.isLt) := by
      intro j
      dsimp only [fanV]
      rw [List.getElem_append_left (by simp [j.isLt]), List.getElem_map]
    have hfanV_succ : ∀ j : Fin fanC.length,
        fanV[j.val + 1]'(Nat.lt_of_lt_of_eq (Nat.succ_lt_succ j.isLt) hlen.symm) =
          inV v₀ (fanC[j.val]'j.isLt) := by
      intro j
      by_cases hj1 : j.val + 1 < fanC.length
      · dsimp only [fanV]
        rw [List.getElem_append_left (by simp [hj1]), List.getElem_map, hInternalLink j.val hj1]
      · have hj_last : j.val = fanC.length - 1 := by omega
        have hj1_eq : j.val + 1 = fanC.length := by omega
        have hleft : fanV[j.val + 1]'(Nat.lt_of_lt_of_eq (Nat.succ_lt_succ j.isLt) hlen.symm) =
            v_prev := by
          dsimp only [fanV]
          rw [List.getElem_append_right (by simp [hj1_eq])]
          simp [hj1_eq]
        have hcj_end : fanC[j.val]'j.isLt = c_end := by
          simpa [hj_last] using hLastC
        rw [hleft, hcj_end, hin_end]

    refine ⟨fanV, fanC, hlen, hPos, hNodupV, hNodupC, ?_, ?_, ?_⟩
    · have h0 := hfanV_curr ⟨0, hPos⟩
      dsimp at h0
      rw [h0, hFirstC, hout_start]
    · dsimp only [fanV]
      rw [List.getElem_append_right (by simp)]
      simp [v_prev]
    · intro c a b
      constructor
      · rintro ⟨hmem, hab⟩
        have hc_inc : IsIncCell v₀ c := hIncFromTri v₀ c a b hmem hab
        have hc_in : c ∈ fanC := hExhaust_k c hc_inc
        rcases List.mem_iff_getElem.mp hc_in with ⟨m, hm, rfl⟩
        let j : Fin fanC.length := ⟨m, hm⟩
        refine ⟨j, ?_⟩
        rcases hab with ha | hb
        · left
          refine ⟨rfl, ha, ?_⟩
          rw [hfanV_curr j]
          dsimp only [j]
          have hmem' : (fanC[m]'hm, v₀, b) ∈ idxTris := by
            dsimp only [v₀]
            rwa [← ha]
          exact (hOut_uniq v₀ (fanC[m]'hm) b hc_inc).mp hmem'
        · right
          refine ⟨rfl, ?_, hb⟩
          rw [hfanV_succ j]
          dsimp only [j]
          have hmem' : (fanC[m]'hm, a, v₀) ∈ idxTris := by
            dsimp only [v₀]
            rwa [← hb]
          exact (hIn_uniq v₀ (fanC[m]'hm) a hc_inc).mp hmem'
      · rintro ⟨j, hcases⟩
        have hcj : IsIncCell v₀ (fanC[j.val]'j.isLt) := hInc_fanC _ (List.getElem_mem _)
        rcases hcases with ⟨hc_eq, ha_eq, hb_eq⟩ | ⟨hc_eq, ha_eq, hb_eq⟩
        · subst hc_eq; subst ha_eq; subst hb_eq
          rw [hfanV_curr j]
          exact ⟨hOut_mem v₀ _ hcj, Or.inl rfl⟩
        · subst hc_eq; subst ha_eq; subst hb_eq
          rw [hfanV_succ j]
          exact ⟨hIn_mem v₀ _ hcj, Or.inr rfl⟩


theorem paired_polygon_common_triangulation : PairedPolyHomeoProp :=
by
  classical
  intro P₁ P₂ hSimp₁ hSimp₂ hLen hwRay₁
  let M : ℕ := P₁.length
  have hWind : WindingEngineSpec := w_ray_engine_and_triangle
  have hMeisters : MeistersParabolaProp :=
    fun Q hQ => meisters_polygon_triangulation_and_parabola_homeo hWind Q hQ
  have hCCW_all : ∀ K : ℕ, StrictConvexCCW (parabolaPoly K) :=
    strict_convex_ccw_parabola_and_chord_hull_split.1

  obtain ⟨σ₁, uTris₁, Φ₁, hHomeo₁, hPos₁⟩ :=
    signed_parabola_chord_homeo_extraction hWind hMeisters P₁ hSimp₁ (hCCW_all P₁.length)
  have hσ₁ : σ₁ = 1 := hPos₁ hwRay₁
  rw [hσ₁] at hHomeo₁
  obtain ⟨σ₂, uTris₂, Φ₂, hHomeo₂, _⟩ :=
    signed_parabola_chord_homeo_extraction hWind hMeisters P₂ hSimp₂ (hCCW_all P₂.length)

  rcases hHomeo₁ with ⟨_, _, hChord₁, hBij₁, hCont₁, hAff₁, hBdry₁⟩
  rcases hHomeo₂ with ⟨hσ₂_cases, _, hChord₂_P2, hBij₂_P2, hCont₂_P2, hAff₂, hBdry₂⟩

  let C : List (ℝ × ℝ) := parabolaPoly M
  let convC : Set (ℝ × ℝ) := convexHull ℝ {p : ℝ × ℝ | p ∈ C}
  have hChord₂ : IsParabolaChordTri M uTris₂ := by
    dsimp only [M]
    rwa [hLen]
  have hBij₂ : Set.BijOn Φ₂ convC (jordanDisk2D P₂) := by
    dsimp only [convC, C, M]
    rwa [hLen]
  have hCont₂ : ContinuousOn Φ₂ convC := by
    dsimp only [convC, C, M]
    rwa [hLen]

  obtain ⟨centStart, intParab, idxTris, hMesh⟩ :=
    parabola_overlay_mesh_and_edge_twins two_parabola_triangles_convex_cell_coning
      M uTris₁ uTris₂ (hCCW_all M) hChord₁ hChord₂
  obtain ⟨hIntFan₀, hBdryFan₀⟩ :=
    parabola_overlay_vertex_link_fans M centStart intParab idxTris uTris₁ uTris₂
      (hCCW_all M) hMesh

  rcases hMesh with ⟨hM3, hCentLt₀, hIdxNe, hIdxNodup, hIntInConv, hTriBounds₀,
    hSubCell, hInjV, hConfParab, hInterParab, hUnionParab, hBdryUniq₀, hIntTwin₀, _, _⟩

  let R₀ : ℕ := intParab.length
  let V : ℕ → ℝ × ℝ := evalIdxVert2D intParab C
  let intDom : List (ℝ × ℝ) := intParab.map Φ₁
  let intTgt : List (ℝ × ℝ) := intParab.map Φ₂
  have hLenDom : intDom.length = R₀ := List.length_map Φ₁
  have hLenTgt : intTgt.length = R₀ := List.length_map Φ₂

  have hGetD_lt : ∀ (L : List (ℝ × ℝ)) (i : ℕ) (hi : i < L.length),
      L.getD i (0, 0) = L[i]'hi := by
    intro L i hi
    simp [List.getD, hi]

  have hC_len : C.length = M := by
    simp [C, parabolaPoly]

  have hC_get : ∀ (k : ℕ) (hk : k < M), C.getD k (0, 0) = parabolaPt2D k := by
    intro k hk
    have hkC : k < C.length := by rw [hC_len]; exact hk
    rw [hGetD_lt C k hkC]
    simp [C, parabolaPoly, parabolaPt2D]

  have hParabPt_mem : ∀ (k : ℕ), k < M → parabolaPt2D k ∈ C := by
    intro k hk
    have hkC : k < C.length := by rw [hC_len]; exact hk
    have hmem := List.getElem_mem hkC
    simpa [C, parabolaPoly, parabolaPt2D] using hmem

  have hΦ₁_bdryPt : ∀ (k : ℕ) (hk : k < M), Φ₁ (parabolaPt2D k) = P₁[k]'hk := by
    intro k hk
    have h := hBdry₁ ⟨k, hk⟩ 0 ⟨le_rfl, zero_le_one⟩
    simpa using h

  have hΦ₂_bdryPt : ∀ (k : ℕ) (hk : k < M), Φ₂ (parabolaPt2D k) = P₂[k]'(hLen ▸ hk) := by
    intro k hk
    have hk2 : k < P₂.length := hLen ▸ hk
    have h := hBdry₂ ⟨k, hk2⟩ 0 ⟨le_rfl, zero_le_one⟩
    simpa using h

  have hVertComm : ∀ i : ℕ, i < R₀ + M →
      V i ∈ convC ∧
      evalIdxVert2D intDom P₁ i = Φ₁ (V i) ∧
      evalIdxVert2D intTgt P₂ i = Φ₂ (V i) := by
    intro i hi
    by_cases hlt : i < R₀
    · have hltDom : i < intDom.length := hLenDom.symm ▸ hlt
      have hltTgt : i < intTgt.length := hLenTgt.symm ▸ hlt
      have hVi : V i = intParab[i]'hlt := by
        dsimp only [V, evalIdxVert2D]
        simp only [show i < intParab.length from hlt, ↓reduceIte, hGetD_lt intParab i hlt]
      have hVmem : V i ∈ convC := by
        dsimp only [V, evalIdxVert2D]
        simp only [show i < intParab.length from hlt, ↓reduceIte]
        exact hIntInConv i hlt
      refine ⟨hVmem, ?_, ?_⟩
      · dsimp only [evalIdxVert2D]
        simp only [hltDom, ↓reduceIte, hGetD_lt intDom i hltDom, hVi]
        simp [intDom]
      · dsimp only [evalIdxVert2D]
        simp only [hltTgt, ↓reduceIte, hGetD_lt intTgt i hltTgt, hVi]
        simp [intTgt]
    · have hltDom : ¬ (i < intDom.length) := by rw [hLenDom]; exact hlt
      have hltTgt : ¬ (i < intTgt.length) := by rw [hLenTgt]; exact hlt
      let k : ℕ := i - R₀
      have hk : k < M := by omega
      have hk2 : k < P₂.length := hLen ▸ hk
      have hVi : V i = parabolaPt2D k := by
        dsimp only [V, evalIdxVert2D]
        simp only [show ¬ (i < intParab.length) from hlt, ↓reduceIte]
        exact hC_get k hk
      have hVmem : V i ∈ convC := by
        rw [hVi]
        exact subset_convexHull ℝ {p : ℝ × ℝ | p ∈ C} (hParabPt_mem k hk)
      refine ⟨hVmem, ?_, ?_⟩
      · dsimp only [evalIdxVert2D]
        simp only [hltDom, ↓reduceIte]
        rw [hLenDom, hVi, hΦ₁_bdryPt k hk]
        exact hGetD_lt P₁ k hk
      · dsimp only [evalIdxVert2D]
        simp only [hltTgt, ↓reduceIte]
        rw [hLenTgt, hVi, hΦ₂_bdryPt k hk]
        exact hGetD_lt P₂ k hk2

  have hTriIdxLt : ∀ t ∈ idxTris, t.1 < R₀ + M ∧ t.2.1 < R₀ + M ∧ t.2.2 < R₀ + M := by
    intro t ht
    obtain ⟨_, ht1, ht21, ht22, _⟩ := hTriBounds₀ t ht
    refine ⟨by omega, ?_, ?_⟩
    · rcases ht21 with h | h <;> omega
    · rcases ht22 with h | h <;> omega

  have hAffBary3 : ∀ (A : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) (p q r : ℝ × ℝ) (α β γ : ℝ),
      α + β + γ = 1 →
      A (α • p + β • q + γ • r) = α • A p + β • A q + γ • A r := by
    intro A p q r α β γ hsum
    have hα : α = 1 - β - γ := by linarith
    have hcomb : α • p + β • q + γ • r = (β • (q -ᵥ p) + γ • (r -ᵥ p)) +ᵥ p := by
      rw [hα]
      ext <;> simp [vsub_eq_sub, vadd_eq_add] <;> ring
    rw [hcomb, AffineMap.map_vadd, LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul,
        AffineMap.linear_apply_vsub, AffineMap.linear_apply_vsub, hα]
    ext <;> simp [vsub_eq_sub, vadd_eq_add] <;> ring

  have hAffSeg : ∀ (A : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) (a b : ℝ × ℝ),
      A '' segment ℝ a b = segment ℝ (A a) (A b) := by
    intro A a b
    ext y
    simp only [segment_eq_image, Set.mem_image]
    constructor
    · rintro ⟨x, ⟨θ, hθ, rfl⟩, rfl⟩
      refine ⟨θ, hθ, ?_⟩
      have h := hAffBary3 A a b a (1 - θ) θ 0 (by ring)
      simpa using h.symm
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨(1 - θ) • a + θ • b, ⟨θ, hθ, rfl⟩, ?_⟩
      have h := hAffBary3 A a b a (1 - θ) θ 0 (by ring)
      simpa using h

  have hTriHull_sub_conv : ∀ t ∈ idxTris,
      triHull2D (evalIdxTri2D intParab C t) ⊆ convC := by
    intro t ht p hp
    dsimp only [convC, C]
    rw [← hUnionParab]
    exact Set.mem_biUnion (List.mem_map_of_mem ht) hp

  have hCellTransfer : ∀ t ∈ idxTris,
      let τ := evalIdxTri2D intParab C t
      let d := evalIdxTri2D intDom P₁ t
      let u := evalIdxTri2D intTgt P₂ t
      d = (Φ₁ τ.1, Φ₁ τ.2.1, Φ₁ τ.2.2) ∧
      u = (Φ₂ τ.1, Φ₂ τ.2.1, Φ₂ τ.2.2) ∧
      0 < det2D (d.2.1 - d.1) (d.2.2 - d.1) ∧
      0 < (σ₂ : ℝ) * det2D (u.2.1 - u.1) (u.2.2 - u.1) ∧
      Φ₁ '' triHull2D τ = triHull2D d ∧
      Φ₂ '' triHull2D τ = triHull2D u ∧
      Φ₁ '' triInt2D τ = triInt2D d ∧
      Φ₂ '' triInt2D τ = triInt2D u ∧
      (∃ A₁ : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn Φ₁ A₁ (triHull2D τ)) ∧
      (∃ A₂ : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn Φ₂ A₂ (triHull2D τ)) := by
    intro t ht τ d u
    obtain ⟨ht1, ht21, ht22⟩ := hTriIdxLt t ht
    have hd_eq : d = (Φ₁ τ.1, Φ₁ τ.2.1, Φ₁ τ.2.2) := by
      dsimp only [d, τ, evalIdxTri2D]
      rw [(hVertComm t.1 ht1).2.1, (hVertComm t.2.1 ht21).2.1, (hVertComm t.2.2 ht22).2.1]
    have hu_eq : u = (Φ₂ τ.1, Φ₂ τ.2.1, Φ₂ τ.2.2) := by
      dsimp only [u, τ, evalIdxTri2D]
      rw [(hVertComm t.1 ht1).2.2, (hVertComm t.2.1 ht21).2.2, (hVertComm t.2.2 ht22).2.2]
    have hDet_τ : 0 < det2D (τ.2.1 - τ.1) (τ.2.2 - τ.1) :=
      hConfParab.2.1 τ (List.mem_map_of_mem ht)
    obtain ⟨u₁, hu₁, u₂, hu₂, hSub_u12⟩ := hSubCell t ht
    obtain ⟨A₁, hEqA₁_u1, hDetA₁⟩ := hAff₁ u₁ hu₁
    obtain ⟨A₂, hEqA₂_u2, hDetA₂⟩ := hAff₂ u₂ hu₂
    have hEqA₁ : Set.EqOn Φ₁ A₁ (triHull2D τ) :=
      hEqA₁_u1.mono (fun x hx => (hSub_u12 hx).1)
    have hEqA₂ : Set.EqOn Φ₂ A₂ (triHull2D τ) :=
      hEqA₂_u2.mono (fun x hx => (hSub_u12 hx).2)
    have hτ1_mem : τ.1 ∈ triHull2D τ := subset_convexHull ℝ _ (by simp)
    have hτ21_mem : τ.2.1 ∈ triHull2D τ := subset_convexHull ℝ _ (by simp)
    have hτ22_mem : τ.2.2 ∈ triHull2D τ := subset_convexHull ℝ _ (by simp)
    have hd1 : d.1 = A₁ τ.1 := by rw [hd_eq]; exact hEqA₁ hτ1_mem
    have hd21 : d.2.1 = A₁ τ.2.1 := by rw [hd_eq]; exact hEqA₁ hτ21_mem
    have hd22 : d.2.2 = A₁ τ.2.2 := by rw [hd_eq]; exact hEqA₁ hτ22_mem
    have hu1 : u.1 = A₂ τ.1 := by rw [hu_eq]; exact hEqA₂ hτ1_mem
    have hu21 : u.2.1 = A₂ τ.2.1 := by rw [hu_eq]; exact hEqA₂ hτ21_mem
    have hu22 : u.2.2 = A₂ τ.2.2 := by rw [hu_eq]; exact hEqA₂ hτ22_mem
    have hDet_d : 0 < det2D (d.2.1 - d.1) (d.2.2 - d.1) := by
      rw [hd1, hd21, hd22]
      simpa using hDetA₁ τ.1 τ.2.1 τ.2.2 hDet_τ
    have hDet_u : 0 < (σ₂ : ℝ) * det2D (u.2.1 - u.1) (u.2.2 - u.1) := by
      rw [hu1, hu21, hu22]
      exact hDetA₂ τ.1 τ.2.1 τ.2.2 hDet_τ
    have hHull_d : Φ₁ '' triHull2D τ = triHull2D d := by
      rw [hEqA₁.image_eq]
      dsimp only [triHull2D]
      rw [AffineMap.image_convexHull]
      simp [hd1, hd21, hd22]
    have hHull_u : Φ₂ '' triHull2D τ = triHull2D u := by
      rw [hEqA₂.image_eq]
      dsimp only [triHull2D]
      rw [AffineMap.image_convexHull]
      simp [hu1, hu21, hu22]
    have hConv_τ : Convex ℝ (triHull2D τ) := convex_convexHull ℝ _
    have hSeg12_sub : segment ℝ τ.1 τ.2.1 ⊆ triHull2D τ := hConv_τ.segment_subset hτ1_mem hτ21_mem
    have hSeg23_sub : segment ℝ τ.2.1 τ.2.2 ⊆ triHull2D τ := hConv_τ.segment_subset hτ21_mem hτ22_mem
    have hSeg31_sub : segment ℝ τ.2.2 τ.1 ⊆ triHull2D τ := hConv_τ.segment_subset hτ22_mem hτ1_mem
    have hEdges_sub : triEdges2D τ ⊆ triHull2D τ :=
      Set.union_subset (Set.union_subset hSeg12_sub hSeg23_sub) hSeg31_sub
    have hEdges_d : Φ₁ '' triEdges2D τ = triEdges2D d := by
      dsimp only [triEdges2D]
      rw [Set.image_union, Set.image_union,
          (hEqA₁.mono hSeg12_sub).image_eq, (hEqA₁.mono hSeg23_sub).image_eq,
          (hEqA₁.mono hSeg31_sub).image_eq,
          hAffSeg, hAffSeg, hAffSeg, hd1, hd21, hd22]
    have hEdges_u : Φ₂ '' triEdges2D τ = triEdges2D u := by
      dsimp only [triEdges2D]
      rw [Set.image_union, Set.image_union,
          (hEqA₂.mono hSeg12_sub).image_eq, (hEqA₂.mono hSeg23_sub).image_eq,
          (hEqA₂.mono hSeg31_sub).image_eq,
          hAffSeg, hAffSeg, hAffSeg, hu1, hu21, hu22]
    have hSubConv_τ : triHull2D τ ⊆ convC := hTriHull_sub_conv t ht
    have hInj₁_τ : Set.InjOn Φ₁ (triHull2D τ) := hBij₁.injOn.mono hSubConv_τ
    have hInj₂_τ : Set.InjOn Φ₂ (triHull2D τ) := hBij₂.injOn.mono hSubConv_τ
    have hImgDiff : ∀ (f : ℝ × ℝ → ℝ × ℝ) (A B : Set (ℝ × ℝ)),
        B ⊆ A → Set.InjOn f A → f '' (A \ B) = (f '' A) \ (f '' B) := by
      intro f A B hBA hInj
      ext y
      constructor
      · rintro ⟨x, ⟨hxA, hxB⟩, rfl⟩
        refine ⟨Set.mem_image_of_mem f hxA, ?_⟩
        rintro ⟨x', hx'B, hfx⟩
        have hxx' : x' = x := hInj (hBA hx'B) hxA hfx
        exact hxB (hxx' ▸ hx'B)
      · rintro ⟨⟨x, hxA, rfl⟩, hyNot⟩
        exact ⟨x, ⟨hxA, fun hxB => hyNot (Set.mem_image_of_mem f hxB)⟩, rfl⟩
    have hInt_d : Φ₁ '' triInt2D τ = triInt2D d := by
      dsimp only [triInt2D]
      rw [hImgDiff Φ₁ (triHull2D τ) (triEdges2D τ) hEdges_sub hInj₁_τ, hHull_d, hEdges_d]
    have hInt_u : Φ₂ '' triInt2D τ = triInt2D u := by
      dsimp only [triInt2D]
      rw [hImgDiff Φ₂ (triHull2D τ) (triEdges2D τ) hEdges_sub hInj₂_τ, hHull_u, hEdges_u]
    exact ⟨hd_eq, hu_eq, hDet_d, hDet_u, hHull_d, hHull_u, hInt_d, hInt_u,
      ⟨A₁, hEqA₁⟩, ⟨A₂, hEqA₂⟩⟩

  have hInjDom₀ : ∀ i j : ℕ, i < R₀ + M → j < R₀ + M →
      evalIdxVert2D intDom P₁ i = evalIdxVert2D intDom P₁ j → i = j := by
    intro i j hi hj hEq
    rw [(hVertComm i hi).2.1, (hVertComm j hj).2.1] at hEq
    have hVeq : V i = V j := hBij₁.injOn (hVertComm i hi).1 (hVertComm j hj).1 hEq
    exact congrArg Fin.val (hInjV (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hVeq)

  have hInjTgt₀ : ∀ i j : ℕ, i < R₀ + M → j < R₀ + M →
      evalIdxVert2D intTgt P₂ i = evalIdxVert2D intTgt P₂ j → i = j := by
    intro i j hi hj hEq
    rw [(hVertComm i hi).2.2, (hVertComm j hj).2.2] at hEq
    have hVeq : V i = V j := hBij₂.injOn (hVertComm i hi).1 (hVertComm j hj).1 hEq
    exact congrArg Fin.val (hInjV (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hVeq)

  have hImgInterOn : ∀ (f : ℝ × ℝ → ℝ × ℝ) (X A B : Set (ℝ × ℝ)),
      A ⊆ X → B ⊆ X → Set.InjOn f X →
      (f '' A) ∩ (f '' B) = f '' (A ∩ B) := by
    intro f X A B hAX hBX hInj
    ext y
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hfb⟩⟩
      have hab : b = a := hInj (hBX hb) (hAX ha) hfb
      exact ⟨a, ⟨ha, hab ▸ hb⟩, rfl⟩
    · rintro ⟨x, ⟨ha, hb⟩, rfl⟩
      exact ⟨Set.mem_image_of_mem f ha, Set.mem_image_of_mem f hb⟩

  have hInterBoth : ∀ t₁ ∈ idxTris, ∀ t₂ ∈ idxTris,
      triHull2D (evalIdxTri2D intDom P₁ t₁) ∩ triHull2D (evalIdxTri2D intDom P₁ t₂) =
        convexHull ℝ ((evalIdxVert2D intDom P₁) ''
          (({t₁.1, t₁.2.1, t₁.2.2} : Set ℕ) ∩ {t₂.1, t₂.2.1, t₂.2.2})) ∧
      triHull2D (evalIdxTri2D intTgt P₂ t₁) ∩ triHull2D (evalIdxTri2D intTgt P₂ t₂) =
        convexHull ℝ ((evalIdxVert2D intTgt P₂) ''
          (({t₁.1, t₁.2.1, t₁.2.2} : Set ℕ) ∩ {t₂.1, t₂.2.1, t₂.2.2})) := by
    intro t₁ ht₁ t₂ ht₂
    let τ₁ := evalIdxTri2D intParab C t₁
    let τ₂ := evalIdxTri2D intParab C t₂
    let S₁ : Set ℕ := {t₁.1, t₁.2.1, t₁.2.2}
    let S₂ : Set ℕ := {t₂.1, t₂.2.1, t₂.2.2}
    obtain ⟨_, _, _, _, hHull₁_d, hHull₁_u, _, _, ⟨A₁, hEqA₁⟩, ⟨A₂, hEqA₂⟩⟩ :=
      hCellTransfer t₁ ht₁
    obtain ⟨_, _, _, _, hHull₂_d, hHull₂_u, _, _, _, _⟩ :=
      hCellTransfer t₂ ht₂
    have hSub₁ : triHull2D τ₁ ⊆ convC := hTriHull_sub_conv t₁ ht₁
    have hSub₂ : triHull2D τ₂ ⊆ convC := hTriHull_sub_conv t₂ ht₂
    have hInter_τ : triHull2D τ₁ ∩ triHull2D τ₂ = convexHull ℝ (V '' (S₁ ∩ S₂)) :=
      hInterParab t₁ ht₁ t₂ ht₂
    have hSub_inter_τ₁ : convexHull ℝ (V '' (S₁ ∩ S₂)) ⊆ triHull2D τ₁ := by
      rw [← hInter_τ]
      exact Set.inter_subset_left
    have hS₁_lt : ∀ idx ∈ S₁, idx < R₀ + M := by
      obtain ⟨h1, h21, h22⟩ := hTriIdxLt t₁ ht₁
      rintro idx (rfl | rfl | rfl) <;> assumption
    have hV_sub_τ₁ : ∀ idx ∈ S₁ ∩ S₂, V idx ∈ triHull2D τ₁ := by
      rintro idx ⟨hidx₁, _⟩
      apply subset_convexHull ℝ ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set (ℝ × ℝ))
      rcases hidx₁ with rfl | rfl | rfl <;> simp [τ₁, evalIdxTri2D, V]
    constructor
    · rw [← hHull₁_d, ← hHull₂_d,
          hImgInterOn Φ₁ convC (triHull2D τ₁) (triHull2D τ₂) hSub₁ hSub₂ hBij₁.injOn,
          hInter_τ, (hEqA₁.mono hSub_inter_τ₁).image_eq, AffineMap.image_convexHull]
      congr 1
      rw [← Set.image_comp]
      refine Set.image_congr ?_
      intro idx hidx
      change A₁ (V idx) = evalIdxVert2D intDom P₁ idx
      rw [← hEqA₁ (hV_sub_τ₁ idx hidx), (hVertComm idx (hS₁_lt idx hidx.1)).2.1]
    · rw [← hHull₁_u, ← hHull₂_u,
          hImgInterOn Φ₂ convC (triHull2D τ₁) (triHull2D τ₂) hSub₁ hSub₂ hBij₂.injOn,
          hInter_τ, (hEqA₂.mono hSub_inter_τ₁).image_eq, AffineMap.image_convexHull]
      congr 1
      rw [← Set.image_comp]
      refine Set.image_congr ?_
      intro idx hidx
      change A₂ (V idx) = evalIdxVert2D intTgt P₂ idx
      rw [← hEqA₂ (hV_sub_τ₁ idx hidx), (hVertComm idx (hS₁_lt idx hidx.1)).2.2]

  have hPW_idx : List.Pairwise
      (fun t₁ t₂ => Disjoint (triInt2D (evalIdxTri2D intParab C t₁))
                             (triInt2D (evalIdxTri2D intParab C t₂))) idxTris := by
    have hpw := hConfParab.2.2.1
    rw [List.pairwise_map] at hpw
    exact hpw

  have hPW_dom : List.Pairwise (fun d₁ d₂ => Disjoint (triInt2D d₁) (triInt2D d₂))
      (idxTris.map (evalIdxTri2D intDom P₁)) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hPW_idx
    intro t₁ t₂ ht₁ ht₂ hDisj
    rw [← (hCellTransfer t₁ ht₁).2.2.2.2.2.2.1, ← (hCellTransfer t₂ ht₂).2.2.2.2.2.2.1]
    rw [Set.disjoint_left] at hDisj ⊢
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
    have hx₁_c : x₁ ∈ convC := hTriHull_sub_conv t₁ ht₁ hx₁.1
    have hx₂_c : x₂ ∈ convC := hTriHull_sub_conv t₂ ht₂ hx₂.1
    have hxx : x₂ = x₁ := hBij₁.injOn hx₂_c hx₁_c hEq
    exact hDisj hx₁ (hxx ▸ hx₂)

  have hPW_tgt : List.Pairwise (fun u₁ u₂ => Disjoint (triInt2D u₁) (triInt2D u₂))
      (idxTris.map (evalIdxTri2D intTgt P₂)) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hPW_idx
    intro t₁ t₂ ht₁ ht₂ hDisj
    rw [← (hCellTransfer t₁ ht₁).2.2.2.2.2.2.2.1, ← (hCellTransfer t₂ ht₂).2.2.2.2.2.2.2.1]
    rw [Set.disjoint_left] at hDisj ⊢
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
    have hx₁_c : x₁ ∈ convC := hTriHull_sub_conv t₁ ht₁ hx₁.1
    have hx₂_c : x₂ ∈ convC := hTriHull_sub_conv t₂ ht₂ hx₂.1
    have hxx : x₂ = x₁ := hBij₂.injOn hx₂_c hx₁_c hEq
    exact hDisj hx₁ (hxx ▸ hx₂)

  have hConfDom : IsConforming2DTriList (idxTris.map (evalIdxTri2D intDom P₁)) := by
    refine ⟨fun h => hIdxNe (List.map_eq_nil_iff.mp h), ?_, hPW_dom, ?_⟩
    · intro d hd
      rcases List.mem_map.mp hd with ⟨t, ht, rfl⟩
      exact (hCellTransfer t ht).2.2.1
    · intro d₁ hd₁ d₂ hd₂
      rcases List.mem_map.mp hd₁ with ⟨t₁, ht₁, rfl⟩
      rcases List.mem_map.mp hd₂ with ⟨t₂, ht₂, rfl⟩
      rw [(hInterBoth t₁ ht₁ t₂ ht₂).1]
      congr 1
      let S₁ : Set ℕ := {t₁.1, t₁.2.1, t₁.2.2}
      let S₂ : Set ℕ := {t₂.1, t₂.2.1, t₂.2.2}
      have hS₁_lt : ∀ idx ∈ S₁, idx < R₀ + M := by
        obtain ⟨h1, h21, h22⟩ := hTriIdxLt t₁ ht₁
        rintro idx (rfl | rfl | rfl) <;> assumption
      have hS₂_lt : ∀ idx ∈ S₂, idx < R₀ + M := by
        obtain ⟨h1, h21, h22⟩ := hTriIdxLt t₂ ht₂
        rintro idx (rfl | rfl | rfl) <;> assumption
      have hImgEq : (evalIdxVert2D intDom P₁) '' (S₁ ∩ S₂) =
          ((evalIdxVert2D intDom P₁) '' S₁) ∩ ((evalIdxVert2D intDom P₁) '' S₂) := by
        ext p
        constructor
        · rintro ⟨idx, ⟨h1, h2⟩, rfl⟩
          exact ⟨Set.mem_image_of_mem _ h1, Set.mem_image_of_mem _ h2⟩
        · rintro ⟨⟨idx₁, h1, rfl⟩, ⟨idx₂, h2, hEq⟩⟩
          have h12 : idx₂ = idx₁ := hInjDom₀ idx₂ idx₁ (hS₂_lt idx₂ h2) (hS₁_lt idx₁ h1) hEq
          exact ⟨idx₁, ⟨h1, h12 ▸ h2⟩, rfl⟩
      rw [hImgEq]
      simp [S₁, S₂, evalIdxTri2D]

  have hUnionDom : (⋃ d ∈ idxTris.map (evalIdxTri2D intDom P₁), triHull2D d) = jordanDisk2D P₁ := by
    have h1 : (⋃ d ∈ idxTris.map (evalIdxTri2D intDom P₁), triHull2D d) =
        Φ₁ '' (⋃ τ ∈ idxTris.map (evalIdxTri2D intParab C), triHull2D τ) := by
      ext y
      simp only [Set.mem_iUnion, List.mem_map, Set.mem_image]
      constructor
      · rintro ⟨d, ⟨t, ht, rfl⟩, hy⟩
        rw [← (hCellTransfer t ht).2.2.2.2.1] at hy
        rcases hy with ⟨x, hx, rfl⟩
        exact ⟨x, ⟨evalIdxTri2D intParab C t, ⟨t, ht, rfl⟩, hx⟩, rfl⟩
      · rintro ⟨x, ⟨τ, ⟨t, ht, rfl⟩, hx⟩, rfl⟩
        refine ⟨evalIdxTri2D intDom P₁ t, ⟨t, ht, rfl⟩, ?_⟩
        rw [← (hCellTransfer t ht).2.2.2.2.1]
        exact Set.mem_image_of_mem _ hx
    rw [h1, hUnionParab, hBij₁.image_eq]

  have hUnionTgt : (⋃ u ∈ idxTris.map (evalIdxTri2D intTgt P₂), triHull2D u) = jordanDisk2D P₂ := by
    have h1 : (⋃ u ∈ idxTris.map (evalIdxTri2D intTgt P₂), triHull2D u) =
        Φ₂ '' (⋃ τ ∈ idxTris.map (evalIdxTri2D intParab C), triHull2D τ) := by
      ext y
      simp only [Set.mem_iUnion, List.mem_map, Set.mem_image]
      constructor
      · rintro ⟨u, ⟨t, ht, rfl⟩, hy⟩
        rw [← (hCellTransfer t ht).2.2.2.2.2.1] at hy
        rcases hy with ⟨x, hx, rfl⟩
        exact ⟨x, ⟨evalIdxTri2D intParab C t, ⟨t, ht, rfl⟩, hx⟩, rfl⟩
      · rintro ⟨x, ⟨τ, ⟨t, ht, rfl⟩, hx⟩, rfl⟩
        refine ⟨evalIdxTri2D intTgt P₂ t, ⟨t, ht, rfl⟩, ?_⟩
        rw [← (hCellTransfer t ht).2.2.2.2.2.1]
        exact Set.mem_image_of_mem _ hx
    rw [h1, hUnionParab, hBij₂.image_eq]

  have hFinC : {p : ℝ × ℝ | p ∈ C}.Finite := List.finite_toSet C
  have hCompC : IsCompact convC := by
    change IsCompact (convexHull ℝ {p : ℝ × ℝ | p ∈ C})
    exact hFinC.isCompact_convexHull (𝕜 := ℝ)
  have : CompactSpace ↥convC := isCompact_iff_compactSpace.mp hCompC

  let e₁ : ↥convC ≃ ↥(jordanDisk2D P₁) := hBij₁.equiv
  let e₂ : ↥convC ≃ ↥(jordanDisk2D P₂) := hBij₂.equiv

  have hCont_e₁ : Continuous e₁ :=
    (continuousOn_iff_continuous_domRestrict.mp hCont₁).subtype_mk (fun x => hBij₁.mapsTo x.2)
  have hCont_e₂ : Continuous e₂ :=
    (continuousOn_iff_continuous_domRestrict.mp hCont₂).subtype_mk (fun x => hBij₂.mapsTo x.2)

  have hCont_e₁_symm : Continuous e₁.symm := hCont_e₁.continuous_symm_of_equiv_compact_to_t2
  have hCont_e₂_symm : Continuous e₂.symm := hCont_e₂.continuous_symm_of_equiv_compact_to_t2

  let φ : ℝ × ℝ → ℝ × ℝ := fun p =>
    if hp : p ∈ jordanDisk2D P₁ then (e₂ (e₁.symm ⟨p, hp⟩)).1 else (0, 0)
  let φ_inv : ℝ × ℝ → ℝ × ℝ := fun q =>
    if hq : q ∈ jordanDisk2D P₂ then (e₁ (e₂.symm ⟨q, hq⟩)).1 else (0, 0)

  have hCont_φ : ContinuousOn φ (jordanDisk2D P₁) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (jordanDisk2D P₁).domRestrict φ = Subtype.val ∘ e₂ ∘ e₁.symm := by
      funext ⟨p, hp⟩
      change φ p = (e₂ (e₁.symm ⟨p, hp⟩)).1
      dsimp only [φ]
      simp only [hp, ↓reduceDIte]
    rw [hEq]
    exact continuous_subtype_val.comp (hCont_e₂.comp hCont_e₁_symm)

  have hCont_φinv : ContinuousOn φ_inv (jordanDisk2D P₂) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (jordanDisk2D P₂).domRestrict φ_inv = Subtype.val ∘ e₁ ∘ e₂.symm := by
      funext ⟨q, hq⟩
      change φ_inv q = (e₁ (e₂.symm ⟨q, hq⟩)).1
      dsimp only [φ_inv]
      simp only [hq, ↓reduceDIte]
    rw [hEq]
    exact continuous_subtype_val.comp (hCont_e₁.comp hCont_e₂_symm)

  have hMaps_φ : Set.MapsTo φ (jordanDisk2D P₁) (jordanDisk2D P₂) := by
    intro p hp
    dsimp only [φ]
    simp only [hp, ↓reduceDIte]
    exact (e₂ (e₁.symm ⟨p, hp⟩)).2

  have hMaps_φinv : Set.MapsTo φ_inv (jordanDisk2D P₂) (jordanDisk2D P₁) := by
    intro q hq
    dsimp only [φ_inv]
    simp only [hq, ↓reduceDIte]
    exact (e₁ (e₂.symm ⟨q, hq⟩)).2

  have hLeft_φ : ∀ p ∈ jordanDisk2D P₁, φ_inv (φ p) = p := by
    intro p hp
    have hφp : φ p ∈ jordanDisk2D P₂ := hMaps_φ hp
    dsimp only [φ_inv]
    simp only [hφp, ↓reduceDIte]
    have hSub : (⟨φ p, hφp⟩ : ↥(jordanDisk2D P₂)) = e₂ (e₁.symm ⟨p, hp⟩) := by
      apply Subtype.ext
      dsimp only [φ]
      simp only [hp, ↓reduceDIte]
    rw [hSub, e₂.symm_apply_apply, e₁.apply_symm_apply]

  have hRight_φ : ∀ q ∈ jordanDisk2D P₂, φ (φ_inv q) = q := by
    intro q hq
    have hφq : φ_inv q ∈ jordanDisk2D P₁ := hMaps_φinv hq
    dsimp only [φ]
    simp only [hφq, ↓reduceDIte]
    have hSub : (⟨φ_inv q, hφq⟩ : ↥(jordanDisk2D P₁)) = e₁ (e₂.symm ⟨q, hq⟩) := by
      apply Subtype.ext
      dsimp only [φ_inv]
      simp only [hq, ↓reduceDIte]
    rw [hSub, e₁.symm_apply_apply, e₂.apply_symm_apply]

  have hφ_on_conv : ∀ z ∈ convC, φ (Φ₁ z) = Φ₂ z := by
    intro z hz
    have h1 : Φ₁ z ∈ jordanDisk2D P₁ := hBij₁.mapsTo hz
    dsimp only [φ]
    simp only [h1, ↓reduceDIte]
    have he₁_eq : e₁ ⟨z, hz⟩ = ⟨Φ₁ z, h1⟩ := rfl
    rw [← he₁_eq, e₁.symm_apply_apply]
    rfl

  have hBary_φ : ∀ t ∈ idxTris,
      let d := evalIdxTri2D intDom P₁ t
      let u := evalIdxTri2D intTgt P₂ t
      ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
        φ (α • d.1 + β • d.2.1 + γ • d.2.2) = α • u.1 + β • u.2.1 + γ • u.2.2 := by
    intro t ht d u α β γ hα hβ hγ hsum
    let τ := evalIdxTri2D intParab C t
    obtain ⟨hd_eq, hu_eq, _, _, _, _, _, _, ⟨A₁, hEqA₁⟩, ⟨A₂, hEqA₂⟩⟩ :=
      hCellTransfer t ht
    have hτ1 : τ.1 ∈ triHull2D τ := subset_convexHull ℝ _ (by simp)
    have hτ21 : τ.2.1 ∈ triHull2D τ := subset_convexHull ℝ _ (by simp)
    have hτ22 : τ.2.2 ∈ triHull2D τ := subset_convexHull ℝ _ (by simp)
    have hConv_τ : Convex ℝ (triHull2D τ) := convex_convexHull ℝ _
    let z : ℝ × ℝ := α • τ.1 + β • τ.2.1 + γ • τ.2.2
    have hz_τ : z ∈ triHull2D τ := by
      by_cases hbc : β + γ = 0
      · have hβ0 : β = 0 := by linarith
        have hγ0 : γ = 0 := by linarith
        have hα1 : α = 1 := by linarith
        simpa [z, hα1, hβ0, hγ0] using hτ1
      · have hbc_pos : 0 < β + γ := lt_of_le_of_ne (by linarith) (Ne.symm hbc)
        let q_bc : ℝ × ℝ := (β / (β + γ)) • τ.2.1 + (γ / (β + γ)) • τ.2.2
        have hq_mem : q_bc ∈ triHull2D τ :=
          hConv_τ hτ21 hτ22 (div_nonneg hβ hbc_pos.le) (div_nonneg hγ hbc_pos.le)
            (by field_simp [hbc_pos.ne'])
        have hz_eq : z = α • τ.1 + (β + γ) • q_bc := by
          dsimp only [z, q_bc]
          rw [smul_add, smul_smul, smul_smul,
              mul_div_cancel₀ _ hbc_pos.ne', mul_div_cancel₀ _ hbc_pos.ne', add_assoc]
        rw [hz_eq]
        exact hConv_τ hτ1 hq_mem hα hbc_pos.le (by linarith)
    have hz_conv : z ∈ convC := hTriHull_sub_conv t ht hz_τ
    have hΦ₁z : Φ₁ z = α • d.1 + β • d.2.1 + γ • d.2.2 := by
      rw [hEqA₁ hz_τ, hAffBary3 A₁ τ.1 τ.2.1 τ.2.2 α β γ hsum,
          ← hEqA₁ hτ1, ← hEqA₁ hτ21, ← hEqA₁ hτ22]
      dsimp only [d, τ]
      rw [hd_eq]
    have hΦ₂z : Φ₂ z = α • u.1 + β • u.2.1 + γ • u.2.2 := by
      rw [hEqA₂ hz_τ, hAffBary3 A₂ τ.1 τ.2.1 τ.2.2 α β γ hsum,
          ← hEqA₂ hτ1, ← hEqA₂ hτ21, ← hEqA₂ hτ22]
      dsimp only [u, τ]
      rw [hu_eq]
    rw [← hΦ₁z, hφ_on_conv z hz_conv, hΦ₂z]

  have hBdry_φ : ∀ k : Fin M, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      φ ((1 - α) • (P₁[k.val]'k.isLt) +
          α • (P₁[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) =
        (1 - α) • (P₂.getD k.val (0, 0)) + α • (P₂.getD ((k.val + 1) % M) (0, 0)) := by
    intro k α hα
    have hM_pos : 0 < M := Nat.zero_lt_of_lt k.isLt
    let kp1 : ℕ := (k.val + 1) % M
    have hkp1 : kp1 < M := Nat.mod_lt _ hM_pos
    let z : ℝ × ℝ := (1 - α) • parabolaPt2D k.val + α • parabolaPt2D kp1
    have hz_conv : z ∈ convC :=
      (convex_convexHull ℝ {p : ℝ × ℝ | p ∈ C})
        (subset_convexHull ℝ _ (hParabPt_mem k.val k.isLt))
        (subset_convexHull ℝ _ (hParabPt_mem kp1 hkp1))
        (by linarith [hα.2]) hα.1 (by ring)
    have h1 := hBdry₁ k α hα
    have hk2 : k.val < P₂.length := hLen ▸ k.isLt
    have hkp1_2 : kp1 < P₂.length := hLen ▸ hkp1
    have h2 := hBdry₂ ⟨k.val, hk2⟩ α hα
    have h2' : Φ₂ z = (1 - α) • (P₂.getD k.val (0, 0)) + α • (P₂.getD kp1 (0, 0)) := by
      dsimp only [z, kp1]
      have hmod_eq : (k.val + 1) % P₂.length = (k.val + 1) % M := by rw [← hLen]
      rw [hGetD_lt P₂ k.val hk2, hGetD_lt P₂ ((k.val + 1) % M) hkp1_2]
      simpa [hmod_eq] using h2
    change φ ((1 - α) • (P₁[k.val]'k.isLt) + α • (P₁[kp1]'hkp1)) =
      (1 - α) • (P₂.getD k.val (0, 0)) + α • (P₂.getD kp1 (0, 0))
    rw [← h1, hφ_on_conv z hz_conv, h2']

  refine ⟨σ₂, centStart, intDom, intTgt, idxTris, φ, φ_inv, ?_⟩
  dsimp only
  refine ⟨hσ₂_cases, ?_, ?_, hIdxNe, hIdxNodup, ?_, hConfDom, ?_, hPW_tgt, hInterBoth,
    ?_, ?_, hUnionDom, hUnionTgt, ?_, ?_, hIntFan₀, ?_,
    hCont_φ, hCont_φinv, hMaps_φ, hMaps_φinv, hLeft_φ, hRight_φ, hBary_φ, hBdry_φ⟩
  · rw [hLenDom]; exact hCentLt₀
  · rw [hLenTgt, hLenDom]
  · intro t ht
    rw [hLenDom]
    exact hTriBounds₀ t ht
  · intro u hu
    rcases List.mem_map.mp hu with ⟨t, ht, rfl⟩
    exact (hCellTransfer t ht).2.2.2.1
  · intro i₁ i₂ hEq
    apply Fin.ext
    exact hInjDom₀ i₁.val i₂.val (by rw [← hLenDom]; exact i₁.isLt)
      (by rw [← hLenDom]; exact i₂.isLt) hEq
  · intro i₁ i₂ hEq
    apply Fin.ext
    exact hInjTgt₀ i₁.val i₂.val (by rw [← hLenDom]; exact i₁.isLt)
      (by rw [← hLenDom]; exact i₂.isLt) hEq
  · intro k
    rw [hLenDom]
    exact hBdryUniq₀ k
  · intro c u v hcuv hnot
    rw [hLenDom] at hnot
    exact hIntTwin₀ c u v hcuv hnot
  · intro k
    rw [hLenDom]
    exact hBdryFan₀ k


theorem chs_annular_closure_and_ccw_norm : ∀ (hWind : WindingEngineSpec),
      (∀ (Q : List (ℝ × ℝ)), IsSimplePoly2D Q →
        ∃ (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
          PolyTriangulationData Q ε tris) →
      ∀ (C₂ C₂_rim : List (ℝ × ℝ)),
        IsSimplePoly2D C₂ →
        IsSimplePoly2D C₂_rim →
        IsCompact (jordanDisk2D C₂) →
        IsCompact (jordanDisk2D C₂_rim) →
        IsOpen (jordanInt2D C₂) →
        IsOpen (jordanInt2D C₂_rim) →
        jordanDisk2D C₂ ⊆ jordanInt2D C₂_rim →
        (let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
         let U_ann : Set (ℝ × ℝ) := jordanInt2D C₂_rim \ jordanDisk2D C₂
         U_ann.Nonempty ∧
         IsOpen U_ann ∧
         closure U_ann = B_col2 ∧
         ∃ C₂_pos : List (ℝ × ℝ),
           IsSimplePoly2D C₂_pos ∧
           polyEdgeSet2D C₂_pos = polyEdgeSet2D C₂ ∧
           (∀ i : Fin C₂_pos.length, ∃ k : Fin C₂.length,
             ({C₂_pos[i.val]'i.isLt,
               C₂_pos[(i.val + 1) % C₂_pos.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))} : Set (ℝ × ℝ)) =
             {C₂[k.val]'k.isLt,
              C₂[(k.val + 1) % C₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))}) ∧
           (∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D C₂_pos → wRay C₂_pos x = 0 ∨ wRay C₂_pos x = 1) ∧
           ∀ i : Fin C₂_pos.length,
             let a := C₂_pos[i.val]'i.isLt
             let b := C₂_pos[(i.val + 1) % C₂_pos.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
             let nL : ℝ × ℝ := (-(b.2 - a.2), b.1 - a.1)
             ∀ q ∈ openSegment ℝ a b, ∃ δ_q > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) δ_q,
               q + δ • nL ∈ jordanInt2D C₂ ∧ q - δ • nL ∈ U_ann) :=
by
  classical
  intro hWind hMeisters C₂ C₂_rim
    hSimp_C2 hSimp_rim hComp_C2 hComp_rim hOpen_C2 hOpen_rim hC2_sub_rim
  let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
  let U_ann : Set (ℝ × ℝ) := jordanInt2D C₂_rim \ jordanDisk2D C₂
  have hGetEq : ∀ (P : List (ℝ × ℝ)) {m₁ m₂ : ℕ} (h₁ : m₁ < P.length) (h₂ : m₂ < P.length),
      m₁ = m₂ → P[m₁]'h₁ = P[m₂]'h₂ := by
    rintro P m₁ m₂ h₁ h₂ rfl
    rfl
  have hSegComp : ∀ u v : ℝ × ℝ, IsCompact (segment ℝ u v) := by
    intro u v
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have hSegDet0 : ∀ {u v p : ℝ × ℝ}, p ∈ segment ℝ u v → det2D (v - u) (p - u) = 0 := by
    intro u v p hp
    rw [segment_eq_image] at hp
    rcases hp with ⟨θ, _, rfl⟩
    simp only [det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hSqPos : ∀ {u v : ℝ × ℝ}, u ≠ v → 0 < (v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2 := by
    intro u v huv
    by_contra hng
    have hle : (v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2 ≤ 0 := le_of_not_gt hng
    have h1 : (v.1 - u.1) ^ 2 = 0 := by nlinarith [sq_nonneg (v.1 - u.1), sq_nonneg (v.2 - u.2)]
    have h2 : (v.2 - u.2) ^ 2 = 0 := by nlinarith [sq_nonneg (v.1 - u.1), sq_nonneg (v.2 - u.2)]
    apply huv
    ext
    · nlinarith [sq_eq_zero_iff.mp h1]
    · nlinarith [sq_eq_zero_iff.mp h2]
  
  have hRevProps : ∀ (Q : List (ℝ × ℝ)), IsSimplePoly2D Q →
      IsSimplePoly2D Q.reverse ∧
      polyEdgeSet2D Q.reverse = polyEdgeSet2D Q ∧
      (∀ i : Fin Q.reverse.length, ∃ k : Fin Q.length,
        ({Q.reverse[i.val]'i.isLt,
          Q.reverse[(i.val + 1) % Q.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))} :
            Set (ℝ × ℝ)) =
        {Q[k.val]'k.isLt,
         Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))}) ∧
      (∀ x : ℝ × ℝ, wRay Q.reverse x = -wRay Q x) := by
    intro Q hSimp
    let L : ℕ := Q.length
    have hL3 : 3 ≤ L := hSimp.1
    have hL_pos : 0 < L := by omega
    have hLenR : Q.reverse.length = L := List.length_reverse
    have hModLen : ∀ m : ℕ, m % Q.reverse.length = m % L := fun m => congrArg (m % ·) hLenR
    let φ_nat : ℕ → ℕ := fun m => L - 1 - (m + 1) % L
    have hPhiLt : ∀ m : ℕ, φ_nat m < L := by
      intro m
      have hmod : (m + 1) % L < L := Nat.mod_lt (m + 1) hL_pos
      dsimp only [φ_nat]
      omega
    have hPhiNext : ∀ m : ℕ, m < L → (φ_nat m + 1) % L = L - 1 - m := by
      intro m hm
      by_cases hm1 : m + 1 < L
      · have hmod1 : (m + 1) % L = m + 1 := Nat.mod_eq_of_lt hm1
        have hval : φ_nat m + 1 = L - 1 - m := by
          dsimp only [φ_nat]
          omega
        rw [hval, Nat.mod_eq_of_lt (by omega)]
      · have hm_eq : m + 1 = L := by omega
        have hmod1 : (m + 1) % L = 0 := by rw [hm_eq, Nat.mod_self]
        have hval : φ_nat m + 1 = L := by
          dsimp only [φ_nat]
          omega
        rw [hval, Nat.mod_self]
        omega
    have hPhiInv : ∀ m : ℕ, m < L → φ_nat (φ_nat m) = m := by
      intro m hm
      have h1 : (φ_nat m + 1) % L = L - 1 - m := hPhiNext m hm
      change L - 1 - (φ_nat m + 1) % L = m
      rw [h1]
      omega
    let φ : Fin Q.reverse.length → Fin L := fun i => ⟨φ_nat i.val, hPhiLt i.val⟩
    let e_rev : Fin Q.reverse.length ≃ Fin L := {
      toFun := φ
      invFun := fun k => ⟨φ_nat k.val, by rw [hLenR]; exact hPhiLt k.val⟩
      left_inv := fun i => Fin.ext (hPhiInv i.val (by rw [← hLenR]; exact i.isLt))
      right_inv := fun k => Fin.ext (hPhiInv k.val k.isLt)
    }
    have hR_a : ∀ i : Fin Q.reverse.length,
        Q.reverse[i.val]'i.isLt =
          Q[((φ i).val + 1) % L]'(Nat.mod_lt _ hL_pos) := by
      intro i
      rw [List.getElem_reverse]
      apply hGetEq
      dsimp only [φ, L]
      exact (hPhiNext i.val (by rw [← hLenR]; exact i.isLt)).symm
    have hR_b : ∀ i : Fin Q.reverse.length,
        Q.reverse[(i.val + 1) % Q.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          Q[(φ i).val]'(φ i).isLt := by
      intro i
      rw [List.getElem_reverse]
      apply hGetEq
      dsimp only [φ, φ_nat, L]
      rw [hModLen]
    have hR_pair : ∀ i : Fin Q.reverse.length,
        ({Q.reverse[i.val]'i.isLt,
          Q.reverse[(i.val + 1) % Q.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))} :
            Set (ℝ × ℝ)) =
        {Q[(φ i).val]'(φ i).isLt,
         Q[((φ i).val + 1) % L]'(Nat.mod_lt _ hL_pos)} := by
      intro i
      rw [hR_a i, hR_b i, Set.pair_comm]
    have hR_seg : ∀ i : Fin Q.reverse.length,
        segment ℝ (Q.reverse[i.val]'i.isLt)
          (Q.reverse[(i.val + 1) % Q.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
        segment ℝ (Q[(φ i).val]'(φ i).isLt)
          (Q[((φ i).val + 1) % L]'(Nat.mod_lt _ hL_pos)) := by
      intro i
      rw [hR_a i, hR_b i, segment_symm]
    have hEdgeEq : polyEdgeSet2D Q.reverse = polyEdgeSet2D Q := by
      ext x
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      constructor
      · rintro ⟨i, hx⟩
        exact ⟨φ i, by rwa [← hR_seg i]⟩
      · rintro ⟨k, hx⟩
        refine ⟨e_rev.symm k, ?_⟩
        have hk : φ (e_rev.symm k) = k := e_rev.apply_symm_apply k
        rw [hR_seg (e_rev.symm k), hk]
        exact hx
    have hSimpR : IsSimplePoly2D Q.reverse := by
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro i hEq
        rw [hR_a i, hR_b i] at hEq
        exact hSimp.2.1 (φ i) hEq.symm
      · intro i x hx
        let i₁ : Fin Q.reverse.length :=
          ⟨(i.val + 1) % Q.reverse.length, Nat.mod_lt _ (by omega)⟩
        have hi1_next : (i₁.val + 1) % Q.reverse.length = (i.val + 2) % Q.reverse.length := by
          dsimp only [i₁]
          exact Nat.mod_add_mod (i.val + 1) Q.reverse.length 1
        have hseg2_R :
            segment ℝ
              (Q.reverse[(i.val + 1) % Q.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
              (Q.reverse[(i.val + 2) % Q.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
            segment ℝ (Q.reverse[i₁.val]'i₁.isLt)
              (Q.reverse[(i₁.val + 1) % Q.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt))) := by
          rw [hGetEq Q.reverse _ _ hi1_next.symm]
        rw [hseg2_R, hR_seg i, hR_seg i₁] at hx
        let k₀ : Fin L := φ i₁
        have hk0_next : (k₀.val + 1) % L = (φ i).val := by
          dsimp only [k₀, φ, i₁]
          rw [hPhiNext _ (by rw [← hLenR]; exact i₁.isLt), hModLen]
        have hk0_next2 : (k₀.val + 2) % L = ((φ i).val + 1) % L := by
          calc (k₀.val + 2) % L = ((k₀.val + 1) % L + 1) % L :=
                (Nat.mod_add_mod (k₀.val + 1) L 1).symm
            _ = ((φ i).val + 1) % L := by rw [hk0_next]
        have hseg2_Q :
            segment ℝ (Q[(φ i).val]'(φ i).isLt) (Q[((φ i).val + 1) % L]'(Nat.mod_lt _ hL_pos)) =
            segment ℝ (Q[(k₀.val + 1) % L]'(Nat.mod_lt _ hL_pos))
              (Q[(k₀.val + 2) % L]'(Nat.mod_lt _ hL_pos)) := by
          rw [hGetEq Q _ _ hk0_next.symm, hGetEq Q _ _ hk0_next2.symm]
        rw [hseg2_Q, Set.inter_comm] at hx
        have hx_mem := hSimp.2.2.1 k₀ hx
        rw [Set.mem_singleton_iff] at hx_mem ⊢
        rw [hx_mem, hR_b i]
        exact hGetEq Q _ _ hk0_next
      · intro i j hij hi1j hj1i
        rw [hR_seg i, hR_seg j]
        apply hSimp.2.2.2 (φ i) (φ j)
        · intro hEq
          apply hij
          have h1 := hPhiInv i.val (by rw [← hLenR]; exact i.isLt)
          have h2 := hPhiInv j.val (by rw [← hLenR]; exact j.isLt)
          have h3 : φ_nat (φ i).val = φ_nat (φ j).val := congrArg φ_nat hEq
          dsimp only [φ] at h3
          omega
        · intro hEq
          apply hj1i
          have h1 : ((φ i).val + 1) % L = L - 1 - i.val :=
            hPhiNext i.val (by rw [← hLenR]; exact i.isLt)
          rw [h1] at hEq
          dsimp only [φ, φ_nat] at hEq
          have hiL : i.val < L := by rw [← hLenR]; exact i.isLt
          have hjmod : (j.val + 1) % L < L := Nat.mod_lt _ hL_pos
          rw [hModLen]
          omega
        · intro hEq
          apply hi1j
          have h1 : ((φ j).val + 1) % L = L - 1 - j.val :=
            hPhiNext j.val (by rw [← hLenR]; exact j.isLt)
          rw [h1] at hEq
          dsimp only [φ, φ_nat] at hEq
          have hjL : j.val < L := by rw [← hLenR]; exact j.isLt
          have himod : (i.val + 1) % L < L := Nat.mod_lt _ hL_pos
          rw [hModLen]
          omega
    have hwRay_rev : ∀ x : ℝ × ℝ, wRay Q.reverse x = -wRay Q x := by
      intro x
      unfold wRay
      rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
      have hterm : ∀ i : Fin Q.reverse.length,
          edgeCrossInt (Q.reverse[i.val]'i.isLt)
            (Q.reverse[(i.val + 1) % Q.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) x =
          -edgeCrossInt (Q[(e_rev i).val]'(e_rev i).isLt)
            (Q[((e_rev i).val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (e_rev i).isLt))) x := by
        intro i
        rw [hR_a i, hR_b i]
        exact hWind.1 _ _ x
      simp_rw [hterm]
      rw [Finset.sum_neg_distrib]
      congr 1
      exact Equiv.sum_comp e_rev (fun k : Fin Q.length =>
        edgeCrossInt (Q[k.val]'k.isLt)
          (Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) x)
    exact ⟨hSimpR, hEdgeEq, fun i => ⟨φ i, hR_pair i⟩, hwRay_rev⟩
  obtain ⟨ε₂, tris₂, hPT₂⟩ := hMeisters C₂ hSimp_C2
  set C₂_pos : List (ℝ × ℝ) := if ε₂ = 1 then C₂ else C₂.reverse with hC₂_pos_def
  have hRev_C2 := hRevProps C₂ hSimp_C2
  have hPosProps :
      IsSimplePoly2D C₂_pos ∧
      polyEdgeSet2D C₂_pos = polyEdgeSet2D C₂ ∧
      (∀ i : Fin C₂_pos.length, ∃ k : Fin C₂.length,
        ({C₂_pos[i.val]'i.isLt,
          C₂_pos[(i.val + 1) % C₂_pos.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))} :
            Set (ℝ × ℝ)) =
        {C₂[k.val]'k.isLt,
         C₂[(k.val + 1) % C₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))}) ∧
      (∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D C₂_pos → wRay C₂_pos x = 0 ∨ wRay C₂_pos x = 1) ∧
      (∀ x : ℝ × ℝ, wRay C₂ x ≠ 0 ↔ wRay C₂_pos x ≠ 0) := by
    by_cases hε2 : ε₂ = 1
    · have hEq_pos : C₂_pos = C₂ := by
        rw [hC₂_pos_def]
        simp [hε2]
      rw [hEq_pos]
      refine ⟨hSimp_C2, rfl, fun i => ⟨i, rfl⟩, ?_, fun _ => Iff.rfl⟩
      intro x _
      exact hPT₂.2.2.2.2.2 hε2 x
    · have hε2_neg : ε₂ = -1 := by
        rcases hPT₂.1 with h | h
        · exact absurd h hε2
        · exact h
      have hEq_pos : C₂_pos = C₂.reverse := by
        rw [hC₂_pos_def]
        simp [hε2]
      rw [hEq_pos]
      refine ⟨hRev_C2.1, hRev_C2.2.1, hRev_C2.2.2.1, ?_, ?_⟩
      · intro x hx
        rw [hRev_C2.2.1] at hx
        have hw := (hPT₂.2.2.2.2.1 x hx).2
        rw [hε2_neg] at hw
        rw [hRev_C2.2.2.2 x]
        omega
      · intro x
        rw [hRev_C2.2.2.2 x]
        omega
  rcases hPosProps with ⟨hSimp_pos, hEdge_pos, hUndir_pos, hwRay_pos, hwRay_nz_iff⟩
  
  have hJump_pos : ∀ i : Fin C₂_pos.length,
      let a := C₂_pos[i.val]'i.isLt
      let b := C₂_pos[(i.val + 1) % C₂_pos.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      let nL : ℝ × ℝ := (-(b.2 - a.2), b.1 - a.1)
      ∀ q ∈ openSegment ℝ a b, ∃ δ_q > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) δ_q,
        q + δ • nL ∈ jordanInt2D C₂ ∧ q - δ • nL ∈ U_ann := by
    intro i
    dsimp only
    let L_pos : ℕ := C₂_pos.length
    have hLp3 : 3 ≤ L_pos := hSimp_pos.1
    have hLp_pos : 0 < L_pos := by omega
    let a : ℝ × ℝ := C₂_pos[i.val]'i.isLt
    let b : ℝ × ℝ := C₂_pos[(i.val + 1) % L_pos]'(Nat.mod_lt _ hLp_pos)
    let nL : ℝ × ℝ := (-(b.2 - a.2), b.1 - a.1)
    intro q hq
    have hab_ne : a ≠ b := hSimp_pos.2.1 i
    have hq_seg : q ∈ segment ℝ a b := openSegment_subset_segment ℝ a b hq
    have hq_edge_pos : q ∈ polyEdgeSet2D C₂_pos := Set.mem_iUnion.mpr ⟨i, hq_seg⟩
    have hq_rim : q ∈ jordanInt2D C₂_rim :=
      hC2_sub_rim (Or.inl (hEdge_pos ▸ hq_edge_pos))
    obtain ⟨r_rim, hr_rim_pos, hBall_rim⟩ := Metric.isOpen_iff.mp hOpen_rim q hq_rim
    let mid : ℝ × ℝ := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
    have hmid_open : mid ∈ openSegment ℝ a b :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    let S_sub : Set (ℝ × ℝ) := segment ℝ q mid
    have hS_sub_open : S_sub ⊆ openSegment ℝ a b :=
      (convex_openSegment a b).segment_subset hq hmid_open
    have ha_not_open : a ∉ openSegment ℝ a b := by
      rw [left_mem_openSegment_iff]
      exact hab_ne
    have hb_not_open : b ∉ openSegment ℝ a b := by
      rw [right_mem_openSegment_iff]
      exact hab_ne
    have hComp_S : IsCompact S_sub := hSegComp q mid
    have hNe_S : S_sub.Nonempty := ⟨q, left_mem_segment ℝ q mid⟩
    let seg_pos : Fin L_pos → Set (ℝ × ℝ) := fun j =>
      segment ℝ (C₂_pos[j.val]'j.isLt) (C₂_pos[(j.val + 1) % L_pos]'(Nat.mod_lt _ hLp_pos))
    let I_other : Finset (Fin L_pos) := Finset.univ.erase i
    let E_other : Set (ℝ × ℝ) := ⋃ j ∈ (I_other : Set (Fin L_pos)), seg_pos j
    have hComp_E : IsCompact E_other :=
      I_other.finite_toSet.isCompact_biUnion (fun j _ => hSegComp _ _)
    let j₁ : Fin L_pos := ⟨(i.val + 1) % L_pos, Nat.mod_lt _ hLp_pos⟩
    have hj1_ne_i : j₁ ≠ i := by
      intro hEq
      have hval : (i.val + 1) % L_pos = i.val := congrArg Fin.val hEq
      by_cases hlt : i.val + 1 < L_pos
      · rw [Nat.mod_eq_of_lt hlt] at hval
        omega
      · have hi_eq : i.val + 1 = L_pos := by omega
        rw [hi_eq, Nat.mod_self] at hval
        omega
    have hj1_mem : j₁ ∈ I_other := Finset.mem_erase.mpr ⟨hj1_ne_i, Finset.mem_univ j₁⟩
    have hNe_E : E_other.Nonempty :=
      ⟨C₂_pos[j₁.val]'j₁.isLt, Set.mem_biUnion hj1_mem (left_mem_segment ℝ _ _)⟩
    have hDisj_SE : Disjoint S_sub E_other := by
      rw [Set.disjoint_left]
      intro x hxS hxE
      have hx_open : x ∈ openSegment ℝ a b := hS_sub_open hxS
      have hx_seg_i : x ∈ seg_pos i := openSegment_subset_segment ℝ a b hx_open
      rw [Set.mem_iUnion₂] at hxE
      rcases hxE with ⟨j, hj_mem, hx_seg_j⟩
      have hj_ne_i : j ≠ i := (Finset.mem_erase.mp hj_mem).1
      have hij_val : i.val ≠ j.val := fun h => hj_ne_i (Fin.ext h.symm)
      by_cases hi1j : (i.val + 1) % L_pos = j.val
      · have hj1 : (j.val + 1) % L_pos = (i.val + 2) % L_pos := by
          rw [← hi1j]
          exact Nat.mod_add_mod (i.val + 1) L_pos 1
        have hseg_j_eq : seg_pos j =
            segment ℝ b (C₂_pos[(i.val + 2) % L_pos]'(Nat.mod_lt _ hLp_pos)) := by
          dsimp only [seg_pos, b, L_pos]
          rw [hGetEq C₂_pos _ _ hi1j, hGetEq C₂_pos _ _ hj1]
        rw [hseg_j_eq] at hx_seg_j
        have hxb : x = b := Set.mem_singleton_iff.mp (hSimp_pos.2.2.1 i ⟨hx_seg_i, hx_seg_j⟩)
        exact hb_not_open (hxb ▸ hx_open)
      · by_cases hj1i : (j.val + 1) % L_pos = i.val
        · have hi1 : (i.val + 1) % L_pos = (j.val + 2) % L_pos := by
            rw [← hj1i]
            exact Nat.mod_add_mod (j.val + 1) L_pos 1
          have hseg_i_eq : seg_pos i =
              segment ℝ a (C₂_pos[(j.val + 2) % L_pos]'(Nat.mod_lt _ hLp_pos)) := by
            dsimp only [seg_pos, a, L_pos]
            rw [hGetEq C₂_pos _ _ hi1]
          have ha_eq : a = C₂_pos[(j.val + 1) % L_pos]'(Nat.mod_lt _ hLp_pos) :=
            hGetEq C₂_pos _ _ hj1i.symm
          rw [hseg_i_eq, ha_eq] at hx_seg_i
          have hxa : x = C₂_pos[(j.val + 1) % L_pos]'(Nat.mod_lt _ hLp_pos) :=
            Set.mem_singleton_iff.mp (hSimp_pos.2.2.1 j ⟨hx_seg_j, hx_seg_i⟩)
          rw [← ha_eq] at hxa
          exact ha_not_open (hxa ▸ hx_open)
        · exact Set.disjoint_left.mp (hSimp_pos.2.2.2 i j hij_val hi1j hj1i) hx_seg_i hx_seg_j
    obtain ⟨⟨u₀, v₀⟩, ⟨hu₀_S, hv₀_E⟩, hMin_SE⟩ :=
      (hComp_S.prod hComp_E).exists_isMinOn (hNe_S.prod hNe_E) continuous_dist.continuousOn
    have hMin_SE' : ∀ p ∈ S_sub ×ˢ E_other, dist u₀ v₀ ≤ dist p.1 p.2 :=
      isMinOn_iff.mp hMin_SE
    have huv₀_ne : u₀ ≠ v₀ := fun hEq =>
      Set.disjoint_left.mp hDisj_SE hu₀_S (hEq ▸ hv₀_E)
    let d_other : ℝ := dist u₀ v₀
    have hd_other_pos : 0 < d_other := dist_pos.mpr huv₀_ne
    obtain ⟨δ₀, hδ₀_pos, hJmp⟩ := hWind.2.2.2.1 C₂_pos hSimp_pos i
    have hnL1_pos : 0 < ‖nL‖ + 1 := by linarith [norm_nonneg nL]
    let δ_q : ℝ := min δ₀ (min (d_other / (‖nL‖ + 1)) (r_rim / (‖nL‖ + 1)))
    have hδq_pos : 0 < δ_q :=
      lt_min hδ₀_pos (lt_min (div_pos hd_other_pos hnL1_pos) (div_pos hr_rim_pos hnL1_pos))
    refine ⟨δ_q, hδq_pos, ?_⟩
    intro δ hδ
    have hδ_pos : 0 < δ := hδ.1
    have hδ_lt_0 : δ < δ₀ := lt_of_lt_of_le hδ.2 (min_le_left _ _)
    have hδ_lt_d : δ < d_other / (‖nL‖ + 1) :=
      lt_of_lt_of_le hδ.2 (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδ_lt_r : δ < r_rim / (‖nL‖ + 1) :=
      lt_of_lt_of_le hδ.2 (le_trans (min_le_right _ _) (min_le_right _ _))
    have hδnL_lt_d : δ * ‖nL‖ < d_other := by
      have h1 : δ * (‖nL‖ + 1) < d_other := (lt_div_iff₀ hnL1_pos).mp hδ_lt_d
      nlinarith [norm_nonneg nL]
    have hδnL_lt_r : δ * ‖nL‖ < r_rim := by
      have h1 : δ * (‖nL‖ + 1) < r_rim := (lt_div_iff₀ hnL1_pos).mp hδ_lt_r
      nlinarith [norm_nonneg nL]
    have hTrans : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
        q + (sgn * δ) • nL ∉ polyEdgeSet2D C₂_pos ∧
        wRay C₂_pos (q + (sgn * δ) • nL) = wRay C₂_pos (mid + (sgn * δ) • nL) := by
      intro sgn hsgn
      let T : Set (ℝ × ℝ) := (fun u : ℝ × ℝ => u + (sgn * δ) • nL) '' S_sub
      have hDisj_T : Disjoint T (polyEdgeSet2D C₂_pos) := by
        rw [Set.disjoint_left]
        rintro y ⟨u, hu_S, rfl⟩ hy_edge
        rw [polyEdgeSet2D, Set.mem_iUnion] at hy_edge
        rcases hy_edge with ⟨j, hy_seg_j⟩
        by_cases hji : j = i
        · rw [hji] at hy_seg_j
          have hu_seg_i : u ∈ seg_pos i :=
            openSegment_subset_segment ℝ a b (hS_sub_open hu_S)
          have hdet_u : det2D (b - a) (u - a) = 0 := hSegDet0 hu_seg_i
          have hdet_y : det2D (b - a) ((u + (sgn * δ) • nL) - a) = 0 := hSegDet0 hy_seg_j
          have hdiff : det2D (b - a) ((u + (sgn * δ) • nL) - a) - det2D (b - a) (u - a) =
              sgn * δ * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := by
            simp only [det2D, nL, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            ring
          rw [hdet_y, hdet_u, sub_self] at hdiff
          have hsq : 0 < (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := hSqPos hab_ne
          rcases hsgn with rfl | rfl <;> nlinarith
        · have hj_mem : j ∈ I_other := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
          have hy_E : u + (sgn * δ) • nL ∈ E_other := Set.mem_biUnion hj_mem hy_seg_j
          have hdist_ge : d_other ≤ dist u (u + (sgn * δ) • nL) :=
            hMin_SE' (u, u + (sgn * δ) • nL) ⟨hu_S, hy_E⟩
          have hdist_eq : dist u (u + (sgn * δ) • nL) = δ * ‖nL‖ := by
            rw [dist_eq_norm, show u - (u + (sgn * δ) • nL) = -((sgn * δ) • nL) by abel,
              norm_neg, norm_smul, Real.norm_eq_abs]
            have habs : |sgn * δ| = δ := by
              rcases hsgn with rfl | rfl
              · rw [one_mul, abs_of_pos hδ_pos]
              · rw [neg_one_mul, abs_neg, abs_of_pos hδ_pos]
            rw [habs]
          linarith
      have hPre_T : IsPreconnected T :=
        (convex_segment q mid).isPreconnected.image _
          (continuous_id.add continuous_const).continuousOn
      have hq_T : q + (sgn * δ) • nL ∈ T := Set.mem_image_of_mem _ (left_mem_segment ℝ q mid)
      have hmid_T : mid + (sgn * δ) • nL ∈ T := Set.mem_image_of_mem _ (right_mem_segment ℝ q mid)
      exact ⟨fun h => Set.disjoint_left.mp hDisj_T hq_T h,
        hWind.2.2.1 C₂_pos hSimp_pos.1 T hPre_T hDisj_T _ hq_T _ hmid_T⟩
    have hPlus := hTrans 1 (Or.inl rfl)
    rw [one_mul] at hPlus
    have hMinus := hTrans (-1) (Or.inr rfl)
    simp only [neg_one_mul, neg_smul, ← sub_eq_add_neg] at hMinus
    have hMidJmp := (hJmp δ hδ_pos hδ_lt_0).2.2
    have hqJmp : wRay C₂_pos (q + δ • nL) - wRay C₂_pos (q - δ • nL) = 1 := by
      rw [hPlus.2, hMinus.2]
      exact hMidJmp
    have hw_plus_01 := hwRay_pos (q + δ • nL) hPlus.1
    have hw_minus_01 := hwRay_pos (q - δ • nL) hMinus.1
    have hw_plus_eq : wRay C₂_pos (q + δ • nL) = 1 := by omega
    have hw_minus_eq : wRay C₂_pos (q - δ • nL) = 0 := by omega
    constructor
    · refine ⟨?_, ?_⟩
      · rw [← hEdge_pos]
        exact hPlus.1
      · rw [hwRay_nz_iff, hw_plus_eq]
        decide
    · refine ⟨?_, ?_⟩
      · apply hBall_rim
        rw [Metric.mem_ball, dist_eq_norm, show q - δ • nL - q = -(δ • nL) by abel,
          norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
        exact hδnL_lt_r
      · rintro (hE | hI)
        · rw [← hEdge_pos] at hE
          exact hMinus.1 hE
        · exact (hwRay_nz_iff (q - δ • nL)).mp hI.2 hw_minus_eq
  
  let triH1 : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) → ℝ :=
    fun t q => det2D (t.2.2 - t.2.1) (q - t.2.1)
  let triH2 : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) → ℝ :=
    fun t q => det2D (t.1 - t.2.2) (q - t.2.2)
  let triH3 : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) → ℝ :=
    fun t q => det2D (t.2.1 - t.1) (q - t.1)
  have hDetAff : ∀ (w p₀ x y : ℝ × ℝ) (u v : ℝ), u + v = 1 →
      det2D w ((u • x + v • y) - p₀) = u * det2D w (x - p₀) + v * det2D w (y - p₀) := by
    intro w p₀ x y u v huv
    have hv : v = 1 - u := by linarith
    subst hv
    simp only [det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hTriHull_iff : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      ∀ q : ℝ × ℝ, q ∈ triHull2D t ↔ 0 ≤ triH1 t q ∧ 0 ≤ triH2 t q ∧ 0 ≤ triH3 t q := by
    intro t hDt q
    let D_t : ℝ := det2D (t.2.1 - t.1) (t.2.2 - t.1)
    constructor
    · intro hq
      let H_set : Set (ℝ × ℝ) := {z | 0 ≤ triH1 t z ∧ 0 ≤ triH2 t z ∧ 0 ≤ triH3 t z}
      suffices hSub : triHull2D t ⊆ H_set from hSub hq
      apply convexHull_min
      · intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · refine ⟨?_, ?_, ?_⟩
          · have h : triH1 t t.1 = D_t := by
              simp only [triH1, D_t, det2D, Prod.fst_sub, Prod.snd_sub]; ring
            linarith
          · have h : triH2 t t.1 = 0 := by
              simp only [triH2, det2D, Prod.fst_sub, Prod.snd_sub]; ring
            linarith
          · have h : triH3 t t.1 = 0 := by
              simp only [triH3, det2D, Prod.fst_sub, Prod.snd_sub]; ring
            linarith
        · refine ⟨?_, ?_, ?_⟩
          · have h : triH1 t t.2.1 = 0 := by
              simp only [triH1, det2D, Prod.fst_sub, Prod.snd_sub]; ring
            linarith
          · have h : triH2 t t.2.1 = D_t := by
              simp only [triH2, D_t, det2D, Prod.fst_sub, Prod.snd_sub]; ring
            linarith
          · have h : triH3 t t.2.1 = 0 := by
              simp only [triH3, det2D, Prod.fst_sub, Prod.snd_sub]; ring
            linarith
        · refine ⟨?_, ?_, ?_⟩
          · have h : triH1 t t.2.2 = 0 := by
              simp only [triH1, det2D, Prod.fst_sub, Prod.snd_sub]; ring
            linarith
          · have h : triH2 t t.2.2 = 0 := by
              simp only [triH2, det2D, Prod.fst_sub, Prod.snd_sub]; ring
            linarith
          · have h : triH3 t t.2.2 = D_t := rfl
            linarith
      · intro x hx y hy u v hu hv huv
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [triH1]
          rw [hDetAff _ _ x y u v huv]
          exact add_nonneg (mul_nonneg hu hx.1) (mul_nonneg hv hy.1)
        · dsimp only [triH2]
          rw [hDetAff _ _ x y u v huv]
          exact add_nonneg (mul_nonneg hu hx.2.1) (mul_nonneg hv hy.2.1)
        · dsimp only [triH3]
          rw [hDetAff _ _ x y u v huv]
          exact add_nonneg (mul_nonneg hu hx.2.2) (mul_nonneg hv hy.2.2)
    · rintro ⟨h1, h2, h3⟩
      have hDt_ne : D_t ≠ 0 := ne_of_gt hDt
      have hSumH : triH1 t q + triH2 t q + triH3 t q = D_t := by
        simp only [triH1, triH2, triH3, D_t, det2D, Prod.fst_sub, Prod.snd_sub]
        ring
      have hCramer : (triH1 t q) • t.1 + (triH2 t q) • t.2.1 + (triH3 t q) • t.2.2 = D_t • q := by
        ext <;> simp only [triH1, triH2, triH3, D_t, det2D, Prod.fst_sub, Prod.snd_sub,
          Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      let α : ℝ := triH1 t q / D_t
      let β : ℝ := triH2 t q / D_t
      let γ : ℝ := triH3 t q / D_t
      have hα : 0 ≤ α := div_nonneg h1 (le_of_lt hDt)
      have hβ : 0 ≤ β := div_nonneg h2 (le_of_lt hDt)
      have hγ : 0 ≤ γ := div_nonneg h3 (le_of_lt hDt)
      have hαβγ : α + β + γ = 1 := by
        dsimp only [α, β, γ]
        rw [← add_div, ← add_div, hSumH, div_self hDt_ne]
      have hq_comb : α • t.1 + β • t.2.1 + γ • t.2.2 = q := by
        have hmul : D_t⁻¹ • ((triH1 t q) • t.1 + (triH2 t q) • t.2.1 + (triH3 t q) • t.2.2) =
            D_t⁻¹ • (D_t • q) := congrArg (D_t⁻¹ • ·) hCramer
        simp only [smul_add, smul_smul, inv_mul_cancel₀ hDt_ne, one_smul] at hmul
        simpa only [α, β, γ, div_eq_inv_mul] using hmul
      have ht1 : t.1 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
      have ht2 : t.2.1 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
      have ht3 : t.2.2 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
      have hConv : Convex ℝ (triHull2D t) := convex_convexHull ℝ _
      by_cases hβγ : β + γ = 0
      · have hβ0 : β = 0 := by linarith
        have hγ0 : γ = 0 := by linarith
        have hα1 : α = 1 := by linarith
        rw [← hq_comb, hα1, hβ0, hγ0]
        simp [ht1]
      · have hβγ_pos : 0 < β + γ := lt_of_le_of_ne (add_nonneg hβ hγ) (Ne.symm hβγ)
        let m : ℝ × ℝ := (β / (β + γ)) • t.2.1 + (γ / (β + γ)) • t.2.2
        have hm_mem : m ∈ triHull2D t := by
          apply hConv ht2 ht3 (div_nonneg hβ (le_of_lt hβγ_pos)) (div_nonneg hγ (le_of_lt hβγ_pos))
          rw [← add_div, div_self (ne_of_gt hβγ_pos)]
        have hq_m : q = α • t.1 + (β + γ) • m := by
          rw [← hq_comb]
          dsimp only [m]
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ (ne_of_gt hβγ_pos),
            mul_div_cancel₀ _ (ne_of_gt hβγ_pos), add_assoc]
        rw [hq_m]
        exact hConv ht1 hm_mem hα (le_of_lt hβγ_pos) (by linarith)
  obtain ⟨ε_rim, tris_raw, hPT_rim⟩ := hMeisters C₂_rim hSimp_rim
  have hDisk_raw : (⋃ u ∈ tris_raw, triHull2D u) = jordanDisk2D C₂_rim := by
    have hε_ne : ε_rim ≠ 0 := by
      rcases hPT_rim.1 with rfl | rfl <;> decide
    ext x
    constructor
    · intro hx
      by_cases hxe : x ∈ polyEdgeSet2D C₂_rim
      · exact Or.inl hxe
      · right
        have hw := (hPT_rim.2.2.2.2.1 x hxe).1.mp hx
        exact ⟨hxe, by rw [hw]; exact hε_ne⟩
    · rintro (hxe | ⟨hxe, hwnz⟩)
      · exact hPT_rim.2.2.2.1 hxe
      · have h0ε := (hPT_rim.2.2.2.2.1 x hxe).2
        have hw : wRay C₂_rim x = ε_rim := by
          rcases h0ε with h0 | hε
          · exact absurd h0 hwnz
          · exact hε
        exact (hPT_rim.2.2.2.2.1 x hxe).1.mpr hw
  let swapTri : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    fun u => (u.1, u.2.2, u.2.1)
  have hSwapHull : ∀ u, triHull2D (swapTri u) = triHull2D u := by
    intro u
    dsimp only [triHull2D, swapTri]
    congr 1
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  set tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    if ε_rim = 1 then tris_raw else tris_raw.map swapTri with htris_def
  have hTris_pos : ∀ t ∈ tris, 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) := by
    intro t ht
    by_cases hε : ε_rim = 1
    · rw [htris_def] at ht
      simp only [hε, ↓reduceIte] at ht
      have hd := (hPT_rim.2.1 t ht).2.2.2
      rw [hε, Int.cast_one, one_mul] at hd
      exact hd
    · have hε_neg : ε_rim = -1 := by
        rcases hPT_rim.1 with h | h
        · exact absurd h hε
        · exact h
      rw [htris_def] at ht
      simp only [hε, ↓reduceIte, List.mem_map] at ht
      rcases ht with ⟨u, hu, rfl⟩
      have hd := (hPT_rim.2.1 u hu).2.2.2
      rw [hε_neg, Int.cast_neg, Int.cast_one, neg_one_mul] at hd
      have hanti : det2D ((swapTri u).2.1 - (swapTri u).1) ((swapTri u).2.2 - (swapTri u).1) =
          -det2D (u.2.1 - u.1) (u.2.2 - u.1) := by
        simp only [swapTri, det2D, Prod.fst_sub, Prod.snd_sub]
        ring
      linarith
  have hTris_union : (⋃ t ∈ tris, triHull2D t) = jordanDisk2D C₂_rim := by
    rw [← hDisk_raw]
    by_cases hε : ε_rim = 1
    · rw [htris_def]
      simp only [hε, ↓reduceIte]
    · rw [htris_def]
      simp only [hε, ↓reduceIte]
      ext x
      simp only [Set.mem_iUnion, List.mem_map]
      constructor
      · rintro ⟨t, ⟨u, hu, rfl⟩, hx⟩
        exact ⟨u, hu, by rwa [hSwapHull u] at hx⟩
      · rintro ⟨u, hu, hx⟩
        exact ⟨swapTri u, ⟨u, hu, rfl⟩, by rwa [hSwapHull u]⟩
  let M_rim : ℕ := C₂_rim.length
  have hM_pos : 0 < M_rim := by have := hSimp_rim.1; omega
  let seg_rim : Fin M_rim → Set (ℝ × ℝ) := fun i =>
    segment ℝ (C₂_rim[i.val]'i.isLt) (C₂_rim[(i.val + 1) % M_rim]'(Nat.mod_lt _ hM_pos))
  have hNoOpenInSegs : ∀ (S : Finset (Fin M_rim)) (W : Set (ℝ × ℝ)),
      IsOpen W → W.Nonempty → ¬ (W ⊆ ⋃ i ∈ (S : Set (Fin M_rim)), seg_rim i) := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · intro W _ ⟨z, hz⟩ hSub
      have := hSub hz
      simp at this
    · intro i S _ ih W hOpenW ⟨z, hz⟩ hSub
      let a := C₂_rim[i.val]'i.isLt
      let b := C₂_rim[(i.val + 1) % M_rim]'(Nat.mod_lt _ hM_pos)
      have hab_ne : a ≠ b := hSimp_rim.2.1 i
      have hExists_out : ∃ w₀ ∈ W, w₀ ∉ seg_rim i := by
        by_cases hz_seg : z ∈ seg_rim i
        · obtain ⟨r, hr_pos, hBall⟩ := Metric.isOpen_iff.mp hOpenW z hz
          let nL : ℝ × ℝ := (-(b.2 - a.2), b.1 - a.1)
          have hnL1 : 0 < ‖nL‖ + 1 := by linarith [norm_nonneg nL]
          let η : ℝ := r / (2 * (‖nL‖ + 1))
          have hη_pos : 0 < η := div_pos hr_pos (by linarith)
          let w₀ : ℝ × ℝ := z + η • nL
          have hw₀_W : w₀ ∈ W := by
            apply hBall
            rw [Metric.mem_ball, dist_eq_norm, show w₀ - z = η • nL by dsimp only [w₀]; abel,
              norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos]
            have h1 : η * (‖nL‖ + 1) = r / 2 := by
              dsimp only [η]
              field_simp
            nlinarith [norm_nonneg nL]
          have hw₀_not : w₀ ∉ seg_rim i := by
            intro hw_seg
            have hdet_z : det2D (b - a) (z - a) = 0 := hSegDet0 hz_seg
            have hdet_w : det2D (b - a) (w₀ - a) = 0 := hSegDet0 hw_seg
            have hdiff : det2D (b - a) (w₀ - a) - det2D (b - a) (z - a) =
                η * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := by
              simp only [w₀, nL, det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
                Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
              ring
            rw [hdet_w, hdet_z, sub_self] at hdiff
            nlinarith [hSqPos hab_ne]
          exact ⟨w₀, hw₀_W, hw₀_not⟩
        · exact ⟨z, hz, hz_seg⟩
      obtain ⟨w₀, hw₀_W, hw₀_not⟩ := hExists_out
      let W' : Set (ℝ × ℝ) := W ∩ (seg_rim i)ᶜ
      have hOpenW' : IsOpen W' := hOpenW.inter (hSegComp a b).isClosed.isOpen_compl
      have hNeW' : W'.Nonempty := ⟨w₀, hw₀_W, hw₀_not⟩
      apply ih W' hOpenW' hNeW'
      intro x hx
      have hx_un := hSub hx.1
      simp only [Finset.coe_insert, Set.mem_insert_iff, Set.iUnion_iUnion_eq_or_left,
        Set.mem_union] at hx_un
      rcases hx_un with hxi | hxS
      · exact absurd hxi hx.2
      · exact hxS
  have hIntClos_rim : jordanDisk2D C₂_rim ⊆ closure (jordanInt2D C₂_rim) := by
    intro p hp
    rw [mem_closure_iff]
    intro V hOpenV hpV
    obtain ⟨r_V, hrV_pos, hBallV⟩ := Metric.isOpen_iff.mp hOpenV p hpV
    have hp_tri : p ∈ ⋃ t ∈ tris, triHull2D t := by rwa [hTris_union]
    rw [Set.mem_iUnion₂] at hp_tri
    rcases hp_tri with ⟨t, ht_mem, hp_hull⟩
    have hDt : 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) := hTris_pos t ht_mem
    rcases (hTriHull_iff t hDt p).mp hp_hull with ⟨hH1_p, hH2_p, hH3_p⟩
    let c_t : ℝ × ℝ := (1 / 3 : ℝ) • t.1 + (1 / 3 : ℝ) • t.2.1 + (1 / 3 : ℝ) • t.2.2
    have hn_cp : 0 < ‖c_t - p‖ + 1 := by linarith [norm_nonneg (c_t - p)]
    let lam : ℝ := min (1 / 2) (r_V / (2 * (‖c_t - p‖ + 1)))
    have hlam_pos : 0 < lam := lt_min (by norm_num) (div_pos hrV_pos (by linarith))
    have hlam_le : lam ≤ 1 / 2 := min_le_left _ _
    let p_lam : ℝ × ℝ := (1 - lam) • p + lam • c_t
    have hp_lam_V : p_lam ∈ V := by
      apply hBallV
      have hdiff_eq : p_lam - p = lam • (c_t - p) := by
        dsimp only [p_lam]
        ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      rw [Metric.mem_ball, dist_eq_norm, hdiff_eq, norm_smul, Real.norm_eq_abs,
        abs_of_pos hlam_pos]
      have hle2 : lam ≤ r_V / (2 * (‖c_t - p‖ + 1)) := min_le_right _ _
      have hmul : lam * (2 * (‖c_t - p‖ + 1)) ≤ r_V := (le_div_iff₀ (by linarith)).mp hle2
      nlinarith [norm_nonneg (c_t - p)]
    let D_t : ℝ := det2D (t.2.1 - t.1) (t.2.2 - t.1)
    have hH1_plam : 0 < triH1 t p_lam := by
      have hEq : triH1 t p_lam = (1 - lam) * triH1 t p + lam * (D_t / 3) := by
        simp only [p_lam, c_t, triH1, D_t, det2D, Prod.fst_sub, Prod.snd_sub,
          Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hEq]
      nlinarith
    have hH2_plam : 0 < triH2 t p_lam := by
      have hEq : triH2 t p_lam = (1 - lam) * triH2 t p + lam * (D_t / 3) := by
        simp only [p_lam, c_t, triH2, D_t, det2D, Prod.fst_sub, Prod.snd_sub,
          Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hEq]
      nlinarith
    have hH3_plam : 0 < triH3 t p_lam := by
      have hEq : triH3 t p_lam = (1 - lam) * triH3 t p + lam * (D_t / 3) := by
        simp only [p_lam, c_t, triH3, D_t, det2D, Prod.fst_sub, Prod.snd_sub,
          Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hEq]
      nlinarith
    let W : Set (ℝ × ℝ) := V ∩ ({q | 0 < triH1 t q} ∩ ({q | 0 < triH2 t q} ∩ {q | 0 < triH3 t q}))
    have hCont1 : Continuous (triH1 t) := by
      dsimp only [triH1, det2D]; fun_prop
    have hCont2 : Continuous (triH2 t) := by
      dsimp only [triH2, det2D]; fun_prop
    have hCont3 : Continuous (triH3 t) := by
      dsimp only [triH3, det2D]; fun_prop
    have hOpenW : IsOpen W :=
      hOpenV.inter ((isOpen_lt continuous_const hCont1).inter
        ((isOpen_lt continuous_const hCont2).inter (isOpen_lt continuous_const hCont3)))
    have hNeW : W.Nonempty := ⟨p_lam, hp_lam_V, hH1_plam, hH2_plam, hH3_plam⟩
    have hNotSub : ¬ (W ⊆ polyEdgeSet2D C₂_rim) := by
      intro hSub
      apply hNoOpenInSegs Finset.univ W hOpenW hNeW
      intro x hx
      have hx' := hSub hx
      rw [polyEdgeSet2D] at hx'
      simpa only [Finset.coe_univ, Set.mem_univ, Set.iUnion_true] using hx'
    obtain ⟨q, hqW, hq_not_edge⟩ := Set.not_subset.mp hNotSub
    rcases hqW with ⟨hqV, hq1, hq2, hq3⟩
    have hq_hull : q ∈ triHull2D t :=
      (hTriHull_iff t hDt q).mpr ⟨le_of_lt hq1, le_of_lt hq2, le_of_lt hq3⟩
    have hq_disk : q ∈ jordanDisk2D C₂_rim := by
      rw [← hTris_union]
      exact Set.mem_biUnion ht_mem hq_hull
    rcases hq_disk with hq_e | hq_i
    · exact absurd hq_e hq_not_edge
    · exact ⟨q, hqV, hq_i⟩
  
  have hOpen_U : IsOpen U_ann := hOpen_rim.sdiff hComp_C2.isClosed
  have hClos_sub : closure U_ann ⊆ B_col2 := by
    refine closure_minimal ?_ (hComp_rim.isClosed.sdiff hOpen_C2)
    intro p hp
    exact ⟨Or.inr hp.1, fun hI => hp.2 (Or.inr hI)⟩
  have hC2_clos : polyEdgeSet2D C₂ ⊆ closure U_ann := by
    rw [← hEdge_pos]
    intro p hp
    rw [polyEdgeSet2D, Set.mem_iUnion] at hp
    rcases hp with ⟨i, hp_seg⟩
    let a := C₂_pos[i.val]'i.isLt
    let b := C₂_pos[(i.val + 1) % C₂_pos.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    let nL : ℝ × ℝ := (-(b.2 - a.2), b.1 - a.1)
    have hOpenSeg_sub : openSegment ℝ a b ⊆ closure U_ann := by
      intro q hq
      rw [Metric.mem_closure_iff]
      intro r hr_pos
      obtain ⟨δ_q, hδq_pos, hJmp_q⟩ := hJump_pos i q hq
      have hnL1 : 0 < ‖nL‖ + 1 := by linarith [norm_nonneg nL]
      let δ : ℝ := min (δ_q / 2) (r / (2 * (‖nL‖ + 1)))
      have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hr_pos (by linarith))
      have hδ_lt : δ < δ_q := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hy_U : q - δ • nL ∈ U_ann := (hJmp_q δ ⟨hδ_pos, hδ_lt⟩).2
      refine ⟨q - δ • nL, hy_U, ?_⟩
      rw [dist_eq_norm, show q - (q - δ • nL) = δ • nL by abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
      have hle2 : δ ≤ r / (2 * (‖nL‖ + 1)) := min_le_right _ _
      have hmul : δ * (2 * (‖nL‖ + 1)) ≤ r := (le_div_iff₀ (by linarith)).mp hle2
      nlinarith [norm_nonneg nL]
    exact (closure_minimal hOpenSeg_sub isClosed_closure)
      (segment_subset_closure_openSegment hp_seg)
  have hRim_clos : polyEdgeSet2D C₂_rim ⊆ closure U_ann := by
    intro p hp
    have hp_not_D2 : p ∉ jordanDisk2D C₂ := by
      intro hpD2
      exact (hC2_sub_rim hpD2).1 hp
    rw [mem_closure_iff]
    intro V hOpenV hpV
    let V' : Set (ℝ × ℝ) := V ∩ (jordanDisk2D C₂)ᶜ
    have hOpenV' : IsOpen V' := hOpenV.inter hComp_C2.isClosed.isOpen_compl
    have hpV' : p ∈ V' := ⟨hpV, hp_not_D2⟩
    obtain ⟨q, ⟨hqV, hq_not_D2⟩, hq_int_rim⟩ :=
      mem_closure_iff.mp (hIntClos_rim (Or.inl hp)) V' hOpenV' hpV'
    exact ⟨q, hqV, hq_int_rim, hq_not_D2⟩
  have hClos_U : closure U_ann = B_col2 := by
    apply Set.Subset.antisymm hClos_sub
    intro p ⟨hp_rim, hp_not_int2⟩
    rcases hp_rim with hp_erim | hp_irim
    · exact hRim_clos hp_erim
    · by_cases hp_e2 : p ∈ polyEdgeSet2D C₂
      · exact hC2_clos hp_e2
      · apply subset_closure
        refine ⟨hp_irim, ?_⟩
        rintro (hE | hI)
        · exact hp_e2 hE
        · exact hp_not_int2 hI
  have hNe_U : U_ann.Nonempty := by
    have h0_C2 : 0 < C₂.length := by have := hSimp_C2.1; omega
    let i₀ : Fin C₂.length := ⟨0, h0_C2⟩
    have hp0_edge : C₂[0]'h0_C2 ∈ polyEdgeSet2D C₂ :=
      Set.mem_iUnion.mpr ⟨i₀, left_mem_segment ℝ _ _⟩
    exact closure_nonempty_iff.mp ⟨C₂[0]'h0_C2, hC2_clos hp0_edge⟩
  exact ⟨hNe_U, hOpen_U, hClos_U, C₂_pos, hSimp_pos, hEdge_pos, hUndir_pos, hwRay_pos, hJump_pos⟩


theorem chs_simple_poly_param_subdivision : ∀ (hWind : WindingEngineSpec) (Q : List (ℝ × ℝ)) (ts : Fin Q.length → List ℝ),
      IsSimplePoly2D Q →
      (∀ i : Fin Q.length,
        1 ≤ (ts i).length ∧
        (∀ h0 : 0 < (ts i).length, (ts i)[0]'h0 = 0) ∧
        (∀ (m : ℕ) (hm : m + 1 < (ts i).length),
          (ts i)[m]'(Nat.lt_of_succ_lt hm) < (ts i)[m + 1]'hm) ∧
        (∀ t ∈ ts i, 0 ≤ t ∧ t < 1)) →
      (let Q_sub := chsSubdivPoly2D Q ts
       IsSimplePoly2D Q_sub ∧
       polyEdgeSet2D Q_sub = polyEdgeSet2D Q ∧
       (∀ x : ℝ × ℝ, wRay Q_sub x = wRay Q x) ∧
       (∀ q : ℝ × ℝ,
         q ∈ Q_sub ↔
           ∃ i : Fin Q.length, ∃ t ∈ ts i,
             q = (1 - t) • (Q[i.val]'i.isLt) +
                 t • (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) ∧
       (∀ j : Fin Q_sub.length,
         ∃ (i : Fin Q.length) (m : Fin (ts i).length),
           let a := Q[i.val]'i.isLt
           let b := Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
           let t_lo := (ts i)[m.val]'m.isLt
           let t_hi := if hm : m.val + 1 < (ts i).length then (ts i)[m.val + 1]'hm else 1
           Q_sub[j.val]'j.isLt = (1 - t_lo) • a + t_lo • b ∧
           Q_sub[(j.val + 1) % Q_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
             (1 - t_hi) • a + t_hi • b)) :=
by
  classical
  intro hWind Q ts hSimp hTs Q_sub
  let L : ℕ := Q.length
  rcases hSimp with ⟨hL3, hNe_Q, hAdj_Q, hDisj_Q⟩
  have hQ_pos : 0 < L := by omega
  have hTs0_pos : ∀ i : Fin L, 0 < (ts i).length :=
    fun i => Nat.lt_of_lt_of_le Nat.zero_lt_one (hTs i).1
  let aP : Fin L → ℝ × ℝ := fun i => Q[i.val]'i.isLt
  let bP : Fin L → ℝ × ℝ := fun i => Q[(i.val + 1) % L]'(Nat.mod_lt _ hQ_pos)
  let γP : Fin L → ℝ → ℝ × ℝ := fun i t => (1 - t) • aP i + t • bP i
  let block : Fin L → List (ℝ × ℝ) := fun i => (ts i).map (γP i)
  let xs : List (Fin L) := List.finRange L
  have hQsub_eq : Q_sub = xs.flatMap block := rfl
  let N : ℕ := Q_sub.length
  let T : Fin L → ℕ → ℝ := fun i r => if hr : r < (ts i).length then (ts i)[r]'hr else 1

  have hGetEq : ∀ {l₁ l₂ : List (ℝ × ℝ)} (hl : l₁ = l₂) (k : ℕ) (hk : k < l₁.length),
      l₁[k]'hk = l₂[k]'(hl ▸ hk) := by
    rintro _ _ rfl _ _; rfl
  have hIdxEq : ∀ (l : List (ℝ × ℝ)) {k₁ k₂ : ℕ} (hk : k₁ = k₂)
      (h₁ : k₁ < l.length) (h₂ : k₂ < l.length), l[k₁]'h₁ = l[k₂]'h₂ := by
    intro _ _ _ hk _ _; subst hk; rfl

  
  have hBlock_len : ∀ i : Fin L, (block i).length = (ts i).length :=
    fun i => List.length_map _
  have hN_sum : N = ∑ i : Fin L, (ts i).length := by
    calc N = (xs.flatMap block).length := rfl
      _ = (xs.map (List.length ∘ block)).sum := List.length_flatMap
      _ = (xs.map (fun i => (ts i).length)).sum := by
          rw [show (List.length ∘ block) = (fun i => (ts i).length) from funext hBlock_len]
      _ = ∑ i : Fin L, (ts i).length := (Fin.sum_univ_def (fun i : Fin L => (ts i).length)).symm
  have hL_le_N : L ≤ N := by
    calc L = ∑ _i : Fin L, 1 := by simp [L]
      _ ≤ ∑ i : Fin L, (ts i).length := Finset.sum_le_sum (fun i _ => (hTs i).1)
      _ = N := hN_sum.symm
  have hN3 : 3 ≤ N := le_trans hL3 hL_le_N
  have hN_pos : 0 < N := by omega

  let off : ℕ → ℕ := fun k => ((xs.take k).flatMap block).length
  have hoff_zero : off 0 = 0 := by simp [off]
  have hxs_len : xs.length = L := List.length_finRange
  have hoff_L : off L = N := by
    have htake_L : xs.take L = xs := List.take_of_length_le (le_of_eq hxs_len)
    dsimp only [off, N]
    rw [htake_L, hQsub_eq]
  have hoff_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → off k₁ ≤ off k₂ := by
    intro k₁ k₂ hle
    dsimp only [off]
    have hsplit : xs.take k₂ = xs.take k₁ ++ (xs.take k₂).drop k₁ := by
      have h := (List.take_append_drop k₁ (xs.take k₂)).symm
      rwa [List.take_take, Nat.min_eq_left hle] at h
    rw [hsplit, List.flatMap_append, List.length_append]
    omega
  have hxs_get : ∀ (i : Fin L) (hi : i.val < xs.length), xs[i.val]'hi = i := by
    intro i hi
    simp [xs, List.getElem_finRange]
  have hoff_succ : ∀ i : Fin L, off (i.val + 1) = off i.val + (ts i).length := by
    intro i
    have hi_xs : i.val < xs.length := by rw [hxs_len]; exact i.isLt
    have htake : xs.take (i.val + 1) = xs.take i.val ++ [i] := by
      rw [List.take_succ_eq_append_getElem hi_xs, hxs_get i hi_xs]
    dsimp only [off]
    rw [htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, hBlock_len]
  have hoff_bound : ∀ (i : Fin L) (m : Fin (ts i).length), off i.val + m.val < N := by
    intro i m
    have h1 : off i.val + m.val < off (i.val + 1) := by
      rw [hoff_succ i]; exact Nat.add_lt_add_left m.isLt _
    have h2 : off (i.val + 1) ≤ off L := hoff_mono (Nat.succ_le_of_lt i.isLt)
    rw [hoff_L] at h2
    exact Nat.lt_of_lt_of_le h1 h2
  have hQsub_at : ∀ (i : Fin L) (m : Fin (ts i).length),
      Q_sub[off i.val + m.val]'(hoff_bound i m) = γP i (T i m.val) := by
    intro i m
    have hi_xs : i.val < xs.length := by rw [hxs_len]; exact i.isLt
    have hxs_decomp : xs = (xs.take i.val ++ [i]) ++ xs.drop (i.val + 1) := by
      calc xs = xs.take (i.val + 1) ++ xs.drop (i.val + 1) :=
          (List.take_append_drop (i.val + 1) xs).symm
        _ = (xs.take i.val ++ [i]) ++ xs.drop (i.val + 1) := by
          rw [List.take_succ_eq_append_getElem hi_xs, hxs_get i hi_xs]
    have hQ_decomp : Q_sub =
        (xs.take i.val).flatMap block ++ (block i ++ (xs.drop (i.val + 1)).flatMap block) := by
      calc Q_sub = xs.flatMap block := hQsub_eq
        _ = ((xs.take i.val ++ [i]) ++ xs.drop (i.val + 1)).flatMap block := by rw [← hxs_decomp]
        _ = (xs.take i.val).flatMap block ++ (block i ++ (xs.drop (i.val + 1)).flatMap block) := by
          simp [List.flatMap_append, List.append_assoc]
    have hRewrite : Q_sub[off i.val + m.val]'(hoff_bound i m) =
        ((xs.take i.val).flatMap block ++
          (block i ++ (xs.drop (i.val + 1)).flatMap block))[off i.val + m.val]'(
            hQ_decomp ▸ (hoff_bound i m : off i.val + m.val < Q_sub.length)) :=
      hGetEq hQ_decomp (off i.val + m.val) (hoff_bound i m)
    rw [hRewrite]
    have hle_pre : ((xs.take i.val).flatMap block).length ≤ off i.val + m.val := by
      change off i.val ≤ off i.val + m.val; omega
    rw [List.getElem_append_right hle_pre]
    have hm_sub : off i.val + m.val - ((xs.take i.val).flatMap block).length = m.val :=
      Nat.add_sub_cancel_left (off i.val) m.val
    have hm_lt_blk : off i.val + m.val - ((xs.take i.val).flatMap block).length <
        (block i).length := by
      rw [hm_sub, hBlock_len]; exact m.isLt
    rw [List.getElem_append_left hm_lt_blk]
    rw [hIdxEq (block i) hm_sub hm_lt_blk (by rw [hBlock_len]; exact m.isLt)]
    dsimp only [block, T]
    rw [List.getElem_map, dif_pos m.isLt]

  let idx : (Σ i : Fin L, Fin (ts i).length) → Fin N :=
    fun ⟨i, m⟩ => ⟨off i.val + m.val, hoff_bound i m⟩
  have hIdx_inj : Function.Injective idx := by
    rintro ⟨i₁, m₁⟩ ⟨i₂, m₂⟩ hEq
    have hval : off i₁.val + m₁.val = off i₂.val + m₂.val := congrArg Fin.val hEq
    have hi_eq : i₁ = i₂ := by
      apply Fin.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hstep := hoff_succ i₁
        have hmono : off (i₁.val + 1) ≤ off i₂.val := hoff_mono (by omega)
        have hm₁ := m₁.isLt
        omega
      · have hstep := hoff_succ i₂
        have hmono : off (i₂.val + 1) ≤ off i₁.val := hoff_mono (by omega)
        have hm₂ := m₂.isLt
        omega
    subst hi_eq
    have hm_eq : m₁ = m₂ := Fin.ext (by omega)
    subst hm_eq
    rfl
  have hIdx_bij : Function.Bijective idx := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hIdx_inj, ?_⟩
    simp only [Fintype.card_sigma, Fintype.card_fin]
    exact hN_sum.symm

  have hIdx_at : ∀ (i : Fin L) (m : Fin (ts i).length),
      Q_sub[(idx ⟨i, m⟩).val]'(idx ⟨i, m⟩).isLt = γP i (T i m.val) :=
    fun i m => hQsub_at i m

  have hIdx_succ : ∀ (i : Fin L) (m : Fin (ts i).length),
      let j := idx ⟨i, m⟩
      let i_next : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ hQ_pos⟩
      (⟨(j.val + 1) % N, Nat.mod_lt _ hN_pos⟩ : Fin N) =
        if hm : m.val + 1 < (ts i).length then idx ⟨i, ⟨m.val + 1, hm⟩⟩
        else idx ⟨i_next, ⟨0, hTs0_pos i_next⟩⟩ := by
    intro i m
    dsimp only
    by_cases hm : m.val + 1 < (ts i).length
    · rw [dif_pos hm]
      apply Fin.ext
      dsimp only [idx]
      have hadd : off i.val + m.val + 1 = off i.val + (m.val + 1) := by omega
      rw [hadd, Nat.mod_eq_of_lt (hoff_bound i ⟨m.val + 1, hm⟩)]
    · rw [dif_neg hm]
      apply Fin.ext
      dsimp only [idx]
      have hm_end : m.val + 1 = (ts i).length := by have := m.isLt; omega
      have hj1 : off i.val + m.val + 1 = off (i.val + 1) := by
        rw [hoff_succ i]; omega
      rw [hj1]
      let i_next : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ hQ_pos⟩
      by_cases hi1 : i.val + 1 < L
      · have hinext_val : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt hi1
        have hlt_N : off (i.val + 1) < N := by
          have hb := hoff_bound i_next ⟨0, hTs0_pos i_next⟩
          dsimp only [i_next] at hb
          rwa [hinext_val, Nat.add_zero] at hb
        simp only [Nat.mod_eq_of_lt hlt_N, hinext_val, Nat.add_zero]
      · have hi_end : i.val + 1 = L := by have := i.isLt; omega
        simp only [hi_end, hoff_L, Nat.mod_self, Nat.add_zero, hoff_zero]

  have hIdx_next_val : ∀ (i : Fin L) (m : Fin (ts i).length),
      let j := idx ⟨i, m⟩
      Q_sub[(j.val + 1) % N]'(Nat.mod_lt _ hN_pos) = γP i (T i (m.val + 1)) := by
    intro i m
    let j := idx ⟨i, m⟩
    let j_next : Fin N := ⟨(j.val + 1) % N, Nat.mod_lt _ hN_pos⟩
    change Q_sub[j_next.val]'j_next.isLt = γP i (T i (m.val + 1))
    have hsucc := hIdx_succ i m
    change j_next = _ at hsucc
    by_cases hm : m.val + 1 < (ts i).length
    · rw [dif_pos hm] at hsucc
      rw [hsucc, hIdx_at i ⟨m.val + 1, hm⟩]
    · rw [dif_neg hm] at hsucc
      let i_next : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ hQ_pos⟩
      rw [hsucc, hIdx_at i_next ⟨0, hTs0_pos i_next⟩]
      have hT0 : T i_next 0 = 0 := by
        dsimp only [T]
        rw [dif_pos (hTs0_pos i_next)]
        exact (hTs i_next).2.1 (hTs0_pos i_next)
      have hT1 : T i (m.val + 1) = 1 := by
        dsimp only [T]
        exact dif_neg hm
      rw [hT0, hT1]
      dsimp only [γP, aP, bP, i_next]
      simp [sub_zero, one_smul, zero_smul, sub_self]

  
  have hMono_ts : ∀ (i : Fin L) {l r : ℕ} (hr : r < (ts i).length) (hlr : l < r),
      (ts i)[l]'(Nat.lt_trans hlr hr) < (ts i)[r]'hr := by
    intro i l r
    induction r with
    | zero => intro _ hlr; omega
    | succ r' ih =>
      intro hr hlr
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlr) with rfl | hlt
      · exact (hTs i).2.2.1 l hr
      · exact lt_trans (ih (Nat.lt_of_succ_lt hr) hlt) ((hTs i).2.2.1 r' hr)

  have hT_zero : ∀ i : Fin L, T i 0 = 0 := by
    intro i
    dsimp only [T]
    rw [dif_pos (hTs0_pos i)]
    exact (hTs i).2.1 (hTs0_pos i)
  have hT_end : ∀ i : Fin L, T i (ts i).length = 1 := by
    intro i
    dsimp only [T]
    exact dif_neg (Nat.lt_irrefl _)
  have hT_bounds : ∀ (i : Fin L) {r : ℕ}, r < (ts i).length →
      0 ≤ T i r ∧ T i r < T i (r + 1) ∧ T i (r + 1) ≤ 1 := by
    intro i r hr
    have hmem : (ts i)[r]'hr ∈ ts i := List.getElem_mem hr
    have h01 : 0 ≤ (ts i)[r]'hr ∧ (ts i)[r]'hr < 1 := (hTs i).2.2.2 _ hmem
    have hTr : T i r = (ts i)[r]'hr := dif_pos hr
    refine ⟨by rw [hTr]; exact h01.1, ?_, ?_⟩
    · dsimp only [T]
      rw [dif_pos hr]
      split_ifs with hr1
      · exact (hTs i).2.2.1 r hr1
      · exact h01.2
    · dsimp only [T]
      split_ifs with hr1
      · exact le_of_lt ((hTs i).2.2.2 _ (List.getElem_mem hr1)).2
      · exact le_rfl

  have hγ_eq_lineMap : ∀ i : Fin L, γP i = ⇑(AffineMap.lineMap (aP i) (bP i)) := by
    intro i
    funext t
    exact (AffineMap.lineMap_apply_module (aP i) (bP i) t).symm
  have hγ_inj : ∀ i : Fin L, Function.Injective (γP i) := by
    intro i
    rw [hγ_eq_lineMap i]
    exact AffineMap.lineMap_injective ℝ (hNe_Q i)
  have hγ0 : ∀ i : Fin L, γP i 0 = aP i := by
    intro i; dsimp only [γP]; simp
  have hγ1 : ∀ i : Fin L, γP i 1 = bP i := by
    intro i; dsimp only [γP]; simp
  have hSeg_γ : ∀ (i : Fin L) {u v : ℝ}, u ≤ v →
      segment ℝ (γP i u) (γP i v) = γP i '' Set.Icc u v := by
    intro i u v huv
    rw [hγ_eq_lineMap i, ← image_segment ℝ (AffineMap.lineMap (aP i) (bP i)) u v,
      segment_eq_Icc huv]
  have hSeg_parent : ∀ i : Fin L, segment ℝ (aP i) (bP i) = γP i '' Set.Icc 0 1 := by
    intro i
    rw [← hγ0 i, ← hγ1 i]
    exact hSeg_γ i (by norm_num)

  have hIcc_cover : ∀ (i : Fin L),
      (⋃ m : Fin (ts i).length, Set.Icc (T i m.val) (T i (m.val + 1))) = Set.Icc (0 : ℝ) 1 := by
    intro i
    ext t
    simp only [Set.mem_iUnion, Set.mem_Icc]
    constructor
    · rintro ⟨m, hlo, hhi⟩
      have hb := hT_bounds i m.isLt
      exact ⟨le_trans hb.1 hlo, le_trans hhi hb.2.2⟩
    · rintro ⟨ht0, ht1⟩
      have hInd : ∀ k : ℕ, k ≤ (ts i).length → t ≤ T i k →
          ∃ m : Fin (ts i).length, T i m.val ≤ t ∧ t ≤ T i (m.val + 1) := by
        intro k
        induction k with
        | zero =>
          intro _ htk
          rw [hT_zero i] at htk
          have ht_eq : t = 0 := le_antisymm htk ht0
          refine ⟨⟨0, hTs0_pos i⟩, ?_, ?_⟩
          · dsimp only; rw [hT_zero i, ht_eq]
          · dsimp only
            have hb := hT_bounds i (hTs0_pos i)
            linarith [hb.1, hb.2.1]
        | succ k' ih =>
          intro hle htk
          have hk' : k' < (ts i).length := hle
          rcases le_total (T i k') t with hlo | hhi
          · exact ⟨⟨k', hk'⟩, hlo, htk⟩
          · exact ih (Nat.le_of_succ_le hle) hhi
      exact hInd (ts i).length le_rfl (by rw [hT_end i]; exact ht1)

  have hSub_union : ∀ i : Fin L,
      (⋃ m : Fin (ts i).length, segment ℝ (γP i (T i m.val)) (γP i (T i (m.val + 1)))) =
        segment ℝ (aP i) (bP i) := by
    intro i
    have hEach : ∀ m : Fin (ts i).length,
        segment ℝ (γP i (T i m.val)) (γP i (T i (m.val + 1))) =
          γP i '' Set.Icc (T i m.val) (T i (m.val + 1)) :=
      fun m => hSeg_γ i (le_of_lt (hT_bounds i m.isLt).2.1)
    simp_rw [hEach, ← Set.image_iUnion, hIcc_cover i, ← hSeg_parent i]

  have hSub_sub : ∀ (i : Fin L) (m : Fin (ts i).length),
      segment ℝ (γP i (T i m.val)) (γP i (T i (m.val + 1))) ⊆ segment ℝ (aP i) (bP i) := by
    intro i m
    rw [← hSub_union i]
    exact Set.subset_iUnion
      (fun m' : Fin (ts i).length => segment ℝ (γP i (T i m'.val)) (γP i (T i (m'.val + 1)))) m

  have hSub_ne : ∀ (i : Fin L) (m : Fin (ts i).length),
      γP i (T i m.val) ≠ γP i (T i (m.val + 1)) := by
    intro i m hEq
    exact ne_of_lt (hT_bounds i m.isLt).2.1 (hγ_inj i hEq)

  have hSub_adj : ∀ (i : Fin L) (m : Fin (ts i).length) (hm : m.val + 1 < (ts i).length),
      segment ℝ (γP i (T i m.val)) (γP i (T i (m.val + 1))) ∩
        segment ℝ (γP i (T i (m.val + 1))) (γP i (T i (m.val + 2))) ⊆
        {γP i (T i (m.val + 1))} := by
    intro i m hm p ⟨hp₁, hp₂⟩
    rw [hSeg_γ i (le_of_lt (hT_bounds i m.isLt).2.1)] at hp₁
    rw [hSeg_γ i (le_of_lt (hT_bounds i hm).2.1)] at hp₂
    rcases hp₁ with ⟨s₁, hs₁, rfl⟩
    rcases hp₂ with ⟨s₂, hs₂, hEq⟩
    have hs_eq : s₂ = s₁ := hγ_inj i hEq
    rw [hs_eq] at hs₂
    have hs_mid : s₁ = T i (m.val + 1) := le_antisymm hs₁.2 hs₂.1
    rw [Set.mem_singleton_iff, hs_mid]

  have hSub_disj : ∀ (i : Fin L) (m₁ m₂ : Fin (ts i).length),
      m₁.val + 1 < m₂.val →
      Disjoint (segment ℝ (γP i (T i m₁.val)) (γP i (T i (m₁.val + 1))))
               (segment ℝ (γP i (T i m₂.val)) (γP i (T i (m₂.val + 1)))) := by
    intro i m₁ m₂ hlt
    have hm₁ : m₁.val + 1 < (ts i).length := Nat.lt_trans hlt m₂.isLt
    have hgap : T i (m₁.val + 1) < T i m₂.val := by
      dsimp only [T]
      rw [dif_pos hm₁, dif_pos m₂.isLt]
      exact hMono_ts i m₂.isLt hlt
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    rw [hSeg_γ i (le_of_lt (hT_bounds i m₁.isLt).2.1)] at hp₁
    rw [hSeg_γ i (le_of_lt (hT_bounds i m₂.isLt).2.1)] at hp₂
    rcases hp₁ with ⟨s₁, hs₁, rfl⟩
    rcases hp₂ with ⟨s₂, hs₂, hEq⟩
    have hs_eq : s₂ = s₁ := hγ_inj i hEq
    rw [hs_eq] at hs₂
    linarith [hs₁.2, hs₂.1]

  have hSub_endA : ∀ (i : Fin L) (m : Fin (ts i).length),
      aP i ∈ segment ℝ (γP i (T i m.val)) (γP i (T i (m.val + 1))) → m.val = 0 := by
    intro i m ha
    rw [hSeg_γ i (le_of_lt (hT_bounds i m.isLt).2.1)] at ha
    rcases ha with ⟨s, hs, hEq⟩
    rw [← hγ0 i] at hEq
    have hs0 : s = 0 := hγ_inj i hEq
    rw [hs0] at hs
    by_contra hm_ne
    have hm_pos : 0 < m.val := Nat.pos_of_ne_zero hm_ne
    have hgt : 0 < T i m.val := by
      calc (0 : ℝ) = (ts i)[0]'(hTs0_pos i) := ((hTs i).2.1 (hTs0_pos i)).symm
        _ < (ts i)[m.val]'m.isLt := hMono_ts i m.isLt hm_pos
        _ = T i m.val := (dif_pos m.isLt).symm
    linarith [hs.1]

  have hSub_endB : ∀ (i : Fin L) (m : Fin (ts i).length),
      bP i ∈ segment ℝ (γP i (T i m.val)) (γP i (T i (m.val + 1))) →
      m.val + 1 = (ts i).length := by
    intro i m hb
    rw [hSeg_γ i (le_of_lt (hT_bounds i m.isLt).2.1)] at hb
    rcases hb with ⟨s, hs, hEq⟩
    rw [← hγ1 i] at hEq
    have hs1 : s = 1 := hγ_inj i hEq
    rw [hs1] at hs
    by_contra hm_ne
    have hm_lt : m.val + 1 < (ts i).length := by have := m.isLt; omega
    have hlt1 : T i (m.val + 1) < 1 := by
      dsimp only [T]
      rw [dif_pos hm_lt]
      exact ((hTs i).2.2.2 _ (List.getElem_mem hm_lt)).2
    linarith [hs.2]

  
  have hCross_self : ∀ (p x : ℝ × ℝ), edgeCrossInt p p x = 0 := by
    intro p x
    have hnot : ¬ (p.2 ≤ x.2 ∧ x.2 < p.2) := fun h => lt_irrefl p.2 (lt_of_le_of_lt h.1 h.2)
    simp [edgeCrossInt, hnot]

  have hEdge_tele : ∀ (i : Fin L) (x : ℝ × ℝ),
      (∑ m : Fin (ts i).length,
        edgeCrossInt (γP i (T i m.val)) (γP i (T i (m.val + 1))) x) =
        edgeCrossInt (aP i) (bP i) x := by
    intro i x
    rw [Fin.sum_univ_eq_sum_range (fun r => edgeCrossInt (γP i (T i r)) (γP i (T i (r + 1))) x)]
    have hPref : ∀ k : ℕ, k ≤ (ts i).length →
        (∑ r ∈ Finset.range k, edgeCrossInt (γP i (T i r)) (γP i (T i (r + 1))) x) =
          edgeCrossInt (aP i) (γP i (T i k)) x := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [Finset.sum_range_zero, hT_zero i, hγ0 i, hCross_self]
      | succ k' ih =>
        intro hle
        have hk' : k' < (ts i).length := hle
        rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hle)]
        let u : ℝ := T i k'
        let v : ℝ := T i (k' + 1)
        have hb := hT_bounds i hk'
        have hu0 : 0 ≤ u := hb.1
        have huv : u < v := hb.2.1
        have hv_pos : 0 < v := lt_of_le_of_lt hu0 huv
        have hv_ne : v ≠ 0 := ne_of_gt hv_pos
        have hMem_seg : γP i u ∈ segment ℝ (aP i) (γP i v) := by
          refine ⟨1 - u / v, u / v, ?_, ?_, by ring, ?_⟩
          · have hle_uv : u / v ≤ 1 := (div_le_one hv_pos).mpr (le_of_lt huv)
            linarith
          · exact div_nonneg hu0 (le_of_lt hv_pos)
          · ext <;> dsimp only [γP] <;>
              simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
              field_simp [hv_ne] <;> ring
        exact hWind.2.1 (aP i) (γP i v) (γP i u) x hMem_seg
    rw [hPref (ts i).length le_rfl, hT_end i, hγ1 i]

  
  let segSub : Fin N → Set (ℝ × ℝ) := fun j =>
    segment ℝ (Q_sub[j.val]'j.isLt) (Q_sub[(j.val + 1) % N]'(Nat.mod_lt _ hN_pos))
  have hSegSub_idx : ∀ (i : Fin L) (m : Fin (ts i).length),
      segSub (idx ⟨i, m⟩) = segment ℝ (γP i (T i m.val)) (γP i (T i (m.val + 1))) := by
    intro i m
    dsimp only [segSub]
    rw [hIdx_at i m, hIdx_next_val i m]

  have hMod2_N : ∀ k : ℕ, ((k + 1) % N + 1) % N = (k + 2) % N := by
    intro k; rw [Nat.mod_add_mod]
  have hMod2_L : ∀ k : ℕ, ((k + 1) % L + 1) % L = (k + 2) % L := by
    intro k; rw [Nat.mod_add_mod]

  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  
  · refine ⟨hN3, ?_, ?_, ?_⟩
    
    · intro j
      obtain ⟨⟨i, m⟩, rfl⟩ := hIdx_bij.2 j
      rw [hIdx_at i m, hIdx_next_val i m]
      exact hSub_ne i m
    
    · intro j
      let j_next : Fin N := ⟨(j.val + 1) % N, Nat.mod_lt _ hN_pos⟩
      have hEnd2 : Q_sub[(j.val + 2) % N]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
          Q_sub[(j_next.val + 1) % N]'(Nat.mod_lt _ hN_pos) := by
        dsimp only [j_next]
        exact hIdxEq Q_sub (hMod2_N j.val).symm _ _
      rw [hEnd2]
      change segSub j ∩ segSub j_next ⊆ {Q_sub[j_next.val]'j_next.isLt}
      obtain ⟨⟨i, m⟩, rfl⟩ := hIdx_bij.2 j
      have hsucc : j_next =
          if hm : m.val + 1 < (ts i).length then idx ⟨i, ⟨m.val + 1, hm⟩⟩
          else
            let i_next : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ hQ_pos⟩
            idx ⟨i_next, ⟨0, hTs0_pos i_next⟩⟩ :=
        hIdx_succ i m
      by_cases hm : m.val + 1 < (ts i).length
      · rw [dif_pos hm] at hsucc
        rw [hSegSub_idx i m, hsucc, hSegSub_idx i ⟨m.val + 1, hm⟩, hIdx_at i ⟨m.val + 1, hm⟩]
        exact hSub_adj i m hm
      · rw [dif_neg hm] at hsucc
        let i_next : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ hQ_pos⟩
        have hQv : Q_sub[j_next.val]'j_next.isLt = Q[(i.val + 1) % L]'(Nat.mod_lt _ hQ_pos) := by
          have hnv := hIdx_next_val i m
          change Q_sub[j_next.val]'j_next.isLt = γP i (T i (m.val + 1)) at hnv
          rw [hnv]
          have hT1 : T i (m.val + 1) = 1 := dif_neg hm
          rw [hT1, hγ1 i]
        rw [hQv, hSegSub_idx i m, hsucc, hSegSub_idx i_next ⟨0, hTs0_pos i_next⟩]
        intro p ⟨hp₁, hp₂⟩
        have hpQ₁ : p ∈ segment ℝ (aP i) (bP i) := hSub_sub i m hp₁
        have hpQ₂ : p ∈ segment ℝ (aP i_next) (bP i_next) :=
          hSub_sub i_next ⟨0, hTs0_pos i_next⟩ hp₂
        have hb_inext : bP i_next = Q[(i.val + 2) % L]'(Nat.mod_lt _ hQ_pos) := by
          dsimp only [bP, i_next]
          exact hIdxEq Q (hMod2_L i.val) _ _
        rw [hb_inext] at hpQ₂
        exact hAdj_Q i ⟨hpQ₁, hpQ₂⟩
    
    · have hDisj_same_fwd : ∀ (i : Fin L) (m₁ m₂ : Fin (ts i).length),
          m₁.val < m₂.val →
          ((idx ⟨i, m₁⟩).val + 1) % N ≠ (idx ⟨i, m₂⟩).val →
          Disjoint (segSub (idx ⟨i, m₁⟩)) (segSub (idx ⟨i, m₂⟩)) := by
        intro i m₁ m₂ hlt hj_not_succ
        have hm12 : m₁.val + 1 < m₂.val := by
          by_contra hnot
          have heq : m₁.val + 1 = m₂.val := by omega
          have hm : m₁.val + 1 < (ts i).length := heq ▸ m₂.isLt
          have hsucc := hIdx_succ i m₁
          dsimp only at hsucc
          rw [dif_pos hm] at hsucc
          have hm_fin : (⟨m₁.val + 1, hm⟩ : Fin (ts i).length) = m₂ := Fin.ext heq
          rw [hm_fin] at hsucc
          exact hj_not_succ (congrArg Fin.val hsucc)
        rw [hSegSub_idx i m₁, hSegSub_idx i m₂]
        exact hSub_disj i m₁ m₂ hm12
      have hDisj_adj_fwd : ∀ (i₁ i₂ : Fin L) (m₁ : Fin (ts i₁).length) (m₂ : Fin (ts i₂).length),
          (i₁.val + 1) % L = i₂.val →
          ((idx ⟨i₁, m₁⟩).val + 1) % N ≠ (idx ⟨i₂, m₂⟩).val →
          Disjoint (segSub (idx ⟨i₁, m₁⟩)) (segSub (idx ⟨i₂, m₂⟩)) := by
        intro i₁ i₂ m₁ m₂ hi12 hj_not_succ
        rw [Set.disjoint_left]
        intro p hp₁ hp₂
        rw [hSegSub_idx i₁ m₁] at hp₁
        rw [hSegSub_idx i₂ m₂] at hp₂
        have hpQ₁ : p ∈ segment ℝ (aP i₁) (bP i₁) := hSub_sub i₁ m₁ hp₁
        have hpQ₂ : p ∈ segment ℝ (aP i₂) (bP i₂) := hSub_sub i₂ m₂ hp₂
        have ha₂ : aP i₂ = Q[(i₁.val + 1) % L]'(Nat.mod_lt _ hQ_pos) := by
          dsimp only [aP]
          exact hIdxEq Q hi12.symm _ _
        have hb₂ : bP i₂ = Q[(i₁.val + 2) % L]'(Nat.mod_lt _ hQ_pos) := by
          dsimp only [bP]
          have hidx : (i₂.val + 1) % L = (i₁.val + 2) % L := by
            rw [← hi12, hMod2_L i₁.val]
          exact hIdxEq Q hidx _ _
        rw [ha₂, hb₂] at hpQ₂
        have hp_shared : p = Q[(i₁.val + 1) % L]'(Nat.mod_lt _ hQ_pos) :=
          Set.mem_singleton_iff.mp (hAdj_Q i₁ ⟨hpQ₁, hpQ₂⟩)
        have hp_b₁ : bP i₁ ∈ segment ℝ (γP i₁ (T i₁ m₁.val)) (γP i₁ (T i₁ (m₁.val + 1))) := by
          dsimp only [bP]
          rwa [← hp_shared]
        have hp_a₂ : aP i₂ ∈ segment ℝ (γP i₂ (T i₂ m₂.val)) (γP i₂ (T i₂ (m₂.val + 1))) := by
          rwa [ha₂, ← hp_shared]
        have hm₁_end : m₁.val + 1 = (ts i₁).length := hSub_endB i₁ m₁ hp_b₁
        have hm₂_zero : m₂.val = 0 := hSub_endA i₂ m₂ hp_a₂
        have hm₁_not : ¬ (m₁.val + 1 < (ts i₁).length) := by omega
        have hsucc := hIdx_succ i₁ m₁
        dsimp only at hsucc
        rw [dif_neg hm₁_not] at hsucc
        have hi_next_eq : (⟨(i₁.val + 1) % L, Nat.mod_lt _ hQ_pos⟩ : Fin L) = i₂ := Fin.ext hi12
        have hsig_eq :
            (⟨⟨(i₁.val + 1) % L, Nat.mod_lt _ hQ_pos⟩,
              ⟨0, hTs0_pos ⟨(i₁.val + 1) % L, Nat.mod_lt _ hQ_pos⟩⟩⟩ :
                Σ i : Fin L, Fin (ts i).length) = ⟨i₂, m₂⟩ := by
          subst hi_next_eq
          congr 1
          exact Fin.ext hm₂_zero.symm
        rw [hsig_eq] at hsucc
        exact hj_not_succ (congrArg Fin.val hsucc)
      intro j₁ j₂ hj_ne hj12 hj21
      change Disjoint (segSub j₁) (segSub j₂)
      obtain ⟨⟨i₁, m₁⟩, rfl⟩ := hIdx_bij.2 j₁
      obtain ⟨⟨i₂, m₂⟩, rfl⟩ := hIdx_bij.2 j₂
      by_cases h_ieq : i₁ = i₂
      · subst h_ieq
        have hm_ne : m₁.val ≠ m₂.val := by
          intro hmeq
          have hm_fin : m₁ = m₂ := Fin.ext hmeq
          subst hm_fin
          exact hj_ne rfl
        rcases lt_or_gt_of_ne hm_ne with hlt | hgt
        · exact hDisj_same_fwd i₁ m₁ m₂ hlt hj12
        · exact (hDisj_same_fwd i₁ m₂ m₁ hgt hj21).symm
      · have hi_val_ne : i₁.val ≠ i₂.val := fun hv => h_ieq (Fin.ext hv)
        by_cases h12 : (i₁.val + 1) % L = i₂.val
        · exact hDisj_adj_fwd i₁ i₂ m₁ m₂ h12 hj12
        · by_cases h21 : (i₂.val + 1) % L = i₁.val
          · exact (hDisj_adj_fwd i₂ i₁ m₂ m₁ h21 hj21).symm
          · rw [hSegSub_idx i₁ m₁, hSegSub_idx i₂ m₂]
            exact (hDisj_Q i₁ i₂ hi_val_ne h12 h21).mono (hSub_sub i₁ m₁) (hSub_sub i₂ m₂)

  
  · change (⋃ j : Fin N, segSub j) = ⋃ i : Fin L, segment ℝ (aP i) (bP i)
    rw [← hIdx_bij.2.iUnion_comp segSub, Set.iUnion_sigma]
    simp_rw [hSegSub_idx, hSub_union]

  
  · intro x
    let eSub : (Σ i : Fin L, Fin (ts i).length) ≃ Fin N := Equiv.ofBijective idx hIdx_bij
    unfold wRay
    rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
    change (∑ j : Fin N, edgeCrossInt (Q_sub[j.val]'j.isLt)
        (Q_sub[(j.val + 1) % N]'(Nat.mod_lt _ hN_pos)) x) =
      ∑ i : Fin L, edgeCrossInt (aP i) (bP i) x
    rw [← Equiv.sum_comp eSub, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hTerm : ∀ m : Fin (ts i).length,
        edgeCrossInt (Q_sub[(eSub ⟨i, m⟩).val]'(eSub ⟨i, m⟩).isLt)
          (Q_sub[((eSub ⟨i, m⟩).val + 1) % N]'(Nat.mod_lt _ hN_pos)) x =
        edgeCrossInt (γP i (T i m.val)) (γP i (T i (m.val + 1))) x := by
      intro m
      change edgeCrossInt (Q_sub[(idx ⟨i, m⟩).val]'(idx ⟨i, m⟩).isLt)
          (Q_sub[((idx ⟨i, m⟩).val + 1) % N]'(Nat.mod_lt _ hN_pos)) x = _
      rw [hIdx_at i m, hIdx_next_val i m]
    simp_rw [hTerm]
    exact hEdge_tele i x

  
  · intro q
    rw [hQsub_eq, List.mem_flatMap]
    constructor
    · rintro ⟨i, _, hq_blk⟩
      rcases List.mem_map.mp hq_blk with ⟨t, ht, rfl⟩
      exact ⟨i, t, ht, rfl⟩
    · rintro ⟨i, t, ht, rfl⟩
      exact ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨t, ht, rfl⟩⟩

  
  · intro j
    obtain ⟨⟨i, m⟩, rfl⟩ := hIdx_bij.2 j
    refine ⟨i, m, ?_, ?_⟩
    · rw [hIdx_at i m]
      dsimp only [γP, T, aP, bP]
      rw [dif_pos m.isLt]
    · exact hIdx_next_val i m

