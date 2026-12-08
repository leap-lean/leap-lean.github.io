import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part79

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem slanted_collar_height_gen_and_complexity_drop : ∀ (K : List (R3 × R3 × R3)) (Q : R3) (W_γ : List R3) (S₁_open S₂_open : Set R3)
      (u_lo u_hi : Fin W_γ.length → R3)
      (ear_idx : List (Fin (W_γ.map projXY).length × Fin (W_γ.map projXY).length × Fin (W_γ.map projXY).length))
      (rk : Fin (W_γ.map projXY).length → ℕ) (δ : ℝ),
      IsConformingTriList K →
      IsGenericHeightDir K eVertical →
      0 < sphereSaddleMult K eVertical →
      SaddleSliceSpec K Q W_γ S₁_open S₂_open →
      (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q →
        u_lo k ∈ surfVertFinset K ∧
        u_hi k ∈ surfVertFinset K ∧
        (u_lo k) 2 < Q 2 ∧
        Q 2 < (u_hi k) 2 ∧
        W_γ[k.val]'k.isLt ∈ openSegment ℝ (u_lo k) (u_hi k) ∧
        (∀ t ∈ K, W_γ[k.val]'k.isLt ∈ surfTriHull t ↔
          u_lo k ∈ surfTriVerts t ∧ u_hi k ∈ surfTriVerts t)) →
      EarShellSpec (W_γ.map projXY) ear_idx rk →
      0 < δ →
      (∀ v ∈ surfVertFinset K, v ≠ Q → 4 * δ ≤ |v 2 - Q 2|) →
      let z_dep := collarZDep Q W_γ rk δ
      let z_elev := collarZElev Q W_γ rk δ
      let wL := wLiftAtZ Q W_γ u_lo u_hi
      let ear_w := ear_idx.map (castTriIdx (le_of_eq (List.length_map _)))
      let D_elev := ear_w.map (fun t =>
        (wL t.1 (z_elev t.1), wL t.2.1 (z_elev t.2.1), wL t.2.2 (z_elev t.2.2)))
      let D_dep := ear_w.map (fun t =>
        (wL t.1 (z_dep t.1), wL t.2.1 (z_dep t.2.1), wL t.2.2 (z_dep t.2.2)))
      let U₁_trim := collarU1Trim K Q W_γ S₁_open u_lo u_hi z_elev
      let U₂_trim := collarU2Trim K Q W_γ S₁_open u_lo u_hi z_dep
      (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt = Q → z_dep k = Q 2 ∧ z_elev k = Q 2) ∧
      (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q →
        z_dep k ∈ Set.Ioo (Q 2 - δ) (Q 2) ∧ z_elev k ∈ Set.Ioo (Q 2) (Q 2 + δ)) ∧
      IsGenericHeightDir (U₁_trim ++ D_elev) eVertical ∧
      Prod.Lex (· < ·) (· < ·) (sphereComplexity (U₁_trim ++ D_elev) eVertical)
        (sphereComplexity K eVertical) ∧
      IsGenericHeightDir (U₂_trim ++ D_dep) eVertical ∧
      Prod.Lex (· < ·) (· < ·) (sphereComplexity (U₂_trim ++ D_dep) eVertical)
        (sphereComplexity K eVertical) :=
by
  classical
  have hStage2_gen :
      ∀ (K : List (R3 × R3 × R3)) (Q : R3) (W_γ : List R3) (S₁_open S₂_open : Set R3)
        (u_lo u_hi : Fin W_γ.length → R3) (δ : ℝ) (z_dep z_elev : Fin W_γ.length → ℝ),
        IsConformingTriList K →
        IsGenericHeightDir K eVertical →
        SaddleSliceSpec K Q W_γ S₁_open S₂_open →
        (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q →
          u_lo k ∈ surfVertFinset K ∧
          u_hi k ∈ surfVertFinset K ∧
          (u_lo k) 2 < Q 2 ∧
          Q 2 < (u_hi k) 2 ∧
          W_γ[k.val]'k.isLt ∈ openSegment ℝ (u_lo k) (u_hi k) ∧
          (∀ t ∈ K, W_γ[k.val]'k.isLt ∈ surfTriHull t ↔
            u_lo k ∈ surfTriVerts t ∧ u_hi k ∈ surfTriVerts t)) →
        0 < δ →
        (∀ v ∈ surfVertFinset K, v ≠ Q → 4 * δ ≤ |v 2 - Q 2|) →
        (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt = Q → z_dep k = Q 2 ∧ z_elev k = Q 2) →
        (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q →
          z_dep k ∈ Set.Ioo (Q 2 - δ) (Q 2) ∧ z_elev k ∈ Set.Ioo (Q 2) (Q 2 + δ)) →
        let U₁_trim := collarU1Trim K Q W_γ S₁_open u_lo u_hi z_elev
        let U₂_trim := collarU2Trim K Q W_γ S₁_open u_lo u_hi z_dep
        (∀ v ∈ surfVertFinset K, v ∉ plEdgeUnion W_γ →
          (v ∈ S₁_open ∨ v ∈ S₂_open) ∧
          surfMidTriCount U₁_trim eVertical v =
            (if @decide (v ∈ S₁_open) (Classical.propDecidable _) then
              surfMidTriCount K eVertical v else 0) ∧
          surfMidTriCount U₂_trim eVertical v =
            (if @decide (v ∈ S₂_open) (Classical.propDecidable _) then
              surfMidTriCount K eVertical v else 0)) ∧
        (W_γ[0]? = some Q →
          surfMidTriCount U₁_trim eVertical Q + surfMidTriCount U₂_trim eVertical Q + 2 ≤
            surfMidTriCount K eVertical Q) ∧
        ((∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q) →
          Q ∉ plEdgeUnion W_γ ∧
          (U₁_trim.filter (fun t =>
            @decide ((∃ u ∈ surfTriVertList t, inner ℝ eVertical u < Q 2) ∧
                     (∃ w ∈ surfTriVertList t, Q 2 < inner ℝ eVertical w))
              (Classical.propDecidable _))).length + W_γ.length ≤
          (K.filter (fun t =>
            @decide ((∃ u ∈ surfTriVertList t, inner ℝ eVertical u < Q 2) ∧
                     (∃ w ∈ surfTriVertList t, Q 2 < inner ℝ eVertical w))
              (Classical.propDecidable _))).length ∧
          (U₂_trim.filter (fun t =>
            @decide ((∃ u ∈ surfTriVertList t, inner ℝ eVertical u < Q 2) ∧
                     (∃ w ∈ surfTriVertList t, Q 2 < inner ℝ eVertical w))
              (Classical.propDecidable _))).length + W_γ.length ≤
          (K.filter (fun t =>
            @decide ((∃ u ∈ surfTriVertList t, inner ℝ eVertical u < Q 2) ∧
                     (∃ w ∈ surfTriVertList t, Q 2 < inner ℝ eVertical w))
              (Classical.propDecidable _))).length) := by
    intro K Q W_γ S₁_open S₂_open u_lo u_hi δ z_dep z_elev
      hConfK _hGenK hSlice hStrad_u hδ_pos hVertSep4 _hZ_root hZ_act
    intro U₁_trim U₂_trim

    have hEz_inner : ∀ x : R3, inner ℝ eVertical x = x 2 := by
      intro x
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [eVertical, BraidClosure.mkR3]

    have hVertMemIff : ∀ (t : R3 × R3 × R3) (x : R3),
        x ∈ surfTriVertList t ↔ x ∈ surfTriVerts t := by
      intro t x
      simp [surfTriVertList, surfTriVerts]

    let wL := wLiftAtZ Q W_γ u_lo u_hi

    have hwL_Q : ∀ (k : Fin W_γ.length) (z : ℝ), W_γ[k.val]'k.isLt = Q → wL k z = Q := by
      intro k z hWk
      dsimp only [wL, wLiftAtZ]
      rw [@decide_eq_true _ (Classical.propDecidable _) hWk, if_pos rfl]

    have hwL_z_of_ne : ∀ (k : Fin W_γ.length) (z : ℝ),
        W_γ[k.val]'k.isLt ≠ Q → (wL k z) 2 = z := by
      intro k z hne
      obtain ⟨_, _, hlo_lt, hhi_gt, _, _⟩ := hStrad_u k hne
      have hd_ne : (u_hi k) 2 - (u_lo k) 2 ≠ 0 := by linarith
      dsimp only [wL, wLiftAtZ]
      rw [@decide_eq_false _ (Classical.propDecidable _) hne, if_neg Bool.false_ne_true]
      change (((u_hi k) 2 - z) / ((u_hi k) 2 - (u_lo k) 2)) * (u_lo k) 2 +
        ((z - (u_lo k) 2) / ((u_hi k) 2 - (u_lo k) 2)) * (u_hi k) 2 = z
      field_simp [hd_ne]
      ring

    have hu_sep : ∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q →
        (u_lo k) 2 ≤ Q 2 - 4 * δ ∧ Q 2 + 4 * δ ≤ (u_hi k) 2 ∧ u_lo k ≠ Q ∧ u_hi k ≠ Q := by
      intro k hne
      obtain ⟨hlo_mem, hhi_mem, hlo_lt, hhi_gt, _, _⟩ := hStrad_u k hne
      have hlo_ne : u_lo k ≠ Q := fun h => by rw [h] at hlo_lt; exact lt_irrefl _ hlo_lt
      have hhi_ne : u_hi k ≠ Q := fun h => by rw [h] at hhi_gt; exact lt_irrefl _ hhi_gt
      have h1 := hVertSep4 (u_lo k) hlo_mem hlo_ne
      have h2 := hVertSep4 (u_hi k) hhi_mem hhi_ne
      rw [abs_of_neg (by linarith)] at h1
      rw [abs_of_pos (by linarith)] at h2
      exact ⟨by linarith, by linarith, hlo_ne, hhi_ne⟩

    rcases hSlice with ⟨hQ_sad, _hQ_min, hm3, hSimpleP, _, _, hQ_cases, hW_verts,
      hW_edges, hNonSlice_inter, hDisjS, hCarDiff, _, _, _, _, hClosed1, hClosed2⟩

    have hm_pos : 0 < W_γ.length := by omega
    let P : List (ℝ × ℝ) := W_γ.map projXY
    have hLenP : P.length = W_γ.length := List.length_map _

    have hW_eq_Q_iff : ∀ k : Fin W_γ.length,
        W_γ[k.val]'k.isLt = Q ↔ (W_γ[0]? = some Q ∧ k.val = 0) := by
      intro k
      constructor
      · intro hWk
        rcases hQ_cases with ⟨h0Q, hPosNe⟩ | hAllNe
        · refine ⟨h0Q, ?_⟩
          by_contra hk0
          exact hPosNe k (Nat.pos_of_ne_zero hk0) hWk
        · exact False.elim (hAllNe k hWk)
      · rintro ⟨h0Q, hk0⟩
        rw [List.getElem?_eq_getElem hm_pos, Option.some.injEq] at h0Q
        have hk_eq : k = ⟨0, hm_pos⟩ := Fin.ext hk0
        rw [hk_eq]
        exact h0Q

    have hNotSegOfNonCol : ∀ {u v w : R3} {a b c : ℝ},
        ¬ Collinear ℝ ({u, v, w} : Set R3) →
        0 < c → a + b + c = 1 →
        a • u + b • v + c • w ∉ segment ℝ u v := by
      intro u v w a b c hNonCol hc_pos habc hseg
      rw [segment_eq_image₂] at hseg
      rcases hseg with ⟨⟨α, β⟩, ⟨_, _, hab⟩, heq⟩
      dsimp only at hab heq
      have hc_ne : c ≠ 0 := ne_of_gt hc_pos
      let r : ℝ := (β - b) / c
      have hw_eq : w = r • (v - u) +ᵥ u := by
        ext j
        have hj := congrArg (fun x : R3 => x j) heq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hj
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, r]
        field_simp [hc_ne]
        linear_combination -hj + (u j) * (hab - habc)
      apply hNonCol
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨u, v - u, ?_⟩
      rintro x (rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨r, hw_eq⟩

    have hPosCombOpen : ∀ (t : R3 × R3 × R3) (a b c : ℝ),
        ¬ Collinear ℝ (surfTriVerts t) →
        0 < a → 0 < b → 0 < c → a + b + c = 1 →
        a • t.1 + b • t.2.1 + c • t.2.2 ∈ surfTriOpen t := by
      intro t a b c hNonCol ha hb hc habc
      refine ⟨?_, ?_⟩
      · have hconv := convex_convexHull ℝ (surfTriVerts t)
        have h1 : t.1 ∈ surfTriHull t := subset_convexHull ℝ _ (by simp [surfTriVerts])
        have h2 : t.2.1 ∈ surfTriHull t := subset_convexHull ℝ _ (by simp [surfTriVerts])
        have h3 : t.2.2 ∈ surfTriHull t := subset_convexHull ℝ _ (by simp [surfTriVerts])
        have hbc_pos : 0 < b + c := by linarith
        have hbc_ne : b + c ≠ 0 := ne_of_gt hbc_pos
        let q : R3 := (b / (b + c)) • t.2.1 + (c / (b + c)) • t.2.2
        have hq : q ∈ surfTriHull t :=
          hconv h2 h3 (by positivity) (by positivity) (by field_simp [hbc_ne])
        have hp_eq : a • t.1 + b • t.2.1 + c • t.2.2 = a • t.1 + (b + c) • q := by
          dsimp only [q]; ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [hbc_ne]; ring
        rw [hp_eq]
        exact hconv h1 hq (le_of_lt ha) (le_of_lt hbc_pos) (by linarith)
      · intro hedge
        unfold surfTriEdges at hedge
        rcases hedge with (h12 | h23) | h31
        · exact hNotSegOfNonCol hNonCol hc habc h12
        · have hNonCol2 : ¬ Collinear ℝ ({t.2.1, t.2.2, t.1} : Set R3) := by
            have hS : ({t.2.1, t.2.2, t.1} : Set R3) = surfTriVerts t := by ext; simp [surfTriVerts]; tauto
            rwa [hS]
          have heq : a • t.1 + b • t.2.1 + c • t.2.2 = b • t.2.1 + c • t.2.2 + a • t.1 := by abel
          rw [heq] at h23
          exact hNotSegOfNonCol hNonCol2 ha (by linarith) h23
        · have hNonCol3 : ¬ Collinear ℝ ({t.2.2, t.1, t.2.1} : Set R3) := by
            have hS : ({t.2.2, t.1, t.2.1} : Set R3) = surfTriVerts t := by ext; simp [surfTriVerts]; tauto
            rwa [hS]
          have heq : a • t.1 + b • t.2.1 + c • t.2.2 = c • t.2.2 + a • t.1 + b • t.2.1 := by abel
          rw [heq] at h31
          exact hNotSegOfNonCol hNonCol3 hb (by linarith) h31

    let bary3 : (R3 × R3 × R3) → R3 := fun t =>
      (1 / 3 : ℝ) • t.1 + (1 / 3 : ℝ) • t.2.1 + (1 / 3 : ℝ) • t.2.2

    have hBaryOpen : ∀ t ∈ K, bary3 t ∈ surfTriOpen t := by
      intro t ht
      exact hPosCombOpen t (1 / 3) (1 / 3) (1 / 3) (hConfK.2.1 t ht)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)

    have hK_nodup : K.Nodup := by
      have hAux : ∀ L : List (R3 × R3 × R3),
          (∀ t ∈ L, (surfTriOpen t).Nonempty) →
          List.Pairwise (fun t₁ t₂ => Disjoint (surfTriOpen t₁) (surfTriOpen t₂)) L →
          L.Nodup := by
        intro L
        induction L with
        | nil => intros; exact List.nodup_nil
        | cons hd tl ih =>
          intro hNe hP
          rw [List.pairwise_cons] at hP
          rw [List.nodup_cons]
          refine ⟨fun hmem => ?_, ih (fun x hx => hNe x (List.mem_cons_of_mem _ hx)) hP.2⟩
          obtain ⟨p, hp⟩ := hNe hd List.mem_cons_self
          exact Set.disjoint_left.mp (hP.1 hd hmem) hp hp
      exact hAux K (fun t ht => ⟨bary3 t, hBaryOpen t ht⟩) hConfK.2.2.1

    have hQ_vert : Q ∈ surfVertFinset K := (Finset.mem_filter.mp hQ_sad).1
    have hQ_flat : Q ∈ K.flatMap surfTriVertList := by
      simpa only [surfVertFinset, List.mem_toFinset] using hQ_vert

    have hQ_in_verts_of_hull : ∀ t ∈ K, Q ∈ surfTriHull t → Q ∈ surfTriVerts t := by
      intro t ht hQhull
      obtain ⟨t_Q, ht_Q, hQ_vlist⟩ := List.mem_flatMap.mp hQ_flat
      have hQ_vtQ : Q ∈ surfTriVerts t_Q := (hVertMemIff t_Q Q).mp hQ_vlist
      have hQ_hullQ : Q ∈ surfTriHull t_Q := subset_convexHull ℝ (surfTriVerts t_Q) hQ_vtQ
      have hQ_inter : Q ∈ convexHull ℝ (surfTriVerts t ∩ surfTriVerts t_Q) := by
        rw [← hConfK.2.2.2 t ht t_Q ht_Q]
        exact ⟨hQhull, hQ_hullQ⟩
      by_contra hNot
      have hCol_tQ : Collinear ℝ (surfTriVerts t_Q) := by
        simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hQ_vtQ
        rcases hQ_vtQ with hQ1 | hQ2 | hQ3
        · have hSub : surfTriVerts t ∩ surfTriVerts t_Q ⊆ ({t_Q.2.1, t_Q.2.2} : Set R3) := by
            rintro x ⟨hxt, hxtQ⟩
            simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hxtQ
            rcases hxtQ with hx1 | hx2 | hx3
            · exfalso; exact hNot (hQ1 ▸ hx1 ▸ hxt)
            · simp [hx2]
            · simp [hx3]
          have hAff : Q ∈ affineSpan ℝ ({t_Q.2.1, t_Q.2.2} : Set R3) :=
            convexHull_subset_affineSpan _ (convexHull_mono hSub hQ_inter)
          simpa only [surfTriVerts, ← hQ1] using collinear_insert_of_mem_affineSpan_pair hAff
        · have hSub : surfTriVerts t ∩ surfTriVerts t_Q ⊆ ({t_Q.1, t_Q.2.2} : Set R3) := by
            rintro x ⟨hxt, hxtQ⟩
            simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hxtQ
            rcases hxtQ with hx1 | hx2 | hx3
            · simp [hx1]
            · exfalso; exact hNot (hQ2 ▸ hx2 ▸ hxt)
            · simp [hx3]
          have hAff : Q ∈ affineSpan ℝ ({t_Q.1, t_Q.2.2} : Set R3) :=
            convexHull_subset_affineSpan _ (convexHull_mono hSub hQ_inter)
          have hCol := collinear_insert_of_mem_affineSpan_pair hAff
          have hSetEq : ({Q, t_Q.1, t_Q.2.2} : Set R3) = surfTriVerts t_Q := by
            ext z; simp [surfTriVerts, hQ2]; tauto
          rwa [hSetEq] at hCol
        · have hSub : surfTriVerts t ∩ surfTriVerts t_Q ⊆ ({t_Q.1, t_Q.2.1} : Set R3) := by
            rintro x ⟨hxt, hxtQ⟩
            simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hxtQ
            rcases hxtQ with hx1 | hx2 | hx3
            · simp [hx1]
            · simp [hx2]
            · exfalso; exact hNot (hQ3 ▸ hx3 ▸ hxt)
          have hAff : Q ∈ affineSpan ℝ ({t_Q.1, t_Q.2.1} : Set R3) :=
            convexHull_subset_affineSpan _ (convexHull_mono hSub hQ_inter)
          have hCol := collinear_insert_of_mem_affineSpan_pair hAff
          have hSetEq : ({Q, t_Q.1, t_Q.2.1} : Set R3) = surfTriVerts t_Q := by
            ext z; simp [surfTriVerts, hQ3]; tauto
          rwa [hSetEq] at hCol
      exact hConfK.2.1 t_Q ht_Q hCol_tQ

    have hVertSubEdges : ∀ (t : R3 × R3 × R3) (x : R3), x ∈ surfTriVerts t → x ∈ surfTriEdges t := by
      rintro t x (rfl | rfl | rfl)
      · exact Or.inl (Or.inl (left_mem_segment ℝ _ _))
      · exact Or.inl (Or.inr (left_mem_segment ℝ _ _))
      · exact Or.inr (left_mem_segment ℝ _ _)

    have hBaryNeQ : ∀ t ∈ K, bary3 t ≠ Q := by
      intro t ht hEq
      obtain ⟨hHull, hNotEdges⟩ := hBaryOpen t ht
      rw [hEq] at hHull hNotEdges
      exact hNotEdges (hVertSubEdges t Q (hQ_in_verts_of_hull t ht hHull))

    let τ : Fin W_γ.length → R3 × R3 × R3 := fun k => Classical.choose (hW_edges k)
    have hτ_spec := fun k => Classical.choose_spec (hW_edges k)

    have hProjSeg : ∀ a b : R3, projXY '' segment ℝ a b = segment ℝ (projXY a) (projXY b) := by
      intro a b
      ext q
      simp only [Set.mem_image, segment_eq_image₂]
      constructor
      · rintro ⟨x, ⟨⟨α, β⟩, hαβ, rfl⟩, rfl⟩
        refine ⟨(α, β), hαβ, ?_⟩
        ext <;> simp [projXY]
      · rintro ⟨⟨α, β⟩, hαβ, rfl⟩
        refine ⟨α • a + β • b, ⟨(α, β), hαβ, rfl⟩, ?_⟩
        ext <;> simp [projXY]

    have hGetCongr : ∀ {α : Type} (L : List α) {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
        a = b → L[a]'ha = L[b]'hb := by
      intro α L a b ha hb h; subst h; rfl

    have hτ_inter : ∀ k : Fin W_γ.length,
        surfTriHull (τ k) ∩ {y : R3 | y 2 = Q 2} =
          segment ℝ (W_γ[k.val]'k.isLt) (W_γ[(k.val + 1) % W_γ.length]'(Nat.mod_lt _ hm_pos)) :=
      fun k => (hτ_spec k).2.2.1

    have hτ_inj : Function.Injective τ := by
      intro i j hij
      by_contra hne
      have hval_ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
      have hSeg3D :
          segment ℝ (W_γ[i.val]'i.isLt) (W_γ[(i.val + 1) % W_γ.length]'(Nat.mod_lt _ hm_pos)) =
          segment ℝ (W_γ[j.val]'j.isLt) (W_γ[(j.val + 1) % W_γ.length]'(Nat.mod_lt _ hm_pos)) := by
        rw [← hτ_inter i, hij, hτ_inter j]
      have hSeg2D := congrArg (Set.image projXY) hSeg3D
      rw [hProjSeg, hProjSeg] at hSeg2D
      let ip : Fin P.length := ⟨i.val, hLenP.symm ▸ i.isLt⟩
      let jp : Fin P.length := ⟨j.val, hLenP.symm ▸ j.isLt⟩
      have hPi_nat : ∀ (r : ℕ) (hr : r < W_γ.length),
          projXY (W_γ[r]'hr) = P[r]'(hLenP.symm ▸ hr) :=
        fun _ _ => (List.getElem_map _).symm
      have hSegP :
          segment ℝ (P[ip.val]'ip.isLt)
            (P[(ip.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ip.isLt))) =
          segment ℝ (P[jp.val]'jp.isLt)
            (P[(jp.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jp.isLt))) := by
        rw [hPi_nat i.val i.isLt, hPi_nat _ (Nat.mod_lt _ hm_pos),
            hPi_nat j.val j.isLt, hPi_nat _ (Nat.mod_lt _ hm_pos)] at hSeg2D
        have hi1 : (ip.val + 1) % P.length = (i.val + 1) % W_γ.length := by simp [ip, hLenP]
        have hj1 : (jp.val + 1) % P.length = (j.val + 1) % W_γ.length := by simp [jp, hLenP]
        have hL : segment ℝ (P[ip.val]'ip.isLt)
            (P[(ip.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ip.isLt))) =
            segment ℝ (P[i.val]'(hLenP.symm ▸ i.isLt))
            (P[(i.val + 1) % W_γ.length]'(hLenP.symm ▸ Nat.mod_lt _ hm_pos)) := by
          congr 1
          exact hGetCongr P _ _ hi1
        have hR : segment ℝ (P[jp.val]'jp.isLt)
            (P[(jp.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jp.isLt))) =
            segment ℝ (P[j.val]'(hLenP.symm ▸ j.isLt))
            (P[(j.val + 1) % W_γ.length]'(hLenP.symm ▸ Nat.mod_lt _ hm_pos)) := by
          congr 1
          exact hGetCongr P _ _ hj1
        rw [hL, hR]
        exact hSeg2D
      by_cases hadj1 : (ip.val + 1) % P.length = jp.val
      · have hj2 : (jp.val + 1) % P.length = (ip.val + 2) % P.length := by
          rw [← hadj1, Nat.mod_add_mod]
        have hMem : P[ip.val]'ip.isLt ∈
            segment ℝ (P[ip.val]'ip.isLt) (P[(ip.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ip.isLt))) ∩
            segment ℝ (P[(ip.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ip.isLt)))
              (P[(ip.val + 2) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ip.isLt))) := by
          refine ⟨left_mem_segment ℝ _ _, ?_⟩
          have hEqSeg2 :
              segment ℝ (P[(ip.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ip.isLt)))
                (P[(ip.val + 2) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ip.isLt))) =
              segment ℝ (P[jp.val]'jp.isLt)
                (P[(jp.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jp.isLt))) := by
            congr 1 <;> apply hGetCongr P
            · exact hadj1
            · exact hj2.symm
          rw [hEqSeg2, ← hSegP]
          exact left_mem_segment ℝ _ _
        exact hSimpleP.2.1 ip (Set.mem_singleton_iff.mp (hSimpleP.2.2.1 ip hMem))
      · by_cases hadj2 : (jp.val + 1) % P.length = ip.val
        · have hi2 : (ip.val + 1) % P.length = (jp.val + 2) % P.length := by
            rw [← hadj2, Nat.mod_add_mod]
          have hMem : P[jp.val]'jp.isLt ∈
              segment ℝ (P[jp.val]'jp.isLt) (P[(jp.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jp.isLt))) ∩
              segment ℝ (P[(jp.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jp.isLt)))
                (P[(jp.val + 2) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jp.isLt))) := by
            refine ⟨left_mem_segment ℝ _ _, ?_⟩
            have hEqSeg2 :
                segment ℝ (P[(jp.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jp.isLt)))
                  (P[(jp.val + 2) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jp.isLt))) =
                segment ℝ (P[ip.val]'ip.isLt)
                  (P[(ip.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ip.isLt))) := by
              congr 1 <;> apply hGetCongr P
              · exact hadj2
              · exact hi2.symm
            rw [hEqSeg2, hSegP]
            exact left_mem_segment ℝ _ _
          exact hSimpleP.2.1 jp (Set.mem_singleton_iff.mp (hSimpleP.2.2.1 jp hMem))
        · have hDisj := hSimpleP.2.2.2 ip jp hval_ne hadj1 hadj2
          have hIn1 := left_mem_segment ℝ (P[ip.val]'ip.isLt)
            (P[(ip.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ip.isLt)))
          exact Set.disjoint_left.mp hDisj hIn1 (hSegP ▸ hIn1)

    have hτ_seg_sub : ∀ k : Fin W_γ.length,
        segment ℝ (W_γ[k.val]'k.isLt)
          (W_γ[(k.val + 1) % W_γ.length]'(Nat.mod_lt _ hm_pos)) ⊆ surfTriHull (τ k) := by
      intro k x hx
      rw [← hτ_inter k] at hx
      exact hx.1

    have hK_perm : K.Perm (nonSliceTris1 K W_γ S₁_open ++ nonSliceTris2 K W_γ S₁_open ++ List.ofFn τ) := by
      have hNS_nodup : (nonSliceTris K W_γ).Nodup := hK_nodup.filter _
      have hNS1_nodup : (nonSliceTris1 K W_γ S₁_open).Nodup := hNS_nodup.filter _
      have hNS2_nodup : (nonSliceTris2 K W_γ S₁_open).Nodup := hNS_nodup.filter _
      have hTau_nodup : (List.ofFn τ).Nodup := List.nodup_ofFn_ofInjective hτ_inj
      have hDisj12 : ∀ t ∈ nonSliceTris1 K W_γ S₁_open, t ∉ nonSliceTris2 K W_γ S₁_open := by
        intro t ht1 ht2
        have h1 := (List.mem_filter.mp ht1).2
        have h2 := (List.mem_filter.mp ht2).2
        rw [h1] at h2
        exact Bool.false_ne_true h2
      have hNotNS_tau : ∀ k : Fin W_γ.length, τ k ∉ nonSliceTris K W_γ := by
        intro k hmem
        have hdec := (List.mem_filter.mp hmem).2
        exact (@of_decide_eq_true _ (Classical.propDecidable _) hdec) k (hτ_seg_sub k)
      have h12_nodup : (nonSliceTris1 K W_γ S₁_open ++ nonSliceTris2 K W_γ S₁_open).Nodup :=
        List.nodup_append.mpr ⟨hNS1_nodup, hNS2_nodup, fun t₁ ht₁ t₂ ht₂ hEq => hDisj12 t₁ ht₁ (hEq ▸ ht₂)⟩
      have hAll_nodup : (nonSliceTris1 K W_γ S₁_open ++ nonSliceTris2 K W_γ S₁_open ++ List.ofFn τ).Nodup := by
        refine List.nodup_append.mpr ⟨h12_nodup, hTau_nodup, ?_⟩
        intro t₁ ht12 t₂ htTau hEq
        subst hEq
        rcases List.mem_ofFn.mp htTau with ⟨k, rfl⟩
        rcases List.mem_append.mp ht12 with ht1 | ht2
        · exact hNotNS_tau k (List.mem_filter.mp ht1).1
        · exact hNotNS_tau k (List.mem_filter.mp ht2).1
      refine List.perm_of_nodup_nodup_toFinset_eq hK_nodup hAll_nodup ?_
      ext t
      simp only [List.mem_toFinset, List.mem_append, List.mem_ofFn]
      constructor
      · intro htK
        by_cases hAllNot : ∀ k : Fin W_γ.length,
            ¬ (segment ℝ (W_γ[k.val]'k.isLt)
              (W_γ[(k.val + 1) % W_γ.length]'(Nat.mod_lt _ hm_pos)) ⊆ surfTriHull t)
        · have htNS : t ∈ nonSliceTris K W_γ :=
            List.mem_filter.mpr ⟨htK, @decide_eq_true _ (Classical.propDecidable _) hAllNot⟩
          left
          by_cases hb1 : bary3 t ∈ S₁_open
          · exact Or.inl (List.mem_filter.mpr ⟨htNS, @decide_eq_true _ (Classical.propDecidable _) hb1⟩)
          · exact Or.inr (List.mem_filter.mpr ⟨htNS, by rw [@decide_eq_false _ (Classical.propDecidable _) hb1]; rfl⟩)
        · push_neg at hAllNot
          rcases hAllNot with ⟨k, hkSub⟩
          exact Or.inr ⟨k, ((hτ_spec k).2.1 t htK hkSub).symm⟩
      · rintro ((ht1 | ht2) | ⟨k, rfl⟩)
        · exact (List.mem_filter.mp (List.mem_filter.mp ht1).1).1
        · exact (List.mem_filter.mp (List.mem_filter.mp ht2).1).1
        · exact (hτ_spec k).1

    have hVertSide : ∀ v ∈ surfVertFinset K, v ∉ plEdgeUnion W_γ → v ∈ S₁_open ∨ v ∈ S₂_open := by
      intro v hvK hvNotPl
      have hvF : v ∈ K.flatMap surfTriVertList := by simpa only [surfVertFinset, List.mem_toFinset] using hvK
      rcases List.mem_flatMap.mp hvF with ⟨t₀, ht₀K, hvt₀⟩
      have hvCar : v ∈ surfCarrier K := by
        simp only [surfCarrier, Set.mem_iUnion]
        exact ⟨t₀, ht₀K, subset_convexHull ℝ _ ((hVertMemIff t₀ v).mp hvt₀)⟩
      have hvDiff : v ∈ surfCarrier K \ plEdgeUnion W_γ := ⟨hvCar, hvNotPl⟩
      rwa [hCarDiff] at hvDiff

    have hNonSliceSideIff : ∀ v ∈ surfVertFinset K, v ∉ plEdgeUnion W_γ →
        ∀ t ∈ nonSliceTris K W_γ, v ∈ surfTriVertList t →
        (v ∈ S₁_open ↔ bary3 t ∈ S₁_open) := by
      intro v hvK hvNotPl t htNS hvt
      obtain ⟨htK, hdecNS⟩ := List.mem_filter.mp htNS
      have hNotSub := @of_decide_eq_true _ (Classical.propDecidable _) hdecNS
      let S : Set R3 := segment ℝ v (bary3 t)
      have hvHull : v ∈ surfTriHull t := subset_convexHull ℝ _ ((hVertMemIff t v).mp hvt)
      have hbHull : bary3 t ∈ surfTriHull t := (hBaryOpen t htK).1
      have hSubHull : S ⊆ surfTriHull t := (convex_convexHull ℝ _).segment_subset hvHull hbHull
      have hSAvoidsPl : ∀ x ∈ S, x ∉ plEdgeUnion W_γ := by
        intro x hxS hxPl
        have hxQ : x = Q := Set.mem_singleton_iff.mp (hNonSlice_inter t htK hNotSub ⟨hSubHull hxS, hxPl⟩)
        dsimp only [S] at hxS
        rw [segment_eq_image₂] at hxS
        rcases hxS with ⟨⟨α, β⟩, ⟨hα0, hβ0, hab⟩, hcomb⟩
        dsimp only at hα0 hβ0 hab hcomb
        rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
        · have hα1 : α = 1 := by linarith
          rw [hα1, one_smul, zero_smul, add_zero] at hcomb
          exact hvNotPl (hcomb ▸ hxPl)
        · rcases eq_or_lt_of_le hα0 with rfl | hα_pos
          · have hβ1 : β = 1 := by linarith
            rw [hβ1, zero_smul, zero_add, one_smul] at hcomb
            exact hBaryNeQ t htK (hcomb.trans hxQ)
          · have hxOpen : x ∈ surfTriOpen t := by
              simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hvt
              rcases hvt with rfl | rfl | rfl
              · have heq : x = (α + β / 3) • t.1 + (β / 3) • t.2.1 + (β / 3) • t.2.2 := by
                  rw [← hcomb]; dsimp only [bary3]
                  ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
                rw [heq]
                exact hPosCombOpen t _ _ _ (hConfK.2.1 t htK) (by positivity) (by positivity) (by positivity) (by linarith)
              · have heq : x = (β / 3) • t.1 + (α + β / 3) • t.2.1 + (β / 3) • t.2.2 := by
                  rw [← hcomb]; dsimp only [bary3]
                  ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
                rw [heq]
                exact hPosCombOpen t _ _ _ (hConfK.2.1 t htK) (by positivity) (by positivity) (by positivity) (by linarith)
              · have heq : x = (β / 3) • t.1 + (β / 3) • t.2.1 + (α + β / 3) • t.2.2 := by
                  rw [← hcomb]; dsimp only [bary3]
                  ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
                rw [heq]
                exact hPosCombOpen t _ _ _ (hConfK.2.1 t htK) (by positivity) (by positivity) (by positivity) (by linarith)
            rw [hxQ] at hxOpen
            exact hxOpen.2 (hVertSubEdges t Q (hQ_in_verts_of_hull t htK hxOpen.1))
      have hS_sub_union : S ⊆ (S₁_open ∪ plEdgeUnion W_γ) ∪ (S₂_open ∪ plEdgeUnion W_γ) := by
        intro x hxS
        have hxCar : x ∈ surfCarrier K := by
          simp only [surfCarrier, Set.mem_iUnion]; exact ⟨t, htK, hSubHull hxS⟩
        have hxDiff : x ∈ surfCarrier K \ plEdgeUnion W_γ := ⟨hxCar, hSAvoidsPl x hxS⟩
        rw [hCarDiff] at hxDiff
        rcases hxDiff with h1 | h2
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (Or.inl h2)
      have hS_disj : S ∩ ((S₁_open ∪ plEdgeUnion W_γ) ∩ (S₂_open ∪ plEdgeUnion W_γ)) = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hxS, h1, h2⟩
        have hnPl := hSAvoidsPl x hxS
        have hx1 : x ∈ S₁_open := h1.resolve_right hnPl
        have hx2 : x ∈ S₂_open := h2.resolve_right hnPl
        exact Set.disjoint_left.mp hDisjS hx1 hx2
      have hSplit := (isPreconnected_iff_subset_of_disjoint_closed.mp (convex_segment v (bary3 t)).isPreconnected)
        _ _ hClosed1 hClosed2 hS_sub_union hS_disj
      have hvInS : v ∈ S := left_mem_segment ℝ _ _
      have hbInS : bary3 t ∈ S := right_mem_segment ℝ _ _
      have hbNotPl : bary3 t ∉ plEdgeUnion W_γ := hSAvoidsPl _ hbInS
      rcases hSplit with hSub1 | hSub2
      · have hv1 : v ∈ S₁_open := (hSub1 hvInS).resolve_right hvNotPl
        have hb1 : bary3 t ∈ S₁_open := (hSub1 hbInS).resolve_right hbNotPl
        exact ⟨fun _ => hb1, fun _ => hv1⟩
      · have hv2 : v ∈ S₂_open := (hSub2 hvInS).resolve_right hvNotPl
        have hb2 : bary3 t ∈ S₂_open := (hSub2 hbInS).resolve_right hbNotPl
        exact ⟨fun hv1 => absurd hv2 (Set.disjoint_left.mp hDisjS hv1),
               fun hb1 => absurd hb2 (Set.disjoint_left.mp hDisjS hb1)⟩

    have hPigeon3 : ∀ (u v w a b c : R3),
        a ≠ b → b ≠ c → a ≠ c →
        (a = u ∨ a = v ∨ a = w) →
        (b = u ∨ b = v ∨ b = w) →
        (c = u ∨ c = v ∨ c = w) →
        (u = a ∨ u = b ∨ u = c) := by
      intro u v w a b c hab hbc hac ha hb hc
      rcases ha with rfl | rfl | rfl
      · exact Or.inl rfl
      · rcases hb with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd rfl hab
        · rcases hc with rfl | rfl | rfl
          · exact Or.inr (Or.inr rfl)
          · exact absurd rfl hac
          · exact absurd rfl hbc
      · rcases hb with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · rcases hc with rfl | rfl | rfl
          · exact Or.inr (Or.inr rfl)
          · exact absurd rfl hbc
          · exact absurd rfl hac
        · exact absurd rfl hab

    have hSet3Eq : ∀ (t : R3 × R3 × R3) (a b c : R3),
        a ≠ b → b ≠ c → a ≠ c →
        a ∈ surfTriVerts t → b ∈ surfTriVerts t → c ∈ surfTriVerts t →
        surfTriVerts t = {a, b, c} := by
      intro t a b c hab hbc hac ha hb hc
      apply Set.Subset.antisymm
      · simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
        rintro x (rfl | rfl | rfl)
        · exact hPigeon3 t.1 t.2.1 t.2.2 a b c hab hbc hac ha hb hc
        · exact hPigeon3 t.2.1 t.1 t.2.2 a b c hab hbc hac (by tauto) (by tauto) (by tauto)
        · exact hPigeon3 t.2.2 t.1 t.2.1 a b c hab hbc hac (by tauto) (by tauto) (by tauto)
      · rintro x (rfl | rfl | rfl) <;> assumption

    have hNo4In3 : ∀ (t : R3 × R3 × R3) (a₁ a₂ b₁ b₂ : R3),
        a₁ ≠ a₂ → b₁ ≠ b₂ →
        a₁ 2 < b₁ 2 → a₁ 2 < b₂ 2 → a₂ 2 < b₁ 2 → a₂ 2 < b₂ 2 →
        a₁ ∈ surfTriVerts t → a₂ ∈ surfTriVerts t → b₁ ∈ surfTriVerts t → b₂ ∈ surfTriVerts t →
        False := by
      intro t a₁ a₂ b₁ b₂ ha hb h11 h12 h21 h22 hm1 hm2 hm3 hm4
      have h13 : a₁ ≠ b₁ := fun h => by rw [h] at h11; exact lt_irrefl _ h11
      have h14 : a₁ ≠ b₂ := fun h => by rw [h] at h12; exact lt_irrefl _ h12
      have h23 : a₂ ≠ b₁ := fun h => by rw [h] at h21; exact lt_irrefl _ h21
      have h24 : a₂ ≠ b₂ := fun h => by rw [h] at h22; exact lt_irrefl _ h22
      have hEq := hSet3Eq t a₁ a₂ b₁ ha h23 h13 hm1 hm2 hm3
      rw [hEq] at hm4
      rcases hm4 with h | h | h
      · exact h14 h.symm
      · exact h24 h.symm
      · exact hb h.symm

    have hu_sides : ∀ j : Fin W_γ.length, W_γ[j.val]'j.isLt ≠ Q →
        u_hi j ∈ S₁_open ∧ u_lo j ∈ S₂_open := by
      intro j hjNe
      let jn : Fin W_γ.length := ⟨(j.val + 1) % W_γ.length, Nat.mod_lt _ hm_pos⟩
      have hWj_hull : W_γ[j.val]'j.isLt ∈ surfTriHull (τ j) :=
        hτ_seg_sub j (left_mem_segment ℝ _ _)
      obtain ⟨_, _, hlo_lt, hhi_gt, _, hiff_j⟩ := hStrad_u j hjNe
      obtain ⟨hlo_in, hhi_in⟩ := (hiff_j (τ j) (hτ_spec j).1).mp hWj_hull
      have hhi_not_seg : u_hi j ∉ segment ℝ (W_γ[j.val]'j.isLt) (W_γ[jn.val]'jn.isLt) := by
        rw [← (hτ_spec j).2.2.1]
        intro h; exact ne_of_gt hhi_gt h.2
      have hlo_not_seg : u_lo j ∉ segment ℝ (W_γ[j.val]'j.isLt) (W_γ[jn.val]'jn.isLt) := by
        rw [← (hτ_spec j).2.2.1]
        intro h; exact ne_of_lt hlo_lt h.2
      exact ⟨(hτ_spec j).2.2.2.2.2.1 ⟨⟨subset_convexHull ℝ _ hhi_in, hhi_not_seg⟩, hhi_gt⟩,
             (hτ_spec j).2.2.2.2.2.2 ⟨⟨subset_convexHull ℝ _ hlo_in, hlo_not_seg⟩, hlo_lt⟩⟩

    have hKnNeQ_of_kEqQ : ∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt = Q →
        let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ hm_pos⟩
        W_γ[kn.val]'kn.isLt ≠ Q := by
      intro k hkQ kn
      obtain ⟨_, hk0⟩ := (hW_eq_Q_iff k).mp hkQ
      have hkn1 : kn.val = 1 := by
        dsimp only [kn]; rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega)]
      intro hknQ
      have hkn0 := ((hW_eq_Q_iff kn).mp hknQ).2
      omega

    have hTauVertsClass : ∀ k : Fin W_γ.length,
        let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ hm_pos⟩
        (W_γ[k.val]'k.isLt = Q → W_γ[kn.val]'kn.isLt ≠ Q ∧ surfTriVerts (τ k) = {Q, u_lo kn, u_hi kn}) ∧
        (W_γ[k.val]'k.isLt ≠ Q → W_γ[kn.val]'kn.isLt = Q → surfTriVerts (τ k) = {Q, u_lo k, u_hi k}) ∧
        (W_γ[k.val]'k.isLt ≠ Q → W_γ[kn.val]'kn.isLt ≠ Q → u_lo k = u_lo kn →
          u_hi k ≠ u_hi kn ∧ surfTriVerts (τ k) = {u_lo k, u_hi k, u_hi kn}) ∧
        (W_γ[k.val]'k.isLt ≠ Q → W_γ[kn.val]'kn.isLt ≠ Q → u_lo k ≠ u_lo kn →
          u_hi k = u_hi kn ∧ surfTriVerts (τ k) = {u_lo k, u_lo kn, u_hi k}) := by
      intro k kn
      have hWk_hull : W_γ[k.val]'k.isLt ∈ surfTriHull (τ k) := hτ_seg_sub k (left_mem_segment ℝ _ _)
      have hWkn_hull : W_γ[kn.val]'kn.isLt ∈ surfTriHull (τ k) := hτ_seg_sub k (right_mem_segment ℝ _ _)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hkQ
        have hknNe := hKnNeQ_of_kEqQ k hkQ
        have hQ_in : Q ∈ surfTriVerts (τ k) := hQ_in_verts_of_hull (τ k) (hτ_spec k).1 (hkQ ▸ hWk_hull)
        obtain ⟨_, _, hlo_lt, hhi_gt, _, hiff_kn⟩ := hStrad_u kn hknNe
        obtain ⟨hlo_in, hhi_in⟩ := (hiff_kn (τ k) (hτ_spec k).1).mp hWkn_hull
        refine ⟨hknNe, hSet3Eq (τ k) Q (u_lo kn) (u_hi kn) ?_ ?_ ?_ hQ_in hlo_in hhi_in⟩
        · intro h; rw [h] at hlo_lt; exact lt_irrefl _ hlo_lt
        · intro h; rw [h] at hlo_lt; linarith
        · intro h; rw [h] at hhi_gt; exact lt_irrefl _ hhi_gt
      · intro hkNe hknQ
        have hQ_in : Q ∈ surfTriVerts (τ k) := hQ_in_verts_of_hull (τ k) (hτ_spec k).1 (hknQ ▸ hWkn_hull)
        obtain ⟨_, _, hlo_lt, hhi_gt, _, hiff_k⟩ := hStrad_u k hkNe
        obtain ⟨hlo_in, hhi_in⟩ := (hiff_k (τ k) (hτ_spec k).1).mp hWk_hull
        refine hSet3Eq (τ k) Q (u_lo k) (u_hi k) ?_ ?_ ?_ hQ_in hlo_in hhi_in
        · intro h; rw [h] at hlo_lt; exact lt_irrefl _ hlo_lt
        · intro h; rw [h] at hlo_lt; linarith
        · intro h; rw [h] at hhi_gt; exact lt_irrefl _ hhi_gt
      · intro hkNe hknNe hloEq
        obtain ⟨_, _, hlo_k, hhi_k, hopen_k, hiff_k⟩ := hStrad_u k hkNe
        obtain ⟨_, _, hlo_kn, hhi_kn, hopen_kn, hiff_kn⟩ := hStrad_u kn hknNe
        obtain ⟨hlo_in_k, hhi_in_k⟩ := (hiff_k (τ k) (hτ_spec k).1).mp hWk_hull
        obtain ⟨_, hhi_in_kn⟩ := (hiff_kn (τ k) (hτ_spec k).1).mp hWkn_hull
        have hhiNe : u_hi k ≠ u_hi kn := by
          intro hhiEq
          rw [← hloEq, ← hhiEq] at hopen_kn
          rw [openSegment_eq_image₂] at hopen_k hopen_kn
          rcases hopen_k with ⟨⟨a₁, b₁⟩, ⟨_, _, hab₁⟩, heq₁⟩
          rcases hopen_kn with ⟨⟨a₂, b₂⟩, ⟨_, _, hab₂⟩, heq₂⟩
          dsimp only at hab₁ hab₂ heq₁ heq₂
          have hz1 : a₁ * (u_lo k) 2 + b₁ * (u_hi k) 2 = Q 2 := by
            calc a₁ * (u_lo k) 2 + b₁ * (u_hi k) 2 = (a₁ • u_lo k + b₁ • u_hi k) 2 := rfl
              _ = (W_γ[k.val]'k.isLt) 2 := by rw [heq₁]
              _ = Q 2 := (hW_verts k).1
          have hz2 : a₂ * (u_lo k) 2 + b₂ * (u_hi k) 2 = Q 2 := by
            calc a₂ * (u_lo k) 2 + b₂ * (u_hi k) 2 = (a₂ • u_lo k + b₂ • u_hi k) 2 := rfl
              _ = (W_γ[kn.val]'kn.isLt) 2 := by rw [heq₂]
              _ = Q 2 := (hW_verts kn).1
          have hb_eq : b₁ = b₂ := by
            have hd : (u_hi k) 2 - (u_lo k) 2 ≠ 0 := by linarith
            apply mul_right_cancel₀ hd
            linear_combination (hz1 - hz2) - (u_lo k) 2 * (hab₁ - hab₂)
          have ha_eq : a₁ = a₂ := by linarith
          have hW_eq : W_γ[k.val]'k.isLt = W_γ[kn.val]'kn.isLt := by
            rw [← heq₁, ← heq₂, ha_eq, hb_eq]
          let ip : Fin P.length := ⟨k.val, hLenP.symm ▸ k.isLt⟩
          have hP_eq : P[ip.val]'ip.isLt =
              P[(ip.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ip.isLt)) := by
            simpa [P, ip, kn, hLenP] using congrArg projXY hW_eq
          exact hSimpleP.2.1 ip hP_eq
        refine ⟨hhiNe, hSet3Eq (τ k) (u_lo k) (u_hi k) (u_hi kn) ?_ hhiNe ?_ hlo_in_k hhi_in_k hhi_in_kn⟩
        · intro h; rw [h] at hlo_k; linarith
        · intro h; rw [h] at hlo_k; linarith
      · intro hkNe hknNe hloNe
        obtain ⟨_, _, hlo_k, hhi_k, _, hiff_k⟩ := hStrad_u k hkNe
        obtain ⟨_, _, hlo_kn, hhi_kn, _, hiff_kn⟩ := hStrad_u kn hknNe
        obtain ⟨hlo_in_k, hhi_in_k⟩ := (hiff_k (τ k) (hτ_spec k).1).mp hWk_hull
        obtain ⟨hlo_in_kn, hhi_in_kn⟩ := (hiff_kn (τ k) (hτ_spec k).1).mp hWkn_hull
        have hhiEq : u_hi k = u_hi kn := by
          by_contra hhiNe
          exact hNo4In3 (τ k) (u_lo k) (u_lo kn) (u_hi k) (u_hi kn) hloNe hhiNe
            (by linarith) (by linarith) (by linarith) (by linarith)
            hlo_in_k hlo_in_kn hhi_in_k hhi_in_kn
        refine ⟨hhiEq, hSet3Eq (τ k) (u_lo k) (u_lo kn) (u_hi k) hloNe ?_ ?_ hlo_in_k hlo_in_kn hhi_in_k⟩
        · intro h; rw [h] at hlo_kn; linarith
        · intro h; rw [h] at hlo_k; linarith

    have hMidPerm : ∀ {L₁ L₂ : List (R3 × R3 × R3)} (hP : L₁.Perm L₂) (v : R3),
        surfMidTriCount L₁ eVertical v = surfMidTriCount L₂ eVertical v := by
      intro L₁ L₂ hP v
      unfold surfMidTriCount
      exact (hP.filter _).length_eq

    have hMidAppend : ∀ (L₁ L₂ : List (R3 × R3 × R3)) (v : R3),
        surfMidTriCount (L₁ ++ L₂) eVertical v =
          surfMidTriCount L₁ eVertical v + surfMidTriCount L₂ eVertical v := by
      intro L₁ L₂ v
      simp only [surfMidTriCount, List.filter_append, List.length_append]

    have hMidSingleVerts : ∀ (t : R3 × R3 × R3) (a b c v : R3),
        surfTriVerts t = {a, b, c} →
        surfMidTriCount [t] eVertical v =
          if (v = a ∨ v = b ∨ v = c) ∧
             (a 2 < v 2 ∨ b 2 < v 2 ∨ c 2 < v 2) ∧
             (v 2 < a 2 ∨ v 2 < b 2 ∨ v 2 < c 2)
          then 1 else 0 := by
      intro t a b c v hEqV
      unfold surfMidTriCount
      have hiff : (v ∈ surfTriVertList t ∧
          (∃ u ∈ surfTriVertList t, inner ℝ eVertical u < inner ℝ eVertical v) ∧
          (∃ w ∈ surfTriVertList t, inner ℝ eVertical v < inner ℝ eVertical w)) ↔
          ((v = a ∨ v = b ∨ v = c) ∧
           (a 2 < v 2 ∨ b 2 < v 2 ∨ c 2 < v 2) ∧
           (v 2 < a 2 ∨ v 2 < b 2 ∨ v 2 < c 2)) := by
        simp only [hVertMemIff, hEqV, Set.mem_insert_iff, Set.mem_singleton_iff, hEz_inner,
          exists_eq_or_imp, exists_eq_left]
      rw [List.filter_cons, List.filter_nil]
      by_cases hP : (v = a ∨ v = b ∨ v = c) ∧
          (a 2 < v 2 ∨ b 2 < v 2 ∨ c 2 < v 2) ∧
          (v 2 < a 2 ∨ v 2 < b 2 ∨ v 2 < c 2)
      · rw [@decide_eq_true _ (Classical.propDecidable _) (hiff.mpr hP), if_pos rfl, if_pos hP]; rfl
      · rw [@decide_eq_false _ (Classical.propDecidable _) (fun h => hP (hiff.mp h)), if_neg Bool.false_ne_true, if_neg hP]; rfl

    have hMidSingle : ∀ (a b c v : R3),
        surfMidTriCount [(a, b, c)] eVertical v =
          if (v = a ∨ v = b ∨ v = c) ∧
             (a 2 < v 2 ∨ b 2 < v 2 ∨ c 2 < v 2) ∧
             (v 2 < a 2 ∨ v 2 < b 2 ∨ v 2 < c 2)
          then 1 else 0 :=
      fun a b c v => hMidSingleVerts (a, b, c) a b c v rfl

    have hMidZeroOfNoVert : ∀ (L : List (R3 × R3 × R3)) (v : R3),
        (∀ t ∈ L, v ∉ surfTriVertList t) → surfMidTriCount L eVertical v = 0 := by
      intro L v hNo
      unfold surfMidTriCount
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro t ht
      rw [@decide_eq_false _ (Classical.propDecidable _) (fun h => hNo t ht h.1)]
      exact Bool.false_ne_true

    have hFlatMapSum : ∀ (f : Fin W_γ.length → List (R3 × R3 × R3)) (v : R3),
        surfMidTriCount ((List.finRange W_γ.length).flatMap f) eVertical v =
          ∑ k : Fin W_γ.length, surfMidTriCount (f k) eVertical v := by
      intro f v
      unfold surfMidTriCount
      rw [List.filter_flatMap, List.length_flatMap]
      have hnod : (List.finRange W_γ.length).Nodup := List.nodup_finRange _
      have htoF : (List.finRange W_γ.length).toFinset = Finset.univ := by
        ext k; simp
      rw [← List.sum_toFinset _ hnod, htoF]

    have hOfFnSum : ∀ v : R3,
        surfMidTriCount (List.ofFn τ) eVertical v =
          ∑ k : Fin W_γ.length, surfMidTriCount [τ k] eVertical v := by
      intro v
      have hEq : List.ofFn τ = (List.finRange W_γ.length).flatMap (fun k => [τ k]) := by
        rw [List.ofFn_eq_map]
        induction (List.finRange W_γ.length) with
        | nil => rfl
        | cons hd tl ih => simp [ih]
      rw [hEq, hFlatMapSum]

    have hConj1 : ∀ v ∈ surfVertFinset K, v ∉ plEdgeUnion W_γ →
        (v ∈ S₁_open ∨ v ∈ S₂_open) ∧
        surfMidTriCount U₁_trim eVertical v =
          (if @decide (v ∈ S₁_open) (Classical.propDecidable _) then
            surfMidTriCount K eVertical v else 0) ∧
        surfMidTriCount U₂_trim eVertical v =
          (if @decide (v ∈ S₂_open) (Classical.propDecidable _) then
            surfMidTriCount K eVertical v else 0) := by
      intro v hvK hvNotPl
      have hSide := hVertSide v hvK hvNotPl
      have hv_ne_wElev : ∀ j : Fin W_γ.length, W_γ[j.val]'j.isLt ≠ Q → v ≠ wL j (z_elev j) := by
        intro j hjNe hEq
        have hwz := hwL_z_of_ne j (z_elev j) hjNe
        have hze := (hZ_act j hjNe).2
        by_cases hvQ : v = Q
        · rw [hvQ] at hEq; have := congrArg (fun x : R3 => x 2) hEq; linarith [hze.1]
        · have hsep := hVertSep4 v hvK hvQ
          have hvz : v 2 = z_elev j := by rw [hEq, hwz]
          rw [hvz, abs_of_pos (by linarith [hze.1])] at hsep; linarith [hze.2]
      have hv_ne_wDep : ∀ j : Fin W_γ.length, W_γ[j.val]'j.isLt ≠ Q → v ≠ wL j (z_dep j) := by
        intro j hjNe hEq
        have hwz := hwL_z_of_ne j (z_dep j) hjNe
        have hzd := (hZ_act j hjNe).1
        by_cases hvQ : v = Q
        · rw [hvQ] at hEq; have := congrArg (fun x : R3 => x 2) hEq; linarith [hzd.2]
        · have hsep := hVertSep4 v hvK hvQ
          have hvz : v 2 = z_dep j := by rw [hEq, hwz]
          rw [hvz, abs_of_neg (by linarith [hzd.2])] at hsep; linarith [hzd.1]
      have hv_ne_Q_of_WkQ : ∀ j : Fin W_γ.length, W_γ[j.val]'j.isLt = Q → v ≠ Q := by
        intro j hjQ rfl
        apply hvNotPl
        simp only [plEdgeUnion, Set.mem_iUnion]
        exact ⟨j, hjQ ▸ left_mem_segment ℝ _ _⟩

      refine ⟨hSide, ?_, ?_⟩
      · by_cases hv1 : v ∈ S₁_open
        · rw [@decide_eq_true _ (Classical.propDecidable _) hv1, if_pos rfl]
          have hv_not2 : v ∉ S₂_open := Set.disjoint_left.mp hDisjS hv1
          have hNS2_0 : surfMidTriCount (nonSliceTris2 K W_γ S₁_open) eVertical v = 0 := by
            apply hMidZeroOfNoVert
            intro t ht hvt
            obtain ⟨htNS, hdec⟩ := List.mem_filter.mp ht
            have hb1 : bary3 t ∈ S₁_open := (hNonSliceSideIff v hvK hvNotPl t htNS hvt).mp hv1
            rw [@decide_eq_true _ (Classical.propDecidable _) hb1] at hdec
            exact Bool.false_ne_true hdec
          rw [hMidPerm hK_perm v, hMidAppend, hMidAppend, hNS2_0, add_zero, hOfFnSum]
          dsimp only [U₁_trim, collarU1Trim]
          rw [hMidAppend, hFlatMapSum]
          congr 1
          refine Finset.sum_congr rfl (fun k _ => ?_)
          let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ hm_pos⟩
          obtain ⟨hB1, hB2, hB3, hB4⟩ := hTauVertsClass k
          dsimp only [upperSliceTrisAt]
          by_cases hkQ : W_γ[k.val]'k.isLt = Q
          · obtain ⟨hknNe, hV⟩ := hB1 hkQ
            rw [@decide_eq_true _ (Classical.propDecidable _) hkQ, if_pos rfl,
                hMidSingle, hMidSingleVerts (τ k) _ _ _ v hV, if_neg, if_neg]
            · rintro ⟨hmem, _, hgt⟩
              rcases hmem with h | h | rfl
              · exact hv_ne_Q_of_WkQ k hkQ h
              · exact hv_not2 (h ▸ (hu_sides kn hknNe).2)
              · rcases hgt with h | h | h <;> linarith [(hu_sep kn hknNe).2.1, (hu_sep kn hknNe).1]
            · rintro ⟨hmem, _, hgt⟩
              rcases hmem with h | h | rfl
              · exact hv_ne_Q_of_WkQ k hkQ h
              · exact hv_ne_wElev kn hknNe h
              · rcases hgt with h | h | h <;>
                  linarith [(hu_sep kn hknNe).2.1, (hZ_act kn hknNe).2.2, hwL_z_of_ne kn (z_elev kn) hknNe]
          · rw [@decide_eq_false _ (Classical.propDecidable _) hkQ, if_neg Bool.false_ne_true]
            by_cases hknQ : W_γ[kn.val]'kn.isLt = Q
            · have hV := hB2 hkQ hknQ
              rw [@decide_eq_true _ (Classical.propDecidable _) hknQ, if_pos rfl,
                  hMidSingle, hMidSingleVerts (τ k) _ _ _ v hV, if_neg, if_neg]
              · rintro ⟨hmem, _, hgt⟩
                rcases hmem with h | h | rfl
                · exact hv_ne_Q_of_WkQ kn hknQ h
                · exact hv_not2 (h ▸ (hu_sides k hkQ).2)
                · rcases hgt with h | h | h <;> linarith [(hu_sep k hkQ).2.1, (hu_sep k hkQ).1]
              · rintro ⟨hmem, _, hgt⟩
                rcases hmem with h | h | rfl
                · exact hv_ne_Q_of_WkQ kn hknQ h
                · exact hv_ne_wElev k hkQ h
                · rcases hgt with h | h | h <;>
                    linarith [(hu_sep k hkQ).2.1, (hZ_act k hkQ).2.2, hwL_z_of_ne k (z_elev k) hkQ]
            · rw [@decide_eq_false _ (Classical.propDecidable _) hknQ, if_neg Bool.false_ne_true]
              by_cases hloEq : u_lo k = u_lo kn
              · obtain ⟨_, hV⟩ := hB3 hkQ hknQ hloEq
                rw [@decide_eq_true _ (Classical.propDecidable _) hloEq, if_pos rfl]
                change surfMidTriCount ([_] ++ [_]) eVertical v = _
                rw [hMidAppend, hMidSingle, hMidSingle, hMidSingleVerts (τ k) _ _ _ v hV]
                have hT2_0 : ¬ ((v = wL k (z_elev k) ∨ v = u_hi kn ∨ v = wL kn (z_elev kn)) ∧
                    ((wL k (z_elev k)) 2 < v 2 ∨ (u_hi kn) 2 < v 2 ∨ (wL kn (z_elev kn)) 2 < v 2) ∧
                    (v 2 < (wL k (z_elev k)) 2 ∨ v 2 < (u_hi kn) 2 ∨ v 2 < (wL kn (z_elev kn)) 2)) := by
                  rintro ⟨hmem, _, hgt⟩
                  rcases hmem with h | rfl | h
                  · exact hv_ne_wElev k hkQ h
                  · rcases hgt with h | h | h <;>
                      linarith [(hu_sep kn hknQ).2.1, (hZ_act k hkQ).2.2, (hZ_act kn hknQ).2.2,
                        hwL_z_of_ne k (z_elev k) hkQ, hwL_z_of_ne kn (z_elev kn) hknQ]
                  · exact hv_ne_wElev kn hknQ h
                rw [if_neg hT2_0, add_zero]
                have hIffT1 :
                    ((v = wL k (z_elev k) ∨ v = u_hi k ∨ v = u_hi kn) ∧
                     ((wL k (z_elev k)) 2 < v 2 ∨ (u_hi k) 2 < v 2 ∨ (u_hi kn) 2 < v 2) ∧
                     (v 2 < (wL k (z_elev k)) 2 ∨ v 2 < (u_hi k) 2 ∨ v 2 < (u_hi kn) 2)) ↔
                    ((v = u_lo k ∨ v = u_hi k ∨ v = u_hi kn) ∧
                     ((u_lo k) 2 < v 2 ∨ (u_hi k) 2 < v 2 ∨ (u_hi kn) 2 < v 2) ∧
                     (v 2 < (u_lo k) 2 ∨ v 2 < (u_hi k) 2 ∨ v 2 < (u_hi kn) 2)) := by
                  have hwz_k := hwL_z_of_ne k (z_elev k) hkQ
                  obtain ⟨hze_k1, hze_k2⟩ := (hZ_act k hkQ).2
                  have hlo_k := (hu_sep k hkQ).1
                  have hhi_k := (hu_sep k hkQ).2.1
                  have hhi_kn := (hu_sep kn hknQ).2.1
                  have hvNeW : v ≠ wL k (z_elev k) := hv_ne_wElev k hkQ
                  have hvNeLo : v ≠ u_lo k := fun h => hv_not2 (h ▸ (hu_sides k hkQ).2)
                  constructor
                  · rintro ⟨hmem, _, hgt⟩
                    have hm' : v = u_hi k ∨ v = u_hi kn := hmem.resolve_left hvNeW
                    have hv_ge : Q 2 + 4 * δ ≤ v 2 := by rcases hm' with rfl | rfl <;> linarith
                    have hgt' : v 2 < (u_hi k) 2 ∨ v 2 < (u_hi kn) 2 :=
                      hgt.resolve_left (by linarith)
                    exact ⟨Or.inr hm', Or.inl (by linarith), Or.inr hgt'⟩
                  · rintro ⟨hmem, _, hgt⟩
                    have hm' : v = u_hi k ∨ v = u_hi kn := hmem.resolve_left hvNeLo
                    have hv_ge : Q 2 + 4 * δ ≤ v 2 := by rcases hm' with rfl | rfl <;> linarith
                    have hgt' : v 2 < (u_hi k) 2 ∨ v 2 < (u_hi kn) 2 :=
                      hgt.resolve_left (by linarith)
                    exact ⟨Or.inr hm', Or.inl (by linarith), Or.inr hgt'⟩
                by_cases hC : (v = u_lo k ∨ v = u_hi k ∨ v = u_hi kn) ∧
                    ((u_lo k) 2 < v 2 ∨ (u_hi k) 2 < v 2 ∨ (u_hi kn) 2 < v 2) ∧
                    (v 2 < (u_lo k) 2 ∨ v 2 < (u_hi k) 2 ∨ v 2 < (u_hi kn) 2)
                · rw [if_pos (hIffT1.mpr hC), if_pos hC]
                · rw [if_neg (fun h => hC (hIffT1.mp h)), if_neg hC]
              · obtain ⟨_, hV⟩ := hB4 hkQ hknQ hloEq
                rw [@decide_eq_false _ (Classical.propDecidable _) hloEq, if_neg Bool.false_ne_true,
                    hMidSingle, hMidSingleVerts (τ k) _ _ _ v hV, if_neg, if_neg]
                · rintro ⟨hmem, _, hgt⟩
                  rcases hmem with h | h | rfl
                  · exact hv_not2 (h ▸ (hu_sides k hkQ).2)
                  · exact hv_not2 (h ▸ (hu_sides kn hknQ).2)
                  · rcases hgt with h | h | h <;>
                      linarith [(hu_sep k hkQ).2.1, (hu_sep k hkQ).1, (hu_sep kn hknQ).1]
                · rintro ⟨hmem, _, hgt⟩
                  rcases hmem with h | h | rfl
                  · exact hv_ne_wElev k hkQ h
                  · exact hv_ne_wElev kn hknQ h
                  · rcases hgt with h | h | h <;>
                      linarith [(hu_sep k hkQ).2.1, (hZ_act k hkQ).2.2, (hZ_act kn hknQ).2.2,
                        hwL_z_of_ne k (z_elev k) hkQ, hwL_z_of_ne kn (z_elev kn) hknQ]
        · rw [@decide_eq_false _ (Classical.propDecidable _) hv1, if_neg Bool.false_ne_true]
          apply hMidZeroOfNoVert
          intro t ht hvt
          rcases List.mem_append.mp ht with htNS1 | htSl
          · obtain ⟨htNS, hdec⟩ := List.mem_filter.mp htNS1
            exact hv1 ((hNonSliceSideIff v hvK hvNotPl t htNS hvt).mpr
              (@of_decide_eq_true _ (Classical.propDecidable _) hdec))
          · rw [List.mem_flatMap] at htSl
            rcases htSl with ⟨k, _, htk⟩
            let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ hm_pos⟩
            dsimp only [upperSliceTrisAt] at htk
            by_cases hkQ : W_γ[k.val]'k.isLt = Q
            · rw [@decide_eq_true _ (Classical.propDecidable _) hkQ, if_pos rfl] at htk
              have hknNe := hKnNeQ_of_kEqQ k hkQ
              simp only [List.mem_singleton] at htk; subst htk
              simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hvt
              rcases hvt with h | h | h
              · exact hv_ne_Q_of_WkQ k hkQ h
              · exact hv_ne_wElev kn hknNe h
              · exact hv1 (h ▸ (hu_sides kn hknNe).1)
            · rw [@decide_eq_false _ (Classical.propDecidable _) hkQ, if_neg Bool.false_ne_true] at htk
              by_cases hknQ : W_γ[kn.val]'kn.isLt = Q
              · rw [@decide_eq_true _ (Classical.propDecidable _) hknQ, if_pos rfl] at htk
                simp only [List.mem_singleton] at htk; subst htk
                simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hvt
                rcases hvt with h | h | h
                · exact hv_ne_Q_of_WkQ kn hknQ h
                · exact hv_ne_wElev k hkQ h
                · exact hv1 (h ▸ (hu_sides k hkQ).1)
              · rw [@decide_eq_false _ (Classical.propDecidable _) hknQ, if_neg Bool.false_ne_true] at htk
                by_cases hloEq : u_lo k = u_lo kn
                · rw [@decide_eq_true _ (Classical.propDecidable _) hloEq, if_pos rfl] at htk
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at htk
                  rcases htk with rfl | rfl <;>
                  (simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hvt;
                   rcases hvt with h | h | h)
                  · exact hv_ne_wElev k hkQ h
                  · exact hv1 (h ▸ (hu_sides k hkQ).1)
                  · exact hv1 (h ▸ (hu_sides kn hknQ).1)
                  · exact hv_ne_wElev k hkQ h
                  · exact hv1 (h ▸ (hu_sides kn hknQ).1)
                  · exact hv_ne_wElev kn hknQ h
                · rw [@decide_eq_false _ (Classical.propDecidable _) hloEq, if_neg Bool.false_ne_true] at htk
                  simp only [List.mem_singleton] at htk; subst htk
                  simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hvt
                  rcases hvt with h | h | h
                  · exact hv_ne_wElev k hkQ h
                  · exact hv_ne_wElev kn hknQ h
                  · exact hv1 (h ▸ (hu_sides k hkQ).1)
      · by_cases hv2 : v ∈ S₂_open
        · rw [@decide_eq_true _ (Classical.propDecidable _) hv2, if_pos rfl]
          have hv_not1 : v ∉ S₁_open := fun h1 => Set.disjoint_left.mp hDisjS h1 hv2
          have hNS1_0 : surfMidTriCount (nonSliceTris1 K W_γ S₁_open) eVertical v = 0 := by
            apply hMidZeroOfNoVert
            intro t ht hvt
            obtain ⟨htNS, hdec⟩ := List.mem_filter.mp ht
            exact hv_not1 ((hNonSliceSideIff v hvK hvNotPl t htNS hvt).mpr
              (@of_decide_eq_true _ (Classical.propDecidable _) hdec))
          rw [hMidPerm hK_perm v, hMidAppend, hMidAppend, hNS1_0, zero_add, hOfFnSum]
          dsimp only [U₂_trim, collarU2Trim]
          rw [hMidAppend, hFlatMapSum]
          congr 1
          refine Finset.sum_congr rfl (fun k _ => ?_)
          let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ hm_pos⟩
          obtain ⟨hB1, hB2, hB3, hB4⟩ := hTauVertsClass k
          dsimp only [lowerSliceTrisAt]
          by_cases hkQ : W_γ[k.val]'k.isLt = Q
          · obtain ⟨hknNe, hV⟩ := hB1 hkQ
            rw [@decide_eq_true _ (Classical.propDecidable _) hkQ, if_pos rfl,
                hMidSingle, hMidSingleVerts (τ k) _ _ _ v hV, if_neg, if_neg]
            · rintro ⟨hmem, hlt, _⟩
              rcases hmem with h | rfl | h
              · exact hv_ne_Q_of_WkQ k hkQ h
              · rcases hlt with h | h | h <;> linarith [(hu_sep kn hknNe).2.1, (hu_sep kn hknNe).1]
              · exact hv_not1 (h ▸ (hu_sides kn hknNe).1)
            · rintro ⟨hmem, hlt, _⟩
              rcases hmem with h | rfl | h
              · exact hv_ne_Q_of_WkQ k hkQ h
              · rcases hlt with h | h | h <;>
                  linarith [(hu_sep kn hknNe).1, (hZ_act kn hknNe).1.1, hwL_z_of_ne kn (z_dep kn) hknNe]
              · exact hv_ne_wDep kn hknNe h
          · rw [@decide_eq_false _ (Classical.propDecidable _) hkQ, if_neg Bool.false_ne_true]
            by_cases hknQ : W_γ[kn.val]'kn.isLt = Q
            · have hV := hB2 hkQ hknQ
              rw [@decide_eq_true _ (Classical.propDecidable _) hknQ, if_pos rfl,
                  hMidSingle, hMidSingleVerts (τ k) _ _ _ v hV, if_neg, if_neg]
              · rintro ⟨hmem, hlt, _⟩
                rcases hmem with h | rfl | h
                · exact hv_ne_Q_of_WkQ kn hknQ h
                · rcases hlt with h | h | h <;> linarith [(hu_sep k hkQ).2.1, (hu_sep k hkQ).1]
                · exact hv_not1 (h ▸ (hu_sides k hkQ).1)
              · rintro ⟨hmem, hlt, _⟩
                rcases hmem with h | rfl | h
                · exact hv_ne_Q_of_WkQ kn hknQ h
                · rcases hlt with h | h | h <;>
                    linarith [(hu_sep k hkQ).1, (hZ_act k hkQ).1.1, hwL_z_of_ne k (z_dep k) hkQ]
                · exact hv_ne_wDep k hkQ h
            · rw [@decide_eq_false _ (Classical.propDecidable _) hknQ, if_neg Bool.false_ne_true]
              by_cases hloEq : u_lo k = u_lo kn
              · obtain ⟨_, hV⟩ := hB3 hkQ hknQ hloEq
                rw [@decide_eq_true _ (Classical.propDecidable _) hloEq, if_pos rfl,
                    hMidSingle, hMidSingleVerts (τ k) _ _ _ v hV, if_neg, if_neg]
                · rintro ⟨hmem, hlt, _⟩
                  rcases hmem with rfl | h | h
                  · rcases hlt with h | h | h <;>
                      linarith [(hu_sep k hkQ).1, (hu_sep k hkQ).2.1, (hu_sep kn hknQ).2.1]
                  · exact hv_not1 (h ▸ (hu_sides k hkQ).1)
                  · exact hv_not1 (h ▸ (hu_sides kn hknQ).1)
                · rintro ⟨hmem, hlt, _⟩
                  rcases hmem with rfl | h | h
                  · rcases hlt with h | h | h <;>
                      linarith [(hu_sep k hkQ).1, (hZ_act k hkQ).1.1, (hZ_act kn hknQ).1.1,
                        hwL_z_of_ne k (z_dep k) hkQ, hwL_z_of_ne kn (z_dep kn) hknQ]
                  · exact hv_ne_wDep k hkQ h
                  · exact hv_ne_wDep kn hknQ h
              · obtain ⟨_, hV⟩ := hB4 hkQ hknQ hloEq
                rw [@decide_eq_false _ (Classical.propDecidable _) hloEq, if_neg Bool.false_ne_true]
                change surfMidTriCount ([_] ++ [_]) eVertical v = _
                rw [hMidAppend, hMidSingle, hMidSingle, hMidSingleVerts (τ k) _ _ _ v hV]
                have hT2_0 : ¬ ((v = u_lo k ∨ v = wL kn (z_dep kn) ∨ v = wL k (z_dep k)) ∧
                    ((u_lo k) 2 < v 2 ∨ (wL kn (z_dep kn)) 2 < v 2 ∨ (wL k (z_dep k)) 2 < v 2) ∧
                    (v 2 < (u_lo k) 2 ∨ v 2 < (wL kn (z_dep kn)) 2 ∨ v 2 < (wL k (z_dep k)) 2)) := by
                  rintro ⟨hmem, hlt, _⟩
                  rcases hmem with rfl | h | h
                  · rcases hlt with h | h | h <;>
                      linarith [(hu_sep k hkQ).1, (hZ_act k hkQ).1.1, (hZ_act kn hknQ).1.1,
                        hwL_z_of_ne k (z_dep k) hkQ, hwL_z_of_ne kn (z_dep kn) hknQ]
                  · exact hv_ne_wDep kn hknQ h
                  · exact hv_ne_wDep k hkQ h
                rw [if_neg hT2_0, add_zero]
                have hIffT1 :
                    ((v = u_lo k ∨ v = u_lo kn ∨ v = wL kn (z_dep kn)) ∧
                     ((u_lo k) 2 < v 2 ∨ (u_lo kn) 2 < v 2 ∨ (wL kn (z_dep kn)) 2 < v 2) ∧
                     (v 2 < (u_lo k) 2 ∨ v 2 < (u_lo kn) 2 ∨ v 2 < (wL kn (z_dep kn)) 2)) ↔
                    ((v = u_lo k ∨ v = u_lo kn ∨ v = u_hi k) ∧
                     ((u_lo k) 2 < v 2 ∨ (u_lo kn) 2 < v 2 ∨ (u_hi k) 2 < v 2) ∧
                     (v 2 < (u_lo k) 2 ∨ v 2 < (u_lo kn) 2 ∨ v 2 < (u_hi k) 2)) := by
                  have hwz_kn := hwL_z_of_ne kn (z_dep kn) hknQ
                  obtain ⟨hzd_kn1, hzd_kn2⟩ := (hZ_act kn hknQ).1
                  have hhi_k := (hu_sep k hkQ).2.1
                  have hlo_k := (hu_sep k hkQ).1
                  have hlo_kn := (hu_sep kn hknQ).1
                  have hvNeW : v ≠ wL kn (z_dep kn) := hv_ne_wDep kn hknQ
                  have hvNeHi : v ≠ u_hi k := fun h => hv_not1 (h ▸ (hu_sides k hkQ).1)
                  constructor
                  · rintro ⟨hmem, hlt, _⟩
                    have hm' : v = u_lo k ∨ v = u_lo kn := by
                      rcases hmem with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd h hvNeW
                    have hv_le : v 2 ≤ Q 2 - 4 * δ := by rcases hm' with rfl | rfl <;> linarith
                    have hlt' : (u_lo k) 2 < v 2 ∨ (u_lo kn) 2 < v 2 := by
                      rcases hlt with h | h | h; exact Or.inl h; exact Or.inr h; exfalso; linarith
                    exact ⟨hm'.elim Or.inl (Or.inr ∘ Or.inl),
                      hlt'.elim Or.inl (Or.inr ∘ Or.inl), Or.inr (Or.inr (by linarith))⟩
                  · rintro ⟨hmem, hlt, _⟩
                    have hm' : v = u_lo k ∨ v = u_lo kn := by
                      rcases hmem with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd h hvNeHi
                    have hv_le : v 2 ≤ Q 2 - 4 * δ := by rcases hm' with rfl | rfl <;> linarith
                    have hlt' : (u_lo k) 2 < v 2 ∨ (u_lo kn) 2 < v 2 := by
                      rcases hlt with h | h | h; exact Or.inl h; exact Or.inr h; exfalso; linarith
                    exact ⟨hm'.elim Or.inl (Or.inr ∘ Or.inl),
                      hlt'.elim Or.inl (Or.inr ∘ Or.inl), Or.inr (Or.inr (by linarith))⟩
                by_cases hC : (v = u_lo k ∨ v = u_lo kn ∨ v = u_hi k) ∧
                    ((u_lo k) 2 < v 2 ∨ (u_lo kn) 2 < v 2 ∨ (u_hi k) 2 < v 2) ∧
                    (v 2 < (u_lo k) 2 ∨ v 2 < (u_lo kn) 2 ∨ v 2 < (u_hi k) 2)
                · rw [if_pos (hIffT1.mpr hC), if_pos hC]
                · rw [if_neg (fun h => hC (hIffT1.mp h)), if_neg hC]
        · rw [@decide_eq_false _ (Classical.propDecidable _) hv2, if_neg Bool.false_ne_true]
          have hv1 : v ∈ S₁_open := hSide.resolve_right hv2
          apply hMidZeroOfNoVert
          intro t ht hvt
          rcases List.mem_append.mp ht with htNS2 | htSl
          · obtain ⟨htNS, hdec⟩ := List.mem_filter.mp htNS2
            have hb1 : bary3 t ∈ S₁_open := (hNonSliceSideIff v hvK hvNotPl t htNS hvt).mp hv1
            rw [@decide_eq_true _ (Classical.propDecidable _) hb1] at hdec
            exact Bool.false_ne_true hdec
          · rw [List.mem_flatMap] at htSl
            rcases htSl with ⟨k, _, htk⟩
            let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ hm_pos⟩
            dsimp only [lowerSliceTrisAt] at htk
            by_cases hkQ : W_γ[k.val]'k.isLt = Q
            · rw [@decide_eq_true _ (Classical.propDecidable _) hkQ, if_pos rfl] at htk
              have hknNe := hKnNeQ_of_kEqQ k hkQ
              simp only [List.mem_singleton] at htk; subst htk
              simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hvt
              rcases hvt with h | h | h
              · exact hv_ne_Q_of_WkQ k hkQ h
              · exact hv2 (h ▸ (hu_sides kn hknNe).2)
              · exact hv_ne_wDep kn hknNe h
            · rw [@decide_eq_false _ (Classical.propDecidable _) hkQ, if_neg Bool.false_ne_true] at htk
              by_cases hknQ : W_γ[kn.val]'kn.isLt = Q
              · rw [@decide_eq_true _ (Classical.propDecidable _) hknQ, if_pos rfl] at htk
                simp only [List.mem_singleton] at htk; subst htk
                simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hvt
                rcases hvt with h | h | h
                · exact hv_ne_Q_of_WkQ kn hknQ h
                · exact hv2 (h ▸ (hu_sides k hkQ).2)
                · exact hv_ne_wDep k hkQ h
              · rw [@decide_eq_false _ (Classical.propDecidable _) hknQ, if_neg Bool.false_ne_true] at htk
                by_cases hloEq : u_lo k = u_lo kn
                · rw [@decide_eq_true _ (Classical.propDecidable _) hloEq, if_pos rfl] at htk
                  simp only [List.mem_singleton] at htk; subst htk
                  simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hvt
                  rcases hvt with h | h | h
                  · exact hv2 (h ▸ (hu_sides k hkQ).2)
                  · exact hv_ne_wDep k hkQ h
                  · exact hv_ne_wDep kn hknQ h
                · rw [@decide_eq_false _ (Classical.propDecidable _) hloEq, if_neg Bool.false_ne_true] at htk
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at htk
                  rcases htk with rfl | rfl <;>
                  (simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hvt;
                   rcases hvt with h | h | h)
                  · exact hv2 (h ▸ (hu_sides k hkQ).2)
                  · exact hv2 (h ▸ (hu_sides kn hknQ).2)
                  · exact hv_ne_wDep kn hknQ h
                  · exact hv2 (h ▸ (hu_sides k hkQ).2)
                  · exact hv_ne_wDep kn hknQ h
                  · exact hv_ne_wDep k hkQ h

    have hConj2 : W_γ[0]? = some Q →
        surfMidTriCount U₁_trim eVertical Q + surfMidTriCount U₂_trim eVertical Q + 2 ≤
          surfMidTriCount K eVertical Q := by
      intro h0Q
      have hGeQ_wElev : ∀ j : Fin W_γ.length, Q 2 ≤ (wL j (z_elev j)) 2 := by
        intro j
        by_cases hjQ : W_γ[j.val]'j.isLt = Q
        · rw [hwL_Q j _ hjQ]
        · linarith [hwL_z_of_ne j (z_elev j) hjQ, (hZ_act j hjQ).2.1]
      have hLeQ_wDep : ∀ j : Fin W_γ.length, (wL j (z_dep j)) 2 ≤ Q 2 := by
        intro j
        by_cases hjQ : W_γ[j.val]'j.isLt = Q
        · rw [hwL_Q j _ hjQ]
        · linarith [hwL_z_of_ne j (z_dep j) hjQ, (hZ_act j hjQ).1.2]
      have hUpperQ0 : ∀ k : Fin W_γ.length,
          surfMidTriCount (upperSliceTrisAt Q W_γ u_lo u_hi z_elev k) eVertical Q = 0 := by
        intro k
        unfold surfMidTriCount
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro t ht
        have hAllGe : ∀ u ∈ surfTriVertList t, Q 2 ≤ u 2 := by
          intro u hu
          let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ hm_pos⟩
          dsimp only [upperSliceTrisAt] at ht
          by_cases hkQ : W_γ[k.val]'k.isLt = Q
          · rw [@decide_eq_true _ (Classical.propDecidable _) hkQ, if_pos rfl] at ht
            have hknNe := hKnNeQ_of_kEqQ k hkQ
            simp only [List.mem_singleton] at ht; subst ht
            simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl
            · exact le_rfl
            · exact hGeQ_wElev kn
            · exact le_of_lt (hStrad_u kn hknNe).2.2.2.1
          · rw [@decide_eq_false _ (Classical.propDecidable _) hkQ, if_neg Bool.false_ne_true] at ht
            by_cases hknQ : W_γ[kn.val]'kn.isLt = Q
            · rw [@decide_eq_true _ (Classical.propDecidable _) hknQ, if_pos rfl] at ht
              simp only [List.mem_singleton] at ht; subst ht
              simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl | rfl
              · exact le_rfl
              · exact hGeQ_wElev k
              · exact le_of_lt (hStrad_u k hkQ).2.2.2.1
            · rw [@decide_eq_false _ (Classical.propDecidable _) hknQ, if_neg Bool.false_ne_true] at ht
              by_cases hloEq : u_lo k = u_lo kn
              · rw [@decide_eq_true _ (Classical.propDecidable _) hloEq, if_pos rfl] at ht
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
                rcases ht with rfl | rfl <;>
                (simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hu;
                 rcases hu with rfl | rfl | rfl)
                · exact hGeQ_wElev k
                · exact le_of_lt (hStrad_u k hkQ).2.2.2.1
                · exact le_of_lt (hStrad_u kn hknQ).2.2.2.1
                · exact hGeQ_wElev k
                · exact le_of_lt (hStrad_u kn hknQ).2.2.2.1
                · exact hGeQ_wElev kn
              · rw [@decide_eq_false _ (Classical.propDecidable _) hloEq, if_neg Bool.false_ne_true] at ht
                simp only [List.mem_singleton] at ht; subst ht
                simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hu
                rcases hu with rfl | rfl | rfl
                · exact hGeQ_wElev k
                · exact hGeQ_wElev kn
                · exact le_of_lt (hStrad_u k hkQ).2.2.2.1
        have hNot : ¬ (Q ∈ surfTriVertList t ∧
            (∃ u ∈ surfTriVertList t, inner ℝ eVertical u < inner ℝ eVertical Q) ∧
            (∃ w ∈ surfTriVertList t, inner ℝ eVertical Q < inner ℝ eVertical w)) := by
          rintro ⟨_, ⟨u, hu, hlt⟩, _⟩
          rw [hEz_inner, hEz_inner] at hlt
          linarith [hAllGe u hu]
        rw [@decide_eq_false _ (Classical.propDecidable _) hNot]
        exact Bool.false_ne_true

      have hLowerQ0 : ∀ k : Fin W_γ.length,
          surfMidTriCount (lowerSliceTrisAt Q W_γ u_lo u_hi z_dep k) eVertical Q = 0 := by
        intro k
        unfold surfMidTriCount
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro t ht
        have hAllLe : ∀ w ∈ surfTriVertList t, w 2 ≤ Q 2 := by
          intro w hw
          let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ hm_pos⟩
          dsimp only [lowerSliceTrisAt] at ht
          by_cases hkQ : W_γ[k.val]'k.isLt = Q
          · rw [@decide_eq_true _ (Classical.propDecidable _) hkQ, if_pos rfl] at ht
            have hknNe := hKnNeQ_of_kEqQ k hkQ
            simp only [List.mem_singleton] at ht; subst ht
            simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl | rfl
            · exact le_rfl
            · exact le_of_lt (hStrad_u kn hknNe).2.2.1
            · exact hLeQ_wDep kn
          · rw [@decide_eq_false _ (Classical.propDecidable _) hkQ, if_neg Bool.false_ne_true] at ht
            by_cases hknQ : W_γ[kn.val]'kn.isLt = Q
            · rw [@decide_eq_true _ (Classical.propDecidable _) hknQ, if_pos rfl] at ht
              simp only [List.mem_singleton] at ht; subst ht
              simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl | rfl
              · exact le_rfl
              · exact le_of_lt (hStrad_u k hkQ).2.2.1
              · exact hLeQ_wDep k
            · rw [@decide_eq_false _ (Classical.propDecidable _) hknQ, if_neg Bool.false_ne_true] at ht
              by_cases hloEq : u_lo k = u_lo kn
              · rw [@decide_eq_true _ (Classical.propDecidable _) hloEq, if_pos rfl] at ht
                simp only [List.mem_singleton] at ht; subst ht
                simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl | rfl
                · exact le_of_lt (hStrad_u k hkQ).2.2.1
                · exact hLeQ_wDep k
                · exact hLeQ_wDep kn
              · rw [@decide_eq_false _ (Classical.propDecidable _) hloEq, if_neg Bool.false_ne_true] at ht
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
                rcases ht with rfl | rfl <;>
                (simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hw;
                 rcases hw with rfl | rfl | rfl)
                · exact le_of_lt (hStrad_u k hkQ).2.2.1
                · exact le_of_lt (hStrad_u kn hknQ).2.2.1
                · exact hLeQ_wDep kn
                · exact le_of_lt (hStrad_u k hkQ).2.2.1
                · exact hLeQ_wDep kn
                · exact hLeQ_wDep k
        have hNot : ¬ (Q ∈ surfTriVertList t ∧
            (∃ u ∈ surfTriVertList t, inner ℝ eVertical u < inner ℝ eVertical Q) ∧
            (∃ w ∈ surfTriVertList t, inner ℝ eVertical Q < inner ℝ eVertical w)) := by
          rintro ⟨_, _, ⟨w, hw, hgt⟩⟩
          rw [hEz_inner, hEz_inner] at hgt
          linarith [hAllLe w hw]
        rw [@decide_eq_false _ (Classical.propDecidable _) hNot]
        exact Bool.false_ne_true

      let k₀ : Fin W_γ.length := ⟨0, hm_pos⟩
      let k_last : Fin W_γ.length := ⟨W_γ.length - 1, by omega⟩
      have hk0_ne_last : k₀ ≠ k_last := fun h => by
        have := congrArg Fin.val h; dsimp only [k₀, k_last] at this; omega
      have hW0_eq : W_γ[0]'hm_pos = Q := (hW_eq_Q_iff k₀).mpr ⟨h0Q, rfl⟩
      have hMid_k0 : surfMidTriCount [τ k₀] eVertical Q = 1 := by
        have hQ_hull : Q ∈ surfTriHull (τ k₀) := hW0_eq ▸ hτ_seg_sub k₀ (left_mem_segment ℝ _ _)
        have hQ_in : Q ∈ surfTriVertList (τ k₀) :=
          (hVertMemIff _ _).mpr (hQ_in_verts_of_hull (τ k₀) (hτ_spec k₀).1 hQ_hull)
        obtain ⟨u, hu, hult⟩ := (hτ_spec k₀).2.2.2.1
        obtain ⟨w, hw, hwgt⟩ := (hτ_spec k₀).2.2.2.2.1
        unfold surfMidTriCount
        rw [List.filter_cons, List.filter_nil,
            @decide_eq_true _ (Classical.propDecidable _) ⟨hQ_in,
              ⟨u, hu, by rwa [hEz_inner, hEz_inner]⟩, ⟨w, hw, by rwa [hEz_inner, hEz_inner]⟩⟩,
            if_pos rfl]
        rfl
      have hMid_klast : surfMidTriCount [τ k_last] eVertical Q = 1 := by
        have hlast_next : (k_last.val + 1) % W_γ.length = 0 := by
          dsimp only [k_last]; rw [show W_γ.length - 1 + 1 = W_γ.length by omega, Nat.mod_self]
        have hQ_hull : Q ∈ surfTriHull (τ k_last) := by
          have hmem := hτ_seg_sub k_last (right_mem_segment ℝ _ _)
          have hEqW : W_γ[(k_last.val + 1) % W_γ.length]'(Nat.mod_lt _ hm_pos) = Q := by
            rw [hGetCongr W_γ _ _ hlast_next]; exact hW0_eq
          rwa [hEqW] at hmem
        have hQ_in : Q ∈ surfTriVertList (τ k_last) :=
          (hVertMemIff _ _).mpr (hQ_in_verts_of_hull (τ k_last) (hτ_spec k_last).1 hQ_hull)
        obtain ⟨u, hu, hult⟩ := (hτ_spec k_last).2.2.2.1
        obtain ⟨w, hw, hwgt⟩ := (hτ_spec k_last).2.2.2.2.1
        unfold surfMidTriCount
        rw [List.filter_cons, List.filter_nil,
            @decide_eq_true _ (Classical.propDecidable _) ⟨hQ_in,
              ⟨u, hu, by rwa [hEz_inner, hEz_inner]⟩, ⟨w, hw, by rwa [hEz_inner, hEz_inner]⟩⟩,
            if_pos rfl]
        rfl
      have hTauGe2 : 2 ≤ surfMidTriCount (List.ofFn τ) eVertical Q := by
        rw [hOfFnSum]
        have hpair : ∑ k ∈ ({k₀, k_last} : Finset (Fin W_γ.length)), surfMidTriCount [τ k] eVertical Q =
            surfMidTriCount [τ k₀] eVertical Q + surfMidTriCount [τ k_last] eVertical Q :=
          Finset.sum_pair hk0_ne_last
        have hsub : ∑ k ∈ ({k₀, k_last} : Finset (Fin W_γ.length)), surfMidTriCount [τ k] eVertical Q ≤
            ∑ k : Fin W_γ.length, surfMidTriCount [τ k] eVertical Q :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        omega
      dsimp only [U₁_trim, U₂_trim, collarU1Trim, collarU2Trim]
      rw [hMidPerm hK_perm Q, hMidAppend, hMidAppend, hMidAppend, hMidAppend,
          hFlatMapSum, hFlatMapSum]
      have hSum1 : (∑ k : Fin W_γ.length, surfMidTriCount (upperSliceTrisAt Q W_γ u_lo u_hi z_elev k) eVertical Q) = 0 :=
        Finset.sum_eq_zero (fun k _ => hUpperQ0 k)
      have hSum2 : (∑ k : Fin W_γ.length, surfMidTriCount (lowerSliceTrisAt Q W_γ u_lo u_hi z_dep k) eVertical Q) = 0 :=
        Finset.sum_eq_zero (fun k _ => hLowerQ0 k)
      rw [hSum1, hSum2]
      omega

    let pStradQ : (R3 × R3 × R3) → Bool := fun t =>
      @decide ((∃ u ∈ surfTriVertList t, inner ℝ eVertical u < Q 2) ∧
               (∃ w ∈ surfTriVertList t, Q 2 < inner ℝ eVertical w))
        (Classical.propDecidable _)

    have hConj3 : (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q) →
        Q ∉ plEdgeUnion W_γ ∧
        (U₁_trim.filter pStradQ).length + W_γ.length ≤ (K.filter pStradQ).length ∧
        (U₂_trim.filter pStradQ).length + W_γ.length ≤ (K.filter pStradQ).length := by
      intro hAllNeQ
      have hQ_not_pl : Q ∉ plEdgeUnion W_γ := by
        intro hmem
        simp only [plEdgeUnion, Set.mem_iUnion] at hmem
        rcases hmem with ⟨k, hQk⟩
        let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ hm_pos⟩
        have hQ_in : Q ∈ surfTriVerts (τ k) :=
          hQ_in_verts_of_hull (τ k) (hτ_spec k).1 (hτ_seg_sub k hQk)
        obtain ⟨_, _, hB3, hB4⟩ := hTauVertsClass k
        by_cases hloEq : u_lo k = u_lo kn
        · rw [(hB3 (hAllNeQ k) (hAllNeQ kn) hloEq).2] at hQ_in
          rcases hQ_in with h | h | h
          · exact (hu_sep k (hAllNeQ k)).2.2.1 h.symm
          · exact (hu_sep k (hAllNeQ k)).2.2.2 h.symm
          · exact (hu_sep kn (hAllNeQ kn)).2.2.2 h.symm
        · rw [(hB4 (hAllNeQ k) (hAllNeQ kn) hloEq).2] at hQ_in
          rcases hQ_in with h | h | h
          · exact (hu_sep k (hAllNeQ k)).2.2.1 h.symm
          · exact (hu_sep kn (hAllNeQ kn)).2.2.1 h.symm
          · exact (hu_sep k (hAllNeQ k)).2.2.2 h.symm

      have hK_strad : (K.filter pStradQ).length =
          ((nonSliceTris1 K W_γ S₁_open).filter pStradQ).length +
          ((nonSliceTris2 K W_γ S₁_open).filter pStradQ).length + W_γ.length := by
        rw [(hK_perm.filter pStradQ).length_eq, List.filter_append, List.filter_append,
            List.length_append, List.length_append]
        have hTauAll : (List.ofFn τ).filter pStradQ = List.ofFn τ := by
          rw [List.filter_eq_self]
          intro t ht
          rcases List.mem_ofFn.mp ht with ⟨k, rfl⟩
          obtain ⟨u, hu, hult⟩ := (hτ_spec k).2.2.2.1
          obtain ⟨w, hw, hwgt⟩ := (hτ_spec k).2.2.2.2.1
          dsimp only [pStradQ]
          exact @decide_eq_true _ (Classical.propDecidable _)
            ⟨⟨u, hu, by rwa [hEz_inner]⟩, ⟨w, hw, by rwa [hEz_inner]⟩⟩
        rw [hTauAll, List.length_ofFn]

      have hSlice1_strad0 :
          (((List.finRange W_γ.length).flatMap (upperSliceTrisAt Q W_γ u_lo u_hi z_elev)).filter pStradQ).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro t ht
        rw [List.mem_flatMap] at ht
        rcases ht with ⟨k, _, htk⟩
        let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ hm_pos⟩
        dsimp only [upperSliceTrisAt] at htk
        rw [@decide_eq_false _ (Classical.propDecidable _) (hAllNeQ k), if_neg Bool.false_ne_true,
            @decide_eq_false _ (Classical.propDecidable _) (hAllNeQ kn), if_neg Bool.false_ne_true] at htk
        have hAllGt : ∀ u ∈ surfTriVertList t, Q 2 < u 2 := by
          intro u hu
          by_cases hloEq : u_lo k = u_lo kn
          · rw [@decide_eq_true _ (Classical.propDecidable _) hloEq, if_pos rfl] at htk
            simp only [List.mem_cons, List.not_mem_nil, or_false] at htk
            rcases htk with rfl | rfl <;>
            (simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hu;
             rcases hu with rfl | rfl | rfl)
            · linarith [hwL_z_of_ne k (z_elev k) (hAllNeQ k), (hZ_act k (hAllNeQ k)).2.1]
            · exact (hStrad_u k (hAllNeQ k)).2.2.2.1
            · exact (hStrad_u kn (hAllNeQ kn)).2.2.2.1
            · linarith [hwL_z_of_ne k (z_elev k) (hAllNeQ k), (hZ_act k (hAllNeQ k)).2.1]
            · exact (hStrad_u kn (hAllNeQ kn)).2.2.2.1
            · linarith [hwL_z_of_ne kn (z_elev kn) (hAllNeQ kn), (hZ_act kn (hAllNeQ kn)).2.1]
          · rw [@decide_eq_false _ (Classical.propDecidable _) hloEq, if_neg Bool.false_ne_true] at htk
            simp only [List.mem_singleton] at htk; subst htk
            simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl
            · linarith [hwL_z_of_ne k (z_elev k) (hAllNeQ k), (hZ_act k (hAllNeQ k)).2.1]
            · linarith [hwL_z_of_ne kn (z_elev kn) (hAllNeQ kn), (hZ_act kn (hAllNeQ kn)).2.1]
            · exact (hStrad_u k (hAllNeQ k)).2.2.2.1
        have hNot : ¬ ((∃ u ∈ surfTriVertList t, inner ℝ eVertical u < Q 2) ∧
            (∃ w ∈ surfTriVertList t, Q 2 < inner ℝ eVertical w)) := by
          rintro ⟨⟨u, hu, hlt⟩, _⟩
          rw [hEz_inner] at hlt
          linarith [hAllGt u hu]
        dsimp only [pStradQ]
        rw [@decide_eq_false _ (Classical.propDecidable _) hNot]
        exact Bool.false_ne_true

      have hSlice2_strad0 :
          (((List.finRange W_γ.length).flatMap (lowerSliceTrisAt Q W_γ u_lo u_hi z_dep)).filter pStradQ).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro t ht
        rw [List.mem_flatMap] at ht
        rcases ht with ⟨k, _, htk⟩
        let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ hm_pos⟩
        dsimp only [lowerSliceTrisAt] at htk
        rw [@decide_eq_false _ (Classical.propDecidable _) (hAllNeQ k), if_neg Bool.false_ne_true,
            @decide_eq_false _ (Classical.propDecidable _) (hAllNeQ kn), if_neg Bool.false_ne_true] at htk
        have hAllLt : ∀ w ∈ surfTriVertList t, w 2 < Q 2 := by
          intro w hw
          by_cases hloEq : u_lo k = u_lo kn
          · rw [@decide_eq_true _ (Classical.propDecidable _) hloEq, if_pos rfl] at htk
            simp only [List.mem_singleton] at htk; subst htk
            simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl | rfl
            · exact (hStrad_u k (hAllNeQ k)).2.2.1
            · linarith [hwL_z_of_ne k (z_dep k) (hAllNeQ k), (hZ_act k (hAllNeQ k)).1.2]
            · linarith [hwL_z_of_ne kn (z_dep kn) (hAllNeQ kn), (hZ_act kn (hAllNeQ kn)).1.2]
          · rw [@decide_eq_false _ (Classical.propDecidable _) hloEq, if_neg Bool.false_ne_true] at htk
            simp only [List.mem_cons, List.not_mem_nil, or_false] at htk
            rcases htk with rfl | rfl <;>
            (simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hw;
             rcases hw with rfl | rfl | rfl)
            · exact (hStrad_u k (hAllNeQ k)).2.2.1
            · exact (hStrad_u kn (hAllNeQ kn)).2.2.1
            · linarith [hwL_z_of_ne kn (z_dep kn) (hAllNeQ kn), (hZ_act kn (hAllNeQ kn)).1.2]
            · exact (hStrad_u k (hAllNeQ k)).2.2.1
            · linarith [hwL_z_of_ne kn (z_dep kn) (hAllNeQ kn), (hZ_act kn (hAllNeQ kn)).1.2]
            · linarith [hwL_z_of_ne k (z_dep k) (hAllNeQ k), (hZ_act k (hAllNeQ k)).1.2]
        have hNot : ¬ ((∃ u ∈ surfTriVertList t, inner ℝ eVertical u < Q 2) ∧
            (∃ w ∈ surfTriVertList t, Q 2 < inner ℝ eVertical w)) := by
          rintro ⟨_, ⟨w, hw, hgt⟩⟩
          rw [hEz_inner] at hgt
          linarith [hAllLt w hw]
        dsimp only [pStradQ]
        rw [@decide_eq_false _ (Classical.propDecidable _) hNot]
        exact Bool.false_ne_true

      refine ⟨hQ_not_pl, ?_, ?_⟩
      · dsimp only [U₁_trim, collarU1Trim]
        rw [List.filter_append, List.length_append, hSlice1_strad0, add_zero, hK_strad]
        omega
      · dsimp only [U₂_trim, collarU2Trim]
        rw [List.filter_append, List.length_append, hSlice2_strad0, add_zero, hK_strad]
        omega

    exact ⟨hConj1, hConj2, hConj3⟩

  intro K Q W_γ S₁_open S₂_open u_lo u_hi ear_idx rk δ
    hConfK hGenK _hPosMult hSlice hStrad_u hEar hδ_pos hVertSep4
  intro z_dep z_elev wL ear_w D_elev D_dep U₁_trim U₂_trim

  have hDecCongr : ∀ (P₁ P₂ : Prop) (d₁ : Decidable P₁) (d₂ : Decidable P₂),
      (P₁ ↔ P₂) → @decide P₁ d₁ = @decide P₂ d₂ := by
    intro P₁ P₂ d₁ d₂ hiff
    by_cases h₁ : P₁
    · rw [@decide_eq_true P₁ d₁ h₁, @decide_eq_true P₂ d₂ (hiff.mp h₁)]
    · rw [@decide_eq_false P₁ d₁ h₁, @decide_eq_false P₂ d₂ (fun h₂ => h₁ (hiff.mpr h₂))]

  have hEz_inner : ∀ x : R3, inner ℝ eVertical x = x 2 := by
    intro x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [eVertical, BraidClosure.mkR3]

  have hMidSingle : ∀ (a b c v : R3),
      surfMidTriCount [(a, b, c)] eVertical v =
        if (v = a ∨ v = b ∨ v = c) ∧
           (a 2 < v 2 ∨ b 2 < v 2 ∨ c 2 < v 2) ∧
           (v 2 < a 2 ∨ v 2 < b 2 ∨ v 2 < c 2)
        then 1 else 0 := by
    intro a b c v
    unfold surfMidTriCount
    have hiff : (v ∈ surfTriVertList (a, b, c) ∧
        (∃ u ∈ surfTriVertList (a, b, c), inner ℝ eVertical u < inner ℝ eVertical v) ∧
        (∃ w ∈ surfTriVertList (a, b, c), inner ℝ eVertical v < inner ℝ eVertical w)) ↔
        ((v = a ∨ v = b ∨ v = c) ∧
         (a 2 < v 2 ∨ b 2 < v 2 ∨ c 2 < v 2) ∧
         (v 2 < a 2 ∨ v 2 < b 2 ∨ v 2 < c 2)) := by
      simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left, hEz_inner]
    rw [List.filter_cons, List.filter_nil]
    by_cases hP : (v = a ∨ v = b ∨ v = c) ∧
        (a 2 < v 2 ∨ b 2 < v 2 ∨ c 2 < v 2) ∧
        (v 2 < a 2 ∨ v 2 < b 2 ∨ v 2 < c 2)
    · rw [@decide_eq_true _ (Classical.propDecidable _) (hiff.mpr hP), if_pos rfl, if_pos hP]; rfl
    · rw [@decide_eq_false _ (Classical.propDecidable _) (fun h => hP (hiff.mp h)), if_neg Bool.false_ne_true, if_neg hP]; rfl

  have hMidAppend : ∀ (L₁ L₂ : List (R3 × R3 × R3)) (v : R3),
      surfMidTriCount (L₁ ++ L₂) eVertical v =
        surfMidTriCount L₁ eVertical v + surfMidTriCount L₂ eVertical v := by
    intro L₁ L₂ v
    simp only [surfMidTriCount, List.filter_append, List.length_append]

  have hMidPair : ∀ (t₁ t₂ : R3 × R3 × R3) (v : R3),
      surfMidTriCount [t₁, t₂] eVertical v =
        surfMidTriCount [t₁] eVertical v + surfMidTriCount [t₂] eVertical v := by
    intro t₁ t₂ v
    exact hMidAppend [t₁] [t₂] v

  have hMidZeroOfNoVert : ∀ (L : List (R3 × R3 × R3)) (v : R3),
      (∀ t ∈ L, v ∉ surfTriVertList t) → surfMidTriCount L eVertical v = 0 := by
    intro L v hNo
    unfold surfMidTriCount
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro t ht
    rw [@decide_eq_false _ (Classical.propDecidable _) (fun h => hNo t ht h.1)]
    exact Bool.false_ne_true

  have hMidZeroOfAllGe : ∀ (L : List (R3 × R3 × R3)) (v : R3),
      (∀ t ∈ L, ∀ u ∈ surfTriVertList t, v 2 ≤ u 2) → surfMidTriCount L eVertical v = 0 := by
    intro L v hGe
    unfold surfMidTriCount
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro t ht
    have hNot : ¬ (v ∈ surfTriVertList t ∧
        (∃ u ∈ surfTriVertList t, inner ℝ eVertical u < inner ℝ eVertical v) ∧
        (∃ w ∈ surfTriVertList t, inner ℝ eVertical v < inner ℝ eVertical w)) := by
      rintro ⟨_, ⟨u, hu, hlt⟩, _⟩
      rw [hEz_inner, hEz_inner] at hlt
      linarith [hGe t ht u hu]
    rw [@decide_eq_false _ (Classical.propDecidable _) hNot]
    exact Bool.false_ne_true

  have hMidZeroOfAllLe : ∀ (L : List (R3 × R3 × R3)) (v : R3),
      (∀ t ∈ L, ∀ w ∈ surfTriVertList t, w 2 ≤ v 2) → surfMidTriCount L eVertical v = 0 := by
    intro L v hLe
    unfold surfMidTriCount
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro t ht
    have hNot : ¬ (v ∈ surfTriVertList t ∧
        (∃ u ∈ surfTriVertList t, inner ℝ eVertical u < inner ℝ eVertical v) ∧
        (∃ w ∈ surfTriVertList t, inner ℝ eVertical v < inner ℝ eVertical w)) := by
      rintro ⟨_, _, ⟨w, hw, hgt⟩⟩
      rw [hEz_inner, hEz_inner] at hgt
      linarith [hLe t ht w hw]
    rw [@decide_eq_false _ (Classical.propDecidable _) hNot]
    exact Bool.false_ne_true

  have hSlice_keep := hSlice
  obtain ⟨hQ_sad, hQ_min, hm3, hSimpleP, _, _, hQ_cases, hW_verts,
    hW_edges, hNonSlice_inter, hDisjS, hCarDiff, _, _, _, _, hClosed1, hClosed2⟩ := hSlice
  rcases hEar with ⟨_, _, hConf2D, hRk0, hRkBij, hEarFan⟩

  let P : List (ℝ × ℝ) := W_γ.map projXY
  have hLenP : P.length = W_γ.length := List.length_map _
  have hm_pos : 0 < W_γ.length := by omega
  have hP_pos : 0 < P.length := by omega
  let kp : Fin W_γ.length → Fin P.length := fun i => ⟨i.val, hLenP.symm ▸ i.isLt⟩

  have hQ_vert : Q ∈ surfVertFinset K := (Finset.mem_filter.mp hQ_sad).1
  have hQ_mid4 : 4 ≤ surfMidTriCount K eVertical Q := (Finset.mem_filter.mp hQ_sad).2

  have hRk_le : ∀ i : Fin P.length, rk i ≤ W_γ.length - 1 := by
    intro i
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, hP_pos⟩ := Fin.ext hi0
      rw [hi_eq, hRk0 hP_pos]
      exact Nat.zero_le _
    · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi0
      have hmem := hRkBij.mapsTo hi_pos
      rw [hLenP] at hmem
      exact hmem.2

  have hRk_pos_of_pos : ∀ i : Fin P.length, 0 < i.val → 1 ≤ rk i := by
    intro i hi_pos
    exact (hRkBij.mapsTo hi_pos).1

  have hRk_inj : Function.Injective rk := by
    intro i j hij
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact Fin.ext (hi0.trans hj0.symm)
    · exfalso
      have hi_eq : i = ⟨0, hP_pos⟩ := Fin.ext hi0
      have h1 : 1 ≤ rk j := hRk_pos_of_pos j (Nat.pos_of_ne_zero hj0)
      rw [hi_eq, hRk0 hP_pos] at hij
      omega
    · exfalso
      have hj_eq : j = ⟨0, hP_pos⟩ := Fin.ext hj0
      have h1 : 1 ≤ rk i := hRk_pos_of_pos i (Nat.pos_of_ne_zero hi0)
      rw [hj_eq, hRk0 hP_pos] at hij
      omega
    · exact hRkBij.injOn (Nat.pos_of_ne_zero hi0) (Nat.pos_of_ne_zero hj0) hij

  have hW_eq_Q_iff : ∀ k : Fin W_γ.length,
      W_γ[k.val]'k.isLt = Q ↔ (W_γ[0]? = some Q ∧ k.val = 0) := by
    intro k
    constructor
    · intro hWk
      rcases hQ_cases with ⟨h0Q, hPosNe⟩ | hAllNe
      · refine ⟨h0Q, ?_⟩
        by_contra hk0
        exact hPosNe k (Nat.pos_of_ne_zero hk0) hWk
      · exact False.elim (hAllNe k hWk)
    · rintro ⟨h0Q, hk0⟩
      rw [List.getElem?_eq_getElem hm_pos, Option.some.injEq] at h0Q
      have hk_eq : k = ⟨0, hm_pos⟩ := Fin.ext hk0
      rw [hk_eq]
      exact h0Q

  have hZ_root_full : ∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt = Q →
      z_dep k = Q 2 ∧ z_elev k = Q 2 ∧ wL k (z_dep k) = Q ∧ wL k (z_elev k) = Q := by
    intro k hWk
    obtain ⟨h0Q, hk0⟩ := (hW_eq_Q_iff k).mp hWk
    have hzd : z_dep k = Q 2 := by
      dsimp only [z_dep, collarZDep]
      rw [@decide_eq_true _ (Classical.propDecidable _) h0Q, if_pos rfl, if_pos hk0]
    have hze : z_elev k = Q 2 := by
      dsimp only [z_elev, collarZElev]
      change 2 * Q 2 - z_dep k = Q 2
      linarith
    have hw_any : ∀ z : ℝ, wL k z = Q := by
      intro z
      dsimp only [wL, wLiftAtZ]
      rw [@decide_eq_true _ (Classical.propDecidable _) hWk, if_pos rfl]
    exact ⟨hzd, hze, hw_any _, hw_any _⟩

  have hwL_z_of_ne : ∀ (k : Fin W_γ.length) (z : ℝ),
      W_γ[k.val]'k.isLt ≠ Q → (wL k z) 2 = z := by
    intro k z hne
    obtain ⟨_, _, hlo_lt, hhi_gt, _, _⟩ := hStrad_u k hne
    have hd_ne : (u_hi k) 2 - (u_lo k) 2 ≠ 0 := by linarith
    dsimp only [wL, wLiftAtZ]
    rw [@decide_eq_false _ (Classical.propDecidable _) hne, if_neg Bool.false_ne_true]
    change (((u_hi k) 2 - z) / ((u_hi k) 2 - (u_lo k) 2)) * (u_lo k) 2 +
      ((z - (u_lo k) 2) / ((u_hi k) 2 - (u_lo k) 2)) * (u_hi k) 2 = z
    field_simp [hd_ne]
    ring

  have hZ_act_full : ∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q →
      z_dep k ∈ Set.Ioo (Q 2 - δ) (Q 2) ∧
      z_elev k ∈ Set.Ioo (Q 2) (Q 2 + δ) ∧
      (wL k (z_dep k)) 2 = z_dep k ∧
      (wL k (z_elev k)) 2 = z_elev k := by
    intro k hne
    have hm_rpos : (0 : ℝ) < (W_γ.length : ℝ) := Nat.cast_pos.mpr hm_pos
    have hzd_mem : z_dep k ∈ Set.Ioo (Q 2 - δ) (Q 2) := by
      by_cases h0Q : W_γ[0]? = some Q
      · have hk0 : k.val ≠ 0 := fun hk0 => hne ((hW_eq_Q_iff k).mpr ⟨h0Q, hk0⟩)
        have hrk1 : 1 ≤ rk (kp k) := hRk_pos_of_pos (kp k) (Nat.pos_of_ne_zero hk0)
        have hrk_hi : rk (kp k) ≤ W_γ.length - 1 := hRk_le (kp k)
        have hrk_lt : (rk (kp k) : ℝ) < (W_γ.length : ℝ) := by exact_mod_cast (show rk (kp k) < W_γ.length by omega)
        have hrk_pos : (0 : ℝ) < (rk (kp k) : ℝ) := by exact_mod_cast (show 0 < rk (kp k) by omega)
        have hfrac_pos : 0 < ((rk (kp k) : ℝ) / (W_γ.length : ℝ)) * δ :=
          mul_pos (div_pos hrk_pos hm_rpos) hδ_pos
        have hfrac_lt : ((rk (kp k) : ℝ) / (W_γ.length : ℝ)) * δ < δ := by
          have hd1 : (rk (kp k) : ℝ) / (W_γ.length : ℝ) < 1 := (div_lt_one hm_rpos).mpr hrk_lt
          nlinarith
        have hzd_eq : z_dep k = Q 2 - ((rk (kp k) : ℝ) / (W_γ.length : ℝ)) * δ := by
          dsimp only [z_dep, collarZDep]
          rw [@decide_eq_true _ (Classical.propDecidable _) h0Q, if_pos rfl, if_neg hk0]
        rw [hzd_eq]
        exact ⟨by linarith, by linarith⟩
      · have hrk_hi : rk (kp k) ≤ W_γ.length - 1 := hRk_le (kp k)
        have hnum_pos : (0 : ℝ) < ((rk (kp k) + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos _)
        have hnum_lt : ((rk (kp k) + 1 : ℕ) : ℝ) < 2 * (W_γ.length : ℝ) := by
          have hnat : rk (kp k) + 1 < 2 * W_γ.length := by omega
          exact_mod_cast hnat
        have h2m_pos : (0 : ℝ) < 2 * (W_γ.length : ℝ) := by linarith
        have hfrac_pos : 0 < (((rk (kp k) + 1 : ℕ) : ℝ) / (2 * (W_γ.length : ℝ))) * δ :=
          mul_pos (div_pos hnum_pos h2m_pos) hδ_pos
        have hfrac_lt : (((rk (kp k) + 1 : ℕ) : ℝ) / (2 * (W_γ.length : ℝ))) * δ < δ := by
          have hd1 : ((rk (kp k) + 1 : ℕ) : ℝ) / (2 * (W_γ.length : ℝ)) < 1 :=
            (div_lt_one h2m_pos).mpr hnum_lt
          nlinarith
        have hzd_eq : z_dep k = Q 2 - (((rk (kp k) + 1 : ℕ) : ℝ) / (2 * (W_γ.length : ℝ))) * δ := by
          dsimp only [z_dep, collarZDep]
          rw [@decide_eq_false _ (Classical.propDecidable _) h0Q, if_neg Bool.false_ne_true]
        rw [hzd_eq]
        exact ⟨by linarith, by linarith⟩
    have hze_eq : z_elev k = 2 * Q 2 - z_dep k := rfl
    have hze_mem : z_elev k ∈ Set.Ioo (Q 2) (Q 2 + δ) := ⟨by linarith [hzd_mem.2], by linarith [hzd_mem.1]⟩
    exact ⟨hzd_mem, hze_mem, hwL_z_of_ne k _ hne, hwL_z_of_ne k _ hne⟩

  have hOrder : ∀ i j : Fin W_γ.length,
      ((wL i (z_elev i)) 2 < (wL j (z_elev j)) 2 ↔ rk (kp i) < rk (kp j)) ∧
      ((wL j (z_dep j)) 2 < (wL i (z_dep i)) 2 ↔ rk (kp i) < rk (kp j)) := by
    have hm_rpos : (0 : ℝ) < (W_γ.length : ℝ) := Nat.cast_pos.mpr hm_pos
    by_cases h0Q : W_γ[0]? = some Q
    · have hFormula : ∀ k : Fin W_γ.length,
          (wL k (z_elev k)) 2 = Q 2 + ((rk (kp k) : ℝ) / (W_γ.length : ℝ)) * δ ∧
          (wL k (z_dep k)) 2 = Q 2 - ((rk (kp k) : ℝ) / (W_γ.length : ℝ)) * δ := by
        intro k
        by_cases hk0 : k.val = 0
        · have hWk : W_γ[k.val]'k.isLt = Q := (hW_eq_Q_iff k).mpr ⟨h0Q, hk0⟩
          obtain ⟨_, _, hwd, hwe⟩ := hZ_root_full k hWk
          have hkp0 : kp k = ⟨0, hP_pos⟩ := Fin.ext hk0
          rw [hwe, hwd, hkp0, hRk0 hP_pos]
          simp
        · have hWk : W_γ[k.val]'k.isLt ≠ Q := fun h => hk0 ((hW_eq_Q_iff k).mp h).2
          have hzd : z_dep k = Q 2 - ((rk (kp k) : ℝ) / (W_γ.length : ℝ)) * δ := by
            dsimp only [z_dep, collarZDep]
            rw [@decide_eq_true _ (Classical.propDecidable _) h0Q, if_pos rfl, if_neg hk0]
          have hze : z_elev k = Q 2 + ((rk (kp k) : ℝ) / (W_γ.length : ℝ)) * δ := by
            change 2 * Q 2 - z_dep k = _; rw [hzd]; ring
          rw [hwL_z_of_ne k _ hWk, hwL_z_of_ne k _ hWk, hze, hzd]
          exact ⟨rfl, rfl⟩
      intro i j
      rw [(hFormula i).1, (hFormula j).1, (hFormula i).2, (hFormula j).2]
      have hscale : 0 < δ / (W_γ.length : ℝ) := div_pos hδ_pos hm_rpos
      have hiff_real : (rk (kp i) : ℝ) < (rk (kp j) : ℝ) ↔ rk (kp i) < rk (kp j) := Nat.cast_lt
      constructor
      · rw [← hiff_real]
        constructor <;> intro h
        · have hmul : (rk (kp i) : ℝ) * (δ / (W_γ.length : ℝ)) <
              (rk (kp j) : ℝ) * (δ / (W_γ.length : ℝ)) := by
            linarith [show ((rk (kp i) : ℝ) / (W_γ.length : ℝ)) * δ =
                (rk (kp i) : ℝ) * (δ / (W_γ.length : ℝ)) by ring,
              show ((rk (kp j) : ℝ) / (W_γ.length : ℝ)) * δ =
                (rk (kp j) : ℝ) * (δ / (W_γ.length : ℝ)) by ring]
          exact lt_of_mul_lt_mul_right hmul (le_of_lt hscale)
        · have hmul : (rk (kp i) : ℝ) * (δ / (W_γ.length : ℝ)) <
              (rk (kp j) : ℝ) * (δ / (W_γ.length : ℝ)) := mul_lt_mul_of_pos_right h hscale
          linarith [show ((rk (kp i) : ℝ) / (W_γ.length : ℝ)) * δ =
              (rk (kp i) : ℝ) * (δ / (W_γ.length : ℝ)) by ring,
            show ((rk (kp j) : ℝ) / (W_γ.length : ℝ)) * δ =
              (rk (kp j) : ℝ) * (δ / (W_γ.length : ℝ)) by ring]
      · rw [← hiff_real]
        constructor <;> intro h
        · have hmul : (rk (kp i) : ℝ) * (δ / (W_γ.length : ℝ)) <
              (rk (kp j) : ℝ) * (δ / (W_γ.length : ℝ)) := by
            linarith [show ((rk (kp i) : ℝ) / (W_γ.length : ℝ)) * δ =
                (rk (kp i) : ℝ) * (δ / (W_γ.length : ℝ)) by ring,
              show ((rk (kp j) : ℝ) / (W_γ.length : ℝ)) * δ =
                (rk (kp j) : ℝ) * (δ / (W_γ.length : ℝ)) by ring]
          exact lt_of_mul_lt_mul_right hmul (le_of_lt hscale)
        · have hmul : (rk (kp i) : ℝ) * (δ / (W_γ.length : ℝ)) <
              (rk (kp j) : ℝ) * (δ / (W_γ.length : ℝ)) := mul_lt_mul_of_pos_right h hscale
          linarith [show ((rk (kp i) : ℝ) / (W_γ.length : ℝ)) * δ =
              (rk (kp i) : ℝ) * (δ / (W_γ.length : ℝ)) by ring,
            show ((rk (kp j) : ℝ) / (W_γ.length : ℝ)) * δ =
              (rk (kp j) : ℝ) * (δ / (W_γ.length : ℝ)) by ring]
    · have hFormula : ∀ k : Fin W_γ.length,
          (wL k (z_elev k)) 2 = Q 2 + (((rk (kp k) + 1 : ℕ) : ℝ) / (2 * (W_γ.length : ℝ))) * δ ∧
          (wL k (z_dep k)) 2 = Q 2 - (((rk (kp k) + 1 : ℕ) : ℝ) / (2 * (W_γ.length : ℝ))) * δ := by
        intro k
        have hWk : W_γ[k.val]'k.isLt ≠ Q := fun h => h0Q ((hW_eq_Q_iff k).mp h).1
        have hzd : z_dep k = Q 2 - (((rk (kp k) + 1 : ℕ) : ℝ) / (2 * (W_γ.length : ℝ))) * δ := by
          dsimp only [z_dep, collarZDep]
          rw [@decide_eq_false _ (Classical.propDecidable _) h0Q, if_neg Bool.false_ne_true]
        have hze : z_elev k = Q 2 + (((rk (kp k) + 1 : ℕ) : ℝ) / (2 * (W_γ.length : ℝ))) * δ := by
          change 2 * Q 2 - z_dep k = _; rw [hzd]; ring
        rw [hwL_z_of_ne k _ hWk, hwL_z_of_ne k _ hWk, hze, hzd]
        exact ⟨rfl, rfl⟩
      intro i j
      rw [(hFormula i).1, (hFormula j).1, (hFormula i).2, (hFormula j).2]
      have hscale : 0 < δ / (2 * (W_γ.length : ℝ)) := div_pos hδ_pos (by linarith)
      have hiff_real : ((rk (kp i) + 1 : ℕ) : ℝ) < ((rk (kp j) + 1 : ℕ) : ℝ) ↔ rk (kp i) < rk (kp j) := by
        rw [Nat.cast_lt]; omega
      constructor
      · rw [← hiff_real]
        constructor <;> intro h
        · have hmul : ((rk (kp i) + 1 : ℕ) : ℝ) * (δ / (2 * (W_γ.length : ℝ))) <
              ((rk (kp j) + 1 : ℕ) : ℝ) * (δ / (2 * (W_γ.length : ℝ))) := by
            linarith [show (((rk (kp i) + 1 : ℕ) : ℝ) / (2 * (W_γ.length : ℝ))) * δ =
                ((rk (kp i) + 1 : ℕ) : ℝ) * (δ / (2 * (W_γ.length : ℝ))) by ring,
              show (((rk (kp j) + 1 : ℕ) : ℝ) / (2 * (W_γ.length : ℝ))) * δ =
                ((rk (kp j) + 1 : ℕ) : ℝ) * (δ / (2 * (W_γ.length : ℝ))) by ring]
          exact lt_of_mul_lt_mul_right hmul (le_of_lt hscale)
        · have hmul := mul_lt_mul_of_pos_right h hscale
          linarith [show (((rk (kp i) + 1 : ℕ) : ℝ) / (2 * (W_γ.length : ℝ))) * δ =
              ((rk (kp i) + 1 : ℕ) : ℝ) * (δ / (2 * (W_γ.length : ℝ))) by ring,
            show (((rk (kp j) + 1 : ℕ) : ℝ) / (2 * (W_γ.length : ℝ))) * δ =
              ((rk (kp j) + 1 : ℕ) : ℝ) * (δ / (2 * (W_γ.length : ℝ))) by ring]
      · rw [← hiff_real]
        constructor <;> intro h
        · have hmul : ((rk (kp i) : ℝ) + 1) * (δ / (2 * (W_γ.length : ℝ))) <
              ((rk (kp j) : ℝ) + 1) * (δ / (2 * (W_γ.length : ℝ))) := by
            push_cast at h
            linarith [show (((rk (kp i) : ℝ) + 1) / (2 * (W_γ.length : ℝ))) * δ =
                ((rk (kp i) : ℝ) + 1) * (δ / (2 * (W_γ.length : ℝ))) by ring,
              show (((rk (kp j) : ℝ) + 1) / (2 * (W_γ.length : ℝ))) * δ =
                ((rk (kp j) : ℝ) + 1) * (δ / (2 * (W_γ.length : ℝ))) by ring]
          have hlt' := lt_of_mul_lt_mul_right hmul (le_of_lt hscale)
          push_cast; linarith
        · have hmul := mul_lt_mul_of_pos_right h hscale
          linarith [show (((rk (kp i) + 1 : ℕ) : ℝ) / (2 * (W_γ.length : ℝ))) * δ =
              ((rk (kp i) + 1 : ℕ) : ℝ) * (δ / (2 * (W_γ.length : ℝ))) by ring,
            show (((rk (kp j) + 1 : ℕ) : ℝ) / (2 * (W_γ.length : ℝ))) * δ =
              ((rk (kp j) + 1 : ℕ) : ℝ) * (δ / (2 * (W_γ.length : ℝ))) by ring]

  have hkp_inj : Function.Injective kp :=
    fun _ _ h => Fin.ext (congrArg (Fin.val : Fin P.length → ℕ) h)

  have hwElev_inj : Function.Injective (fun i : Fin W_γ.length => wL i (z_elev i)) := by
    intro i j hij
    have hz : (wL i (z_elev i)) 2 = (wL j (z_elev j)) 2 := congrArg (fun x : R3 => x 2) hij
    have h1 : ¬ rk (kp i) < rk (kp j) := fun h => ne_of_lt ((hOrder i j).1.mpr h) hz
    have h2 : ¬ rk (kp j) < rk (kp i) := fun h => ne_of_gt ((hOrder j i).1.mpr h) hz
    exact hkp_inj (hRk_inj (by omega : rk (kp i) = rk (kp j)))

  have hwDep_inj : Function.Injective (fun i : Fin W_γ.length => wL i (z_dep i)) := by
    intro i j hij
    have hz : (wL i (z_dep i)) 2 = (wL j (z_dep j)) 2 := congrArg (fun x : R3 => x 2) hij
    have h1 : ¬ rk (kp i) < rk (kp j) := fun h => ne_of_gt ((hOrder i j).2.mpr h) hz
    have h2 : ¬ rk (kp j) < rk (kp i) := fun h => ne_of_lt ((hOrder j i).2.mpr h) hz
    exact hkp_inj (hRk_inj (by omega : rk (kp i) = rk (kp j)))

  have hu_sep : ∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q →
      (u_lo k) 2 ≤ Q 2 - 4 * δ ∧ Q 2 + 4 * δ ≤ (u_hi k) 2 ∧ u_lo k ≠ Q ∧ u_hi k ≠ Q := by
    intro k hne
    obtain ⟨hlo_mem, hhi_mem, hlo_lt, hhi_gt, _, _⟩ := hStrad_u k hne
    have hlo_ne : u_lo k ≠ Q := fun h => by rw [h] at hlo_lt; exact lt_irrefl _ hlo_lt
    have hhi_ne : u_hi k ≠ Q := fun h => by rw [h] at hhi_gt; exact lt_irrefl _ hhi_gt
    have h1 := hVertSep4 (u_lo k) hlo_mem hlo_ne
    have h2 := hVertSep4 (u_hi k) hhi_mem hhi_ne
    rw [abs_of_neg (by linarith)] at h1
    rw [abs_of_pos (by linarith)] at h2
    exact ⟨by linarith, by linarith, hlo_ne, hhi_ne⟩

  have hClassLiftElev : ∀ j : Fin W_γ.length,
      wL j (z_elev j) = Q ∨
      (∃ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q ∧ wL j (z_elev j) = wL k (z_elev k)) := by
    intro j
    by_cases hj : W_γ[j.val]'j.isLt = Q
    · exact Or.inl (hZ_root_full j hj).2.2.2
    · exact Or.inr ⟨j, hj, rfl⟩

  have hClassLiftDep : ∀ j : Fin W_γ.length,
      wL j (z_dep j) = Q ∨
      (∃ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q ∧ wL j (z_dep j) = wL k (z_dep k)) := by
    intro j
    by_cases hj : W_γ[j.val]'j.isLt = Q
    · exact Or.inl (hZ_root_full j hj).2.2.1
    · exact Or.inr ⟨j, hj, rfl⟩

  have hKnNeQ_of_kEqQ : ∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt = Q →
      let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      W_γ[kn.val]'kn.isLt ≠ Q := by
    intro k hkQ kn
    obtain ⟨_, hk0⟩ := (hW_eq_Q_iff k).mp hkQ
    have hkn1 : kn.val = 1 := by
      dsimp only [kn]
      rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega)]
    intro hknQ
    have hkn0 := ((hW_eq_Q_iff kn).mp hknQ).2
    omega

  have hVerts_K1 : ∀ x ∈ (U₁_trim ++ D_elev).flatMap surfTriVertList,
      x = Q ∨ (x ∈ surfVertFinset K ∧ x ≠ Q) ∨
      ∃ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q ∧ x = wL k (z_elev k) := by
    intro x hx
    rw [List.mem_flatMap] at hx
    rcases hx with ⟨t, ht, hxt⟩
    rcases List.mem_append.mp ht with htU | htD
    · rcases List.mem_append.mp htU with htNS | htSl
      · have htK : t ∈ K := (List.mem_filter.mp (List.mem_filter.mp htNS).1).1
        have hxK : x ∈ surfVertFinset K := by
          simp only [surfVertFinset, List.mem_toFinset]
          exact List.mem_flatMap.mpr ⟨t, htK, hxt⟩
        by_cases hxQ : x = Q
        · exact Or.inl hxQ
        · exact Or.inr (Or.inl ⟨hxK, hxQ⟩)
      · rw [List.mem_flatMap] at htSl
        rcases htSl with ⟨k, _, htk⟩
        let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
        dsimp only [upperSliceTrisAt] at htk
        by_cases hkQ : W_γ[k.val]'k.isLt = Q
        · rw [@decide_eq_true _ (Classical.propDecidable _) hkQ, if_pos rfl] at htk
          have hknNe : W_γ[kn.val]'kn.isLt ≠ Q := hKnNeQ_of_kEqQ k hkQ
          simp only [List.mem_singleton] at htk; subst htk
          simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hxt
          rcases hxt with rfl | rfl | rfl
          · exact Or.inl rfl
          · rcases hClassLiftElev kn with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (Or.inr h2)
          · exact Or.inr (Or.inl ⟨(hStrad_u kn hknNe).2.1, (hu_sep kn hknNe).2.2.2⟩)
        · rw [@decide_eq_false _ (Classical.propDecidable _) hkQ, if_neg Bool.false_ne_true] at htk
          by_cases hknQ : W_γ[kn.val]'kn.isLt = Q
          · rw [@decide_eq_true _ (Classical.propDecidable _) hknQ, if_pos rfl] at htk
            simp only [List.mem_singleton] at htk; subst htk
            simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hxt
            rcases hxt with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨k, hkQ, rfl⟩)
            · exact Or.inr (Or.inl ⟨(hStrad_u k hkQ).2.1, (hu_sep k hkQ).2.2.2⟩)
          · rw [@decide_eq_false _ (Classical.propDecidable _) hknQ, if_neg Bool.false_ne_true] at htk
            by_cases hloEq : u_lo k = u_lo kn
            · rw [@decide_eq_true _ (Classical.propDecidable _) hloEq, if_pos rfl] at htk
              simp only [List.mem_cons, List.not_mem_nil, or_false] at htk
              rcases htk with rfl | rfl <;>
              (simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hxt;
               rcases hxt with rfl | rfl | rfl)
              · exact Or.inr (Or.inr ⟨k, hkQ, rfl⟩)
              · exact Or.inr (Or.inl ⟨(hStrad_u k hkQ).2.1, (hu_sep k hkQ).2.2.2⟩)
              · exact Or.inr (Or.inl ⟨(hStrad_u kn hknQ).2.1, (hu_sep kn hknQ).2.2.2⟩)
              · exact Or.inr (Or.inr ⟨k, hkQ, rfl⟩)
              · exact Or.inr (Or.inl ⟨(hStrad_u kn hknQ).2.1, (hu_sep kn hknQ).2.2.2⟩)
              · exact Or.inr (Or.inr ⟨kn, hknQ, rfl⟩)
            · rw [@decide_eq_false _ (Classical.propDecidable _) hloEq, if_neg Bool.false_ne_true] at htk
              simp only [List.mem_singleton] at htk; subst htk
              simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hxt
              rcases hxt with rfl | rfl | rfl
              · exact Or.inr (Or.inr ⟨k, hkQ, rfl⟩)
              · exact Or.inr (Or.inr ⟨kn, hknQ, rfl⟩)
              · exact Or.inr (Or.inl ⟨(hStrad_u k hkQ).2.1, (hu_sep k hkQ).2.2.2⟩)
    · rcases List.mem_map.mp htD with ⟨tw, _, rfl⟩
      simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hxt
      rcases hxt with rfl | rfl | rfl
      · rcases hClassLiftElev tw.1 with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2)
      · rcases hClassLiftElev tw.2.1 with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2)
      · rcases hClassLiftElev tw.2.2 with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2)

  have hVerts_K2 : ∀ x ∈ (U₂_trim ++ D_dep).flatMap surfTriVertList,
      x = Q ∨ (x ∈ surfVertFinset K ∧ x ≠ Q) ∨
      ∃ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q ∧ x = wL k (z_dep k) := by
    intro x hx
    rw [List.mem_flatMap] at hx
    rcases hx with ⟨t, ht, hxt⟩
    rcases List.mem_append.mp ht with htU | htD
    · rcases List.mem_append.mp htU with htNS | htSl
      · have htK : t ∈ K := (List.mem_filter.mp (List.mem_filter.mp htNS).1).1
        have hxK : x ∈ surfVertFinset K := by
          simp only [surfVertFinset, List.mem_toFinset]
          exact List.mem_flatMap.mpr ⟨t, htK, hxt⟩
        by_cases hxQ : x = Q
        · exact Or.inl hxQ
        · exact Or.inr (Or.inl ⟨hxK, hxQ⟩)
      · rw [List.mem_flatMap] at htSl
        rcases htSl with ⟨k, _, htk⟩
        let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
        dsimp only [lowerSliceTrisAt] at htk
        by_cases hkQ : W_γ[k.val]'k.isLt = Q
        · rw [@decide_eq_true _ (Classical.propDecidable _) hkQ, if_pos rfl] at htk
          have hknNe : W_γ[kn.val]'kn.isLt ≠ Q := hKnNeQ_of_kEqQ k hkQ
          simp only [List.mem_singleton] at htk; subst htk
          simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hxt
          rcases hxt with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨(hStrad_u kn hknNe).1, (hu_sep kn hknNe).2.2.1⟩)
          · rcases hClassLiftDep kn with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (Or.inr h2)
        · rw [@decide_eq_false _ (Classical.propDecidable _) hkQ, if_neg Bool.false_ne_true] at htk
          by_cases hknQ : W_γ[kn.val]'kn.isLt = Q
          · rw [@decide_eq_true _ (Classical.propDecidable _) hknQ, if_pos rfl] at htk
            simp only [List.mem_singleton] at htk; subst htk
            simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hxt
            rcases hxt with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨(hStrad_u k hkQ).1, (hu_sep k hkQ).2.2.1⟩)
            · exact Or.inr (Or.inr ⟨k, hkQ, rfl⟩)
          · rw [@decide_eq_false _ (Classical.propDecidable _) hknQ, if_neg Bool.false_ne_true] at htk
            by_cases hloEq : u_lo k = u_lo kn
            · rw [@decide_eq_true _ (Classical.propDecidable _) hloEq, if_pos rfl] at htk
              simp only [List.mem_singleton] at htk; subst htk
              simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hxt
              rcases hxt with rfl | rfl | rfl
              · exact Or.inr (Or.inl ⟨(hStrad_u k hkQ).1, (hu_sep k hkQ).2.2.1⟩)
              · exact Or.inr (Or.inr ⟨k, hkQ, rfl⟩)
              · exact Or.inr (Or.inr ⟨kn, hknQ, rfl⟩)
            · rw [@decide_eq_false _ (Classical.propDecidable _) hloEq, if_neg Bool.false_ne_true] at htk
              simp only [List.mem_cons, List.not_mem_nil, or_false] at htk
              rcases htk with rfl | rfl <;>
              (simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hxt;
               rcases hxt with rfl | rfl | rfl)
              · exact Or.inr (Or.inl ⟨(hStrad_u k hkQ).1, (hu_sep k hkQ).2.2.1⟩)
              · exact Or.inr (Or.inl ⟨(hStrad_u kn hknQ).1, (hu_sep kn hknQ).2.2.1⟩)
              · exact Or.inr (Or.inr ⟨kn, hknQ, rfl⟩)
              · exact Or.inr (Or.inl ⟨(hStrad_u k hkQ).1, (hu_sep k hkQ).2.2.1⟩)
              · exact Or.inr (Or.inr ⟨kn, hknQ, rfl⟩)
              · exact Or.inr (Or.inr ⟨k, hkQ, rfl⟩)
    · rcases List.mem_map.mp htD with ⟨tw, _, rfl⟩
      simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hxt
      rcases hxt with rfl | rfl | rfl
      · rcases hClassLiftDep tw.1 with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2)
      · rcases hClassLiftDep tw.2.1 with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2)
      · rcases hClassLiftDep tw.2.2 with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2)

  have hGen_K1 : IsGenericHeightDir (U₁_trim ++ D_elev) eVertical := by
    refine ⟨hGenK.1, ?_⟩
    intro u hu v hv huv
    have huz : u 2 = v 2 := by simpa only [hEz_inner] using huv
    rcases hVerts_K1 u hu with rfl | ⟨huK, huNe⟩ | ⟨k₁, hk₁, rfl⟩ <;>
    rcases hVerts_K1 v hv with rfl | ⟨hvK, hvNe⟩ | ⟨k₂, hk₂, rfl⟩
    · rfl
    · exfalso; have := hVertSep4 v hvK hvNe; rw [← huz, sub_self, abs_zero] at this; linarith
    · exfalso; obtain ⟨_, hze, _, hwz⟩ := hZ_act_full k₂ hk₂; linarith [hze.1]
    · exfalso; have := hVertSep4 u huK huNe; rw [huz, sub_self, abs_zero] at this; linarith
    · have huF : u ∈ K.flatMap surfTriVertList := by simpa only [surfVertFinset, List.mem_toFinset] using huK
      have hvF : v ∈ K.flatMap surfTriVertList := by simpa only [surfVertFinset, List.mem_toFinset] using hvK
      exact hGenK.2 u huF v hvF huv
    · exfalso
      have hsep := hVertSep4 u huK huNe
      obtain ⟨_, hze, _, hwz⟩ := hZ_act_full k₂ hk₂
      rw [huz, hwz, abs_of_pos (by linarith [hze.1])] at hsep
      linarith [hze.2]
    · exfalso; obtain ⟨_, hze, _, hwz⟩ := hZ_act_full k₁ hk₁; linarith [hze.1]
    · exfalso
      have hsep := hVertSep4 v hvK hvNe
      obtain ⟨_, hze, _, hwz⟩ := hZ_act_full k₁ hk₁
      rw [← huz, hwz, abs_of_pos (by linarith [hze.1])] at hsep
      linarith [hze.2]
    · have h1 : ¬ rk (kp k₁) < rk (kp k₂) := fun h => ne_of_lt ((hOrder k₁ k₂).1.mpr h) huz
      have h2 : ¬ rk (kp k₂) < rk (kp k₁) := fun h => ne_of_gt ((hOrder k₂ k₁).1.mpr h) huz
      have hk_eq : k₁ = k₂ := hkp_inj (hRk_inj (by omega : rk (kp k₁) = rk (kp k₂)))
      rw [hk_eq]

  have hGen_K2 : IsGenericHeightDir (U₂_trim ++ D_dep) eVertical := by
    refine ⟨hGenK.1, ?_⟩
    intro u hu v hv huv
    have huz : u 2 = v 2 := by simpa only [hEz_inner] using huv
    rcases hVerts_K2 u hu with rfl | ⟨huK, huNe⟩ | ⟨k₁, hk₁, rfl⟩ <;>
    rcases hVerts_K2 v hv with rfl | ⟨hvK, hvNe⟩ | ⟨k₂, hk₂, rfl⟩
    · rfl
    · exfalso; have := hVertSep4 v hvK hvNe; rw [← huz, sub_self, abs_zero] at this; linarith
    · exfalso; obtain ⟨hzd, _, hwz, _⟩ := hZ_act_full k₂ hk₂; linarith [hzd.2]
    · exfalso; have := hVertSep4 u huK huNe; rw [huz, sub_self, abs_zero] at this; linarith
    · have huF : u ∈ K.flatMap surfTriVertList := by simpa only [surfVertFinset, List.mem_toFinset] using huK
      have hvF : v ∈ K.flatMap surfTriVertList := by simpa only [surfVertFinset, List.mem_toFinset] using hvK
      exact hGenK.2 u huF v hvF huv
    · exfalso
      have hsep := hVertSep4 u huK huNe
      obtain ⟨hzd, _, hwz, _⟩ := hZ_act_full k₂ hk₂
      rw [huz, hwz, abs_of_neg (by linarith [hzd.2])] at hsep
      linarith [hzd.1]
    · exfalso; obtain ⟨hzd, _, hwz, _⟩ := hZ_act_full k₁ hk₁; linarith [hzd.2]
    · exfalso
      have hsep := hVertSep4 v hvK hvNe
      obtain ⟨hzd, _, hwz, _⟩ := hZ_act_full k₁ hk₁
      rw [← huz, hwz, abs_of_neg (by linarith [hzd.2])] at hsep
      linarith [hzd.1]
    · have h1 : ¬ rk (kp k₁) < rk (kp k₂) := fun h => ne_of_gt ((hOrder k₁ k₂).2.mpr h) huz
      have h2 : ¬ rk (kp k₂) < rk (kp k₁) := fun h => ne_of_lt ((hOrder k₂ k₁).2.mpr h) huz
      have hk_eq : k₁ = k₂ := hkp_inj (hRk_inj (by omega : rk (kp k₁) = rk (kp k₂)))
      rw [hk_eq]

  let sliceU1 := (List.finRange W_γ.length).flatMap (upperSliceTrisAt Q W_γ u_lo u_hi z_elev)
  let sliceU2 := (List.finRange W_γ.length).flatMap (lowerSliceTrisAt Q W_γ u_lo u_hi z_dep)

  have hTriInt2D_ne : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) → (triInt2D T).Nonempty := by
    intro ⟨p₀, p₁, p₂⟩ hdet
    let g : ℝ × ℝ := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • p₁ + (1 / 3 : ℝ) • p₂
    refine ⟨g, ?_, ?_⟩
    · have hp0 : p₀ ∈ triHull2D (p₀, p₁, p₂) := subset_convexHull ℝ _ (by simp)
      have hp1 : p₁ ∈ triHull2D (p₀, p₁, p₂) := subset_convexHull ℝ _ (by simp)
      have hp2 : p₂ ∈ triHull2D (p₀, p₁, p₂) := subset_convexHull ℝ _ (by simp)
      have hconv := convex_convexHull ℝ ({p₀, p₁, p₂} : Set (ℝ × ℝ))
      have h12 : (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ ∈ triHull2D (p₀, p₁, p₂) :=
        hconv hp1 hp2 (by norm_num) (by norm_num) (by norm_num)
      have hg_eq : g = (1 / 3 : ℝ) • p₀ + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) := by
        dsimp only [g]; ext <;> simp <;> ring
      rw [hg_eq]
      exact hconv hp0 h12 (by norm_num) (by norm_num) (by norm_num)
    · intro hedge
      unfold triEdges2D at hedge
      rcases hedge with (h01 | h12) | h20
      · rw [segment_eq_image₂] at h01
        rcases h01 with ⟨⟨α, β⟩, ⟨_, _, hab⟩, heq⟩
        dsimp only [g] at hab heq
        have hβ : β = 1 - α := by linarith
        have hx1 : p₂.1 = 3 * (α * p₀.1 + (1 - α) * p₁.1) - p₀.1 - p₁.1 := by
          have := congrArg Prod.fst heq; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hβ] at this
          linarith
        have hx2 : p₂.2 = 3 * (α * p₀.2 + (1 - α) * p₁.2) - p₀.2 - p₁.2 := by
          have := congrArg Prod.snd heq; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hβ] at this
          linarith
        have hdet0 : det2D (p₁ - p₀) (p₂ - p₀) = 0 := by
          dsimp only [det2D, Prod.fst_sub, Prod.snd_sub] at *; rw [hx1, hx2]; ring
        linarith
      · rw [segment_eq_image₂] at h12
        rcases h12 with ⟨⟨α, β⟩, ⟨_, _, hab⟩, heq⟩
        dsimp only [g] at hab heq
        have hβ : β = 1 - α := by linarith
        have hx1 : p₀.1 = 3 * (α * p₁.1 + (1 - α) * p₂.1) - p₁.1 - p₂.1 := by
          have := congrArg Prod.fst heq; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hβ] at this
          linarith
        have hx2 : p₀.2 = 3 * (α * p₁.2 + (1 - α) * p₂.2) - p₁.2 - p₂.2 := by
          have := congrArg Prod.snd heq; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hβ] at this
          linarith
        have hdet0 : det2D (p₁ - p₀) (p₂ - p₀) = 0 := by
          dsimp only [det2D, Prod.fst_sub, Prod.snd_sub] at *; rw [hx1, hx2]; ring
        linarith
      · rw [segment_eq_image₂] at h20
        rcases h20 with ⟨⟨α, β⟩, ⟨_, _, hab⟩, heq⟩
        dsimp only [g] at hab heq
        have hβ : β = 1 - α := by linarith
        have hx1 : p₁.1 = 3 * (α * p₂.1 + (1 - α) * p₀.1) - p₀.1 - p₂.1 := by
          have := congrArg Prod.fst heq; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hβ] at this
          linarith
        have hx2 : p₁.2 = 3 * (α * p₂.2 + (1 - α) * p₀.2) - p₀.2 - p₂.2 := by
          have := congrArg Prod.snd heq; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hβ] at this
          linarith
        have hdet0 : det2D (p₁ - p₀) (p₂ - p₀) = 0 := by
          dsimp only [det2D, Prod.fst_sub, Prod.snd_sub] at *; rw [hx1, hx2]; ring
        linarith

  have hPairDisjEar : List.Pairwise (fun t₁ t₂ =>
      Disjoint (triInt2D (eval2DTri P t₁)) (triInt2D (eval2DTri P t₂))) ear_idx := by
    have h := hConf2D.2.2.1
    rwa [List.pairwise_map] at h

  have hNodupOfDisj : ∀ {α : Type} (S : α → Set (ℝ × ℝ)) (L : List α),
      (∀ x ∈ L, (S x).Nonempty) → List.Pairwise (fun x y => Disjoint (S x) (S y)) L → L.Nodup := by
    intro α S L
    induction L with
    | nil => intros; exact List.nodup_nil
    | cons hd tl ih =>
      intro hNe hP
      rw [List.pairwise_cons] at hP
      rw [List.nodup_cons]
      refine ⟨fun hmem => ?_, ih (fun x hx => hNe x (List.mem_cons_of_mem _ hx)) hP.2⟩
      obtain ⟨p, hp⟩ := hNe hd List.mem_cons_self
      exact Set.disjoint_left.mp (hP.1 hd hmem) hp hp

  have hEarNodup : ear_idx.Nodup :=
    hNodupOfDisj (fun t => triInt2D (eval2DTri P t)) ear_idx
      (fun t ht => hTriInt2D_ne _ (hConf2D.2.1 _ (List.mem_map.mpr ⟨t, ht, rfl⟩)))
      hPairDisjEar

  have hTriIntCyc : ∀ a b c : ℝ × ℝ,
      triInt2D (b, c, a) = triInt2D (a, b, c) ∧ triInt2D (c, a, b) = triInt2D (a, b, c) := by
    intro a b c
    have hH1 : ({b, c, a} : Set (ℝ × ℝ)) = {a, b, c} := by ext; simp; tauto
    have hH2 : ({c, a, b} : Set (ℝ × ℝ)) = {a, b, c} := by ext; simp; tauto
    have hE1 : triEdges2D (b, c, a) = triEdges2D (a, b, c) := by
      ext; simp [triEdges2D]; tauto
    have hE2 : triEdges2D (c, a, b) = triEdges2D (a, b, c) := by
      ext; simp [triEdges2D]; tauto
    exact ⟨by simp [triInt2D, triHull2D, hH1, hE1], by simp [triInt2D, triHull2D, hH2, hE2]⟩

  have hDisjOfPairwise : ∀ {α : Type} {S : α → Set (ℝ × ℝ)} (L : List α),
      List.Pairwise (fun x y => Disjoint (S x) (S y)) L →
      ∀ x ∈ L, ∀ y ∈ L, x ≠ y → Disjoint (S x) (S y) := by
    intro α S L
    induction L with
    | nil => intro _ x hx; cases hx
    | cons hd tl ih =>
      intro hP x hx y hy hne
      rw [List.pairwise_cons] at hP
      rcases List.mem_cons.mp hx with rfl | hxtl <;>
      rcases List.mem_cons.mp hy with rfl | hytl
      · exact absurd rfl hne
      · exact hP.1 y hytl
      · exact (hP.1 x hxtl).symm
      · exact ih hP.2 x hxtl y hytl hne

  have hCycUniq : ∀ (a b c : Fin P.length) (t₁ t₂ : Fin P.length × Fin P.length × Fin P.length),
      t₁ ∈ ear_idx → t₂ ∈ ear_idx →
      (t₁ = (a, b, c) ∨ t₁ = (b, c, a) ∨ t₁ = (c, a, b)) →
      (t₂ = (a, b, c) ∨ t₂ = (b, c, a) ∨ t₂ = (c, a, b)) →
      t₁ = t₂ := by
    intro a b c t₁ t₂ ht₁ ht₂ hc₁ hc₂
    by_contra hne
    have hDisj : Disjoint (triInt2D (eval2DTri P t₁)) (triInt2D (eval2DTri P t₂)) :=
      hDisjOfPairwise ear_idx hPairDisjEar t₁ ht₁ t₂ ht₂ hne
    have hEq1 : triInt2D (eval2DTri P t₁) = triInt2D (eval2DTri P (a, b, c)) := by
      rcases hc₁ with rfl | rfl | rfl
      · rfl
      · exact (hTriIntCyc _ _ _).1
      · exact (hTriIntCyc _ _ _).2
    have hEq2 : triInt2D (eval2DTri P t₂) = triInt2D (eval2DTri P (a, b, c)) := by
      rcases hc₂ with rfl | rfl | rfl
      · rfl
      · exact (hTriIntCyc _ _ _).1
      · exact (hTriIntCyc _ _ _).2
    obtain ⟨p, hp⟩ := hTriInt2D_ne _ (hConf2D.2.1 _ (List.mem_map_of_mem ht₁))
    rw [hEq1, hEq2] at hDisj
    rw [hEq1] at hp
    exact Set.disjoint_left.mp hDisj hp hp

  have hFlatMapSum : ∀ (f : Fin W_γ.length → List (R3 × R3 × R3)) (v : R3),
      surfMidTriCount ((List.finRange W_γ.length).flatMap f) eVertical v =
        ∑ j : Fin W_γ.length, surfMidTriCount (f j) eVertical v := by
    intro f v
    unfold surfMidTriCount
    rw [List.filter_flatMap, List.length_flatMap]
    have hnod : (List.finRange W_γ.length).Nodup := List.nodup_finRange _
    have htoF : (List.finRange W_γ.length).toFinset = Finset.univ := by
      ext j; simp
    rw [← List.sum_toFinset _ hnod, htoF]

  have hLiftLe2 : ∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q →
      surfMidTriCount (sliceU1 ++ D_elev) eVertical (wL k (z_elev k)) ≤ 2 ∧
      surfMidTriCount (sliceU2 ++ D_dep) eVertical (wL k (z_dep k)) ≤ 2 := by
    intro k hkNe
    by_cases hk0 : k.val = 0
    · have hNoQ : ∀ j : Fin W_γ.length, W_γ[j.val]'j.isLt ≠ Q := by
        intro j hjQ
        obtain ⟨h0Q, _⟩ := (hW_eq_Q_iff j).mp hjQ
        exact hkNe ((hW_eq_Q_iff k).mpr ⟨h0Q, hk0⟩)
      have hkp0 : kp k = ⟨0, hP_pos⟩ := Fin.ext hk0
      have hrk_k0 : rk (kp k) = 0 := by rw [hkp0, hRk0 hP_pos]
      have hw_le_elev : ∀ j : Fin W_γ.length, (wL k (z_elev k)) 2 ≤ (wL j (z_elev j)) 2 := by
        intro j
        by_contra hlt; push_neg at hlt
        have hrk_lt := (hOrder j k).1.mp hlt
        omega
      have hw_ge_dep : ∀ j : Fin W_γ.length, (wL j (z_dep j)) 2 ≤ (wL k (z_dep k)) 2 := by
        intro j
        by_contra hlt; push_neg at hlt
        have hrk_lt := (hOrder j k).2.mp hlt
        omega
      have hze_k := (hZ_act_full k hkNe).2.1
      have hwz_elev_k := (hZ_act_full k hkNe).2.2.2
      have hzd_k := (hZ_act_full k hkNe).1
      have hwz_dep_k := (hZ_act_full k hkNe).2.2.1
      have hZero1 : surfMidTriCount (sliceU1 ++ D_elev) eVertical (wL k (z_elev k)) = 0 := by
        apply hMidZeroOfAllGe
        intro t ht u hu
        rcases List.mem_append.mp ht with htS | htD
        · rw [List.mem_flatMap] at htS
          rcases htS with ⟨j, _, htj⟩
          let jn : Fin W_γ.length := ⟨(j.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
          dsimp only [upperSliceTrisAt] at htj
          rw [@decide_eq_false _ (Classical.propDecidable _) (hNoQ j), if_neg Bool.false_ne_true,
              @decide_eq_false _ (Classical.propDecidable _) (hNoQ jn), if_neg Bool.false_ne_true] at htj
          by_cases hlo : u_lo j = u_lo jn
          · rw [@decide_eq_true _ (Classical.propDecidable _) hlo, if_pos rfl] at htj
            simp only [List.mem_cons, List.not_mem_nil, or_false] at htj
            rcases htj with rfl | rfl <;>
            (simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hu;
             rcases hu with rfl | rfl | rfl)
            · exact hw_le_elev j
            · linarith [(hu_sep j (hNoQ j)).2.1, hze_k.2]
            · linarith [(hu_sep jn (hNoQ jn)).2.1, hze_k.2]
            · exact hw_le_elev j
            · linarith [(hu_sep jn (hNoQ jn)).2.1, hze_k.2]
            · exact hw_le_elev jn
          · rw [@decide_eq_false _ (Classical.propDecidable _) hlo, if_neg Bool.false_ne_true] at htj
            simp only [List.mem_singleton] at htj; subst htj
            simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl
            · exact hw_le_elev j
            · exact hw_le_elev jn
            · linarith [(hu_sep j (hNoQ j)).2.1, hze_k.2]
        · rcases List.mem_map.mp htD with ⟨tw, _, rfl⟩
          simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl
          · exact hw_le_elev tw.1
          · exact hw_le_elev tw.2.1
          · exact hw_le_elev tw.2.2
      have hZero2 : surfMidTriCount (sliceU2 ++ D_dep) eVertical (wL k (z_dep k)) = 0 := by
        apply hMidZeroOfAllLe
        intro t ht u hu
        rcases List.mem_append.mp ht with htS | htD
        · rw [List.mem_flatMap] at htS
          rcases htS with ⟨j, _, htj⟩
          let jn : Fin W_γ.length := ⟨(j.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
          dsimp only [lowerSliceTrisAt] at htj
          rw [@decide_eq_false _ (Classical.propDecidable _) (hNoQ j), if_neg Bool.false_ne_true,
              @decide_eq_false _ (Classical.propDecidable _) (hNoQ jn), if_neg Bool.false_ne_true] at htj
          by_cases hlo : u_lo j = u_lo jn
          · rw [@decide_eq_true _ (Classical.propDecidable _) hlo, if_pos rfl] at htj
            simp only [List.mem_singleton] at htj; subst htj
            simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl
            · linarith [(hu_sep j (hNoQ j)).1, hzd_k.1]
            · exact hw_ge_dep j
            · exact hw_ge_dep jn
          · rw [@decide_eq_false _ (Classical.propDecidable _) hlo, if_neg Bool.false_ne_true] at htj
            simp only [List.mem_cons, List.not_mem_nil, or_false] at htj
            rcases htj with rfl | rfl <;>
            (simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hu;
             rcases hu with rfl | rfl | rfl)
            · linarith [(hu_sep j (hNoQ j)).1, hzd_k.1]
            · linarith [(hu_sep jn (hNoQ jn)).1, hzd_k.1]
            · exact hw_ge_dep jn
            · linarith [(hu_sep j (hNoQ j)).1, hzd_k.1]
            · exact hw_ge_dep jn
            · exact hw_ge_dep j
        · rcases List.mem_map.mp htD with ⟨tw, _, rfl⟩
          simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl
          · exact hw_ge_dep tw.1
          · exact hw_ge_dep tw.2.1
          · exact hw_ge_dep tw.2.2
      rw [hZero1, hZero2]
      exact ⟨by omega, by omega⟩
    · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
      let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ hm_pos⟩
      let kp_prev : Fin W_γ.length := ⟨k.val - 1, by omega⟩
      have hk_ne_prev : k ≠ kp_prev := fun h => by have := congrArg Fin.val h; dsimp [kp_prev] at this; omega
      have hk_ne_kn : k ≠ kn := by
        intro h; have hval := congrArg Fin.val h; dsimp [kn] at hval
        have hklt := k.isLt
        by_cases hlt : k.val + 1 < W_γ.length
        · rw [Nat.mod_eq_of_lt hlt] at hval; omega
        · have heq : k.val + 1 = W_γ.length := by omega
          rw [heq, Nat.mod_self] at hval; omega
      have hNextEqK : ∀ j : Fin W_γ.length, (j.val + 1) % W_γ.length = k.val ↔ j = kp_prev := by
        intro j
        constructor
        · intro hj
          apply Fin.ext; dsimp only [kp_prev]
          have hjlt := j.isLt; have hklt := k.isLt
          by_cases hlt : j.val + 1 < W_γ.length
          · rw [Nat.mod_eq_of_lt hlt] at hj; omega
          · have heq : j.val + 1 = W_γ.length := by omega
            rw [heq, Nat.mod_self] at hj; omega
        · rintro rfl
          dsimp only [kp_prev]
          have hklt := k.isLt
          rw [show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt hklt]

      obtain ⟨hzd_k, hze_k, hwz_dep_k, hwz_elev_k⟩ := hZ_act_full k hkNe
      have hw_elev_ne_Q : wL k (z_elev k) ≠ Q := fun h => by
        have := congrArg (fun x : R3 => x 2) h; linarith [hze_k.1]
      have hw_dep_ne_Q : wL k (z_dep k) ≠ Q := fun h => by
        have := congrArg (fun x : R3 => x 2) h; linarith [hzd_k.2]
      have hw_elev_ne_uhi : ∀ j : Fin W_γ.length, W_γ[j.val]'j.isLt ≠ Q → wL k (z_elev k) ≠ u_hi j := by
        intro j hj h; have := congrArg (fun x : R3 => x 2) h; linarith [hze_k.2, (hu_sep j hj).2.1]
      have hw_dep_ne_ulo : ∀ j : Fin W_γ.length, W_γ[j.val]'j.isLt ≠ Q → wL k (z_dep k) ≠ u_lo j := by
        intro j hj h; have := congrArg (fun x : R3 => x 2) h; linarith [hzd_k.1, (hu_sep j hj).1]

      have hSlice1_other : ∀ j : Fin W_γ.length, j ≠ k → j ≠ kp_prev →
          surfMidTriCount (upperSliceTrisAt Q W_γ u_lo u_hi z_elev j) eVertical (wL k (z_elev k)) = 0 := by
        intro j hjk hjprev
        let jn : Fin W_γ.length := ⟨(j.val + 1) % W_γ.length, Nat.mod_lt _ hm_pos⟩
        have hjnk : jn ≠ k := fun h => hjprev ((hNextEqK j).mp (congrArg Fin.val h))
        apply hMidZeroOfNoVert
        intro t ht
        dsimp only [upperSliceTrisAt] at ht
        by_cases hjQ : W_γ[j.val]'j.isLt = Q
        · rw [@decide_eq_true _ (Classical.propDecidable _) hjQ, if_pos rfl] at ht
          have hjnNe := hKnNeQ_of_kEqQ j hjQ
          simp only [List.mem_singleton] at ht; subst ht
          simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false]
          rintro (h | h | h)
          · exact hw_elev_ne_Q h
          · exact hjnk (hwElev_inj h.symm)
          · exact hw_elev_ne_uhi jn hjnNe h
        · rw [@decide_eq_false _ (Classical.propDecidable _) hjQ, if_neg Bool.false_ne_true] at ht
          by_cases hjnQ : W_γ[jn.val]'jn.isLt = Q
          · rw [@decide_eq_true _ (Classical.propDecidable _) hjnQ, if_pos rfl] at ht
            simp only [List.mem_singleton] at ht; subst ht
            simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false]
            rintro (h | h | h)
            · exact hw_elev_ne_Q h
            · exact hjk (hwElev_inj h.symm)
            · exact hw_elev_ne_uhi j hjQ h
          · rw [@decide_eq_false _ (Classical.propDecidable _) hjnQ, if_neg Bool.false_ne_true] at ht
            by_cases hlo : u_lo j = u_lo jn
            · rw [@decide_eq_true _ (Classical.propDecidable _) hlo, if_pos rfl] at ht
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
              rcases ht with rfl | rfl <;>
              (simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false];
               rintro (h | h | h))
              · exact hjk (hwElev_inj h.symm)
              · exact hw_elev_ne_uhi j hjQ h
              · exact hw_elev_ne_uhi jn hjnQ h
              · exact hjk (hwElev_inj h.symm)
              · exact hw_elev_ne_uhi jn hjnQ h
              · exact hjnk (hwElev_inj h.symm)
            · rw [@decide_eq_false _ (Classical.propDecidable _) hlo, if_neg Bool.false_ne_true] at ht
              simp only [List.mem_singleton] at ht; subst ht
              simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false]
              rintro (h | h | h)
              · exact hjk (hwElev_inj h.symm)
              · exact hjnk (hwElev_inj h.symm)
              · exact hw_elev_ne_uhi j hjQ h

      have hSlice1_at_k :
          surfMidTriCount (upperSliceTrisAt Q W_γ u_lo u_hi z_elev k) eVertical (wL k (z_elev k)) =
            if rk (kp kn) < rk (kp k) then 1 else 0 := by
        dsimp only [upperSliceTrisAt]
        rw [@decide_eq_false _ (Classical.propDecidable _) hkNe, if_neg Bool.false_ne_true]
        by_cases hknQ : W_γ[kn.val]'kn.isLt = Q
        · rw [@decide_eq_true _ (Classical.propDecidable _) hknQ, if_pos rfl, hMidSingle]
          have hkn0 : kn.val = 0 := ((hW_eq_Q_iff kn).mp hknQ).2
          have hrk_kn0 : rk (kp kn) = 0 := by rw [show kp kn = ⟨0, hP_pos⟩ from Fin.ext hkn0, hRk0 hP_pos]
          have hrk_pos : 1 ≤ rk (kp k) := hRk_pos_of_pos (kp k) hk_pos
          have hrk_lt : rk (kp kn) < rk (kp k) := by omega
          rw [if_pos hrk_lt, if_pos]
          exact ⟨Or.inr (Or.inl rfl), Or.inl (by linarith [hze_k.1]),
            Or.inr (Or.inr (by linarith [hze_k.2, (hu_sep k hkNe).2.1]))⟩
        · rw [@decide_eq_false _ (Classical.propDecidable _) hknQ, if_neg Bool.false_ne_true]
          have hhi_k := (hu_sep k hkNe).2.1
          have hhi_kn := (hu_sep kn hknQ).2.1
          by_cases hlo : u_lo k = u_lo kn
          · rw [@decide_eq_true _ (Classical.propDecidable _) hlo, if_pos rfl, hMidPair, hMidSingle, hMidSingle]
            have hT1_false : ¬ ((wL k (z_elev k) = wL k (z_elev k) ∨
                wL k (z_elev k) = u_hi k ∨ wL k (z_elev k) = u_hi kn) ∧
                ((wL k (z_elev k)) 2 < (wL k (z_elev k)) 2 ∨
                 (u_hi k) 2 < (wL k (z_elev k)) 2 ∨ (u_hi kn) 2 < (wL k (z_elev k)) 2) ∧
                ((wL k (z_elev k)) 2 < (wL k (z_elev k)) 2 ∨
                 (wL k (z_elev k)) 2 < (u_hi k) 2 ∨ (wL k (z_elev k)) 2 < (u_hi kn) 2)) := by
              rintro ⟨_, hlt, _⟩
              rcases hlt with h | h | h <;> linarith [hze_k.2]
            rw [if_neg hT1_false, zero_add]
            by_cases hrk : rk (kp kn) < rk (kp k)
            · have hw_lt : (wL kn (z_elev kn)) 2 < (wL k (z_elev k)) 2 := (hOrder kn k).1.mpr hrk
              rw [if_pos hrk, if_pos ⟨Or.inl rfl, Or.inr (Or.inr hw_lt), Or.inr (Or.inl (by linarith [hze_k.2]))⟩]
            · have hw_ge : ¬ (wL kn (z_elev kn)) 2 < (wL k (z_elev k)) 2 := fun h => hrk ((hOrder kn k).1.mp h)
              rw [if_neg hrk, if_neg]
              rintro ⟨_, hlt, _⟩
              rcases hlt with h | h | h
              · exact lt_irrefl _ h
              · linarith [hze_k.2]
              · exact hw_ge h
          · rw [@decide_eq_false _ (Classical.propDecidable _) hlo, if_neg Bool.false_ne_true, hMidSingle]
            by_cases hrk : rk (kp kn) < rk (kp k)
            · have hw_lt : (wL kn (z_elev kn)) 2 < (wL k (z_elev k)) 2 := (hOrder kn k).1.mpr hrk
              rw [if_pos hrk, if_pos ⟨Or.inl rfl, Or.inr (Or.inl hw_lt), Or.inr (Or.inr (by linarith [hze_k.2]))⟩]
            · have hw_ge : ¬ (wL kn (z_elev kn)) 2 < (wL k (z_elev k)) 2 := fun h => hrk ((hOrder kn k).1.mp h)
              rw [if_neg hrk, if_neg]
              rintro ⟨_, hlt, _⟩
              rcases hlt with h | h | h
              · exact lt_irrefl _ h
              · exact hw_ge h
              · linarith [hze_k.2]

      have hSlice1_at_prev :
          surfMidTriCount (upperSliceTrisAt Q W_γ u_lo u_hi z_elev kp_prev) eVertical (wL k (z_elev k)) =
            if rk (kp kp_prev) < rk (kp k) then 1 else 0 := by
        have hprev_next : (⟨(kp_prev.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt kp_prev.isLt)⟩ :
            Fin W_γ.length) = k := Fin.ext ((hNextEqK kp_prev).mpr rfl)
        have hkn_prev_neQ : W_γ[(kp_prev.val + 1) % W_γ.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kp_prev.isLt)) ≠ Q :=
          fun h => hkNe ((congrArg (fun j : Fin W_γ.length => W_γ[j.val]'j.isLt) hprev_next).symm.trans h)
        dsimp only [upperSliceTrisAt]
        by_cases hpQ : W_γ[kp_prev.val]'kp_prev.isLt = Q
        · rw [@decide_eq_true _ (Classical.propDecidable _) hpQ, if_pos rfl, hprev_next, hMidSingle]
          have hp0 : kp_prev.val = 0 := ((hW_eq_Q_iff kp_prev).mp hpQ).2
          have hrk_p0 : rk (kp kp_prev) = 0 := by rw [show kp kp_prev = ⟨0, hP_pos⟩ from Fin.ext hp0, hRk0 hP_pos]
          have hrk_pos : 1 ≤ rk (kp k) := hRk_pos_of_pos (kp k) hk_pos
          have hrk_lt : rk (kp kp_prev) < rk (kp k) := by omega
          rw [if_pos hrk_lt, if_pos]
          exact ⟨Or.inr (Or.inl rfl), Or.inl (by linarith [hze_k.1]),
            Or.inr (Or.inr (by linarith [hze_k.2, (hu_sep k hkNe).2.1]))⟩
        · rw [@decide_eq_false _ (Classical.propDecidable _) hpQ, if_neg Bool.false_ne_true,
              @decide_eq_false _ (Classical.propDecidable _) hkn_prev_neQ, if_neg Bool.false_ne_true, hprev_next]
          have hhi_k := (hu_sep k hkNe).2.1
          have hhi_p := (hu_sep kp_prev hpQ).2.1
          by_cases hlo : u_lo kp_prev = u_lo k
          · rw [@decide_eq_true _ (Classical.propDecidable _) hlo, if_pos rfl, hMidPair, hMidSingle, hMidSingle]
            have hT1_false : ¬ ((wL k (z_elev k) = wL kp_prev (z_elev kp_prev) ∨
                wL k (z_elev k) = u_hi kp_prev ∨ wL k (z_elev k) = u_hi k) ∧
                ((wL kp_prev (z_elev kp_prev)) 2 < (wL k (z_elev k)) 2 ∨
                 (u_hi kp_prev) 2 < (wL k (z_elev k)) 2 ∨ (u_hi k) 2 < (wL k (z_elev k)) 2) ∧
                ((wL k (z_elev k)) 2 < (wL kp_prev (z_elev kp_prev)) 2 ∨
                 (wL k (z_elev k)) 2 < (u_hi kp_prev) 2 ∨ (wL k (z_elev k)) 2 < (u_hi k) 2)) := by
              rintro ⟨hmem, _, _⟩
              rcases hmem with h | h | h
              · exact hk_ne_prev (hwElev_inj h)
              · exact hw_elev_ne_uhi kp_prev hpQ h
              · exact hw_elev_ne_uhi k hkNe h
            rw [if_neg hT1_false, zero_add]
            by_cases hrk : rk (kp kp_prev) < rk (kp k)
            · have hw_lt : (wL kp_prev (z_elev kp_prev)) 2 < (wL k (z_elev k)) 2 := (hOrder kp_prev k).1.mpr hrk
              rw [if_pos hrk, if_pos ⟨Or.inr (Or.inr rfl), Or.inl hw_lt, Or.inr (Or.inl (by linarith [hze_k.2]))⟩]
            · have hw_ge : ¬ (wL kp_prev (z_elev kp_prev)) 2 < (wL k (z_elev k)) 2 := fun h => hrk ((hOrder kp_prev k).1.mp h)
              rw [if_neg hrk, if_neg]
              rintro ⟨_, hlt, _⟩
              rcases hlt with h | h | h
              · exact hw_ge h
              · linarith [hze_k.2]
              · exact lt_irrefl _ h
          · rw [@decide_eq_false _ (Classical.propDecidable _) hlo, if_neg Bool.false_ne_true, hMidSingle]
            by_cases hrk : rk (kp kp_prev) < rk (kp k)
            · have hw_lt : (wL kp_prev (z_elev kp_prev)) 2 < (wL k (z_elev k)) 2 := (hOrder kp_prev k).1.mpr hrk
              rw [if_pos hrk, if_pos ⟨Or.inr (Or.inl rfl), Or.inl hw_lt, Or.inr (Or.inr (by linarith [hze_k.2]))⟩]
            · have hw_ge : ¬ (wL kp_prev (z_elev kp_prev)) 2 < (wL k (z_elev k)) 2 := fun h => hrk ((hOrder kp_prev k).1.mp h)
              rw [if_neg hrk, if_neg]
              rintro ⟨_, hlt, _⟩
              rcases hlt with h | h | h
              · exact hw_ge h
              · exact lt_irrefl _ h
              · linarith [hze_k.2]

      have hSlice1_sum :
          surfMidTriCount sliceU1 eVertical (wL k (z_elev k)) =
            (if rk (kp kn) < rk (kp k) then 1 else 0) +
            (if rk (kp kp_prev) < rk (kp k) then 1 else 0) := by
        rw [hFlatMapSum]
        rw [← Finset.sum_subset (Finset.subset_univ ({k, kp_prev} : Finset (Fin W_γ.length)))]
        · rw [Finset.sum_pair hk_ne_prev, hSlice1_at_k, hSlice1_at_prev]
        · intro j _ hjNot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjNot
          exact hSlice1_other j hjNot.1 hjNot.2

      have hSlice2_other : ∀ j : Fin W_γ.length, j ≠ k → j ≠ kp_prev →
          surfMidTriCount (lowerSliceTrisAt Q W_γ u_lo u_hi z_dep j) eVertical (wL k (z_dep k)) = 0 := by
        intro j hjk hjprev
        let jn : Fin W_γ.length := ⟨(j.val + 1) % W_γ.length, Nat.mod_lt _ hm_pos⟩
        have hjnk : jn ≠ k := fun h => hjprev ((hNextEqK j).mp (congrArg Fin.val h))
        apply hMidZeroOfNoVert
        intro t ht
        dsimp only [lowerSliceTrisAt] at ht
        by_cases hjQ : W_γ[j.val]'j.isLt = Q
        · rw [@decide_eq_true _ (Classical.propDecidable _) hjQ, if_pos rfl] at ht
          have hjnNe := hKnNeQ_of_kEqQ j hjQ
          simp only [List.mem_singleton] at ht; subst ht
          simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false]
          rintro (h | h | h)
          · exact hw_dep_ne_Q h
          · exact hw_dep_ne_ulo jn hjnNe h
          · exact hjnk (hwDep_inj h.symm)
        · rw [@decide_eq_false _ (Classical.propDecidable _) hjQ, if_neg Bool.false_ne_true] at ht
          by_cases hjnQ : W_γ[jn.val]'jn.isLt = Q
          · rw [@decide_eq_true _ (Classical.propDecidable _) hjnQ, if_pos rfl] at ht
            simp only [List.mem_singleton] at ht; subst ht
            simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false]
            rintro (h | h | h)
            · exact hw_dep_ne_Q h
            · exact hw_dep_ne_ulo j hjQ h
            · exact hjk (hwDep_inj h.symm)
          · rw [@decide_eq_false _ (Classical.propDecidable _) hjnQ, if_neg Bool.false_ne_true] at ht
            by_cases hlo : u_lo j = u_lo jn
            · rw [@decide_eq_true _ (Classical.propDecidable _) hlo, if_pos rfl] at ht
              simp only [List.mem_singleton] at ht; subst ht
              simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false]
              rintro (h | h | h)
              · exact hw_dep_ne_ulo j hjQ h
              · exact hjk (hwDep_inj h.symm)
              · exact hjnk (hwDep_inj h.symm)
            · rw [@decide_eq_false _ (Classical.propDecidable _) hlo, if_neg Bool.false_ne_true] at ht
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
              rcases ht with rfl | rfl <;>
              (simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false];
               rintro (h | h | h))
              · exact hw_dep_ne_ulo j hjQ h
              · exact hw_dep_ne_ulo jn hjnQ h
              · exact hjnk (hwDep_inj h.symm)
              · exact hw_dep_ne_ulo j hjQ h
              · exact hjnk (hwDep_inj h.symm)
              · exact hjk (hwDep_inj h.symm)

      have hSlice2_at_k :
          surfMidTriCount (lowerSliceTrisAt Q W_γ u_lo u_hi z_dep k) eVertical (wL k (z_dep k)) =
            if rk (kp kn) < rk (kp k) then 1 else 0 := by
        dsimp only [lowerSliceTrisAt]
        rw [@decide_eq_false _ (Classical.propDecidable _) hkNe, if_neg Bool.false_ne_true]
        by_cases hknQ : W_γ[kn.val]'kn.isLt = Q
        · rw [@decide_eq_true _ (Classical.propDecidable _) hknQ, if_pos rfl, hMidSingle]
          have hkn0 : kn.val = 0 := ((hW_eq_Q_iff kn).mp hknQ).2
          have hrk_kn0 : rk (kp kn) = 0 := by rw [show kp kn = ⟨0, hP_pos⟩ from Fin.ext hkn0, hRk0 hP_pos]
          have hrk_pos : 1 ≤ rk (kp k) := hRk_pos_of_pos (kp k) hk_pos
          have hrk_lt : rk (kp kn) < rk (kp k) := by omega
          rw [if_pos hrk_lt, if_pos]
          exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl (by linarith [hzd_k.1, (hu_sep k hkNe).1])),
            Or.inl (by linarith [hzd_k.2])⟩
        · rw [@decide_eq_false _ (Classical.propDecidable _) hknQ, if_neg Bool.false_ne_true]
          have hlo_k := (hu_sep k hkNe).1
          have hlo_kn := (hu_sep kn hknQ).1
          by_cases hlo : u_lo k = u_lo kn
          · rw [@decide_eq_true _ (Classical.propDecidable _) hlo, if_pos rfl, hMidSingle]
            by_cases hrk : rk (kp kn) < rk (kp k)
            · have hw_gt : (wL k (z_dep k)) 2 < (wL kn (z_dep kn)) 2 := (hOrder kn k).2.mpr hrk
              rw [if_pos hrk, if_pos ⟨Or.inr (Or.inl rfl), Or.inl (by linarith [hzd_k.1]), Or.inr (Or.inr hw_gt)⟩]
            · have hw_le : ¬ (wL k (z_dep k)) 2 < (wL kn (z_dep kn)) 2 := fun h => hrk ((hOrder kn k).2.mp h)
              rw [if_neg hrk, if_neg]
              rintro ⟨_, _, hgt⟩
              rcases hgt with h | h | h
              · linarith [hzd_k.1]
              · exact lt_irrefl _ h
              · exact hw_le h
          · rw [@decide_eq_false _ (Classical.propDecidable _) hlo, if_neg Bool.false_ne_true, hMidPair, hMidSingle, hMidSingle]
            have hT1_false : ¬ ((wL k (z_dep k) = u_lo k ∨
                wL k (z_dep k) = u_lo kn ∨ wL k (z_dep k) = wL kn (z_dep kn)) ∧
                ((u_lo k) 2 < (wL k (z_dep k)) 2 ∨
                 (u_lo kn) 2 < (wL k (z_dep k)) 2 ∨ (wL kn (z_dep kn)) 2 < (wL k (z_dep k)) 2) ∧
                ((wL k (z_dep k)) 2 < (u_lo k) 2 ∨
                 (wL k (z_dep k)) 2 < (u_lo kn) 2 ∨ (wL k (z_dep k)) 2 < (wL kn (z_dep kn)) 2)) := by
              rintro ⟨hmem, _, _⟩
              rcases hmem with h | h | h
              · exact hw_dep_ne_ulo k hkNe h
              · exact hw_dep_ne_ulo kn hknQ h
              · exact hk_ne_kn (hwDep_inj h)
            rw [if_neg hT1_false, zero_add]
            by_cases hrk : rk (kp kn) < rk (kp k)
            · have hw_gt : (wL k (z_dep k)) 2 < (wL kn (z_dep kn)) 2 := (hOrder kn k).2.mpr hrk
              rw [if_pos hrk, if_pos ⟨Or.inr (Or.inr rfl), Or.inl (by linarith [hzd_k.1]), Or.inr (Or.inl hw_gt)⟩]
            · have hw_le : ¬ (wL k (z_dep k)) 2 < (wL kn (z_dep kn)) 2 := fun h => hrk ((hOrder kn k).2.mp h)
              rw [if_neg hrk, if_neg]
              rintro ⟨_, _, hgt⟩
              rcases hgt with h | h | h
              · linarith [hzd_k.1]
              · exact hw_le h
              · exact lt_irrefl _ h

      have hSlice2_at_prev :
          surfMidTriCount (lowerSliceTrisAt Q W_γ u_lo u_hi z_dep kp_prev) eVertical (wL k (z_dep k)) =
            if rk (kp kp_prev) < rk (kp k) then 1 else 0 := by
        have hprev_next : (⟨(kp_prev.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt kp_prev.isLt)⟩ :
            Fin W_γ.length) = k := Fin.ext ((hNextEqK kp_prev).mpr rfl)
        have hkn_prev_neQ : W_γ[(kp_prev.val + 1) % W_γ.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kp_prev.isLt)) ≠ Q :=
          fun h => hkNe ((congrArg (fun j : Fin W_γ.length => W_γ[j.val]'j.isLt) hprev_next).symm.trans h)
        dsimp only [lowerSliceTrisAt]
        by_cases hpQ : W_γ[kp_prev.val]'kp_prev.isLt = Q
        · rw [@decide_eq_true _ (Classical.propDecidable _) hpQ, if_pos rfl, hprev_next, hMidSingle]
          have hp0 : kp_prev.val = 0 := ((hW_eq_Q_iff kp_prev).mp hpQ).2
          have hrk_p0 : rk (kp kp_prev) = 0 := by rw [show kp kp_prev = ⟨0, hP_pos⟩ from Fin.ext hp0, hRk0 hP_pos]
          have hrk_pos : 1 ≤ rk (kp k) := hRk_pos_of_pos (kp k) hk_pos
          have hrk_lt : rk (kp kp_prev) < rk (kp k) := by omega
          rw [if_pos hrk_lt, if_pos]
          exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl (by linarith [hzd_k.1, (hu_sep k hkNe).1])),
            Or.inl (by linarith [hzd_k.2])⟩
        · rw [@decide_eq_false _ (Classical.propDecidable _) hpQ, if_neg Bool.false_ne_true,
              @decide_eq_false _ (Classical.propDecidable _) hkn_prev_neQ, if_neg Bool.false_ne_true, hprev_next]
          have hlo_k := (hu_sep k hkNe).1
          have hlo_p := (hu_sep kp_prev hpQ).1
          by_cases hlo : u_lo kp_prev = u_lo k
          · rw [@decide_eq_true _ (Classical.propDecidable _) hlo, if_pos rfl, hMidSingle]
            by_cases hrk : rk (kp kp_prev) < rk (kp k)
            · have hw_gt : (wL k (z_dep k)) 2 < (wL kp_prev (z_dep kp_prev)) 2 := (hOrder kp_prev k).2.mpr hrk
              rw [if_pos hrk, if_pos ⟨Or.inr (Or.inr rfl), Or.inl (by linarith [hzd_k.1]), Or.inr (Or.inl hw_gt)⟩]
            · have hw_le : ¬ (wL k (z_dep k)) 2 < (wL kp_prev (z_dep kp_prev)) 2 := fun h => hrk ((hOrder kp_prev k).2.mp h)
              rw [if_neg hrk, if_neg]
              rintro ⟨_, _, hgt⟩
              rcases hgt with h | h | h
              · linarith [hzd_k.1]
              · exact hw_le h
              · exact lt_irrefl _ h
          · rw [@decide_eq_false _ (Classical.propDecidable _) hlo, if_neg Bool.false_ne_true, hMidPair, hMidSingle, hMidSingle]
            have hT1_false : ¬ ((wL k (z_dep k) = u_lo kp_prev ∨
                wL k (z_dep k) = u_lo k ∨ wL k (z_dep k) = wL k (z_dep k)) ∧
                ((u_lo kp_prev) 2 < (wL k (z_dep k)) 2 ∨
                 (u_lo k) 2 < (wL k (z_dep k)) 2 ∨ (wL k (z_dep k)) 2 < (wL k (z_dep k)) 2) ∧
                ((wL k (z_dep k)) 2 < (u_lo kp_prev) 2 ∨
                 (wL k (z_dep k)) 2 < (u_lo k) 2 ∨ (wL k (z_dep k)) 2 < (wL k (z_dep k)) 2)) := by
              rintro ⟨_, _, hgt⟩
              rcases hgt with h | h | h <;> linarith [hzd_k.1]
            rw [if_neg hT1_false, zero_add]
            by_cases hrk : rk (kp kp_prev) < rk (kp k)
            · have hw_gt : (wL k (z_dep k)) 2 < (wL kp_prev (z_dep kp_prev)) 2 := (hOrder kp_prev k).2.mpr hrk
              rw [if_pos hrk, if_pos ⟨Or.inr (Or.inl rfl), Or.inl (by linarith [hzd_k.1]), Or.inr (Or.inr hw_gt)⟩]
            · have hw_le : ¬ (wL k (z_dep k)) 2 < (wL kp_prev (z_dep kp_prev)) 2 := fun h => hrk ((hOrder kp_prev k).2.mp h)
              rw [if_neg hrk, if_neg]
              rintro ⟨_, _, hgt⟩
              rcases hgt with h | h | h
              · linarith [hzd_k.1]
              · exact lt_irrefl _ h
              · exact hw_le h

      have hSlice2_sum :
          surfMidTriCount sliceU2 eVertical (wL k (z_dep k)) =
            (if rk (kp kn) < rk (kp k) then 1 else 0) +
            (if rk (kp kp_prev) < rk (kp k) then 1 else 0) := by
        rw [hFlatMapSum]
        rw [← Finset.sum_subset (Finset.subset_univ ({k, kp_prev} : Finset (Fin W_γ.length)))]
        · rw [Finset.sum_pair hk_ne_prev, hSlice2_at_k, hSlice2_at_prev]
        · intro j _ hjNot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjNot
          exact hSlice2_other j hjNot.1 hjNot.2

      let i : Fin P.length := kp k
      have hi_pos : 0 < i.val := hk_pos
      let isMidIdx : (Fin P.length × Fin P.length × Fin P.length) → Prop := fun t =>
        (i = t.1 ∨ i = t.2.1 ∨ i = t.2.2) ∧
        (rk t.1 < rk i ∨ rk t.2.1 < rk i ∨ rk t.2.2 < rk i) ∧
        (rk i < rk t.1 ∨ rk i < rk t.2.1 ∨ rk i < rk t.2.2)

      have hCastEqKp : ∀ t : Fin P.length × Fin P.length × Fin P.length,
          let tw := castTriIdx (le_of_eq hLenP) t
          kp tw.1 = t.1 ∧ kp tw.2.1 = t.2.1 ∧ kp tw.2.2 = t.2.2 := by
        intro t; exact ⟨Fin.ext rfl, Fin.ext rfl, Fin.ext rfl⟩

      have hCapElevEq : surfMidTriCount D_elev eVertical (wL k (z_elev k)) =
          (ear_idx.filter (fun t => @decide (isMidIdx t) (Classical.propDecidable _))).length := by
        dsimp only [D_elev, ear_w, surfMidTriCount]
        rw [List.map_map, List.filter_map, List.length_map]
        congr 1
        apply List.filter_congr
        intro t _
        apply hDecCongr
        let tw := castTriIdx (le_of_eq hLenP) t
        obtain ⟨hc1, hc2, hc3⟩ := hCastEqKp t
        simp only [Function.comp_apply, surfTriVertList, List.mem_cons, List.not_mem_nil, or_false,
          exists_eq_or_imp, exists_eq_left, hEz_inner, isMidIdx]
        have hmem_iff : (wL k (z_elev k) = wL tw.1 (z_elev tw.1) ∨
            wL k (z_elev k) = wL tw.2.1 (z_elev tw.2.1) ∨
            wL k (z_elev k) = wL tw.2.2 (z_elev tw.2.2)) ↔
            (i = t.1 ∨ i = t.2.1 ∨ i = t.2.2) := by
          simp only [hwElev_inj.eq_iff]
          constructor <;> rintro (h | h | h)
          · exact Or.inl ((congrArg kp h).trans hc1)
          · exact Or.inr (Or.inl ((congrArg kp h).trans hc2))
          · exact Or.inr (Or.inr ((congrArg kp h).trans hc3))
          · exact Or.inl (hkp_inj (h.trans hc1.symm))
          · exact Or.inr (Or.inl (hkp_inj (h.trans hc2.symm)))
          · exact Or.inr (Or.inr (hkp_inj (h.trans hc3.symm)))
        rw [hmem_iff, (hOrder tw.1 k).1, (hOrder tw.2.1 k).1, (hOrder tw.2.2 k).1,
            (hOrder k tw.1).1, (hOrder k tw.2.1).1, (hOrder k tw.2.2).1, hc1, hc2, hc3]

      have hCapDepEq : surfMidTriCount D_dep eVertical (wL k (z_dep k)) =
          (ear_idx.filter (fun t => @decide (isMidIdx t) (Classical.propDecidable _))).length := by
        dsimp only [D_dep, ear_w, surfMidTriCount]
        rw [List.map_map, List.filter_map, List.length_map]
        congr 1
        apply List.filter_congr
        intro t _
        apply hDecCongr
        let tw := castTriIdx (le_of_eq hLenP) t
        obtain ⟨hc1, hc2, hc3⟩ := hCastEqKp t
        simp only [Function.comp_apply, surfTriVertList, List.mem_cons, List.not_mem_nil, or_false,
          exists_eq_or_imp, exists_eq_left, hEz_inner, isMidIdx]
        have hmem_iff : (wL k (z_dep k) = wL tw.1 (z_dep tw.1) ∨
            wL k (z_dep k) = wL tw.2.1 (z_dep tw.2.1) ∨
            wL k (z_dep k) = wL tw.2.2 (z_dep tw.2.2)) ↔
            (i = t.1 ∨ i = t.2.1 ∨ i = t.2.2) := by
          simp only [hwDep_inj.eq_iff]
          constructor <;> rintro (h | h | h)
          · exact Or.inl ((congrArg kp h).trans hc1)
          · exact Or.inr (Or.inl ((congrArg kp h).trans hc2))
          · exact Or.inr (Or.inr ((congrArg kp h).trans hc3))
          · exact Or.inl (hkp_inj (h.trans hc1.symm))
          · exact Or.inr (Or.inl (hkp_inj (h.trans hc2.symm)))
          · exact Or.inr (Or.inr (hkp_inj (h.trans hc3.symm)))
        rw [hmem_iff, (hOrder k tw.1).2, (hOrder k tw.2.1).2, (hOrder k tw.2.2).2,
            (hOrder tw.1 k).2, (hOrder tw.2.1 k).2, (hOrder tw.2.2 k).2, hc1, hc2, hc3]
        exact and_congr_right (fun _ => and_comm)

      obtain ⟨fan, hLenFan, _hFanNodup, hFanNe, hFan0, hFanLast, hFanTris, ⟨a, b, hab, hb, hInterval⟩⟩ :=
        hEarFan i hi_pos
      have h0_lt_fan : 0 < fan.length := by omega
      have hlast_lt_fan : fan.length - 1 < fan.length := by omega
      have hFan0_eq : fan[0]'h0_lt_fan = kp kn := by
        rw [List.getElem?_eq_getElem h0_lt_fan, Option.some.injEq] at hFan0
        exact hFan0.trans (Fin.ext (by simp [kp, kn, i]))
      have hFanLast_eq : fan[fan.length - 1]'hlast_lt_fan = kp kp_prev := by
        rw [List.getElem?_eq_getElem hlast_lt_fan, Option.some.injEq] at hFanLast
        refine hFanLast.trans (Fin.ext ?_)
        dsimp only [kp, kp_prev, i]
        rw [hLenP]
        have hklt := k.isLt
        have hrew : k.val + W_γ.length - 1 = W_γ.length + (k.val - 1) := by omega
        rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

      let L_mid := ear_idx.filter (fun t => @decide (isMidIdx t) (Classical.propDecidable _))
      have hLmid_nodup : L_mid.Nodup := hEarNodup.filter _
      let S_mid := L_mid.toFinset
      have hCardEq : L_mid.length = S_mid.card := (List.toFinset_card_of_nodup hLmid_nodup).symm

      let isCycFan : ℕ → (Fin P.length × Fin P.length × Fin P.length) → Prop := fun r t =>
        ∃ hr : r + 1 < fan.length,
          let u := fan[r]'(Nat.lt_of_succ_lt hr)
          let v := fan[r + 1]'hr
          t = (i, u, v) ∨ t = (u, v, i) ∨ t = (v, i, u)
      let φ : (Fin P.length × Fin P.length × Fin P.length) → ℕ := fun t =>
        if h : ∃ r : ℕ, isCycFan r t then Classical.choose h else 0

      have hφ_spec : ∀ t ∈ S_mid, isCycFan (φ t) t := by
        intro t ht
        have htL : t ∈ L_mid := List.mem_toFinset.mp ht
        obtain ⟨ht_ear, ht_dec⟩ := List.mem_filter.mp htL
        have ht_mid : isMidIdx t := @of_decide_eq_true _ (Classical.propDecidable _) ht_dec
        have hex : ∃ r : ℕ, isCycFan r t := (hFanTris t ht_ear).mp ht_mid.1
        dsimp only [φ]
        rw [dif_pos hex]
        exact Classical.choose_spec hex

      have hφ_inj : Set.InjOn φ (S_mid : Set (Fin P.length × Fin P.length × Fin P.length)) := by
        intro t₁ ht₁ t₂ ht₂ hEq
        obtain ⟨hr₁, hc₁⟩ := hφ_spec t₁ ht₁
        obtain ⟨hr₂, hc₂⟩ := hφ_spec t₂ ht₂
        have ht₁_ear : t₁ ∈ ear_idx := (List.mem_filter.mp (List.mem_toFinset.mp ht₁)).1
        have ht₂_ear : t₂ ∈ ear_idx := (List.mem_filter.mp (List.mem_toFinset.mp ht₂)).1
        have hc₂' : t₂ = (i, fan[φ t₁]'(Nat.lt_of_succ_lt hr₁), fan[φ t₁ + 1]'hr₁) ∨
            t₂ = (fan[φ t₁]'(Nat.lt_of_succ_lt hr₁), fan[φ t₁ + 1]'hr₁, i) ∨
            t₂ = (fan[φ t₁ + 1]'hr₁, i, fan[φ t₁]'(Nat.lt_of_succ_lt hr₁)) := by
          simpa only [hEq] using hc₂
        exact hCycUniq i (fan[φ t₁]'(Nat.lt_of_succ_lt hr₁)) (fan[φ t₁ + 1]'hr₁) t₁ t₂
          ht₁_ear ht₂_ear hc₁ hc₂'

      let T₁ : Finset ℕ := if rk (kp kn) < rk i then ∅ else {a - 1}
      let T₂ : Finset ℕ := if rk (kp kp_prev) < rk i then ∅ else {b}

      have hφ_maps : Set.MapsTo φ (S_mid : Set _) ((T₁ ∪ T₂ : Finset ℕ) : Set ℕ) := by
        intro t ht
        have htL : t ∈ L_mid := List.mem_toFinset.mp ht
        have ht_mid : isMidIdx t := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp htL).2
        obtain ⟨hr, hc⟩ := hφ_spec t ht
        let r := φ t
        let u := fan[r]'(Nat.lt_of_succ_lt hr)
        let v := fan[r + 1]'hr
        have hc_uv : t = (i, u, v) ∨ t = (u, v, i) ∨ t = (v, i, u) := hc
        have h_lt_or : rk u < rk i ∨ rk v < rk i := by
          obtain ⟨_, hlt, _⟩ := ht_mid
          rcases hc_uv with htEq | htEq | htEq <;> rw [htEq] at hlt <;> dsimp only at hlt
          · exact hlt.resolve_left (lt_irrefl _)
          · rcases hlt with h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd h (lt_irrefl _)
          · rcases hlt with h | h | h
            · exact Or.inr h
            · exact absurd h (lt_irrefl _)
            · exact Or.inl h
        have h_gt_or : ¬ rk u < rk i ∨ ¬ rk v < rk i := by
          obtain ⟨_, _, hgt⟩ := ht_mid
          rcases hc_uv with htEq | htEq | htEq <;> rw [htEq] at hgt <;> dsimp only at hgt
          · rcases hgt with h | h | h
            · exact absurd h (lt_irrefl _)
            · exact Or.inl (not_lt_of_gt h)
            · exact Or.inr (not_lt_of_gt h)
          · rcases hgt with h | h | h
            · exact Or.inl (not_lt_of_gt h)
            · exact Or.inr (not_lt_of_gt h)
            · exact absurd h (lt_irrefl _)
          · rcases hgt with h | h | h
            · exact Or.inr (not_lt_of_gt h)
            · exact absurd h (lt_irrefl _)
            · exact Or.inl (not_lt_of_gt h)
        have hu_int : rk u < rk i ↔ a ≤ r ∧ r ≤ b := hInterval ⟨r, Nat.lt_of_succ_lt hr⟩
        have hv_int : rk v < rk i ↔ a ≤ r + 1 ∧ r + 1 ≤ b := hInterval ⟨r + 1, hr⟩
        rw [hu_int, hv_int] at h_lt_or h_gt_or
        simp only [Finset.mem_coe, Finset.mem_union]
        by_cases hur : a ≤ r ∧ r ≤ b
        · have hvr : ¬ (a ≤ r + 1 ∧ r + 1 ≤ b) := by
            rcases h_gt_or with h | h; exact absurd hur h; exact h
          have hrb : r = b := by omega
          have hnot_last : ¬ (a ≤ fan.length - 1 ∧ fan.length - 1 ≤ b) := by omega
          have hnot_rk_prev : ¬ rk (kp kp_prev) < rk i := by
            rw [← hFanLast_eq]
            exact fun h => hnot_last ((hInterval ⟨fan.length - 1, hlast_lt_fan⟩).mp h)
          right
          dsimp only [T₂]
          rw [if_neg hnot_rk_prev]
          exact Finset.mem_singleton.mpr hrb
        · have hvr : a ≤ r + 1 ∧ r + 1 ≤ b := by
            rcases h_lt_or with h | h; exact absurd h hur; exact h
          have hra : 0 < a ∧ r = a - 1 := by omega
          have hnot_0 : ¬ (a ≤ 0 ∧ 0 ≤ b) := by omega
          have hnot_rk_kn : ¬ rk (kp kn) < rk i := by
            rw [← hFan0_eq]
            exact fun h => hnot_0 ((hInterval ⟨0, h0_lt_fan⟩).mp h)
          left
          dsimp only [T₁]
          rw [if_neg hnot_rk_kn]
          exact Finset.mem_singleton.mpr hra.2

      have hCapBound : L_mid.length ≤
          (if rk (kp kn) < rk i then 0 else 1) + (if rk (kp kp_prev) < rk i then 0 else 1) := by
        rw [hCardEq]
        have h1 : S_mid.card ≤ (T₁ ∪ T₂).card := Finset.card_le_card_of_injOn φ hφ_maps hφ_inj
        have h2 : (T₁ ∪ T₂).card ≤ T₁.card + T₂.card := Finset.card_union_le T₁ T₂
        have hcT1 : T₁.card = if rk (kp kn) < rk i then 0 else 1 := by dsimp only [T₁]; split_ifs <;> simp
        have hcT2 : T₂.card = if rk (kp kp_prev) < rk i then 0 else 1 := by dsimp only [T₂]; split_ifs <;> simp
        omega

      have hPairSum1 : (if rk (kp kn) < rk i then 1 else 0) + (if rk (kp kn) < rk i then 0 else 1) = 1 := by
        split_ifs <;> rfl
      have hPairSum2 : (if rk (kp kp_prev) < rk i then 1 else 0) +
          (if rk (kp kp_prev) < rk i then 0 else 1) = 1 := by
        split_ifs <;> rfl

      rw [hMidAppend, hMidAppend, hSlice1_sum, hSlice2_sum, hCapElevEq, hCapDepEq]
      change (if rk (kp kn) < rk i then 1 else 0) + (if rk (kp kp_prev) < rk i then 1 else 0) + L_mid.length ≤ 2 ∧
             (if rk (kp kn) < rk i then 1 else 0) + (if rk (kp kp_prev) < rk i then 1 else 0) + L_mid.length ≤ 2
      omega

  obtain ⟨hOrigMid, hDropQ_II, hDropStrad_I⟩ :=
    hStage2_gen K Q W_γ S₁_open S₂_open u_lo u_hi δ z_dep z_elev
      hConfK hGenK hSlice_keep hStrad_u hδ_pos hVertSep4
      (fun k hk => ⟨(hZ_root_full k hk).1, (hZ_root_full k hk).2.1⟩)
      (fun k hk => ⟨(hZ_act_full k hk).1, (hZ_act_full k hk).2.1⟩)

  have hPosMemVert : ∀ (M : List (R3 × R3 × R3)) (v : R3),
      0 < surfMidTriCount M eVertical v → v ∈ surfVertFinset M := by
    intro M v hpos
    unfold surfMidTriCount at hpos
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos)
    obtain ⟨htM, hdec⟩ := List.mem_filter.mp ht
    have hv_in : v ∈ surfTriVertList t := (@of_decide_eq_true _ (Classical.propDecidable _) hdec).1
    simp only [surfVertFinset, List.mem_toFinset]
    exact List.mem_flatMap.mpr ⟨t, htM, hv_in⟩

  have hLiftMidK1_le2 : ∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q →
      surfMidTriCount (U₁_trim ++ D_elev) eVertical (wL k (z_elev k)) ≤ 2 := by
    intro k hkNe
    have hEq : U₁_trim ++ D_elev = nonSliceTris1 K W_γ S₁_open ++ (sliceU1 ++ D_elev) :=
      List.append_assoc _ _ _
    rw [hEq, hMidAppend]
    have hNS0 : surfMidTriCount (nonSliceTris1 K W_γ S₁_open) eVertical (wL k (z_elev k)) = 0 := by
      apply hMidZeroOfNoVert
      intro t ht hmem
      have htK : t ∈ K := (List.mem_filter.mp (List.mem_filter.mp ht).1).1
      have hvK : wL k (z_elev k) ∈ surfVertFinset K := by
        simp only [surfVertFinset, List.mem_toFinset]
        exact List.mem_flatMap.mpr ⟨t, htK, hmem⟩
      obtain ⟨_, hze, _, hwz⟩ := hZ_act_full k hkNe
      have hsep := hVertSep4 _ hvK (fun h => by have := congrArg (fun x : R3 => x 2) h; linarith [hze.1])
      rw [hwz, abs_of_pos (by linarith [hze.1])] at hsep
      linarith [hze.2]
    rw [hNS0, zero_add]
    exact (hLiftLe2 k hkNe).1

  have hLiftMidK2_le2 : ∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q →
      surfMidTriCount (U₂_trim ++ D_dep) eVertical (wL k (z_dep k)) ≤ 2 := by
    intro k hkNe
    have hEq : U₂_trim ++ D_dep = nonSliceTris2 K W_γ S₁_open ++ (sliceU2 ++ D_dep) :=
      List.append_assoc _ _ _
    rw [hEq, hMidAppend]
    have hNS0 : surfMidTriCount (nonSliceTris2 K W_γ S₁_open) eVertical (wL k (z_dep k)) = 0 := by
      apply hMidZeroOfNoVert
      intro t ht hmem
      have htK : t ∈ K := (List.mem_filter.mp (List.mem_filter.mp ht).1).1
      have hvK : wL k (z_dep k) ∈ surfVertFinset K := by
        simp only [surfVertFinset, List.mem_toFinset]
        exact List.mem_flatMap.mpr ⟨t, htK, hmem⟩
      obtain ⟨hzd, _, hwz, _⟩ := hZ_act_full k hkNe
      have hsep := hVertSep4 _ hvK (fun h => by have := congrArg (fun x : R3 => x 2) h; linarith [hzd.2])
      rw [hwz, abs_of_neg (by linarith [hzd.2])] at hsep
      linarith [hzd.1]
    rw [hNS0, zero_add]
    exact (hLiftLe2 k hkNe).2

  have hSadInK_1 : ∀ v ∈ surfSaddleFinset (U₁_trim ++ D_elev) eVertical, v ∈ surfVertFinset K := by
    intro v hv
    obtain ⟨hv_vert, hv4⟩ := Finset.mem_filter.mp hv
    have hv_flat : v ∈ (U₁_trim ++ D_elev).flatMap surfTriVertList := by
      simpa only [surfVertFinset, List.mem_toFinset] using hv_vert
    rcases hVerts_K1 v hv_flat with rfl | ⟨hvK, _⟩ | ⟨k, hkNe, rfl⟩
    · exact hQ_vert
    · exact hvK
    · exfalso; have := hLiftMidK1_le2 k hkNe; omega

  have hSadInK_2 : ∀ v ∈ surfSaddleFinset (U₂_trim ++ D_dep) eVertical, v ∈ surfVertFinset K := by
    intro v hv
    obtain ⟨hv_vert, hv4⟩ := Finset.mem_filter.mp hv
    have hv_flat : v ∈ (U₂_trim ++ D_dep).flatMap surfTriVertList := by
      simpa only [surfVertFinset, List.mem_toFinset] using hv_vert
    rcases hVerts_K2 v hv_flat with rfl | ⟨hvK, _⟩ | ⟨k, hkNe, rfl⟩
    · exact hQ_vert
    · exact hvK
    · exfalso; have := hLiftMidK2_le2 k hkNe; omega

  have hNotMemPlEdge_of_neQ : ∀ v ∈ surfVertFinset K, v ≠ Q → v ∉ plEdgeUnion W_γ := by
    intro v hvK hvNe hmem
    simp only [plEdgeUnion, Set.mem_iUnion] at hmem
    rcases hmem with ⟨k, hvk⟩
    let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ hm_pos⟩
    rw [segment_eq_image₂] at hvk
    rcases hvk with ⟨⟨α, β⟩, ⟨_, _, hab⟩, heq⟩
    dsimp only at hab heq
    have hvz : v 2 = Q 2 := by
      calc v 2 = (α • W_γ[k.val]'k.isLt + β • W_γ[kn.val]'kn.isLt) 2 := by rw [heq]
        _ = α * (W_γ[k.val]'k.isLt) 2 + β * (W_γ[kn.val]'kn.isLt) 2 := rfl
        _ = α * Q 2 + β * Q 2 := by rw [(hW_verts k).1, (hW_verts kn).1]
        _ = (α + β) * Q 2 := by ring
        _ = Q 2 := by rw [hab, one_mul]
    have hsep := hVertSep4 v hvK hvNe
    rw [hvz, sub_self, abs_zero] at hsep
    linarith

  have hCap0_of_neQ : ∀ v ∈ surfVertFinset K, v ≠ Q →
      surfMidTriCount D_elev eVertical v = 0 ∧ surfMidTriCount D_dep eVertical v = 0 := by
    intro v hvK hvNe
    have hsep := hVertSep4 v hvK hvNe
    constructor
    · apply hMidZeroOfNoVert
      intro t ht hvt
      rcases List.mem_map.mp ht with ⟨tw, _, rfl⟩
      simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hvt
      have hnot : ∀ j : Fin W_γ.length, v ≠ wL j (z_elev j) := by
        intro j hjEq
        by_cases hjQ : W_γ[j.val]'j.isLt = Q
        · rw [(hZ_root_full j hjQ).2.2.2] at hjEq; exact hvNe hjEq
        · obtain ⟨_, hze, _, hwz⟩ := hZ_act_full j hjQ
          have hvz : v 2 = z_elev j := by rw [hjEq, hwz]
          rw [hvz, abs_of_pos (by linarith [hze.1])] at hsep
          linarith [hze.2]
      rcases hvt with h | h | h
      · exact hnot tw.1 h
      · exact hnot tw.2.1 h
      · exact hnot tw.2.2 h
    · apply hMidZeroOfNoVert
      intro t ht hvt
      rcases List.mem_map.mp ht with ⟨tw, _, rfl⟩
      simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hvt
      have hnot : ∀ j : Fin W_γ.length, v ≠ wL j (z_dep j) := by
        intro j hjEq
        by_cases hjQ : W_γ[j.val]'j.isLt = Q
        · rw [(hZ_root_full j hjQ).2.2.1] at hjEq; exact hvNe hjEq
        · obtain ⟨hzd, _, hwz, _⟩ := hZ_act_full j hjQ
          have hvz : v 2 = z_dep j := by rw [hjEq, hwz]
          rw [hvz, abs_of_neg (by linarith [hzd.2])] at hsep
          linarith [hzd.1]
      rcases hvt with h | h | h
      · exact hnot tw.1 h
      · exact hnot tw.2.1 h
      · exact hnot tw.2.2 h

  have hLexCaseII : ∀ (K' : List (R3 × R3 × R3)),
      (∀ v ∈ surfSaddleFinset K' eVertical, v ∈ surfVertFinset K) →
      (∀ v ∈ surfVertFinset K, v ≠ Q →
        surfMidTriCount K' eVertical v = surfMidTriCount K eVertical v ∨
        surfMidTriCount K' eVertical v = 0) →
      surfMidTriCount K' eVertical Q + 2 ≤ surfMidTriCount K eVertical Q →
      Prod.Lex (· < ·) (· < ·) (sphereComplexity K' eVertical) (sphereComplexity K eVertical) := by
    intro K' hSadSubV hMidNe hDropQ
    have hSadSub : surfSaddleFinset K' eVertical ⊆ surfSaddleFinset K eVertical := by
      intro v hv
      have hvK := hSadSubV v hv
      by_cases hvQ : v = Q
      · rwa [hvQ]
      · have hv4 : 4 ≤ surfMidTriCount K' eVertical v := (Finset.mem_filter.mp hv).2
        rcases hMidNe v hvK hvQ with hEq | h0
        · exact Finset.mem_filter.mpr ⟨hvK, by omega⟩
        · omega
    have hEqNeQ : ∀ v ∈ surfSaddleFinset K' eVertical, v ≠ Q →
        surfMidTriCount K' eVertical v = surfMidTriCount K eVertical v := by
      intro v hv hvQ
      have hv4 : 4 ≤ surfMidTriCount K' eVertical v := (Finset.mem_filter.mp hv).2
      rcases hMidNe v (hSadSubV v hv) hvQ with hEq | h0
      · exact hEq
      · omega
    apply Prod.Lex.left
    unfold sphereSaddleMult
    by_cases hM'4 : 4 ≤ surfMidTriCount K' eVertical Q
    · have hQ_in' : Q ∈ surfSaddleFinset K' eVertical :=
        Finset.mem_filter.mpr ⟨hPosMemVert K' Q (by omega), hM'4⟩
      have hlt_on_K' :
          ∑ v ∈ surfSaddleFinset K' eVertical, (surfMidTriCount K' eVertical v / 2 - 1) <
          ∑ v ∈ surfSaddleFinset K' eVertical, (surfMidTriCount K eVertical v / 2 - 1) := by
        refine Finset.sum_lt_sum (fun v hv => ?_) ⟨Q, hQ_in', by omega⟩
        by_cases hvQ : v = Q
        · subst hvQ; omega
        · rw [hEqNeQ v hv hvQ]
      exact lt_of_lt_of_le hlt_on_K' (Finset.sum_le_sum_of_subset hSadSub)
    · have hQ_not_in' : Q ∉ surfSaddleFinset K' eVertical :=
        fun h => hM'4 (Finset.mem_filter.mp h).2
      have hSumEq :
          ∑ v ∈ surfSaddleFinset K' eVertical, (surfMidTriCount K' eVertical v / 2 - 1) =
          ∑ v ∈ surfSaddleFinset K' eVertical, (surfMidTriCount K eVertical v / 2 - 1) := by
        refine Finset.sum_congr rfl (fun v hv => ?_)
        rw [hEqNeQ v hv (fun h => hQ_not_in' (h ▸ hv))]
      rw [hSumEq]
      exact Finset.sum_lt_sum_of_subset hSadSub hQ_sad hQ_not_in' (by omega)
        (fun _ _ _ => Nat.zero_le _)

  let pStradQ : (R3 × R3 × R3) → Bool := fun t =>
    @decide ((∃ u ∈ surfTriVertList t, inner ℝ eVertical u < Q 2) ∧
             (∃ w ∈ surfTriVertList t, Q 2 < inner ℝ eVertical w))
      (Classical.propDecidable _)

  have hLowestAtEqSad : ∀ (M : List (R3 × R3 × R3)),
      surfSaddleFinset M eVertical = surfSaddleFinset K eVertical →
      lowestSaddleStraddles M eVertical = (M.filter pStradQ).length := by
    intro M hSadEq
    unfold lowestSaddleStraddles
    dsimp only
    have hQ_inM : Q ∈ surfSaddleFinset M eVertical := by rwa [hSadEq]
    have hNe : (surfSaddleFinset M eVertical).Nonempty := ⟨Q, hQ_inM⟩
    rw [dif_pos hNe]
    set img : Finset ℝ := @Finset.image R3 ℝ (Classical.decEq ℝ)
      (fun v => inner ℝ eVertical v) (surfSaddleFinset M eVertical)
    have hc_eq : img.min' (hNe.image _) = Q 2 := by
      apply le_antisymm
      · have hQ_img : inner ℝ eVertical Q ∈ img :=
          (@Finset.mem_image R3 ℝ (Classical.decEq ℝ) (fun v => inner ℝ eVertical v)
            (surfSaddleFinset M eVertical) (inner ℝ eVertical Q)).mpr ⟨Q, hQ_inM, rfl⟩
        simpa only [hEz_inner] using Finset.min'_le img _ hQ_img
      · refine Finset.le_min' img _ _ (fun y hy => ?_)
        rcases (@Finset.mem_image R3 ℝ (Classical.decEq ℝ) _ _ _).mp hy with ⟨v, hv, rfl⟩
        rw [hEz_inner]
        have hvK : v ∈ surfSaddleFinset K eVertical := by rwa [← hSadEq]
        exact hQ_min v hvK
    congr 1
    apply List.filter_congr
    intro t _
    apply hDecCongr
    rw [hc_eq]

  have hLexCaseI : ∀ (K' : List (R3 × R3 × R3)),
      (∀ v ∈ surfSaddleFinset K' eVertical, v ∈ surfVertFinset K) →
      (∀ v ∈ surfVertFinset K,
        surfMidTriCount K' eVertical v = surfMidTriCount K eVertical v ∨
        surfMidTriCount K' eVertical v = 0) →
      (K'.filter pStradQ).length + W_γ.length ≤ (K.filter pStradQ).length →
      Prod.Lex (· < ·) (· < ·) (sphereComplexity K' eVertical) (sphereComplexity K eVertical) := by
    intro K' hSadSubV hMidAll hStradDrop
    have hEqOnSad : ∀ v ∈ surfSaddleFinset K' eVertical,
        surfMidTriCount K' eVertical v = surfMidTriCount K eVertical v := by
      intro v hv
      have hv4 : 4 ≤ surfMidTriCount K' eVertical v := (Finset.mem_filter.mp hv).2
      rcases hMidAll v (hSadSubV v hv) with hEq | h0
      · exact hEq
      · omega
    have hSadSub : surfSaddleFinset K' eVertical ⊆ surfSaddleFinset K eVertical := by
      intro v hv
      have hv4 : 4 ≤ surfMidTriCount K' eVertical v := (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨hSadSubV v hv, hEqOnSad v hv ▸ hv4⟩
    by_cases hAllSub : surfSaddleFinset K eVertical ⊆ surfSaddleFinset K' eVertical
    · have hSadEq : surfSaddleFinset K' eVertical = surfSaddleFinset K eVertical :=
        Finset.Subset.antisymm hSadSub hAllSub
      have hMultEq : sphereSaddleMult K' eVertical = sphereSaddleMult K eVertical := by
        unfold sphereSaddleMult
        refine Finset.sum_congr hSadEq (fun v hv => ?_)
        rw [hEqOnSad v (hSadEq.symm ▸ hv)]
      unfold sphereComplexity
      rw [hMultEq]
      apply Prod.Lex.right
      rw [hLowestAtEqSad K' hSadEq, hLowestAtEqSad K rfl]
      omega
    · obtain ⟨v₀, hv₀K, hv₀Not⟩ := Finset.not_subset.mp hAllSub
      have hv₀4 : 4 ≤ surfMidTriCount K eVertical v₀ := (Finset.mem_filter.mp hv₀K).2
      apply Prod.Lex.left
      unfold sphereSaddleMult
      have hSumEq :
          ∑ v ∈ surfSaddleFinset K' eVertical, (surfMidTriCount K' eVertical v / 2 - 1) =
          ∑ v ∈ surfSaddleFinset K' eVertical, (surfMidTriCount K eVertical v / 2 - 1) :=
        Finset.sum_congr rfl (fun v hv => by rw [hEqOnSad v hv])
      rw [hSumEq]
      exact Finset.sum_lt_sum_of_subset hSadSub hv₀K hv₀Not (by omega)
        (fun _ _ _ => Nat.zero_le _)

  have hLexBoth :
      Prod.Lex (· < ·) (· < ·) (sphereComplexity (U₁_trim ++ D_elev) eVertical)
        (sphereComplexity K eVertical) ∧
      Prod.Lex (· < ·) (· < ·) (sphereComplexity (U₂_trim ++ D_dep) eVertical)
        (sphereComplexity K eVertical) := by
    rcases hQ_cases with ⟨h0Q, _⟩ | hAllNeQ
    · have hDrop := hDropQ_II h0Q
      have hCap1_Q0 : surfMidTriCount D_elev eVertical Q = 0 := by
        apply hMidZeroOfAllGe
        intro t ht u hu
        rcases List.mem_map.mp ht with ⟨tw, _, rfl⟩
        simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hu
        have hge : ∀ j : Fin W_γ.length, Q 2 ≤ (wL j (z_elev j)) 2 := by
          intro j
          by_cases hjQ : W_γ[j.val]'j.isLt = Q
          · rw [(hZ_root_full j hjQ).2.2.2]
          · obtain ⟨_, hze, _, hwz⟩ := hZ_act_full j hjQ; linarith [hze.1]
        rcases hu with rfl | rfl | rfl
        · exact hge tw.1
        · exact hge tw.2.1
        · exact hge tw.2.2
      have hCap2_Q0 : surfMidTriCount D_dep eVertical Q = 0 := by
        apply hMidZeroOfAllLe
        intro t ht w hw
        rcases List.mem_map.mp ht with ⟨tw, _, rfl⟩
        simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hw
        have hle : ∀ j : Fin W_γ.length, (wL j (z_dep j)) 2 ≤ Q 2 := by
          intro j
          by_cases hjQ : W_γ[j.val]'j.isLt = Q
          · rw [(hZ_root_full j hjQ).2.2.1]
          · obtain ⟨hzd, _, hwz, _⟩ := hZ_act_full j hjQ; linarith [hzd.2]
        rcases hw with rfl | rfl | rfl
        · exact hle tw.1
        · exact hle tw.2.1
        · exact hle tw.2.2
      have hMid1_ne : ∀ v ∈ surfVertFinset K, v ≠ Q →
          surfMidTriCount (U₁_trim ++ D_elev) eVertical v = surfMidTriCount K eVertical v ∨
          surfMidTriCount (U₁_trim ++ D_elev) eVertical v = 0 := by
        intro v hvK hvNe
        rw [hMidAppend, (hCap0_of_neQ v hvK hvNe).1, add_zero,
            (hOrigMid v hvK (hNotMemPlEdge_of_neQ v hvK hvNe)).2.1]
        split_ifs <;> simp
      have hMid2_ne : ∀ v ∈ surfVertFinset K, v ≠ Q →
          surfMidTriCount (U₂_trim ++ D_dep) eVertical v = surfMidTriCount K eVertical v ∨
          surfMidTriCount (U₂_trim ++ D_dep) eVertical v = 0 := by
        intro v hvK hvNe
        rw [hMidAppend, (hCap0_of_neQ v hvK hvNe).2, add_zero,
            (hOrigMid v hvK (hNotMemPlEdge_of_neQ v hvK hvNe)).2.2]
        split_ifs <;> simp
      constructor
      · refine hLexCaseII _ hSadInK_1 hMid1_ne ?_
        rw [hMidAppend, hCap1_Q0, add_zero]
        dsimp only [U₁_trim, U₂_trim] at hDrop ⊢; omega
      · refine hLexCaseII _ hSadInK_2 hMid2_ne ?_
        rw [hMidAppend, hCap2_Q0, add_zero]
        dsimp only [U₁_trim, U₂_trim] at hDrop ⊢; omega
    · obtain ⟨hQ_not_pl, hStrad1, hStrad2⟩ := hDropStrad_I hAllNeQ
      have hAllNotPl : ∀ v ∈ surfVertFinset K, v ∉ plEdgeUnion W_γ := by
        intro v hvK
        by_cases hvQ : v = Q
        · rwa [hvQ]
        · exact hNotMemPlEdge_of_neQ v hvK hvQ
      have hCapQ0 : surfMidTriCount D_elev eVertical Q = 0 ∧ surfMidTriCount D_dep eVertical Q = 0 := by
        constructor
        · apply hMidZeroOfNoVert
          intro t ht hQt
          rcases List.mem_map.mp ht with ⟨tw, _, rfl⟩
          simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hQt
          have hne : ∀ j : Fin W_γ.length, Q ≠ wL j (z_elev j) := by
            intro j h; obtain ⟨_, hze, _, hwz⟩ := hZ_act_full j (hAllNeQ j)
            have := congrArg (fun x : R3 => x 2) h; linarith [hze.1]
          rcases hQt with h | h | h; exact hne tw.1 h; exact hne tw.2.1 h; exact hne tw.2.2 h
        · apply hMidZeroOfNoVert
          intro t ht hQt
          rcases List.mem_map.mp ht with ⟨tw, _, rfl⟩
          simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hQt
          have hne : ∀ j : Fin W_γ.length, Q ≠ wL j (z_dep j) := by
            intro j h; obtain ⟨hzd, _, hwz, _⟩ := hZ_act_full j (hAllNeQ j)
            have := congrArg (fun x : R3 => x 2) h; linarith [hzd.2]
          rcases hQt with h | h | h; exact hne tw.1 h; exact hne tw.2.1 h; exact hne tw.2.2 h
      have hCap1_strad0 : (D_elev.filter pStradQ).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro t ht
        rcases List.mem_map.mp ht with ⟨tw, _, rfl⟩
        have hNot : ¬ ((∃ u ∈ surfTriVertList (wL tw.1 (z_elev tw.1), wL tw.2.1 (z_elev tw.2.1), wL tw.2.2 (z_elev tw.2.2)),
            inner ℝ eVertical u < Q 2) ∧
            (∃ w ∈ surfTriVertList (wL tw.1 (z_elev tw.1), wL tw.2.1 (z_elev tw.2.1), wL tw.2.2 (z_elev tw.2.2)),
            Q 2 < inner ℝ eVertical w)) := by
          rintro ⟨⟨u, hu, hlt⟩, _⟩
          rw [hEz_inner] at hlt
          simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl
          · obtain ⟨_, hze, _, hwz⟩ := hZ_act_full tw.1 (hAllNeQ tw.1); linarith [hze.1]
          · obtain ⟨_, hze, _, hwz⟩ := hZ_act_full tw.2.1 (hAllNeQ tw.2.1); linarith [hze.1]
          · obtain ⟨_, hze, _, hwz⟩ := hZ_act_full tw.2.2 (hAllNeQ tw.2.2); linarith [hze.1]
        dsimp only [pStradQ]
        rw [@decide_eq_false _ (Classical.propDecidable _) hNot]
        exact Bool.false_ne_true
      have hCap2_strad0 : (D_dep.filter pStradQ).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro t ht
        rcases List.mem_map.mp ht with ⟨tw, _, rfl⟩
        have hNot : ¬ ((∃ u ∈ surfTriVertList (wL tw.1 (z_dep tw.1), wL tw.2.1 (z_dep tw.2.1), wL tw.2.2 (z_dep tw.2.2)),
            inner ℝ eVertical u < Q 2) ∧
            (∃ w ∈ surfTriVertList (wL tw.1 (z_dep tw.1), wL tw.2.1 (z_dep tw.2.1), wL tw.2.2 (z_dep tw.2.2)),
            Q 2 < inner ℝ eVertical w)) := by
          rintro ⟨_, ⟨w, hw, hgt⟩⟩
          rw [hEz_inner] at hgt
          simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl
          · obtain ⟨hzd, _, hwz, _⟩ := hZ_act_full tw.1 (hAllNeQ tw.1); linarith [hzd.2]
          · obtain ⟨hzd, _, hwz, _⟩ := hZ_act_full tw.2.1 (hAllNeQ tw.2.1); linarith [hzd.2]
          · obtain ⟨hzd, _, hwz, _⟩ := hZ_act_full tw.2.2 (hAllNeQ tw.2.2); linarith [hzd.2]
        dsimp only [pStradQ]
        rw [@decide_eq_false _ (Classical.propDecidable _) hNot]
        exact Bool.false_ne_true
      constructor
      · refine hLexCaseI _ hSadInK_1 (fun v hvK => ?_) ?_
        · rw [hMidAppend]
          have hc0 : surfMidTriCount D_elev eVertical v = 0 := by
            by_cases hvQ : v = Q; rw [hvQ]; exact hCapQ0.1; exact (hCap0_of_neQ v hvK hvQ).1
          rw [hc0, add_zero, (hOrigMid v hvK (hAllNotPl v hvK)).2.1]
          split_ifs <;> simp
        · rw [List.filter_append, List.length_append, hCap1_strad0, add_zero]
          exact hStrad1
      · refine hLexCaseI _ hSadInK_2 (fun v hvK => ?_) ?_
        · rw [hMidAppend]
          have hc0 : surfMidTriCount D_dep eVertical v = 0 := by
            by_cases hvQ : v = Q; rw [hvQ]; exact hCapQ0.2; exact (hCap0_of_neQ v hvK hvQ).2
          rw [hc0, add_zero, (hOrigMid v hvK (hAllNotPl v hvK)).2.2]
          split_ifs <;> simp
        · rw [List.filter_append, List.length_append, hCap2_strad0, add_zero]
          exact hStrad2

  exact ⟨fun k hk => ⟨(hZ_root_full k hk).1, (hZ_root_full k hk).2.1⟩,
    fun k hk => ⟨(hZ_act_full k hk).1, (hZ_act_full k hk).2.1⟩,
    hGen_K1, hLexBoth.1, hGen_K2, hLexBoth.2⟩


theorem slanted_collar_trim_and_complexity_drop : ∀ (K : List (R3 × R3 × R3)) (Q : R3) (W_γ : List R3) (S₁_open S₂_open : Set R3)
      (u_lo u_hi : Fin W_γ.length → R3)
      (ear_idx : List (Fin (W_γ.map projXY).length × Fin (W_γ.map projXY).length × Fin (W_γ.map projXY).length))
      (rk : Fin (W_γ.map projXY).length → ℕ),
      IsConformingTriList K →
      IsGenericHeightDir K eVertical →
      0 < sphereSaddleMult K eVertical →
      (∀ v ∈ surfVertFinset K,
        ∃ lk : List R3,
          3 ≤ lk.length ∧
          lk.Nodup ∧
          (∀ u ∈ lk, u ∈ surfVertFinset K ∧ u ≠ v) ∧
          surfMidTriCount K eVertical v =
            ((List.finRange lk.length).filter (fun i =>
              @decide ((lk[i.val]'i.isLt) 2 < v 2 ↔
                v 2 < (lk[(i.val + 1) % lk.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) 2)
                (Classical.propDecidable _))).length) →
      SaddleSliceSpec K Q W_γ S₁_open S₂_open →
      (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q →
        u_lo k ∈ surfVertFinset K ∧
        u_hi k ∈ surfVertFinset K ∧
        (u_lo k) 2 < Q 2 ∧
        Q 2 < (u_hi k) 2 ∧
        W_γ[k.val]'k.isLt ∈ openSegment ℝ (u_lo k) (u_hi k) ∧
        (∀ t ∈ K, W_γ[k.val]'k.isLt ∈ surfTriHull t ↔
          u_lo k ∈ surfTriVerts t ∧ u_hi k ∈ surfTriVerts t)) →
      EarShellSpec (W_γ.map projXY) ear_idx rk →
      ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) δ₁,
        ∃ (U₁_plus U₂_plus U₁_trim U₂_trim D_elev D_dep : List (R3 × R3 × R3))
          (V_γ_hi V_γ_lo : List R3)
          (z_dep z_elev : Fin W_γ.length → ℝ),
          SlantedCollarSpec K Q W_γ u_lo u_hi
            (ear_idx.map (castTriIdx (le_of_eq (List.length_map _)))) δ
            U₁_plus U₂_plus U₁_trim U₂_trim D_elev D_dep V_γ_hi V_γ_lo z_dep z_elev :=
by
  classical
  intro K Q W_γ S₁_open S₂_open u_lo u_hi ear_idx rk
    hConfK hGenK hPosMult _hLinks hSlice hStrad_u hEar

  have hInnerMkR3 : ∀ (a b c : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 a b c) x = a * x 0 + b * x 1 + c * x 2 := by
    intro a b c x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring
  have hEz_inner : ∀ x : R3, inner ℝ eVertical x = x 2 := by
    intro x
    simpa [eVertical] using hInnerMkR3 0 0 1 x

  have hColMono : ∀ {S T : Set R3}, S ⊆ T → Collinear ℝ T → Collinear ℝ S := by
    intro S T hST hCol
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hCol ⊢
    rcases hCol with ⟨p₀, v, hp⟩
    exact ⟨p₀, v, fun p hpS => hp p (hST hpS)⟩

  have hSliceCopy : SaddleSliceSpec K Q W_γ S₁_open S₂_open := hSlice
  rcases hSliceCopy with ⟨hQ_sad, _, hm3, hSimpleP, _, _, _, hW_verts, _, _,
    _, _, _, _, _, _, _, _⟩

  have hQ_vert : Q ∈ surfVertFinset K := (Finset.mem_filter.mp hQ_sad).1
  have hQ_flat : Q ∈ K.flatMap surfTriVertList := by
    simpa only [surfVertFinset, List.mem_toFinset] using hQ_vert

  have hQ_in_verts_of_hull : ∀ t ∈ K, Q ∈ surfTriHull t → Q ∈ surfTriVerts t := by
    intro t ht hQhull
    obtain ⟨t_Q, ht_Q, hQ_vlist⟩ := List.mem_flatMap.mp hQ_flat
    have hQ_vtQ : Q ∈ surfTriVerts t_Q := by
      simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hQ_vlist
      simpa only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] using hQ_vlist
    have hQ_hullQ : Q ∈ surfTriHull t_Q := subset_convexHull ℝ (surfTriVerts t_Q) hQ_vtQ
    have hQ_inter : Q ∈ convexHull ℝ (surfTriVerts t ∩ surfTriVerts t_Q) := by
      rw [← hConfK.2.2.2 t ht t_Q ht_Q]
      exact ⟨hQhull, hQ_hullQ⟩
    by_contra hNot
    have hCol_tQ : Collinear ℝ (surfTriVerts t_Q) := by
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hQ_vtQ
      rcases hQ_vtQ with hQ1 | hQ2 | hQ3
      · have hSub : surfTriVerts t ∩ surfTriVerts t_Q ⊆ ({t_Q.2.1, t_Q.2.2} : Set R3) := by
          rintro x ⟨hxt, hxtQ⟩
          simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hxtQ
          rcases hxtQ with hx1 | hx2 | hx3
          · exfalso; exact hNot (hQ1 ▸ hx1 ▸ hxt)
          · simp [hx2]
          · simp [hx3]
        have hAff : Q ∈ affineSpan ℝ ({t_Q.2.1, t_Q.2.2} : Set R3) :=
          convexHull_subset_affineSpan _ (convexHull_mono hSub hQ_inter)
        simpa only [surfTriVerts, ← hQ1] using collinear_insert_of_mem_affineSpan_pair hAff
      · have hSub : surfTriVerts t ∩ surfTriVerts t_Q ⊆ ({t_Q.1, t_Q.2.2} : Set R3) := by
          rintro x ⟨hxt, hxtQ⟩
          simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hxtQ
          rcases hxtQ with hx1 | hx2 | hx3
          · simp [hx1]
          · exfalso; exact hNot (hQ2 ▸ hx2 ▸ hxt)
          · simp [hx3]
        have hAff : Q ∈ affineSpan ℝ ({t_Q.1, t_Q.2.2} : Set R3) :=
          convexHull_subset_affineSpan _ (convexHull_mono hSub hQ_inter)
        have hCol := collinear_insert_of_mem_affineSpan_pair hAff
        have hSetEq : ({Q, t_Q.1, t_Q.2.2} : Set R3) = surfTriVerts t_Q := by
          ext z; simp [surfTriVerts, hQ2]; tauto
        rwa [hSetEq] at hCol
      · have hSub : surfTriVerts t ∩ surfTriVerts t_Q ⊆ ({t_Q.1, t_Q.2.1} : Set R3) := by
          rintro x ⟨hxt, hxtQ⟩
          simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hxtQ
          rcases hxtQ with hx1 | hx2 | hx3
          · simp [hx1]
          · simp [hx2]
          · exfalso; exact hNot (hQ3 ▸ hx3 ▸ hxt)
        have hAff : Q ∈ affineSpan ℝ ({t_Q.1, t_Q.2.1} : Set R3) :=
          convexHull_subset_affineSpan _ (convexHull_mono hSub hQ_inter)
        have hCol := collinear_insert_of_mem_affineSpan_pair hAff
        have hSetEq : ({Q, t_Q.1, t_Q.2.1} : Set R3) = surfTriVerts t_Q := by
          ext z; simp [surfTriVerts, hQ3]; tauto
        rwa [hSetEq] at hCol
    exact hConfK.2.1 t_Q ht_Q hCol_tQ

  
  have hExVertNeQ : ∃ v ∈ surfVertFinset K, v ≠ Q := by
    obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil K hConfK.1
    by_contra hAll
    push_neg at hAll
    have hv1 : t₀.1 ∈ surfVertFinset K := by
      simp only [surfVertFinset, List.mem_toFinset]
      exact List.mem_flatMap.mpr ⟨t₀, ht₀, by simp [surfTriVertList]⟩
    have hv2 : t₀.2.1 ∈ surfVertFinset K := by
      simp only [surfVertFinset, List.mem_toFinset]
      exact List.mem_flatMap.mpr ⟨t₀, ht₀, by simp [surfTriVertList]⟩
    have hv3 : t₀.2.2 ∈ surfVertFinset K := by
      simp only [surfVertFinset, List.mem_toFinset]
      exact List.mem_flatMap.mpr ⟨t₀, ht₀, by simp [surfTriVertList]⟩
    have hSub : surfTriVerts t₀ ⊆ ({Q, Q} : Set R3) := by
      rintro x (rfl | rfl | rfl)
      · simp [hAll _ hv1]
      · simp [hAll _ hv2]
      · simp [hAll _ hv3]
    exact hConfK.2.1 t₀ ht₀ (hColMono hSub (collinear_pair ℝ Q Q))

  let V_other : Finset R3 := (surfVertFinset K).erase Q
  have hV_other_ne : V_other.Nonempty := by
    rcases hExVertNeQ with ⟨v, hv_mem, hv_ne⟩
    exact ⟨v, Finset.mem_erase.mpr ⟨hv_ne, hv_mem⟩⟩
  let D_vert_set : Finset ℝ := V_other.image (fun v : R3 => |v 2 - Q 2|)
  have hD_vert_ne : D_vert_set.Nonempty := hV_other_ne.image _
  let Δ_vert : ℝ := D_vert_set.min' hD_vert_ne
  have hΔ_vert_pos : 0 < Δ_vert := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨v, hv_er, rfl⟩
    obtain ⟨hv_ne, hv_mem⟩ := Finset.mem_erase.mp hv_er
    have hv_flat : v ∈ K.flatMap surfTriVertList := by
      simpa only [surfVertFinset, List.mem_toFinset] using hv_mem
    have hz_ne : v 2 ≠ Q 2 := fun hEq =>
      hv_ne (hGenK.2 v hv_flat Q hQ_flat (by rw [hEz_inner, hEz_inner, hEq]))
    exact abs_pos.mpr (sub_ne_zero.mpr hz_ne)
  have hΔ_vert_le : ∀ v ∈ surfVertFinset K, v ≠ Q → Δ_vert ≤ |v 2 - Q 2| := by
    intro v hv_mem hv_ne
    exact Finset.min'_le D_vert_set |v 2 - Q 2|
      (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hv_ne, hv_mem⟩))

  
  have h0_lt_W : 0 < W_γ.length := by omega
  let slopeAt : Fin W_γ.length → ℝ := fun k =>
    if @decide (W_γ[k.val]'k.isLt = Q) (Classical.propDecidable _) then 0
    else ‖projXY (u_hi k - u_lo k)‖ / ((u_hi k) 2 - (u_lo k) 2)
  have hSlope_nonneg : ∀ k : Fin W_γ.length, 0 ≤ slopeAt k := by
    intro k
    dsimp only [slopeAt]
    by_cases hEq : W_γ[k.val]'k.isLt = Q
    · simp [@decide_eq_true _ (Classical.propDecidable _) hEq]
    · simp only [@decide_eq_false _ (Classical.propDecidable _) hEq, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨_, _, hlo_lt, hhi_gt, _, _⟩ := hStrad_u k hEq
      exact div_nonneg (norm_nonneg _) (by linarith)
  have hUnivW_ne : (Finset.univ : Finset (Fin W_γ.length)).Nonempty :=
    ⟨⟨0, h0_lt_W⟩, Finset.mem_univ _⟩
  let S_max : ℝ := (Finset.univ : Finset (Fin W_γ.length)).sup' hUnivW_ne slopeAt
  have hS_max_nonneg : 0 ≤ S_max :=
    le_trans (hSlope_nonneg ⟨0, h0_lt_W⟩)
      (Finset.le_sup' slopeAt (Finset.mem_univ ⟨0, h0_lt_W⟩))

  
  let hWind : WindingEngineSpec := w_ray_engine_and_triangle
  let hMeisters := meisters_polygon_triangulation_and_parabola_homeo hWind
  obtain ⟨r_2d, hr_2d_pos, hCap2D⟩ :=
    perturbed_ear_cap_param_and_interior_preconn hWind hMeisters
      (W_γ.map projXY) ear_idx rk hSimpleP hEar
  obtain ⟨δ_clr, hδ_clr_pos, hClr3D⟩ :=
    slanted_cap_surface_collision_clearance K Q W_γ S₁_open S₂_open u_lo u_hi ear_idx rk
      hConfK hGenK hSlice hStrad_u hEar

  
  let δ₁ : ℝ := min (Δ_vert / 4) (min δ_clr (r_2d / (S_max + 1)))
  have hS1_pos : 0 < S_max + 1 := by linarith
  have hδ₁_pos : 0 < δ₁ :=
    lt_min (by linarith) (lt_min hδ_clr_pos (div_pos hr_2d_pos hS1_pos))

  refine ⟨δ₁, hδ₁_pos, ?_⟩
  rintro δ ⟨hδ_pos, hδ_lt1⟩
  have hδ_lt_vert : δ < Δ_vert / 4 := lt_of_lt_of_le hδ_lt1 (min_le_left _ _)
  have hδ_lt_min2 : δ < min δ_clr (r_2d / (S_max + 1)) :=
    lt_of_lt_of_le hδ_lt1 (min_le_right _ _)
  have hδ_lt_clr : δ < δ_clr := lt_of_lt_of_le hδ_lt_min2 (min_le_left _ _)
  have hδ_lt_r2d : δ * (S_max + 1) < r_2d :=
    (lt_div_iff₀ hS1_pos).mp (lt_of_lt_of_le hδ_lt_min2 (min_le_right _ _))

  have hVertSep4 : ∀ v ∈ surfVertFinset K, v ≠ Q → 4 * δ ≤ |v 2 - Q 2| := by
    intro v hv_mem hv_ne
    have h1 := hΔ_vert_le v hv_mem hv_ne
    linarith

  let z_dep : Fin W_γ.length → ℝ := collarZDep Q W_γ rk δ
  let z_elev : Fin W_γ.length → ℝ := collarZElev Q W_γ rk δ
  let wL := wLiftAtZ Q W_γ u_lo u_hi
  let ear_w := ear_idx.map (castTriIdx (le_of_eq (List.length_map _)))
  let V_γ_lo : List R3 := List.ofFn (fun k : Fin W_γ.length => wL k (z_dep k))
  let V_γ_hi : List R3 := List.ofFn (fun k : Fin W_γ.length => wL k (z_elev k))
  let D_elev : List (R3 × R3 × R3) := ear_w.map (fun t =>
    (wL t.1 (z_elev t.1), wL t.2.1 (z_elev t.2.1), wL t.2.2 (z_elev t.2.2)))
  let D_dep : List (R3 × R3 × R3) := ear_w.map (fun t =>
    (wL t.1 (z_dep t.1), wL t.2.1 (z_dep t.2.1), wL t.2.2 (z_dep t.2.2)))
  let U₁_trim := collarU1Trim K Q W_γ S₁_open u_lo u_hi z_elev
  let U₂_trim := collarU2Trim K Q W_γ S₁_open u_lo u_hi z_dep
  let U₁_plus := collarU1Plus K Q W_γ S₁_open u_lo u_hi z_dep z_elev
  let U₂_plus := collarU2Plus K Q W_γ S₁_open u_lo u_hi z_dep z_elev

  
  obtain ⟨hZ_root, hZ_act, hGen_K1, hLex_K1, hGen_K2, hLex_K2⟩ :=
    slanted_collar_height_gen_and_complexity_drop K Q W_γ S₁_open S₂_open u_lo u_hi ear_idx rk δ
      hConfK hGenK hPosMult hSlice hStrad_u hEar hδ_pos hVertSep4

  
  have hPerturbBound : ∀ (z_fn : Fin W_γ.length → ℝ),
      (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt = Q → z_fn k = Q 2) →
      (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q → |z_fn k - Q 2| < δ) →
      let V_b := List.ofFn (fun k : Fin W_γ.length => wL k (z_fn k))
      ∀ (hLen : V_b.length = (W_γ.map projXY).length) (k : Fin V_b.length),
        ‖projXY (V_b[k.val]'k.isLt) - (W_γ.map projXY)[k.val]'(hLen ▸ k.isLt)‖ < r_2d := by
    intro z_fn hz_root hz_act V_b hLen k
    have hkW : k.val < W_γ.length := by simpa [V_b] using k.isLt
    let kw : Fin W_γ.length := ⟨k.val, hkW⟩
    have hVb_k : V_b[k.val]'k.isLt = wL kw (z_fn kw) := by simp [V_b, kw]
    have hPk : (W_γ.map projXY)[k.val]'(hLen ▸ k.isLt) = projXY (W_γ[kw.val]'kw.isLt) := by
      simp [kw]
    rw [hVb_k, hPk]
    by_cases hEqQ : W_γ[kw.val]'kw.isLt = Q
    · have hwL_Q : wL kw (z_fn kw) = Q := by
        dsimp only [wL, wLiftAtZ]
        simp [@decide_eq_true _ (Classical.propDecidable _) hEqQ]
      rw [hwL_Q, hEqQ, sub_self, norm_zero]
      exact hr_2d_pos
    · obtain ⟨_, _, hlo_lt, hhi_gt, hopen_k, _⟩ := hStrad_u kw hEqQ
      have hd_pos : 0 < (u_hi kw) 2 - (u_lo kw) 2 := by linarith
      have hd_ne : (u_hi kw) 2 - (u_lo kw) 2 ≠ 0 := ne_of_gt hd_pos
      rw [openSegment_eq_image₂] at hopen_k
      rcases hopen_k with ⟨⟨a, b⟩, ⟨_, _, hab⟩, hWk_comb⟩
      dsimp only at hab hWk_comb
      have hWk_z : a * (u_lo kw) 2 + b * (u_hi kw) 2 = Q 2 := by
        calc a * (u_lo kw) 2 + b * (u_hi kw) 2
            = (a • u_lo kw + b • u_hi kw) 2 := rfl
          _ = (W_γ[kw.val]'kw.isLt) 2 := by rw [hWk_comb]
          _ = Q 2 := (hW_verts kw).1
      have ha_eq : a = ((u_hi kw) 2 - Q 2) / ((u_hi kw) 2 - (u_lo kw) 2) := by
        rw [eq_div_iff hd_ne]
        linear_combination ((u_hi kw) 2) * hab - hWk_z
      have hb_eq : b = (Q 2 - (u_lo kw) 2) / ((u_hi kw) 2 - (u_lo kw) 2) := by
        rw [eq_div_iff hd_ne]
        linear_combination hWk_z - ((u_lo kw) 2) * hab
      have hDiffXY : projXY (wL kw (z_fn kw)) - projXY (W_γ[kw.val]'kw.isLt) =
          ((z_fn kw - Q 2) / ((u_hi kw) 2 - (u_lo kw) 2)) • projXY (u_hi kw - u_lo kw) := by
        have hdec : @decide (W_γ[kw.val]'kw.isLt = Q) (Classical.propDecidable _) = false :=
          @decide_eq_false _ (Classical.propDecidable _) hEqQ
        have hwL_eq : wL kw (z_fn kw) =
            (((u_hi kw) 2 - z_fn kw) / ((u_hi kw) 2 - (u_lo kw) 2)) • u_lo kw +
            ((z_fn kw - (u_lo kw) 2) / ((u_hi kw) 2 - (u_lo kw) 2)) • u_hi kw := by
          dsimp only [wL, wLiftAtZ]
          simp [hdec]
        rw [hwL_eq, ← hWk_comb, ha_eq, hb_eq]
        ext <;> simp only [projXY, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
          PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;>
          (field_simp [hd_ne]; ring)
      have hSlope_eq : ‖projXY (u_hi kw - u_lo kw)‖ / ((u_hi kw) 2 - (u_lo kw) 2) = slopeAt kw := by
        dsimp only [slopeAt]
        simp [@decide_eq_false _ (Classical.propDecidable _) hEqQ]
      have hSlope_le : slopeAt kw ≤ S_max :=
        Finset.le_sup' slopeAt (Finset.mem_univ kw)
      have hAbs_lt : |z_fn kw - Q 2| < δ := hz_act kw hEqQ
      rw [hDiffXY, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hd_pos,
        div_mul_eq_mul_div, mul_div_assoc, hSlope_eq]
      calc |z_fn kw - Q 2| * slopeAt kw
          ≤ |z_fn kw - Q 2| * S_max :=
            mul_le_mul_of_nonneg_left hSlope_le (abs_nonneg _)
        _ ≤ δ * S_max :=
            mul_le_mul_of_nonneg_right (le_of_lt hAbs_lt) hS_max_nonneg
        _ < δ * (S_max + 1) := by linarith
        _ < r_2d := hδ_lt_r2d

  have hLen_lo : V_γ_lo.length = (W_γ.map projXY).length := by simp [V_γ_lo]
  have hLen_hi : V_γ_hi.length = (W_γ.map projXY).length := by simp [V_γ_hi]

  have hCapEq : ∀ (z_fn : Fin W_γ.length → ℝ)
      (hLen : (List.ofFn (fun k : Fin W_γ.length => wL k (z_fn k))).length = (W_γ.map projXY).length),
      let V_b := List.ofFn (fun k : Fin W_γ.length => wL k (z_fn k))
      let ear_v := ear_idx.map (castTriIdx (le_of_eq hLen.symm))
      ear_v.map (fun t => (V_b[t.1.val]'t.1.isLt, V_b[t.2.1.val]'t.2.1.isLt, V_b[t.2.2.val]'t.2.2.isLt)) =
        ear_w.map (fun t => (wL t.1 (z_fn t.1), wL t.2.1 (z_fn t.2.1), wL t.2.2 (z_fn t.2.2))) := by
    intro z_fn hLen
    apply List.ext_getElem
    · simp [ear_w]
    · intro n h1 h2
      simp [ear_w, castTriIdx]

  
  have hCap_lo_raw := hCap2D V_γ_lo hLen_lo
    (hPerturbBound z_dep (fun k hk => (hZ_root k hk).1)
      (fun k hk => abs_lt.mpr ⟨by linarith [(hZ_act k hk).1.1], by linarith [(hZ_act k hk).1.2]⟩)
      hLen_lo)
  dsimp only at hCap_lo_raw
  rw [hCapEq z_dep hLen_lo] at hCap_lo_raw
  obtain ⟨_, hSimp_lo, hParam_lo, hConf_Ddep, hSub_lo_Ddep, hNe_Ddep, hPre_Ddep, hEdgeInt_lo⟩ :=
    hCap_lo_raw

  have hCap_hi_raw := hCap2D V_γ_hi hLen_hi
    (hPerturbBound z_elev (fun k hk => (hZ_root k hk).2)
      (fun k hk => abs_lt.mpr ⟨by linarith [(hZ_act k hk).2.1], by linarith [(hZ_act k hk).2.2]⟩)
      hLen_hi)
  dsimp only at hCap_hi_raw
  rw [hCapEq z_elev hLen_hi] at hCap_hi_raw
  obtain ⟨_, hSimp_hi, hParam_hi, hConf_Delev, hSub_hi_Delev, hNe_Delev, hPre_Delev, hEdgeInt_hi⟩ :=
    hCap_hi_raw

  
  obtain ⟨hInt_Ddep_K, hNonSlice_lo, hSliceInt_lo⟩ :=
    hClr3D δ ⟨hδ_pos, hδ_lt_clr⟩ z_dep
      (fun k hk => (hZ_root k hk).1)
      (Or.inl fun k hk => (hZ_act k hk).1)
      hSub_lo_Ddep

  obtain ⟨hInt_Delev_K, hNonSlice_hi, hSliceInt_hi⟩ :=
    hClr3D δ ⟨hδ_pos, hδ_lt_clr⟩ z_elev
      (fun k hk => (hZ_root k hk).2)
      (Or.inr fun k hk => (hZ_act k hk).2)
      hSub_hi_Delev

  
  obtain ⟨hCarK_1, hCarK_2, hConf_P1, hConf_P2, hInt1_pn, hInt2_pn,
      hNe_P1, hPre_P1, hNe_U2o, hPre_U2o, hNe_P2, hPre_P2, hNe_U1o, hPre_U1o,
      hSliceSubA, hNormLift, hNormK, hFixedWalls⟩ :=
    slanted_hemisphere_trim_walls_and_norm_guard K Q W_γ S₁_open S₂_open u_lo u_hi δ z_dep z_elev
      hConfK hGenK hSlice hStrad_u hδ_pos hVertSep4 hZ_root hZ_act

  
  have hTwoPtHullInter : ∀ (a b : R3) (S₁ S₂ : Set R3),
      S₁ ⊆ ({a, b} : Set R3) → S₂ ⊆ ({a, b} : Set R3) →
      convexHull ℝ S₁ ∩ convexHull ℝ S₂ = convexHull ℝ (S₁ ∩ S₂) := by
    intro a b S₁ S₂ hS₁ hS₂
    have hClass : ∀ S : Set R3, S ⊆ ({a, b} : Set R3) →
        S = ∅ ∨ S = ({a, b} : Set R3) ∨ (∃ u : R3, S = {u}) := by
      intro S hS
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
      · right; left
        apply Set.Subset.antisymm hS
        rintro x (rfl | rfl) <;> assumption
      · right; right; refine ⟨a, Set.Subset.antisymm ?_ (by rintro x rfl; exact ha)⟩
        intro x hx
        rcases hS hx with rfl | rfl
        · rfl
        · exfalso; exact hb hx
      · right; right; refine ⟨b, Set.Subset.antisymm ?_ (by rintro x rfl; exact hb)⟩
        intro x hx
        rcases hS hx with rfl | rfl
        · exfalso; exact ha hx
        · rfl
      · left
        rw [Set.eq_empty_iff_forall_notMem]
        intro x hx
        rcases hS hx with rfl | rfl
        · exact ha hx
        · exact hb hx
    apply Set.Subset.antisymm
    · rintro x ⟨hx1, hx2⟩
      rcases hClass S₁ hS₁ with rfl | rfl | ⟨u, rfl⟩
      · rw [convexHull_empty] at hx1; exact False.elim hx1
      · rwa [Set.inter_eq_right.mpr hS₂]
      · rcases hClass S₂ hS₂ with rfl | rfl | ⟨v, rfl⟩
        · rw [convexHull_empty] at hx2; exact False.elim hx2
        · rwa [Set.inter_eq_left.mpr hS₁]
        · rw [convexHull_singleton] at hx1 hx2
          exact subset_convexHull ℝ _ ⟨by simp [hx1], by simp [hx2]⟩
    · exact Set.subset_inter
        (convexHull_mono Set.inter_subset_left)
        (convexHull_mono Set.inter_subset_right)

  
  have hQ_in_cap_verts : ∀ (z_fn : Fin W_γ.length → ℝ) (σ : ℝ),
      (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt = Q → z_fn k = Q 2) →
      (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q → 0 < σ * (z_fn k - Q 2)) →
      ∀ Δ ∈ ear_w.map (fun t => (wL t.1 (z_fn t.1), wL t.2.1 (z_fn t.2.1), wL t.2.2 (z_fn t.2.2))),
        Q ∈ surfTriHull Δ → Q ∈ surfTriVerts Δ := by
    intro z_fn σ hz_r hz_s Δ hΔ hQ_in
    have hwL_prop : ∀ k : Fin W_γ.length,
        0 ≤ σ * ((wL k (z_fn k)) 2 - Q 2) ∧
        (σ * ((wL k (z_fn k)) 2 - Q 2) = 0 → wL k (z_fn k) = Q) := by
      intro k
      by_cases hEqQ : W_γ[k.val]'k.isLt = Q
      · have hw : wL k (z_fn k) = Q := by
          dsimp only [wL, wLiftAtZ]
          simp [@decide_eq_true _ (Classical.propDecidable _) hEqQ]
        rw [hw, sub_self, mul_zero]
        exact ⟨le_rfl, fun _ => rfl⟩
      · obtain ⟨_, _, hlo_lt, hhi_gt, _, _⟩ := hStrad_u k hEqQ
        have hd_ne : (u_hi k) 2 - (u_lo k) 2 ≠ 0 := by linarith
        have hw_z : (wL k (z_fn k)) 2 = z_fn k := by
          dsimp only [wL, wLiftAtZ]
          simp only [@decide_eq_false _ (Classical.propDecidable _) hEqQ,
            Bool.false_eq_true, ↓reduceIte]
          change (((u_hi k) 2 - z_fn k) / ((u_hi k) 2 - (u_lo k) 2)) * (u_lo k) 2 +
            ((z_fn k - (u_lo k) 2) / ((u_hi k) 2 - (u_lo k) 2)) * (u_hi k) 2 = z_fn k
          field_simp [hd_ne]; ring
        rw [hw_z]
        have hpos := hz_s k hEqQ
        exact ⟨le_of_lt hpos, fun h0 => absurd h0 (ne_of_gt hpos)⟩
    rcases List.mem_map.mp hΔ with ⟨t, _, rfl⟩
    let v₁ := wL t.1 (z_fn t.1)
    let v₂ := wL t.2.1 (z_fn t.2.1)
    let v₃ := wL t.2.2 (z_fn t.2.2)
    let B3 : Set R3 := {y : R3 | ∃ a₁ a₂ a₃ : ℝ,
      0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧ a₁ + a₂ + a₃ = 1 ∧ y = a₁ • v₁ + a₂ • v₂ + a₃ • v₃}
    have hSubB : ({v₁, v₂, v₃} : Set R3) ⊆ B3 := by
      rintro v (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    have hConvB : Convex ℝ B3 := by
      rintro x₁ ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, has, rfl⟩
        x₂ ⟨b₁, b₂, b₃, hb₁, hb₂, hb₃, hbs, rfl⟩ a b ha hb hab
      refine ⟨a * a₁ + b * b₁, a * a₂ + b * b₂, a * a₃ + b * b₃,
        by positivity, by positivity, by positivity, by nlinarith, ?_⟩
      ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    obtain ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, hasum, hQ_eq⟩ := convexHull_min hSubB hConvB hQ_in
    have hQz : Q 2 = a₁ * v₁ 2 + a₂ * v₂ 2 + a₃ * v₃ 2 := by
      calc Q 2 = (a₁ • v₁ + a₂ • v₂ + a₃ • v₃) 2 := by rw [← hQ_eq]
        _ = a₁ * v₁ 2 + a₂ * v₂ 2 + a₃ * v₃ 2 := rfl
    obtain ⟨hp1, hq1⟩ := hwL_prop t.1
    obtain ⟨hp2, hq2⟩ := hwL_prop t.2.1
    obtain ⟨hp3, hq3⟩ := hwL_prop t.2.2
    have hnn1 : 0 ≤ a₁ * (σ * (v₁ 2 - Q 2)) := mul_nonneg ha₁ hp1
    have hnn2 : 0 ≤ a₂ * (σ * (v₂ 2 - Q 2)) := mul_nonneg ha₂ hp2
    have hnn3 : 0 ≤ a₃ * (σ * (v₃ 2 - Q 2)) := mul_nonneg ha₃ hp3
    have hSum0 : a₁ * (σ * (v₁ 2 - Q 2)) + a₂ * (σ * (v₂ 2 - Q 2)) + a₃ * (σ * (v₃ 2 - Q 2)) = 0 := by
      linear_combination σ * (hQz.symm - (Q 2) * hasum)
    by_cases h1pos : 0 < a₁
    · have h0 : σ * (v₁ 2 - Q 2) = 0 :=
        (mul_eq_zero.mp (by linarith : a₁ * (σ * (v₁ 2 - Q 2)) = 0)).resolve_left (ne_of_gt h1pos)
      simp [surfTriVerts, (hq1 h0).symm]
    · by_cases h2pos : 0 < a₂
      · have h0 : σ * (v₂ 2 - Q 2) = 0 :=
          (mul_eq_zero.mp (by linarith : a₂ * (σ * (v₂ 2 - Q 2)) = 0)).resolve_left (ne_of_gt h2pos)
        simp [surfTriVerts, (hq2 h0).symm]
      · have h3pos : 0 < a₃ := by linarith
        have h0 : σ * (v₃ 2 - Q 2) = 0 :=
          (mul_eq_zero.mp (by linarith : a₃ * (σ * (v₃ 2 - Q 2)) = 0)).resolve_left (ne_of_gt h3pos)
        simp [surfTriVerts, (hq3 h0).symm]

  
  
  have hClassifyU : ∀ A : R3 × R3 × R3,
      A ∈ U₁_plus ++ U₂_trim ∨ A ∈ U₂_plus ++ U₁_trim →
      (A ∈ nonSliceTris K W_γ ∨
       ∃ k : Fin W_γ.length,
         A ∈ upperSliceTrisAt Q W_γ u_lo u_hi z_elev k ++
             stripSliceTrisAt Q W_γ u_lo u_hi z_dep z_elev k ++
             lowerSliceTrisAt Q W_γ u_lo u_hi z_dep k) ∧
      surfTriHull A ⊆ surfCarrier K := by
    intro A hMem
    have hInPieces :
        A ∈ nonSliceTris1 K W_γ S₁_open ∨
        A ∈ nonSliceTris2 K W_γ S₁_open ∨
        A ∈ (List.finRange W_γ.length).flatMap (upperSliceTrisAt Q W_γ u_lo u_hi z_elev) ∨
        A ∈ (List.finRange W_γ.length).flatMap (lowerSliceTrisAt Q W_γ u_lo u_hi z_dep) ∨
        A ∈ (List.finRange W_γ.length).flatMap (stripSliceTrisAt Q W_γ u_lo u_hi z_dep z_elev) := by
      dsimp only [U₁_plus, U₂_plus, U₁_trim, U₂_trim, collarU1Plus, collarU2Plus,
        collarU1Trim, collarU2Trim, collarStripTris] at hMem
      simp only [List.mem_append] at hMem
      tauto
    have hCase : A ∈ nonSliceTris K W_γ ∨
        ∃ k : Fin W_γ.length,
          A ∈ upperSliceTrisAt Q W_γ u_lo u_hi z_elev k ++
              stripSliceTrisAt Q W_γ u_lo u_hi z_dep z_elev k ++
              lowerSliceTrisAt Q W_γ u_lo u_hi z_dep k := by
      rcases hInPieces with h1 | h2 | h3 | h4 | h5
      · exact Or.inl (List.mem_filter.mp h1).1
      · exact Or.inl (List.mem_filter.mp h2).1
      · rcases List.mem_flatMap.mp h3 with ⟨k, _, hk⟩
        exact Or.inr ⟨k, by simp [hk]⟩
      · rcases List.mem_flatMap.mp h4 with ⟨k, _, hk⟩
        exact Or.inr ⟨k, by simp [hk]⟩
      · rcases List.mem_flatMap.mp h5 with ⟨k, _, hk⟩
        exact Or.inr ⟨k, by simp [hk]⟩
    refine ⟨hCase, ?_⟩
    rcases hCase with hNS | ⟨k, hkA⟩
    · have hAK : A ∈ K := (List.mem_filter.mp hNS).1
      intro x hx
      simp only [surfCarrier, Set.mem_iUnion]
      exact ⟨A, hAK, hx⟩
    · obtain ⟨⟨t, htK, _, hSubt⟩, _, _⟩ := hSliceSubA k A hkA
      intro x hx
      simp only [surfCarrier, Set.mem_iUnion]
      exact ⟨t, htK, hSubt hx⟩

  
  have hBuildCapConf : ∀ (U : List (R3 × R3 × R3)) (z_fn : Fin W_γ.length → ℝ)
      (hLen_b : (List.ofFn (fun k : Fin W_γ.length => wL k (z_fn k))).length = (W_γ.map projXY).length),
      let V_b := List.ofFn (fun k : Fin W_γ.length => wL k (z_fn k))
      let ear_v := ear_idx.map (castTriIdx (le_of_eq hLen_b.symm))
      let D_c := ear_w.map (fun t => (wL t.1 (z_fn t.1), wL t.2.1 (z_fn t.2.1), wL t.2.2 (z_fn t.2.2)))
      (∀ t ∈ U, ¬ Collinear ℝ (surfTriVerts t)) →
      List.Pairwise (fun t₁ t₂ => Disjoint (surfTriOpen t₁) (surfTriOpen t₂)) U →
      (∀ t₁ ∈ U, ∀ t₂ ∈ U,
        surfTriHull t₁ ∩ surfTriHull t₂ = convexHull ℝ (surfTriVerts t₁ ∩ surfTriVerts t₂)) →
      (∀ A ∈ U, A ∈ U₁_plus ++ U₂_trim ∨ A ∈ U₂_plus ++ U₁_trim) →
      IsConformingTriList D_c →
      surfCarrier D_c ∩ surfCarrier K = plEdgeUnion V_b →
      (∀ t ∈ nonSliceTris K W_γ, surfTriHull t ∩ plEdgeUnion V_b ⊆ {Q}) →
      (∀ k : Fin W_γ.length, ∀ t ∈ K,
        let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
        segment ℝ (W_γ[k.val]'k.isLt) (W_γ[kn.val]'kn.isLt) ⊆ surfTriHull t →
        surfTriHull t ∩ plEdgeUnion V_b = segment ℝ (wL k (z_fn k)) (wL kn (z_fn kn))) →
      (∀ Δ ∈ D_c, Q ∈ surfTriHull Δ → Q ∈ surfTriVerts Δ) →
      (∀ t ∈ ear_v, ∀ j : Fin V_b.length,
        let jn : Fin V_b.length := ⟨(j.val + 1) % V_b.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
        surfTriHull (V_b[t.1.val]'t.1.isLt, V_b[t.2.1.val]'t.2.1.isLt, V_b[t.2.2.val]'t.2.2.isLt) ∩
          segment ℝ (V_b[j.val]'j.isLt) (V_b[jn.val]'jn.isLt) =
        convexHull ℝ
          (({V_b[t.1.val]'t.1.isLt, V_b[t.2.1.val]'t.2.1.isLt, V_b[t.2.2.val]'t.2.2.isLt} : Set R3) ∩
           {V_b[j.val]'j.isLt, V_b[jn.val]'jn.isLt})) →
      (∀ k : Fin W_γ.length,
        let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
        ∀ A ∈ upperSliceTrisAt Q W_γ u_lo u_hi z_elev k ++
            stripSliceTrisAt Q W_γ u_lo u_hi z_dep z_elev k ++
            lowerSliceTrisAt Q W_γ u_lo u_hi z_dep k,
          surfTriHull A ∩ segment ℝ (wL k (z_fn k)) (wL kn (z_fn kn)) =
            convexHull ℝ (surfTriVerts A ∩ {wL k (z_fn k), wL kn (z_fn kn)})) →
      IsConformingTriList (U ++ D_c) := by
    intro U z_fn hLen_b V_b ear_v D_c
      hNonColU hPairU hInterU hSubU hConfDc hIntDcK hNS_Vb hSlice_Vb hQ_Dc hCapSegInt hASegInt
    have hCapSegInt' : ∀ Δ ∈ D_c, ∀ k : Fin W_γ.length,
        let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
        surfTriHull Δ ∩ segment ℝ (wL k (z_fn k)) (wL kn (z_fn kn)) =
          convexHull ℝ (surfTriVerts Δ ∩ {wL k (z_fn k), wL kn (z_fn kn)}) := by
      intro Δ hΔ k kn
      have hEqList : D_c = ear_v.map (fun t =>
          (V_b[t.1.val]'t.1.isLt, V_b[t.2.1.val]'t.2.1.isLt, V_b[t.2.2.val]'t.2.2.isLt)) :=
        (hCapEq z_fn hLen_b).symm
      rw [hEqList] at hΔ
      rcases List.mem_map.mp hΔ with ⟨t, ht, rfl⟩
      have hk_vb : k.val < V_b.length := by simp [V_b, k.isLt]
      let jb : Fin V_b.length := ⟨k.val, hk_vb⟩
      have hjb : V_b[jb.val]'jb.isLt = wL k (z_fn k) := by simp [V_b, jb]
      have hjnb : V_b[(jb.val + 1) % V_b.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jb.isLt)) =
          wL kn (z_fn kn) := by simp [V_b, jb, kn]
      have hSpec := hCapSegInt t ht jb
      simpa only [surfTriVerts, hjb, hjnb] using hSpec
    have hCrossHull : ∀ A ∈ U, ∀ Δ ∈ D_c,
        surfTriHull A ∩ surfTriHull Δ = convexHull ℝ (surfTriVerts A ∩ surfTriVerts Δ) := by
      intro A hAU Δ hΔ
      apply Set.Subset.antisymm
      · intro x ⟨hxA, hxΔ⟩
        obtain ⟨hCaseA, hSubAK⟩ := hClassifyU A (hSubU A hAU)
        have hxCarDc : x ∈ surfCarrier D_c := by
          simp only [surfCarrier, Set.mem_iUnion]
          exact ⟨Δ, hΔ, hxΔ⟩
        have hxVb : x ∈ plEdgeUnion V_b := by
          rw [← hIntDcK]
          exact ⟨hxCarDc, hSubAK hxA⟩
        rcases hCaseA with hANS | ⟨k, hkA⟩
        · have hxQ : x = Q := Set.mem_singleton_iff.mp (hNS_Vb A hANS ⟨hxA, hxVb⟩)
          rw [hxQ] at hxA hxΔ ⊢
          have hAK : A ∈ K := (List.mem_filter.mp hANS).1
          have hQA : Q ∈ surfTriVerts A := hQ_in_verts_of_hull A hAK hxA
          have hQΔ : Q ∈ surfTriVerts Δ := hQ_Dc Δ hΔ hxΔ
          exact subset_convexHull ℝ _ ⟨hQA, hQΔ⟩
        · obtain ⟨⟨t, htK, hSegt, hSubAt⟩, _, _⟩ := hSliceSubA k A hkA
          have hxSeg : x ∈ segment ℝ (wL k (z_fn k))
              (wL ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
                (z_fn ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩)) := by
            rw [← hSlice_Vb k t htK hSegt]
            exact ⟨hSubAt hxA, hxVb⟩
          let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
          have hx1 : x ∈ convexHull ℝ (surfTriVerts A ∩ {wL k (z_fn k), wL kn (z_fn kn)}) := by
            rw [← hASegInt k A hkA]
            exact ⟨hxA, hxSeg⟩
          have hx2 : x ∈ convexHull ℝ (surfTriVerts Δ ∩ {wL k (z_fn k), wL kn (z_fn kn)}) := by
            rw [← hCapSegInt' Δ hΔ k]
            exact ⟨hxΔ, hxSeg⟩
          have hx12 : x ∈ convexHull ℝ
              ((surfTriVerts A ∩ {wL k (z_fn k), wL kn (z_fn kn)}) ∩
               (surfTriVerts Δ ∩ {wL k (z_fn k), wL kn (z_fn kn)})) := by
            rw [← hTwoPtHullInter (wL k (z_fn k)) (wL kn (z_fn kn)) _ _
              Set.inter_subset_right Set.inter_subset_right]
            exact ⟨hx1, hx2⟩
          have hSubVerts :
              (surfTriVerts A ∩ {wL k (z_fn k), wL kn (z_fn kn)}) ∩
                (surfTriVerts Δ ∩ {wL k (z_fn k), wL kn (z_fn kn)}) ⊆
              surfTriVerts A ∩ surfTriVerts Δ :=
            fun y hy => ⟨hy.1.1, hy.2.1⟩
          exact convexHull_mono hSubVerts hx12
      · exact convexHull_min
          (fun y hy => ⟨subset_convexHull ℝ _ hy.1, subset_convexHull ℝ _ hy.2⟩)
          ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _))
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hNil
      exact hConfDc.1 (List.append_eq_nil_iff.mp hNil).2
    · intro t ht
      rcases List.mem_append.mp ht with htU | htDc
      · exact hNonColU t htU
      · exact hConfDc.2.1 t htDc
    · rw [List.pairwise_append]
      refine ⟨hPairU, hConfDc.2.2.1, ?_⟩
      intro A hAU Δ hΔ
      rw [Set.disjoint_left]
      rintro x ⟨hxA_hull, _⟩ ⟨hxΔ_hull, hxΔ_not_edges⟩
      obtain ⟨_, hSubAK⟩ := hClassifyU A (hSubU A hAU)
      have hxCarDc : x ∈ surfCarrier D_c := by
        simp only [surfCarrier, Set.mem_iUnion]
        exact ⟨Δ, hΔ, hxΔ_hull⟩
      have hxVb : x ∈ plEdgeUnion V_b := by
        rw [← hIntDcK]
        exact ⟨hxCarDc, hSubAK hxA_hull⟩
      simp only [plEdgeUnion, Set.mem_iUnion] at hxVb
      rcases hxVb with ⟨j, hxj⟩
      have hjW : j.val < W_γ.length := by simpa [V_b] using j.isLt
      let kw : Fin W_γ.length := ⟨j.val, hjW⟩
      let knw : Fin W_γ.length := ⟨(kw.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt kw.isLt)⟩
      have hVj : V_b[j.val]'j.isLt = wL kw (z_fn kw) := by simp [V_b, kw]
      have hVjn : V_b[(j.val + 1) % V_b.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
          wL knw (z_fn knw) := by simp [V_b, kw, knw]
      rw [hVj, hVjn] at hxj
      have hxCapSeg : x ∈ convexHull ℝ (surfTriVerts Δ ∩ {wL kw (z_fn kw), wL knw (z_fn knw)}) := by
        rw [← hCapSegInt' Δ hΔ kw]
        exact ⟨hxΔ_hull, hxj⟩
      let S := surfTriVerts Δ ∩ {wL kw (z_fn kw), wL knw (z_fn knw)}
      have hNotAll3 : ¬ (Δ.1 ∈ S ∧ Δ.2.1 ∈ S ∧ Δ.2.2 ∈ S) := by
        rintro ⟨h1, h2, h3⟩
        have hSubPair : surfTriVerts Δ ⊆ ({wL kw (z_fn kw), wL knw (z_fn knw)} : Set R3) := by
          rintro y (rfl | rfl | rfl)
          · exact h1.2
          · exact h2.2
          · exact h3.2
        exact hConfDc.2.1 Δ hΔ (hColMono hSubPair (collinear_pair ℝ _ _))
      apply hxΔ_not_edges
      unfold surfTriEdges
      by_cases h1 : Δ.1 ∈ S
      · by_cases h2 : Δ.2.1 ∈ S
        · have h3 : Δ.2.2 ∉ S := fun h3 => hNotAll3 ⟨h1, h2, h3⟩
          have hSub12 : S ⊆ ({Δ.1, Δ.2.1} : Set R3) := by
            rintro y ⟨hyΔ, hyP⟩
            rcases hyΔ with rfl | rfl | rfl
            · simp
            · simp
            · exfalso; exact h3 ⟨by simp [surfTriVerts], hyP⟩
          have hxSeg12 : x ∈ segment ℝ Δ.1 Δ.2.1 := by
            rw [← convexHull_pair]
            exact convexHull_mono hSub12 hxCapSeg
          exact Or.inl (Or.inl hxSeg12)
        · have hSub31 : S ⊆ ({Δ.2.2, Δ.1} : Set R3) := by
            rintro y ⟨hyΔ, hyP⟩
            rcases hyΔ with rfl | rfl | rfl
            · simp
            · exfalso; exact h2 ⟨by simp [surfTriVerts], hyP⟩
            · simp
          have hxSeg31 : x ∈ segment ℝ Δ.2.2 Δ.1 := by
            rw [← convexHull_pair]
            exact convexHull_mono hSub31 hxCapSeg
          exact Or.inr hxSeg31
      · have hSub23 : S ⊆ ({Δ.2.1, Δ.2.2} : Set R3) := by
          rintro y ⟨hyΔ, hyP⟩
          rcases hyΔ with rfl | rfl | rfl
          · exfalso; exact h1 ⟨by simp [surfTriVerts], hyP⟩
          · simp
          · simp
        have hxSeg23 : x ∈ segment ℝ Δ.2.1 Δ.2.2 := by
          rw [← convexHull_pair]
          exact convexHull_mono hSub23 hxCapSeg
        exact Or.inl (Or.inr hxSeg23)
    · intro t₁ ht₁ t₂ ht₂
      rcases List.mem_append.mp ht₁ with ht₁U | ht₁D <;>
      rcases List.mem_append.mp ht₂ with ht₂U | ht₂D
      · exact hInterU t₁ ht₁U t₂ ht₂U
      · exact hCrossHull t₁ ht₁U t₂ ht₂D
      · rw [Set.inter_comm, hCrossHull t₂ ht₂U t₁ ht₁D, Set.inter_comm (surfTriVerts t₂)]
      · exact hConfDc.2.2.2 t₁ ht₁D t₂ ht₂D

  have hQ_Delev := hQ_in_cap_verts z_elev 1
    (fun k hk => (hZ_root k hk).2)
    (fun k hk => by linarith [(hZ_act k hk).2.1])
  have hQ_Ddep := hQ_in_cap_verts z_dep (-1)
    (fun k hk => (hZ_root k hk).1)
    (fun k hk => by linarith [(hZ_act k hk).1.2])

  have hConf_K1 : IsConformingTriList (U₁_trim ++ D_elev) :=
    hBuildCapConf U₁_trim z_elev hLen_hi
      (fun t ht => hConf_P2.2.1 t (List.mem_append_right _ ht))
      (List.pairwise_append.mp hConf_P2.2.2.1).2.1
      (fun t₁ h₁ t₂ h₂ => hConf_P2.2.2.2 t₁ (List.mem_append_right _ h₁) t₂ (List.mem_append_right _ h₂))
      (fun A hA => Or.inr (List.mem_append_right _ hA))
      hConf_Delev hInt_Delev_K hNonSlice_hi hSliceInt_hi hQ_Delev hEdgeInt_hi
      (fun k A hA => (hSliceSubA k A hA).2.1)

  have hConf_Cap2 : IsConformingTriList (U₂_plus ++ D_elev) :=
    hBuildCapConf U₂_plus z_elev hLen_hi
      (fun t ht => hConf_P2.2.1 t (List.mem_append_left _ ht))
      (List.pairwise_append.mp hConf_P2.2.2.1).1
      (fun t₁ h₁ t₂ h₂ => hConf_P2.2.2.2 t₁ (List.mem_append_left _ h₁) t₂ (List.mem_append_left _ h₂))
      (fun A hA => Or.inr (List.mem_append_left _ hA))
      hConf_Delev hInt_Delev_K hNonSlice_hi hSliceInt_hi hQ_Delev hEdgeInt_hi
      (fun k A hA => (hSliceSubA k A hA).2.1)

  have hConf_K2 : IsConformingTriList (U₂_trim ++ D_dep) :=
    hBuildCapConf U₂_trim z_dep hLen_lo
      (fun t ht => hConf_P1.2.1 t (List.mem_append_right _ ht))
      (List.pairwise_append.mp hConf_P1.2.2.1).2.1
      (fun t₁ h₁ t₂ h₂ => hConf_P1.2.2.2 t₁ (List.mem_append_right _ h₁) t₂ (List.mem_append_right _ h₂))
      (fun A hA => Or.inl (List.mem_append_right _ hA))
      hConf_Ddep hInt_Ddep_K hNonSlice_lo hSliceInt_lo hQ_Ddep hEdgeInt_lo
      (fun k A hA => (hSliceSubA k A hA).2.2)

  have hConf_Cap1 : IsConformingTriList (U₁_plus ++ D_dep) :=
    hBuildCapConf U₁_plus z_dep hLen_lo
      (fun t ht => hConf_P1.2.1 t (List.mem_append_left _ ht))
      (List.pairwise_append.mp hConf_P1.2.2.1).1
      (fun t₁ h₁ t₂ h₂ => hConf_P1.2.2.2 t₁ (List.mem_append_left _ h₁) t₂ (List.mem_append_left _ h₂))
      (fun A hA => Or.inl (List.mem_append_left _ hA))
      hConf_Ddep hInt_Ddep_K hNonSlice_lo hSliceInt_lo hQ_Ddep hEdgeInt_lo
      (fun k A hA => (hSliceSubA k A hA).2.2)

  
  have hCapNormGuard : ∀ (z_fn : Fin W_γ.length → ℝ),
      (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt = Q → z_fn k = Q 2) →
      (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q → z_fn k ∈ Set.Ioo (Q 2 - δ) (Q 2 + δ)) →
      ∀ y ∈ surfCarrier (ear_w.map (fun t =>
          (wL t.1 (z_fn t.1), wL t.2.1 (z_fn t.2.1), wL t.2.2 (z_fn t.2.2)))),
        y = Q ∨ ∃ z ∈ (surfCarrier U₁_trim \ plEdgeUnion V_γ_hi) ∪
          (surfCarrier U₂_trim \ plEdgeUnion V_γ_lo), ‖y - Q‖ < ‖z - Q‖ := by
    intro z_fn hz_r hz_in y hy
    by_cases hyQ : y = Q
    · exact Or.inl hyQ
    · right
      simp only [surfCarrier, Set.mem_iUnion, List.mem_map] at hy
      rcases hy with ⟨_, ⟨t, _, rfl⟩, hy_hull⟩
      let v₁ := wL t.1 (z_fn t.1)
      let v₂ := wL t.2.1 (z_fn t.2.1)
      let v₃ := wL t.2.2 (z_fn t.2.2)
      let M := max (‖v₁ - Q‖) (max (‖v₂ - Q‖) (‖v₃ - Q‖))
      have hConvBall : Convex ℝ {x : R3 | ‖x - Q‖ ≤ M} := by
        intro x₁ hx₁ x₂ hx₂ a b ha hb hab
        have hEq : (a • x₁ + b • x₂) - Q = a • (x₁ - Q) + b • (x₂ - Q) := by
          calc (a • x₁ + b • x₂) - Q = (a • x₁ + b • x₂) - (a + b) • Q := by rw [hab, one_smul]
            _ = a • (x₁ - Q) + b • (x₂ - Q) := by rw [add_smul, smul_sub, smul_sub]; abel
        change ‖(a • x₁ + b • x₂) - Q‖ ≤ M
        rw [hEq]
        calc ‖a • (x₁ - Q) + b • (x₂ - Q)‖
            ≤ ‖a • (x₁ - Q)‖ + ‖b • (x₂ - Q)‖ := norm_add_le _ _
          _ = a * ‖x₁ - Q‖ + b * ‖x₂ - Q‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
          _ ≤ a * M + b * M :=
              add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hx₂ hb)
          _ = (a + b) * M := by ring
          _ = M := by rw [hab, one_mul]
      have hSubBall : ({v₁, v₂, v₃} : Set R3) ⊆ {x : R3 | ‖x - Q‖ ≤ M} := by
        rintro v (rfl | rfl | rfl)
        · show ‖v₁ - Q‖ ≤ M; exact le_max_left _ _
        · show ‖v₂ - Q‖ ≤ M; exact le_trans (le_max_left _ _) (le_max_right _ _)
        · show ‖v₃ - Q‖ ≤ M; exact le_trans (le_max_right _ _) (le_max_right _ _)
      have hy_le_M : ‖y - Q‖ ≤ M := convexHull_min hSubBall hConvBall hy_hull
      have hy_pos : 0 < ‖y - Q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyQ)
      have hPick : ∃ k : Fin W_γ.length, ‖y - Q‖ ≤ ‖wL k (z_fn k) - Q‖ := by
        rcases le_max_iff.mp hy_le_M with h1 | h23
        · exact ⟨t.1, h1⟩
        · rcases le_max_iff.mp h23 with h2 | h3
          · exact ⟨t.2.1, h2⟩
          · exact ⟨t.2.2, h3⟩
      rcases hPick with ⟨k, hy_le_k⟩
      have hk_ne_Q : W_γ[k.val]'k.isLt ≠ Q := by
        intro hEqQ
        have hwQ : wL k (z_fn k) = Q := by
          dsimp only [wL, wLiftAtZ]
          simp [@decide_eq_true _ (Classical.propDecidable _) hEqQ]
        rw [hwQ, sub_self, norm_zero] at hy_le_k
        linarith
      obtain ⟨u, hu_mem, hu_gt⟩ := hNormLift k hk_ne_Q (z_fn k) (hz_in k hk_ne_Q)
      exact ⟨u, hu_mem, lt_of_le_of_lt hy_le_k hu_gt⟩

  
  refine ⟨U₁_plus, U₂_plus, U₁_trim, U₂_trim, D_elev, D_dep, V_γ_hi, V_γ_lo, z_dep, z_elev, ?_⟩
  refine ⟨hConf_K1, hGen_K1, hLex_K1,
    hConf_K2, hGen_K2, hLex_K2,
    hCarK_1, hCarK_2,
    hConf_P1, hConf_Cap1, hConf_P2, hConf_Cap2,
    hSimp_lo, hSimp_hi,
    hParam_lo, hParam_hi,
    hInt1_pn, hInt_Ddep_K, hInt2_pn, hInt_Delev_K,
    hNe_P1, hPre_P1, hNe_U2o, hPre_U2o, hNe_Ddep, hPre_Ddep,
    hNe_P2, hPre_P2, hNe_U1o, hPre_U1o, hNe_Delev, hPre_Delev,
    ?_, hZ_root, ?_, ?_, ?_, hFixedWalls⟩
  · intro y hy
    rcases hy with (hyK | hyDelev) | hyDdep
    · exact hNormK y hyK
    · exact hCapNormGuard z_elev
        (fun k hk => (hZ_root k hk).2)
        (fun k hk => ⟨by linarith [(hZ_act k hk).2.1], (hZ_act k hk).2.2⟩)
        y hyDelev
    · exact hCapNormGuard z_dep
        (fun k hk => (hZ_root k hk).1)
        (fun k hk => ⟨(hZ_act k hk).1.1, by linarith [(hZ_act k hk).1.2]⟩)
        y hyDdep
  · intro k hk_ne
    obtain ⟨hlo_mem, hhi_mem, hlo_lt, hhi_gt, _, _⟩ := hStrad_u k hk_ne
    have hlo_sep : 4 * δ ≤ |(u_lo k) 2 - Q 2| :=
      hVertSep4 (u_lo k) hlo_mem (fun hEq => by rw [hEq] at hlo_lt; exact lt_irrefl _ hlo_lt)
    have hhi_sep : 4 * δ ≤ |(u_hi k) 2 - Q 2| :=
      hVertSep4 (u_hi k) hhi_mem (fun hEq => by rw [hEq] at hhi_gt; exact lt_irrefl _ hhi_gt)
    have hlo_abs : |(u_lo k) 2 - Q 2| = Q 2 - (u_lo k) 2 := by
      rw [abs_of_neg (sub_neg.mpr hlo_lt)]; ring
    have hhi_abs : |(u_hi k) 2 - Q 2| = (u_hi k) 2 - Q 2 :=
      abs_of_pos (sub_pos.mpr hhi_gt)
    exact ⟨(hZ_act k hk_ne).1, (hZ_act k hk_ne).2, by linarith, by linarith⟩
  · ext x
    simp only [D_elev, ear_w, wL, surfCarrier, Set.mem_iUnion, List.mem_map]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hx⟩
      exact ⟨t, ht, hx⟩
    · rintro ⟨t, ht, hx⟩
      exact ⟨_, ⟨t, ht, rfl⟩, hx⟩
  · ext x
    simp only [D_dep, ear_w, wL, surfCarrier, Set.mem_iUnion, List.mem_map]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hx⟩
      exact ⟨t, ht, hx⟩
    · rintro ⟨t, ht, hx⟩
      exact ⟨_, ⟨t, ht, rfl⟩, hx⟩


theorem abstract_conforming_tet_bijection_global_pl_homeo : ∀ (hTetBasic : ∀ (T S : Tet3), 0 < tetDet T → 0 < tetDet S →
        polyCellSet (tetCell T) = convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) ∧
        (interior (polyCellSet (tetCell T))).Nonempty ∧
        Set.MapsTo (tetAffineMap T S) (polyCellSet (tetCell T)) (polyCellSet (tetCell S)) ∧
        (tetAffineMap T S T.1 = S.1 ∧ tetAffineMap T S T.2.1 = S.2.1 ∧
         tetAffineMap T S T.2.2.1 = S.2.2.1 ∧ tetAffineMap T S T.2.2.2 = S.2.2.2) ∧
        ∀ x : R3, tetAffineMap S T (tetAffineMap T S x) = x)
      (hGPPoint : ∀ (c : R3) (r : ℝ), 0 < r → ∀ triples : List (R3 × R3 × R3),
        ∃ p ∈ Metric.ball c r,
          ∀ t ∈ triples, p ∉ affineSpan ℝ ({t.1, t.2.1, t.2.2} : Set R3))
      (hSplitCube : ∀ (R : ℝ), 0 < R → ∀ (planes : List (R3 × ℝ)),
        ∃ cells : List PolyCell3,
          IsPolyCellPartition (closedCube3 R) cells ∧
          ∀ H ∈ cells, ∀ p ∈ planes,
            (∀ x ∈ polyCellSet H, inner ℝ p.1 x ≤ p.2) ∨
            (∀ x ∈ polyCellSet H, p.2 ≤ inner ℝ p.1 x))
      (N : ℕ) (pos_dom pos_tgt : Fin N → R3)
      (tets : List (Fin N × Fin N × Fin N × Fin N)),
      tets ≠ [] →
      (∀ q ∈ tets, 0 < tetDet (evalCombTet pos_dom q) ∧ 0 < tetDet (evalCombTet pos_tgt q)) →
      (∀ i j : Fin tets.length, i ≠ j →
        Disjoint (interior (polyCellSet (tetCell (evalCombTet pos_dom (tets[i.val]'i.isLt)))))
                 (interior (polyCellSet (tetCell (evalCombTet pos_dom (tets[j.val]'j.isLt)))))) →
      (∀ i j : Fin tets.length, i ≠ j →
        Disjoint (interior (polyCellSet (tetCell (evalCombTet pos_tgt (tets[i.val]'i.isLt)))))
                 (interior (polyCellSet (tetCell (evalCombTet pos_tgt (tets[j.val]'j.isLt)))))) →
      (∀ q₁ ∈ tets, ∀ q₂ ∈ tets,
        convexHull ℝ (pos_dom '' ↑(tetFinset q₁)) ∩ convexHull ℝ (pos_dom '' ↑(tetFinset q₂)) =
          convexHull ℝ (pos_dom '' ↑(tetFinset q₁ ∩ tetFinset q₂))) →
      (∀ q₁ ∈ tets, ∀ q₂ ∈ tets,
        convexHull ℝ (pos_tgt '' ↑(tetFinset q₁)) ∩ convexHull ℝ (pos_tgt '' ↑(tetFinset q₂)) =
          convexHull ℝ (pos_tgt '' ↑(tetFinset q₁ ∩ tetFinset q₂))) →
      (∀ f : Finset (Fin N), f.card = 3 →
        (∃! q : Fin N × Fin N × Fin N × Fin N, q ∈ tets ∧ f ⊆ tetFinset q) →
        ∀ v ∈ f, pos_dom v = pos_tgt v) →
      ∃ Φ Φ_inv : R3 → R3,
        IsGlobalPLHomeoR3 Φ Φ_inv ∧
        (∀ q ∈ tets, ∀ x ∈ convexHull ℝ (pos_dom '' ↑(tetFinset q)),
          Φ x = tetAffineMap (evalCombTet pos_dom q) (evalCombTet pos_tgt q) x) ∧
        (∀ q ∈ tets, ∀ y ∈ convexHull ℝ (pos_tgt '' ↑(tetFinset q)),
          Φ_inv y = tetAffineMap (evalCombTet pos_tgt q) (evalCombTet pos_dom q) y) ∧
        (∀ x : R3, x ∉ (⋃ q ∈ tets, convexHull ℝ (pos_dom '' ↑(tetFinset q))) →
          Φ x = x ∧ Φ_inv x = x) :=
by
  intro hTetBasic hGPPoint hSplitCube N pos_dom pos_tgt tets _hTetsNe hDet hDisjDom hDisjTgt
    hConfDom hConfTgt hBdryFix
  classical

  
  
  
  have hInnerApply : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]

  have hMkR3 : ∀ x y z : ℝ,
      (BraidClosure.mkR3 x y z) 0 = x ∧
      (BraidClosure.mkR3 x y z) 1 = y ∧
      (BraidClosure.mkR3 x y z) 2 = z := by
    intro x y z
    simp [BraidClosure.mkR3]

  have hInnerCross : ∀ u v w : R3, inner ℝ (crossR3 u v) w = det3Vec w u v := by
    intro u v w
    rw [hInnerApply]
    obtain ⟨h0, h1, h2⟩ :=
      hMkR3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)
    unfold crossR3 det3Vec
    rw [h0, h1, h2]
    ring

  have hCramerVec : ∀ e₁ e₂ e₃ u : R3,
      (det3Vec u e₂ e₃) • e₁ + (det3Vec u e₃ e₁) • e₂ + (det3Vec u e₁ e₂) • e₃ =
        (det3Vec e₁ e₂ e₃) • u := by
    intro e₁ e₂ e₃ u
    ext i
    fin_cases i
    · change ((det3Vec u e₂ e₃) • e₁ + (det3Vec u e₃ e₁) • e₂ + (det3Vec u e₁ e₂) • e₃) 0 =
        ((det3Vec e₁ e₂ e₃) • u) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, det3Vec]; ring
    · change ((det3Vec u e₂ e₃) • e₁ + (det3Vec u e₃ e₁) • e₂ + (det3Vec u e₁ e₂) • e₃) 1 =
        ((det3Vec e₁ e₂ e₃) • u) 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, det3Vec]; ring
    · change ((det3Vec u e₂ e₃) • e₁ + (det3Vec u e₃ e₁) • e₂ + (det3Vec u e₁ e₂) • e₃) 2 =
        ((det3Vec e₁ e₂ e₃) • u) 2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, det3Vec]; ring

  have hTetBarySum : ∀ (T : Tet3) (y : R3),
      tetBary0 T y + tetBary1 T y + tetBary2 T y + tetBary3 T y = 1 := by
    intro T y
    unfold tetBary0
    ring

  have hTetBaryRecon : ∀ (T : Tet3) (y : R3), tetDet T ≠ 0 →
      tetBary0 T y • T.1 + tetBary1 T y • T.2.1 + tetBary2 T y • T.2.2.1 +
        tetBary3 T y • T.2.2.2 = y := by
    intro T y hDetNe
    let e₁ : R3 := T.2.1 - T.1
    let e₂ : R3 := T.2.2.1 - T.1
    let e₃ : R3 := T.2.2.2 - T.1
    let u : R3 := y - T.1
    have hN1 : inner ℝ (tetNormal1 T) u = det3Vec u e₂ e₃ := hInnerCross e₂ e₃ u
    have hN2 : inner ℝ (tetNormal2 T) u = det3Vec u e₃ e₁ := hInnerCross e₃ e₁ u
    have hN3 : inner ℝ (tetNormal3 T) u = det3Vec u e₁ e₂ := hInnerCross e₁ e₂ u
    have hScaled :
        (tetDet T) • (tetBary1 T y • e₁ + tetBary2 T y • e₂ + tetBary3 T y • e₃) =
          (tetDet T) • u := by
      simp only [smul_add, smul_smul]
      have hm1 : tetDet T * tetBary1 T y = det3Vec u e₂ e₃ := by
        unfold tetBary1; change tetDet T * (inner ℝ (tetNormal1 T) u / tetDet T) = _
        rw [hN1, mul_div_cancel₀ _ hDetNe]
      have hm2 : tetDet T * tetBary2 T y = det3Vec u e₃ e₁ := by
        unfold tetBary2; change tetDet T * (inner ℝ (tetNormal2 T) u / tetDet T) = _
        rw [hN2, mul_div_cancel₀ _ hDetNe]
      have hm3 : tetDet T * tetBary3 T y = det3Vec u e₁ e₂ := by
        unfold tetBary3; change tetDet T * (inner ℝ (tetNormal3 T) u / tetDet T) = _
        rw [hN3, mul_div_cancel₀ _ hDetNe]
      rw [hm1, hm2, hm3]
      exact hCramerVec e₁ e₂ e₃ u
    have hDiff : tetBary1 T y • e₁ + tetBary2 T y • e₂ + tetBary3 T y • e₃ = u := by
      have h := congrArg (fun v : R3 => (tetDet T)⁻¹ • v) hScaled
      simpa only [inv_smul_smul₀ hDetNe] using h
    dsimp only [e₁, e₂, e₃, u] at hDiff
    unfold tetBary0
    calc (1 - tetBary1 T y - tetBary2 T y - tetBary3 T y) • T.1 +
          tetBary1 T y • T.2.1 + tetBary2 T y • T.2.2.1 + tetBary3 T y • T.2.2.2
        = T.1 + (tetBary1 T y • (T.2.1 - T.1) + tetBary2 T y • (T.2.2.1 - T.1) +
            tetBary3 T y • (T.2.2.2 - T.1)) := by
            simp only [sub_smul, one_smul, smul_sub]; abel
      _ = T.1 + (y - T.1) := by rw [hDiff]
      _ = y := add_sub_cancel T.1 y

  have hNormOrth : ∀ (T : Tet3),
      inner ℝ (tetNormal1 T) (T.2.1 - T.1) = tetDet T ∧
      inner ℝ (tetNormal1 T) (T.2.2.1 - T.1) = 0 ∧
      inner ℝ (tetNormal1 T) (T.2.2.2 - T.1) = 0 ∧
      inner ℝ (tetNormal2 T) (T.2.1 - T.1) = 0 ∧
      inner ℝ (tetNormal2 T) (T.2.2.1 - T.1) = tetDet T ∧
      inner ℝ (tetNormal2 T) (T.2.2.2 - T.1) = 0 ∧
      inner ℝ (tetNormal3 T) (T.2.1 - T.1) = 0 ∧
      inner ℝ (tetNormal3 T) (T.2.2.1 - T.1) = 0 ∧
      inner ℝ (tetNormal3 T) (T.2.2.2 - T.1) = tetDet T := by
    intro T
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> {
      dsimp only [tetNormal1, tetNormal2, tetNormal3, tetDet]
      rw [hInnerCross]
      try { unfold det3Vec; ring }
    }

  have hTetBaryUniq : ∀ (T : Tet3) (y : R3) (w₀ w₁ w₂ w₃ : ℝ),
      tetDet T ≠ 0 →
      w₀ + w₁ + w₂ + w₃ = 1 →
      w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2.1 + w₃ • T.2.2.2 = y →
      tetBary0 T y = w₀ ∧ tetBary1 T y = w₁ ∧ tetBary2 T y = w₂ ∧ tetBary3 T y = w₃ := by
    intro T y w₀ w₁ w₂ w₃ hDetNe hSum hy
    have hw₀ : w₀ = 1 - w₁ - w₂ - w₃ := by linarith
    have hyDiff : y - T.1 =
        w₁ • (T.2.1 - T.1) + w₂ • (T.2.2.1 - T.1) + w₃ • (T.2.2.2 - T.1) := by
      rw [← hy, hw₀]
      simp only [sub_smul, one_smul, smul_sub]
      abel
    obtain ⟨h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ := hNormOrth T
    have hb1 : tetBary1 T y = w₁ := by
      unfold tetBary1
      rw [hyDiff, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right, h11, h12, h13]
      field_simp
      ring
    have hb2 : tetBary2 T y = w₂ := by
      unfold tetBary2
      rw [hyDiff, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right, h21, h22, h23]
      field_simp
      ring
    have hb3 : tetBary3 T y = w₃ := by
      unfold tetBary3
      rw [hyDiff, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right, h31, h32, h33]
      field_simp
      ring
    have hb0 : tetBary0 T y = w₀ := by
      unfold tetBary0
      rw [hb1, hb2, hb3, hw₀]
    exact ⟨hb0, hb1, hb2, hb3⟩

  have hTetVertBary : ∀ (T : Tet3), tetDet T ≠ 0 →
      (tetBary0 T T.1 = 1 ∧ tetBary1 T T.1 = 0 ∧ tetBary2 T T.1 = 0 ∧ tetBary3 T T.1 = 0) ∧
      (tetBary0 T T.2.1 = 0 ∧ tetBary1 T T.2.1 = 1 ∧ tetBary2 T T.2.1 = 0 ∧ tetBary3 T T.2.1 = 0) ∧
      (tetBary0 T T.2.2.1 = 0 ∧ tetBary1 T T.2.2.1 = 0 ∧ tetBary2 T T.2.2.1 = 1 ∧ tetBary3 T T.2.2.1 = 0) ∧
      (tetBary0 T T.2.2.2 = 0 ∧ tetBary1 T T.2.2.2 = 0 ∧ tetBary2 T T.2.2.2 = 0 ∧ tetBary3 T T.2.2.2 = 1) := by
    intro T hDetNe
    refine ⟨hTetBaryUniq T T.1 1 0 0 0 hDetNe (by ring) (by simp),
      hTetBaryUniq T T.2.1 0 1 0 0 hDetNe (by ring) (by simp),
      hTetBaryUniq T T.2.2.1 0 0 1 0 hDetNe (by ring) (by simp),
      hTetBaryUniq T T.2.2.2 0 0 0 1 hDetNe (by ring) (by simp)⟩

  have hTetVertsDist : ∀ (T : Tet3), tetDet T ≠ 0 →
      T.1 ≠ T.2.1 ∧ T.1 ≠ T.2.2.1 ∧ T.1 ≠ T.2.2.2 ∧
      T.2.1 ≠ T.2.2.1 ∧ T.2.1 ≠ T.2.2.2 ∧ T.2.2.1 ≠ T.2.2.2 := by
    intro T hDetNe
    obtain ⟨hv0, hv1, hv2, hv3⟩ := hTetVertBary T hDetNe
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; have := hv0.1; rw [h, hv1.1] at this; norm_num at this
    · intro h; have := hv0.1; rw [h, hv2.1] at this; norm_num at this
    · intro h; have := hv0.1; rw [h, hv3.1] at this; norm_num at this
    · intro h; have := hv1.2.1; rw [h, hv2.2.1] at this; norm_num at this
    · intro h; have := hv1.2.1; rw [h, hv3.2.1] at this; norm_num at this
    · intro h; have := hv2.2.2.1; rw [h, hv3.2.2.1] at this; norm_num at this

  have hStrictIntHalfspace : ∀ (H : PolyCell3) (p : R3 × ℝ) (y : R3),
      p ∈ H → p.1 ≠ 0 → y ∈ interior (polyCellSet H) → inner ℝ p.1 y < p.2 := by
    intro H p y hp hp0 hy
    obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
    have hNormPos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp0
    let δ : ℝ := ε / (2 * ‖p.1‖)
    have hδ : 0 < δ := div_pos hε (mul_pos two_pos hNormPos)
    let z : R3 := y + δ • p.1
    have hzBall : z ∈ Metric.ball y ε := by
      rw [Metric.mem_ball, dist_eq_norm, show z - y = δ • p.1 from add_sub_cancel_left y (δ • p.1),
        norm_smul, Real.norm_of_nonneg (le_of_lt hδ)]
      have hEq : δ * ‖p.1‖ = ε / 2 := by
        dsimp only [δ]; field_simp
      linarith
    have hzLe : inner ℝ p.1 z ≤ p.2 := hBall hzBall p hp
    have hzInner : inner ℝ p.1 z = inner ℝ p.1 y + δ * ‖p.1‖ ^ 2 := by
      dsimp only [z]
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hPosTerm : 0 < δ * ‖p.1‖ ^ 2 := mul_pos hδ (sq_pos_of_pos hNormPos)
    linarith

  have hTetCellNormalsNe : ∀ (T : Tet3), 0 < tetDet T → ∀ p ∈ tetCell T, p.1 ≠ 0 := by
    intro T hDetT p hp hZero
    obtain ⟨h11, _, _, h21, h22, _, h31, _, h33⟩ := hNormOrth T
    simp only [tetCell, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · have h := congrArg (fun v : R3 => inner ℝ v (T.2.1 - T.1)) hZero
      simp only [inner_zero_left, inner_neg_left, h11] at h
      linarith
    · have h := congrArg (fun v : R3 => inner ℝ v (T.2.2.1 - T.1)) hZero
      simp only [inner_zero_left, inner_neg_left, h22] at h
      linarith
    · have h := congrArg (fun v : R3 => inner ℝ v (T.2.2.2 - T.1)) hZero
      simp only [inner_zero_left, inner_neg_left, h33] at h
      linarith
    · have h := congrArg (fun v : R3 => inner ℝ v (T.2.1 - T.1)) hZero
      unfold tetNormal0 at h
      simp only [inner_zero_left, inner_add_left, h11, h21, h31] at h
      linarith

  have hDivNonnegPos : ∀ {a d : ℝ}, 0 < d → (0 ≤ a / d ↔ 0 ≤ a) := by
    intro a d hd
    constructor
    · intro h
      have := mul_nonneg h (le_of_lt hd)
      rwa [div_mul_cancel₀ a (ne_of_gt hd)] at this
    · intro h
      exact div_nonneg h (le_of_lt hd)

  have hDivPosPos : ∀ {a d : ℝ}, 0 < d → (0 < a / d ↔ 0 < a) := by
    intro a d hd
    constructor
    · intro h
      have := mul_pos h hd
      rwa [div_mul_cancel₀ a (ne_of_gt hd)] at this
    · intro h
      exact div_pos h hd

  have hTetCellMemIff : ∀ (T : Tet3), 0 < tetDet T → ∀ y : R3,
      y ∈ polyCellSet (tetCell T) ↔
        0 ≤ tetBary0 T y ∧ 0 ≤ tetBary1 T y ∧ 0 ≤ tetBary2 T y ∧ 0 ≤ tetBary3 T y := by
    intro T hDetT y
    have h0Iff : inner ℝ (tetNormal0 T) y ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T ↔
        0 ≤ tetBary0 T y := by
      have hSub : inner ℝ (tetNormal0 T) y - inner ℝ (tetNormal0 T) T.1 =
          inner ℝ (tetNormal1 T) (y - T.1) + inner ℝ (tetNormal2 T) (y - T.1) +
            inner ℝ (tetNormal3 T) (y - T.1) := by
        rw [← inner_sub_right]
        unfold tetNormal0
        rw [inner_add_left, inner_add_left]
      have hB0 : tetBary0 T y =
          (tetDet T - (inner ℝ (tetNormal1 T) (y - T.1) +
            inner ℝ (tetNormal2 T) (y - T.1) + inner ℝ (tetNormal3 T) (y - T.1))) / tetDet T := by
        unfold tetBary0 tetBary1 tetBary2 tetBary3
        field_simp [ne_of_gt hDetT]
        ring
      rw [hB0, hDivNonnegPos hDetT]
      constructor <;> intro h <;> linarith
    simp only [polyCellSet, Set.mem_ofPred_eq, tetCell, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, inner_neg_left]
    rw [h0Iff]
    unfold tetBary1 tetBary2 tetBary3
    rw [hDivNonnegPos hDetT, hDivNonnegPos hDetT, hDivNonnegPos hDetT,
      inner_sub_right, inner_sub_right, inner_sub_right]
    constructor
    · rintro ⟨h1, h2, h3, h0⟩
      exact ⟨h0, by linarith, by linarith, by linarith⟩
    · rintro ⟨h0, h1, h2, h3⟩
      exact ⟨by linarith, by linarith, by linarith, h0⟩

  have hFinHullComp : ∀ (S : Set R3), S.Finite → IsCompact (convexHull ℝ S) :=
    fun _ hS => Set.Finite.isCompact_convexHull ℝ hS

  have hContBary : ∀ (T : Tet3),
      Continuous (tetBary0 T) ∧ Continuous (tetBary1 T) ∧
      Continuous (tetBary2 T) ∧ Continuous (tetBary3 T) := by
    intro T
    have hc1 : Continuous (tetBary1 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
    have hc2 : Continuous (tetBary2 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
    have hc3 : Continuous (tetBary3 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
    have hc0 : Continuous (tetBary0 T) :=
      ((continuous_const.sub hc1).sub hc2).sub hc3
    exact ⟨hc0, hc1, hc2, hc3⟩

  have hTetCellIntIff : ∀ (T : Tet3), 0 < tetDet T → ∀ y : R3,
      y ∈ interior (polyCellSet (tetCell T)) ↔
        0 < tetBary0 T y ∧ 0 < tetBary1 T y ∧ 0 < tetBary2 T y ∧ 0 < tetBary3 T y := by
    intro T hDetT y
    constructor
    · intro hy
      have hNe := hTetCellNormalsNe T hDetT
      have hs1 := hStrictIntHalfspace (tetCell T) (-tetNormal1 T, inner ℝ (-tetNormal1 T) T.1) y
        (by simp [tetCell]) (hNe _ (by simp [tetCell])) hy
      have hs2 := hStrictIntHalfspace (tetCell T) (-tetNormal2 T, inner ℝ (-tetNormal2 T) T.1) y
        (by simp [tetCell]) (hNe _ (by simp [tetCell])) hy
      have hs3 := hStrictIntHalfspace (tetCell T) (-tetNormal3 T, inner ℝ (-tetNormal3 T) T.1) y
        (by simp [tetCell]) (hNe _ (by simp [tetCell])) hy
      have hs0 := hStrictIntHalfspace (tetCell T)
        (tetNormal0 T, inner ℝ (tetNormal0 T) T.1 + tetDet T) y
        (by simp [tetCell]) (hNe _ (by simp [tetCell])) hy
      dsimp only at hs1 hs2 hs3 hs0
      rw [inner_neg_left, inner_neg_left] at hs1 hs2 hs3
      have hb1 : 0 < tetBary1 T y := by
        unfold tetBary1; rw [hDivPosPos hDetT, inner_sub_right]; linarith
      have hb2 : 0 < tetBary2 T y := by
        unfold tetBary2; rw [hDivPosPos hDetT, inner_sub_right]; linarith
      have hb3 : 0 < tetBary3 T y := by
        unfold tetBary3; rw [hDivPosPos hDetT, inner_sub_right]; linarith
      have hb0 : 0 < tetBary0 T y := by
        have hSub : inner ℝ (tetNormal0 T) y - inner ℝ (tetNormal0 T) T.1 =
            inner ℝ (tetNormal1 T) (y - T.1) + inner ℝ (tetNormal2 T) (y - T.1) +
              inner ℝ (tetNormal3 T) (y - T.1) := by
          rw [← inner_sub_right]; unfold tetNormal0; rw [inner_add_left, inner_add_left]
        have hB0 : tetBary0 T y =
            (tetDet T - (inner ℝ (tetNormal1 T) (y - T.1) +
              inner ℝ (tetNormal2 T) (y - T.1) + inner ℝ (tetNormal3 T) (y - T.1))) / tetDet T := by
          unfold tetBary0 tetBary1 tetBary2 tetBary3
          field_simp [ne_of_gt hDetT]
          ring
        rw [hB0, hDivPosPos hDetT]
        linarith
      exact ⟨hb0, hb1, hb2, hb3⟩
    · rintro ⟨hb0, hb1, hb2, hb3⟩
      obtain ⟨hc0, hc1, hc2, hc3⟩ := hContBary T
      let O_T : Set R3 :=
        {z : R3 | 0 < tetBary0 T z ∧ 0 < tetBary1 T z ∧ 0 < tetBary2 T z ∧ 0 < tetBary3 T z}
      have hOpen : IsOpen O_T :=
        (isOpen_lt continuous_const hc0).inter
          ((isOpen_lt continuous_const hc1).inter
            ((isOpen_lt continuous_const hc2).inter (isOpen_lt continuous_const hc3)))
      have hSub : O_T ⊆ polyCellSet (tetCell T) := by
        intro z ⟨hz0, hz1, hz2, hz3⟩
        exact (hTetCellMemIff T hDetT z).mpr
          ⟨le_of_lt hz0, le_of_lt hz1, le_of_lt hz2, le_of_lt hz3⟩
      exact interior_maximal hSub hOpen ⟨hb0, hb1, hb2, hb3⟩

  have hBary0OppNormal : ∀ (W P₁ P₂ P₃ y : R3),
      tetDet (W, P₁, P₂, P₃) ≠ 0 →
      tetBary0 (W, P₁, P₂, P₃) y =
        -inner ℝ (crossR3 (P₂ - P₁) (P₃ - P₁)) (y - P₁) / tetDet (W, P₁, P₂, P₃) ∧
      inner ℝ (crossR3 (P₂ - P₁) (P₃ - P₁)) (W - P₁) = -tetDet (W, P₁, P₂, P₃) := by
    intro W P₁ P₂ P₃ y hDetNe
    have hPoly : ∀ z : R3,
        tetDet (W, P₁, P₂, P₃) -
          inner ℝ (tetNormal1 (W, P₁, P₂, P₃)) (z - W) -
          inner ℝ (tetNormal2 (W, P₁, P₂, P₃)) (z - W) -
          inner ℝ (tetNormal3 (W, P₁, P₂, P₃)) (z - W) =
          -inner ℝ (crossR3 (P₂ - P₁) (P₃ - P₁)) (z - P₁) := by
      intro z
      unfold tetNormal1 tetNormal2 tetNormal3 tetDet
      simp only [hInnerCross, det3Vec, PiLp.sub_apply]
      ring
    have hAtW := hPoly W
    simp only [sub_self, inner_zero_right, sub_zero] at hAtW
    refine ⟨?_, by linarith⟩
    unfold tetBary0 tetBary1 tetBary2 tetBary3
    have hEq := hPoly y
    dsimp only at hEq ⊢
    field_simp [hDetNe]
    linarith

  let rotTet : Fin 4 → (Fin N × Fin N × Fin N × Fin N) → (Fin N × Fin N × Fin N × Fin N) :=
    fun r q =>
      if r = 0 then q
      else if r = 1 then (q.2.1, q.1, q.2.2.2, q.2.2.1)
      else if r = 2 then (q.2.2.1, q.1, q.2.1, q.2.2.2)
      else (q.2.2.2, q.1, q.2.2.1, q.2.1)

  have hRotFinset : ∀ (r : Fin 4) (q : Fin N × Fin N × Fin N × Fin N),
      tetFinset (rotTet r q) = tetFinset q := by
    intro r q
    fin_cases r
    · rfl
    · ext v; simp [rotTet, tetFinset]; tauto
    · ext v; simp [rotTet, tetFinset]; tauto
    · ext v; simp [rotTet, tetFinset]; tauto

  have hRotDet : ∀ (r : Fin 4) (pos : Fin N → R3) (q : Fin N × Fin N × Fin N × Fin N),
      tetDet (evalCombTet pos (rotTet r q)) = tetDet (evalCombTet pos q) := by
    intro r pos q
    fin_cases r
    · rfl
    · change tetDet (pos q.2.1, pos q.1, pos q.2.2.2, pos q.2.2.1) =
        tetDet (pos q.1, pos q.2.1, pos q.2.2.1, pos q.2.2.2)
      unfold tetDet det3Vec; simp only [PiLp.sub_apply]; ring
    · change tetDet (pos q.2.2.1, pos q.1, pos q.2.1, pos q.2.2.2) =
        tetDet (pos q.1, pos q.2.1, pos q.2.2.1, pos q.2.2.2)
      unfold tetDet det3Vec; simp only [PiLp.sub_apply]; ring
    · change tetDet (pos q.2.2.2, pos q.1, pos q.2.2.1, pos q.2.1) =
        tetDet (pos q.1, pos q.2.1, pos q.2.2.1, pos q.2.2.2)
      unfold tetDet det3Vec; simp only [PiLp.sub_apply]; ring

  have hCellEqHull : ∀ (pos : Fin N → R3) (q : Fin N × Fin N × Fin N × Fin N),
      0 < tetDet (evalCombTet pos q) →
      polyCellSet (tetCell (evalCombTet pos q)) = convexHull ℝ (pos '' ↑(tetFinset q)) := by
    intro pos q hDetPos
    let T := evalCombTet pos q
    have h1 := (hTetBasic T T hDetPos hDetPos).1
    have hImg : pos '' (↑(tetFinset q) : Set (Fin N)) =
        ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) := by
      ext z
      simp only [tetFinset, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
        Set.image_singleton, T, evalCombTet]
    rw [hImg]
    exact h1

  
  
  
  have hLocalDichotomy : ∀ (pos₁ pos₂ : Fin N → R3),
      (∀ q ∈ tets, 0 < tetDet (evalCombTet pos₁ q) ∧ 0 < tetDet (evalCombTet pos₂ q)) →
      (∀ i j : Fin tets.length, i ≠ j →
        Disjoint (interior (polyCellSet (tetCell (evalCombTet pos₁ (tets[i.val]'i.isLt)))))
                 (interior (polyCellSet (tetCell (evalCombTet pos₁ (tets[j.val]'j.isLt)))))) →
      (∀ q₁ ∈ tets, ∀ q₂ ∈ tets,
        convexHull ℝ (pos₁ '' ↑(tetFinset q₁)) ∩ convexHull ℝ (pos₁ '' ↑(tetFinset q₂)) =
          convexHull ℝ (pos₁ '' ↑(tetFinset q₁ ∩ tetFinset q₂))) →
      (∀ q₁ ∈ tets, ∀ q₂ ∈ tets,
        convexHull ℝ (pos₂ '' ↑(tetFinset q₁)) ∩ convexHull ℝ (pos₂ '' ↑(tetFinset q₂)) =
          convexHull ℝ (pos₂ '' ↑(tetFinset q₁ ∩ tetFinset q₂))) →
      (∀ f : Finset (Fin N), f.card = 3 →
        (∃! q : Fin N × Fin N × Fin N × Fin N, q ∈ tets ∧ f ⊆ tetFinset q) →
        ∀ v ∈ f, pos₁ v = pos₂ v) →
      let X₁ := ⋃ q ∈ tets, convexHull ℝ (pos₁ '' ↑(tetFinset q))
      let X₂ := ⋃ q ∈ tets, convexHull ℝ (pos₂ '' ↑(tetFinset q))
      ∀ x ∈ X₁ \ interior X₁,
        (∀ q ∈ tets, ∀ u ∈ tetFinset q, ∀ v ∈ tetFinset q,
          x ∉ segment ℝ (pos₁ u) (pos₁ v)) →
        (∃ f : Finset (Fin N), f.card = 3 ∧
          (∃! q : Fin N × Fin N × Fin N × Fin N, q ∈ tets ∧ f ⊆ tetFinset q) ∧
          x ∈ convexHull ℝ (pos₁ '' ↑f)) ∧
        (∃ ε : ℝ, 0 < ε ∧ X₁ ∩ Metric.ball x ε = X₂ ∩ Metric.ball x ε) := by
    intro pos₁ pos₂ hDet₁₂ hDisj₁ hConf₁ hConf₂ hBdry₁₂ X₁ X₂ x ⟨hxX₁, hxNotInt⟩ hNoSeg
    obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.mp hxX₁
    let T₀ := evalCombTet pos₁ q
    have hDetT₀ : 0 < tetDet T₀ := (hDet₁₂ q hq).1
    have hxqCell : x ∈ polyCellSet (tetCell T₀) := by
      rwa [hCellEqHull pos₁ q hDetT₀]
    obtain ⟨hb0, hb1, hb2, hb3⟩ := (hTetCellMemIff T₀ hDetT₀ x).mp hxqCell
    have hNotAllPos : ¬ (0 < tetBary0 T₀ x ∧ 0 < tetBary1 T₀ x ∧
        0 < tetBary2 T₀ x ∧ 0 < tetBary3 T₀ x) := by
      intro hAll
      have hxIntT₀ : x ∈ interior (convexHull ℝ (pos₁ '' ↑(tetFinset q))) := by
        rw [← hCellEqHull pos₁ q hDetT₀]
        exact (hTetCellIntIff T₀ hDetT₀ x).mpr hAll
      have hSubQ : convexHull ℝ (pos₁ '' ↑(tetFinset q)) ⊆ X₁ :=
        fun z hz => Set.mem_iUnion₂.mpr ⟨q, hq, hz⟩
      exact hxNotInt (interior_mono hSubQ hxIntT₀)
    have hZeroSlot : ∃ r : Fin 4, tetBary0 (evalCombTet pos₁ (rotTet r q)) x = 0 := by
      have hRec0 : tetBary0 T₀ x • pos₁ q.1 + tetBary1 T₀ x • pos₁ q.2.1 +
          tetBary2 T₀ x • pos₁ q.2.2.1 + tetBary3 T₀ x • pos₁ q.2.2.2 = x :=
        hTetBaryRecon T₀ x (ne_of_gt hDetT₀)
      have hSum0 := hTetBarySum T₀ x
      rcases eq_or_lt_of_le hb0 with h0z | h0p
      · exact ⟨0, h0z.symm⟩
      · rcases eq_or_lt_of_le hb1 with h1z | h1p
        · refine ⟨1, ?_⟩
          have hDet1 : tetDet (evalCombTet pos₁ (rotTet 1 q)) ≠ 0 := by
            rw [hRotDet]; exact ne_of_gt hDetT₀
          exact (hTetBaryUniq (evalCombTet pos₁ (rotTet 1 q)) x
            0 (tetBary0 T₀ x) (tetBary3 T₀ x) (tetBary2 T₀ x) hDet1
            (by linarith [h1z]) (by
              calc (0 : ℝ) • pos₁ q.2.1 + tetBary0 T₀ x • pos₁ q.1 +
                    tetBary3 T₀ x • pos₁ q.2.2.2 + tetBary2 T₀ x • pos₁ q.2.2.1
                  = tetBary0 T₀ x • pos₁ q.1 + tetBary1 T₀ x • pos₁ q.2.1 +
                      tetBary2 T₀ x • pos₁ q.2.2.1 + tetBary3 T₀ x • pos₁ q.2.2.2 := by
                      rw [← h1z]; abel
                _ = x := hRec0)).1
        · rcases eq_or_lt_of_le hb2 with h2z | h2p
          · refine ⟨2, ?_⟩
            have hDet2 : tetDet (evalCombTet pos₁ (rotTet 2 q)) ≠ 0 := by
              rw [hRotDet]; exact ne_of_gt hDetT₀
            exact (hTetBaryUniq (evalCombTet pos₁ (rotTet 2 q)) x
              0 (tetBary0 T₀ x) (tetBary1 T₀ x) (tetBary3 T₀ x) hDet2
              (by linarith [h2z]) (by
                calc (0 : ℝ) • pos₁ q.2.2.1 + tetBary0 T₀ x • pos₁ q.1 +
                      tetBary1 T₀ x • pos₁ q.2.1 + tetBary3 T₀ x • pos₁ q.2.2.2
                    = tetBary0 T₀ x • pos₁ q.1 + tetBary1 T₀ x • pos₁ q.2.1 +
                        tetBary2 T₀ x • pos₁ q.2.2.1 + tetBary3 T₀ x • pos₁ q.2.2.2 := by
                        rw [← h2z]; abel
                  _ = x := hRec0)).1
          · rcases eq_or_lt_of_le hb3 with h3z | h3p
            · refine ⟨3, ?_⟩
              have hDet3 : tetDet (evalCombTet pos₁ (rotTet 3 q)) ≠ 0 := by
                rw [hRotDet]; exact ne_of_gt hDetT₀
              exact (hTetBaryUniq (evalCombTet pos₁ (rotTet 3 q)) x
                0 (tetBary0 T₀ x) (tetBary2 T₀ x) (tetBary1 T₀ x) hDet3
                (by linarith [h3z]) (by
                  calc (0 : ℝ) • pos₁ q.2.2.2 + tetBary0 T₀ x • pos₁ q.1 +
                        tetBary2 T₀ x • pos₁ q.2.2.1 + tetBary1 T₀ x • pos₁ q.2.1
                      = tetBary0 T₀ x • pos₁ q.1 + tetBary1 T₀ x • pos₁ q.2.1 +
                          tetBary2 T₀ x • pos₁ q.2.2.1 + tetBary3 T₀ x • pos₁ q.2.2.2 := by
                          rw [← h3z]; abel
                    _ = x := hRec0)).1
            · exact False.elim (hNotAllPos ⟨h0p, h1p, h2p, h3p⟩)
    obtain ⟨r₀, hr₀⟩ := hZeroSlot
    let q_rot := rotTet r₀ q
    let w := q_rot.1
    let u₁ := q_rot.2.1
    let u₂ := q_rot.2.2.1
    let u₃ := q_rot.2.2.2
    have hFinRot : tetFinset q_rot = tetFinset q := hRotFinset r₀ q
    let T_std := evalCombTet pos₁ q_rot
    have hr₀Std : tetBary0 T_std x = 0 := hr₀
    have hDetStd : 0 < tetDet T_std := by
      dsimp only [T_std, q_rot]; rw [hRotDet]; exact hDetT₀
    have hCellStd : polyCellSet (tetCell T_std) = convexHull ℝ (pos₁ '' ↑(tetFinset q)) := by
      rw [hCellEqHull pos₁ q_rot hDetStd, hFinRot]
    have hxCellStd : x ∈ polyCellSet (tetCell T_std) := by rwa [hCellStd]
    obtain ⟨_, hα₁_nn, hα₂_nn, hα₃_nn⟩ := (hTetCellMemIff T_std hDetStd x).mp hxCellStd
    let α₁ := tetBary1 T_std x
    let α₂ := tetBary2 T_std x
    let α₃ := tetBary3 T_std x
    have hαSum : α₁ + α₂ + α₃ = 1 := by
      have := hTetBarySum T_std x
      dsimp only [α₁, α₂, α₃]
      linarith [hr₀Std]
    let P₁ := pos₁ u₁
    let P₂ := pos₁ u₂
    let P₃ := pos₁ u₃
    have hTStdEq : T_std = (pos₁ w, P₁, P₂, P₃) := rfl
    have hxComb : α₁ • P₁ + α₂ • P₂ + α₃ • P₃ = x := by
      have hRec := hTetBaryRecon T_std x (ne_of_gt hDetStd)
      rw [hr₀Std, zero_smul, zero_add] at hRec
      exact hRec
    have hu₁_mem : u₁ ∈ tetFinset q := by rw [← hFinRot]; simp [tetFinset, u₁]
    have hu₂_mem : u₂ ∈ tetFinset q := by rw [← hFinRot]; simp [tetFinset, u₂]
    have hu₃_mem : u₃ ∈ tetFinset q := by rw [← hFinRot]; simp [tetFinset, u₃]
    have hα₁_pos : 0 < α₁ := by
      rcases eq_or_lt_of_le hα₁_nn with h0 | hp
      · exfalso
        have h0' : α₁ = 0 := h0.symm
        refine hNoSeg q hq u₂ hu₂_mem u₃ hu₃_mem ?_
        rw [segment_eq_image₂]
        refine ⟨(α₂, α₃), ⟨hα₂_nn, hα₃_nn, by linarith [h0']⟩, ?_⟩
        dsimp only
        rw [← hxComb, h0', zero_smul, zero_add]
      · exact hp
    have hα₂_pos : 0 < α₂ := by
      rcases eq_or_lt_of_le hα₂_nn with h0 | hp
      · exfalso
        have h0' : α₂ = 0 := h0.symm
        refine hNoSeg q hq u₁ hu₁_mem u₃ hu₃_mem ?_
        rw [segment_eq_image₂]
        refine ⟨(α₁, α₃), ⟨hα₁_nn, hα₃_nn, by linarith [h0']⟩, ?_⟩
        dsimp only
        rw [← hxComb, h0', zero_smul, add_zero]
      · exact hp
    have hα₃_pos : 0 < α₃ := by
      rcases eq_or_lt_of_le hα₃_nn with h0 | hp
      · exfalso
        have h0' : α₃ = 0 := h0.symm
        refine hNoSeg q hq u₁ hu₁_mem u₂ hu₂_mem ?_
        rw [segment_eq_image₂]
        refine ⟨(α₁, α₂), ⟨hα₁_nn, hα₂_nn, by linarith [h0']⟩, ?_⟩
        dsimp only
        rw [← hxComb, h0', zero_smul, add_zero]
      · exact hp
    obtain ⟨hwu₁P, hwu₂P, hwu₃P, hu₁u₂P, hu₁u₃P, hu₂u₃P⟩ :=
      hTetVertsDist T_std (ne_of_gt hDetStd)
    have hwu₁ : w ≠ u₁ := fun h => hwu₁P (congrArg pos₁ h)
    have hwu₂ : w ≠ u₂ := fun h => hwu₂P (congrArg pos₁ h)
    have hwu₃ : w ≠ u₃ := fun h => hwu₃P (congrArg pos₁ h)
    have hu₁u₂ : u₁ ≠ u₂ := fun h => hu₁u₂P (congrArg pos₁ h)
    have hu₁u₃ : u₁ ≠ u₃ := fun h => hu₁u₃P (congrArg pos₁ h)
    have hu₂u₃ : u₂ ≠ u₃ := fun h => hu₂u₃P (congrArg pos₁ h)
    let f : Finset (Fin N) := {u₁, u₂, u₃}
    have hf_sub : f ⊆ tetFinset q := by
      intro z hz
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hu₁_mem
      · exact hu₂_mem
      · exact hu₃_mem
    have hf_card : f.card = 3 := by
      dsimp only [f]
      rw [Finset.card_insert_of_notMem (by simp [hu₁u₂, hu₁u₃]),
        Finset.card_pair hu₂u₃]
    have hxHullF : x ∈ convexHull ℝ (pos₁ '' ↑f) := by
      let S_f := convexHull ℝ (pos₁ '' (↑f : Set (Fin N)))
      have hP₁ : P₁ ∈ S_f :=
        subset_convexHull ℝ _ (Set.mem_image_of_mem pos₁ (by simp [f]))
      have hP₂ : P₂ ∈ S_f :=
        subset_convexHull ℝ _ (Set.mem_image_of_mem pos₁ (by simp [f]))
      have hP₃ : P₃ ∈ S_f :=
        subset_convexHull ℝ _ (Set.mem_image_of_mem pos₁ (by simp [f]))
      let s₁₂ := α₁ + α₂
      have hs₁₂_pos : 0 < s₁₂ := add_pos hα₁_pos hα₂_pos
      let p₁₂ := (α₁ / s₁₂) • P₁ + (α₂ / s₁₂) • P₂
      have hp₁₂ : p₁₂ ∈ S_f :=
        (convex_convexHull ℝ _) hP₁ hP₂
          (div_nonneg (le_of_lt hα₁_pos) (le_of_lt hs₁₂_pos))
          (div_nonneg (le_of_lt hα₂_pos) (le_of_lt hs₁₂_pos))
          (by rw [← add_div, div_self (ne_of_gt hs₁₂_pos)])
      have hxEq : s₁₂ • p₁₂ + α₃ • P₃ = x := by
        dsimp only [p₁₂]
        rw [smul_add, smul_smul, smul_smul,
          mul_div_cancel₀ α₁ (ne_of_gt hs₁₂_pos),
          mul_div_cancel₀ α₂ (ne_of_gt hs₁₂_pos), hxComb]
      rw [← hxEq]
      exact (convex_convexHull ℝ _) hp₁₂ hP₃ (le_of_lt hs₁₂_pos) (le_of_lt hα₃_pos)
        (by dsimp only [s₁₂]; linarith)

    let n := crossR3 (P₂ - P₁) (P₃ - P₁)
    obtain ⟨hB0StdForm, hNormAtW⟩ :=
      hBary0OppNormal (pos₁ w) P₁ P₂ P₃ x (ne_of_gt hDetStd)
    have hn_ne : n ≠ 0 := by
      intro hn0
      have h := hNormAtW
      change inner ℝ n (pos₁ w - P₁) = -tetDet T_std at h
      rw [hn0, inner_zero_left] at h
      linarith
    have hxOnPlane : inner ℝ n (x - P₁) = 0 := by
      have h0 : tetBary0 T_std x = 0 := hr₀Std
      change tetBary0 T_std x = -inner ℝ n (x - P₁) / tetDet T_std at hB0StdForm
      rw [h0] at hB0StdForm
      have hMul : (0 : ℝ) * tetDet T_std =
          (-inner ℝ n (x - P₁) / tetDet T_std) * tetDet T_std :=
        congrArg (fun t => t * tetDet T_std) hB0StdForm
      rw [zero_mul, div_mul_cancel₀ _ (ne_of_gt hDetStd)] at hMul
      linarith

    
    have hUniqEq : ∀ q' : Fin N × Fin N × Fin N × Fin N,
        q' ∈ tets ∧ f ⊆ tetFinset q' → q' = q := by
      rintro q' ⟨hq', hf_sub'⟩
      by_contra hne
      let T'₀ := evalCombTet pos₁ q'
      have hDetT'₀ : 0 < tetDet T'₀ := (hDet₁₂ q' hq').1
      obtain ⟨hd01, hd02, hd03, hd12, hd13, hd23⟩ := hTetVertsDist T'₀ (ne_of_gt hDetT'₀)
      have hCard4 : (tetFinset q').card = 4 := by
        have hv01 : q'.1 ≠ q'.2.1 := fun h => hd01 (congrArg pos₁ h)
        have hv02 : q'.1 ≠ q'.2.2.1 := fun h => hd02 (congrArg pos₁ h)
        have hv03 : q'.1 ≠ q'.2.2.2 := fun h => hd03 (congrArg pos₁ h)
        have hv12 : q'.2.1 ≠ q'.2.2.1 := fun h => hd12 (congrArg pos₁ h)
        have hv13 : q'.2.1 ≠ q'.2.2.2 := fun h => hd13 (congrArg pos₁ h)
        have hv23 : q'.2.2.1 ≠ q'.2.2.2 := fun h => hd23 (congrArg pos₁ h)
        simp only [tetFinset]
        rw [Finset.card_insert_of_notMem (by simp [hv01, hv02, hv03]),
          Finset.card_insert_of_notMem (by simp [hv12, hv13]),
          Finset.card_pair hv23]
      have hSdiffCard : (tetFinset q' \ f).card = 1 := by
        have := Finset.card_sdiff_add_card_eq_card hf_sub'
        omega
      obtain ⟨w', hw'_sdiff⟩ := Finset.card_eq_one.mp hSdiffCard
      have hw'_mem_sdiff : w' ∈ tetFinset q' \ f := by
        rw [hw'_sdiff]; exact Finset.mem_singleton_self w'
      obtain ⟨hw'_in, hw'_not_f⟩ := Finset.mem_sdiff.mp hw'_mem_sdiff
      have hFinEq' : tetFinset q' = insert w' f := by
        ext z
        constructor
        · intro hz
          by_cases hzf : z ∈ f
          · exact Finset.mem_insert_of_mem hzf
          · have hz_sd : z ∈ tetFinset q' \ f := Finset.mem_sdiff.mpr ⟨hz, hzf⟩
            rw [hw'_sdiff, Finset.mem_singleton] at hz_sd
            exact Finset.mem_insert.mpr (Or.inl hz_sd)
        · intro hz
          rcases Finset.mem_insert.mp hz with rfl | hzf
          · exact hw'_in
          · exact hf_sub' hzf
      have hExRot' : ∃ r' : Fin 4, (rotTet r' q').1 = w' := by
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hw'_in
        rcases hw'_in with rfl | rfl | rfl | rfl
        · exact ⟨0, by simp [rotTet]⟩
        · exact ⟨1, by simp [rotTet]⟩
        · exact ⟨2, by simp [rotTet]⟩
        · exact ⟨3, by simp [rotTet]⟩
      obtain ⟨r', hr'⟩ := hExRot'
      let q'_rot := rotTet r' q'
      let T'_til := evalCombTet pos₁ q'_rot
      have hDetTil : 0 < tetDet T'_til := by
        dsimp only [T'_til, q'_rot]; rw [hRotDet]; exact hDetT'₀
      obtain ⟨ht01, ht02, ht03, ht12, ht13, ht23⟩ :=
        hTetVertsDist T'_til (ne_of_gt hDetTil)
      let v₁ := q'_rot.2.1
      let v₂ := q'_rot.2.2.1
      let v₃ := q'_rot.2.2.2
      have hw'v₁ : w' ≠ v₁ := by rw [← hr']; exact fun h => ht01 (congrArg pos₁ h)
      have hw'v₂ : w' ≠ v₂ := by rw [← hr']; exact fun h => ht02 (congrArg pos₁ h)
      have hw'v₃ : w' ≠ v₃ := by rw [← hr']; exact fun h => ht03 (congrArg pos₁ h)
      have hv₁v₂ : v₁ ≠ v₂ := fun h => ht12 (congrArg pos₁ h)
      have hv₁v₃ : v₁ ≠ v₃ := fun h => ht13 (congrArg pos₁ h)
      have hv₂v₃ : v₂ ≠ v₃ := fun h => ht23 (congrArg pos₁ h)
      have hSet3Eq : ({v₁, v₂, v₃} : Finset (Fin N)) = f := by
        have hRotF := hRotFinset r' q'
        rw [hFinEq'] at hRotF
        ext z
        constructor
        · intro hz
          have hz4 : z ∈ tetFinset q'_rot := by
            simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            exact Or.inr hz
          rw [hRotF, Finset.mem_insert] at hz4
          rcases hz4 with rfl | hzf
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with h | h | h
            · exact False.elim (hw'v₁ h)
            · exact False.elim (hw'v₂ h)
            · exact False.elim (hw'v₃ h)
          · exact hzf
        · intro hzf
          have hz4 : z ∈ tetFinset q'_rot := by
            rw [hRotF]; exact Finset.mem_insert_of_mem hzf
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hz4 ⊢
          rcases hz4 with hzw | hz3
          · rw [hr'] at hzw
            exact False.elim (hw'_not_f (hzw ▸ hzf))
          · exact hz3
      have hv₁_in : v₁ ∈ f := by rw [← hSet3Eq]; simp
      have hv₂_in : v₂ ∈ f := by rw [← hSet3Eq]; simp
      have hv₃_in : v₃ ∈ f := by rw [← hSet3Eq]; simp
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hv₁_in hv₂_in hv₃_in
      have hPermSign : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          0 < tetBary1 T'_til x ∧ 0 < tetBary2 T'_til x ∧ 0 < tetBary3 T'_til x ∧
          ∀ y : R3,
            inner ℝ (crossR3 (T'_til.2.2.1 - T'_til.2.1) (T'_til.2.2.2 - T'_til.2.1))
              (y - T'_til.2.1) = σ * inner ℝ n (y - P₁) := by
        rcases hv₁_in with hv₁_eq | hv₁_eq | hv₁_eq <;>
          rcases hv₂_in with hv₂_eq | hv₂_eq | hv₂_eq <;>
          rcases hv₃_in with hv₃_eq | hv₃_eq | hv₃_eq
        all_goals try (exfalso; exact hv₁v₂ (hv₁_eq.trans hv₂_eq.symm))
        all_goals try (exfalso; exact hv₁v₃ (hv₁_eq.trans hv₃_eq.symm))
        all_goals try (exfalso; exact hv₂v₃ (hv₂_eq.trans hv₃_eq.symm))
        · 
          have hb := hTetBaryUniq T'_til x 0 α₁ α₂ α₃ (ne_of_gt hDetTil) (by linarith) (by
            dsimp only [T'_til, evalCombTet]; change 0 • _ + α₁ • pos₁ v₁ + α₂ • pos₁ v₂ + α₃ • pos₁ v₃ = x
            rw [hv₁_eq, hv₂_eq, hv₃_eq, zero_smul, zero_add]; exact hxComb)
          refine ⟨1, Or.inl rfl, hb.2.1.symm ▸ hα₁_pos, hb.2.2.1.symm ▸ hα₂_pos,
            hb.2.2.2.symm ▸ hα₃_pos, fun y => ?_⟩
          dsimp only [T'_til, evalCombTet, n]
          change inner ℝ (crossR3 (pos₁ v₂ - pos₁ v₁) (pos₁ v₃ - pos₁ v₁)) (y - pos₁ v₁) = _
          rw [hv₁_eq, hv₂_eq, hv₃_eq, one_mul]
        · 
          have hb := hTetBaryUniq T'_til x 0 α₁ α₃ α₂ (ne_of_gt hDetTil) (by linarith) (by
            dsimp only [T'_til, evalCombTet]; change 0 • _ + α₁ • pos₁ v₁ + α₃ • pos₁ v₂ + α₂ • pos₁ v₃ = x
            rw [hv₁_eq, hv₂_eq, hv₃_eq, zero_smul, zero_add, ← hxComb]; abel)
          refine ⟨-1, Or.inr rfl, hb.2.1.symm ▸ hα₁_pos, hb.2.2.1.symm ▸ hα₃_pos,
            hb.2.2.2.symm ▸ hα₂_pos, fun y => ?_⟩
          dsimp only [T'_til, evalCombTet, n]
          change inner ℝ (crossR3 (pos₁ v₂ - pos₁ v₁) (pos₁ v₃ - pos₁ v₁)) (y - pos₁ v₁) = _
          rw [hv₁_eq, hv₂_eq, hv₃_eq, hInnerCross, hInnerCross]
          dsimp only [P₁, P₂, P₃, det3Vec]
          simp only [PiLp.sub_apply]
          ring
        · 
          have hb := hTetBaryUniq T'_til x 0 α₂ α₁ α₃ (ne_of_gt hDetTil) (by linarith) (by
            dsimp only [T'_til, evalCombTet]; change 0 • _ + α₂ • pos₁ v₁ + α₁ • pos₁ v₂ + α₃ • pos₁ v₃ = x
            rw [hv₁_eq, hv₂_eq, hv₃_eq, zero_smul, zero_add, ← hxComb]; abel)
          refine ⟨-1, Or.inr rfl, hb.2.1.symm ▸ hα₂_pos, hb.2.2.1.symm ▸ hα₁_pos,
            hb.2.2.2.symm ▸ hα₃_pos, fun y => ?_⟩
          dsimp only [T'_til, evalCombTet, n]
          change inner ℝ (crossR3 (pos₁ v₂ - pos₁ v₁) (pos₁ v₃ - pos₁ v₁)) (y - pos₁ v₁) = _
          rw [hv₁_eq, hv₂_eq, hv₃_eq, hInnerCross, hInnerCross]
          dsimp only [P₁, P₂, P₃, det3Vec]
          simp only [PiLp.sub_apply]
          ring
        · 
          have hb := hTetBaryUniq T'_til x 0 α₂ α₃ α₁ (ne_of_gt hDetTil) (by linarith) (by
            dsimp only [T'_til, evalCombTet]; change 0 • _ + α₂ • pos₁ v₁ + α₃ • pos₁ v₂ + α₁ • pos₁ v₃ = x
            rw [hv₁_eq, hv₂_eq, hv₃_eq, zero_smul, zero_add, ← hxComb]; abel)
          refine ⟨1, Or.inl rfl, hb.2.1.symm ▸ hα₂_pos, hb.2.2.1.symm ▸ hα₃_pos,
            hb.2.2.2.symm ▸ hα₁_pos, fun y => ?_⟩
          dsimp only [T'_til, evalCombTet, n]
          change inner ℝ (crossR3 (pos₁ v₂ - pos₁ v₁) (pos₁ v₃ - pos₁ v₁)) (y - pos₁ v₁) = _
          rw [hv₁_eq, hv₂_eq, hv₃_eq, hInnerCross, hInnerCross]
          dsimp only [P₁, P₂, P₃, det3Vec]
          simp only [PiLp.sub_apply]
          ring
        · 
          have hb := hTetBaryUniq T'_til x 0 α₃ α₁ α₂ (ne_of_gt hDetTil) (by linarith) (by
            dsimp only [T'_til, evalCombTet]; change 0 • _ + α₃ • pos₁ v₁ + α₁ • pos₁ v₂ + α₂ • pos₁ v₃ = x
            rw [hv₁_eq, hv₂_eq, hv₃_eq, zero_smul, zero_add, ← hxComb]; abel)
          refine ⟨1, Or.inl rfl, hb.2.1.symm ▸ hα₃_pos, hb.2.2.1.symm ▸ hα₁_pos,
            hb.2.2.2.symm ▸ hα₂_pos, fun y => ?_⟩
          dsimp only [T'_til, evalCombTet, n]
          change inner ℝ (crossR3 (pos₁ v₂ - pos₁ v₁) (pos₁ v₃ - pos₁ v₁)) (y - pos₁ v₁) = _
          rw [hv₁_eq, hv₂_eq, hv₃_eq, hInnerCross, hInnerCross]
          dsimp only [P₁, P₂, P₃, det3Vec]
          simp only [PiLp.sub_apply]
          ring
        · 
          have hb := hTetBaryUniq T'_til x 0 α₃ α₂ α₁ (ne_of_gt hDetTil) (by linarith) (by
            dsimp only [T'_til, evalCombTet]; change 0 • _ + α₃ • pos₁ v₁ + α₂ • pos₁ v₂ + α₁ • pos₁ v₃ = x
            rw [hv₁_eq, hv₂_eq, hv₃_eq, zero_smul, zero_add, ← hxComb]; abel)
          refine ⟨-1, Or.inr rfl, hb.2.1.symm ▸ hα₃_pos, hb.2.2.1.symm ▸ hα₂_pos,
            hb.2.2.2.symm ▸ hα₁_pos, fun y => ?_⟩
          dsimp only [T'_til, evalCombTet, n]
          change inner ℝ (crossR3 (pos₁ v₂ - pos₁ v₁) (pos₁ v₃ - pos₁ v₁)) (y - pos₁ v₁) = _
          rw [hv₁_eq, hv₂_eq, hv₃_eq, hInnerCross, hInnerCross]
          dsimp only [P₁, P₂, P₃, det3Vec]
          simp only [PiLp.sub_apply]
          ring
      obtain ⟨σ, hσ, hb1Til, hb2Til, hb3Til, hNormSign⟩ := hPermSign
      obtain ⟨_, hc1S, hc2S, hc3S⟩ := hContBary T_std
      obtain ⟨_, hc1T, hc2T, hc3T⟩ := hContBary T'_til
      let O_pos : Set R3 :=
        {y : R3 | 0 < tetBary1 T_std y ∧ 0 < tetBary2 T_std y ∧ 0 < tetBary3 T_std y ∧
          0 < tetBary1 T'_til y ∧ 0 < tetBary2 T'_til y ∧ 0 < tetBary3 T'_til y}
      have hOpenO : IsOpen O_pos :=
        (isOpen_lt continuous_const hc1S).inter
          ((isOpen_lt continuous_const hc2S).inter
            ((isOpen_lt continuous_const hc3S).inter
              ((isOpen_lt continuous_const hc1T).inter
                ((isOpen_lt continuous_const hc2T).inter (isOpen_lt continuous_const hc3T)))))
      obtain ⟨ε₀, hε₀, hBallO⟩ :=
        Metric.isOpen_iff.mp hOpenO x ⟨hα₁_pos, hα₂_pos, hα₃_pos, hb1Til, hb2Til, hb3Til⟩
      have hCellTil : polyCellSet (tetCell T'_til) = convexHull ℝ (pos₁ '' ↑(tetFinset q')) := by
        rw [hCellEqHull pos₁ q'_rot hDetTil, hRotFinset r' q']
      rcases hσ with rfl | rfl
      · 
        have hNormPos : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne
        let δ := ε₀ / (2 * ‖n‖)
        have hδ : 0 < δ := div_pos hε₀ (mul_pos two_pos hNormPos)
        let y := x - δ • n
        have hyBall : y ∈ Metric.ball x ε₀ := by
          rw [Metric.mem_ball, dist_eq_norm,
            show y - x = -(δ • n) from sub_sub_cancel_left x (δ • n),
            norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hδ)]
          have hEq : δ * ‖n‖ = ε₀ / 2 := by dsimp only [δ]; field_simp
          linarith
        obtain ⟨hy1S, hy2S, hy3S, hy1T, hy2T, hy3T⟩ := hBallO hyBall
        have hyInnerNeg : inner ℝ n (y - P₁) < 0 := by
          have hySub : y - P₁ = (x - P₁) - δ • n := by dsimp only [y]; abel
          rw [hySub, inner_sub_right, hxOnPlane, inner_smul_right, real_inner_self_eq_norm_sq]
          have : 0 < δ * ‖n‖ ^ 2 := mul_pos hδ (sq_pos_of_pos hNormPos)
          linarith
        have hy0S : 0 < tetBary0 T_std y := by
          rw [hTStdEq, (hBary0OppNormal (pos₁ w) P₁ P₂ P₃ y (ne_of_gt hDetStd)).1,
            hDivPosPos (show 0 < tetDet (pos₁ w, P₁, P₂, P₃) from hDetStd)]
          linarith
        have hy0T : 0 < tetBary0 T'_til y := by
          have hFormT := (hBary0OppNormal T'_til.1 T'_til.2.1 T'_til.2.2.1 T'_til.2.2.2 y
            (ne_of_gt hDetTil)).1
          change tetBary0 T'_til y = _ at hFormT
          rw [hFormT, hNormSign y, one_mul, hDivPosPos hDetTil]
          linarith
        have hyIntQ : y ∈ interior (polyCellSet (tetCell (evalCombTet pos₁ q))) := by
          rw [hCellEqHull pos₁ q hDetT₀, ← hCellStd]
          exact (hTetCellIntIff T_std hDetStd y).mpr ⟨hy0S, hy1S, hy2S, hy3S⟩
        have hyIntQ' : y ∈ interior (polyCellSet (tetCell (evalCombTet pos₁ q'))) := by
          rw [hCellEqHull pos₁ q' hDetT'₀, ← hCellTil]
          exact (hTetCellIntIff T'_til hDetTil y).mpr ⟨hy0T, hy1T, hy2T, hy3T⟩
        obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hq
        obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hq'
        have hij : (⟨i, hi⟩ : Fin tets.length) ≠ ⟨j, hj⟩ := by
          intro hEq
          have hi_val : i = j := congrArg Fin.val hEq
          subst hi_val
          exact hne (hj_eq.symm.trans hi_eq)
        have hDisjIJ := hDisj₁ ⟨i, hi⟩ ⟨j, hj⟩ hij
        dsimp only at hDisjIJ
        rw [hi_eq, hj_eq] at hDisjIJ
        exact Set.disjoint_left.mp hDisjIJ hyIntQ hyIntQ'
      · 
        have hBallSubX₁ : Metric.ball x ε₀ ⊆ X₁ := by
          intro y hyBall
          obtain ⟨hy1S, hy2S, hy3S, hy1T, hy2T, hy3T⟩ := hBallO hyBall
          rcases le_total (inner ℝ n (y - P₁)) 0 with hLe | hGe
          · have hy0S : 0 ≤ tetBary0 T_std y := by
              rw [hTStdEq, (hBary0OppNormal (pos₁ w) P₁ P₂ P₃ y (ne_of_gt hDetStd)).1,
                hDivNonnegPos (show 0 < tetDet (pos₁ w, P₁, P₂, P₃) from hDetStd)]
              linarith
            have hyC : y ∈ convexHull ℝ (pos₁ '' ↑(tetFinset q)) := by
              rw [← hCellStd]
              exact (hTetCellMemIff T_std hDetStd y).mpr
                ⟨hy0S, le_of_lt hy1S, le_of_lt hy2S, le_of_lt hy3S⟩
            exact Set.mem_biUnion hq hyC
          · have hy0T : 0 ≤ tetBary0 T'_til y := by
              have hFormT := (hBary0OppNormal T'_til.1 T'_til.2.1 T'_til.2.2.1 T'_til.2.2.2 y
                (ne_of_gt hDetTil)).1
              change tetBary0 T'_til y = _ at hFormT
              rw [hFormT, hNormSign y, hDivNonnegPos hDetTil]
              linarith
            have hyC' : y ∈ convexHull ℝ (pos₁ '' ↑(tetFinset q')) := by
              rw [← hCellTil]
              exact (hTetCellMemIff T'_til hDetTil y).mpr
                ⟨hy0T, le_of_lt hy1T, le_of_lt hy2T, le_of_lt hy3T⟩
            exact Set.mem_biUnion hq' hyC'
        exact hxNotInt
          (interior_maximal hBallSubX₁ Metric.isOpen_ball (Metric.mem_ball_self hε₀))

    have hUniq : ∃! q'' : Fin N × Fin N × Fin N × Fin N, q'' ∈ tets ∧ f ⊆ tetFinset q'' :=
      ⟨q, ⟨hq, hf_sub⟩, hUniqEq⟩
    refine ⟨⟨f, hf_card, hUniq, hxHullF⟩, ?_⟩

    
    have hFixF := hBdry₁₂ f hf_card hUniq
    have hu₁Fix : pos₁ u₁ = pos₂ u₁ := hFixF u₁ (by simp [f])
    have hu₂Fix : pos₁ u₂ = pos₂ u₂ := hFixF u₂ (by simp [f])
    have hu₃Fix : pos₁ u₃ = pos₂ u₃ := hFixF u₃ (by simp [f])
    let T₂ := evalCombTet pos₂ q_rot
    have hDetT₂ : 0 < tetDet T₂ := by
      dsimp only [T₂, q_rot]; rw [hRotDet]; exact (hDet₁₂ q hq).2
    have hT₂Eq : T₂ = (pos₂ w, P₁, P₂, P₃) := by
      dsimp only [T₂, evalCombTet, P₁, P₂, P₃]
      rw [hu₁Fix, hu₂Fix, hu₃Fix]
    have hBaryT₂AtX : tetBary0 T₂ x = 0 ∧ tetBary1 T₂ x = α₁ ∧
        tetBary2 T₂ x = α₂ ∧ tetBary3 T₂ x = α₃ := by
      refine hTetBaryUniq T₂ x 0 α₁ α₂ α₃ (ne_of_gt hDetT₂) (by linarith) ?_
      rw [hT₂Eq]
      dsimp only
      rw [zero_smul, zero_add]
      exact hxComb
    obtain ⟨_, hc1_1, hc2_1, hc3_1⟩ := hContBary T_std
    obtain ⟨_, hc1_2, hc2_2, hc3_2⟩ := hContBary T₂
    let O₁₂ : Set R3 :=
      {y : R3 | 0 < tetBary1 T_std y ∧ 0 < tetBary2 T_std y ∧ 0 < tetBary3 T_std y ∧
        0 < tetBary1 T₂ y ∧ 0 < tetBary2 T₂ y ∧ 0 < tetBary3 T₂ y}
    have hOpenO₁₂ : IsOpen O₁₂ :=
      (isOpen_lt continuous_const hc1_1).inter
        ((isOpen_lt continuous_const hc2_1).inter
          ((isOpen_lt continuous_const hc3_1).inter
            ((isOpen_lt continuous_const hc1_2).inter
              ((isOpen_lt continuous_const hc2_2).inter (isOpen_lt continuous_const hc3_2)))))
    obtain ⟨ε₁, hε₁, hBallO₁₂⟩ := Metric.isOpen_iff.mp hOpenO₁₂ x
      ⟨hα₁_pos, hα₂_pos, hα₃_pos,
        hBaryT₂AtX.2.1.symm ▸ hα₁_pos,
        hBaryT₂AtX.2.2.1.symm ▸ hα₂_pos,
        hBaryT₂AtX.2.2.2.symm ▸ hα₃_pos⟩
    have hCellT₂ : polyCellSet (tetCell T₂) = convexHull ℝ (pos₂ '' ↑(tetFinset q)) := by
      rw [hCellEqHull pos₂ q_rot hDetT₂, hFinRot]
    have hBallQEq : ∀ y ∈ Metric.ball x ε₁,
        (y ∈ convexHull ℝ (pos₁ '' ↑(tetFinset q)) ↔
         y ∈ convexHull ℝ (pos₂ '' ↑(tetFinset q))) := by
      intro y hy
      obtain ⟨hy1_1, hy2_1, hy3_1, hy1_2, hy2_2, hy3_2⟩ := hBallO₁₂ hy
      rw [← hCellStd, ← hCellT₂, hTetCellMemIff T_std hDetStd y, hTetCellMemIff T₂ hDetT₂ y]
      have h0_1 : 0 ≤ tetBary0 T_std y ↔ inner ℝ n (y - P₁) ≤ 0 := by
        rw [hTStdEq, (hBary0OppNormal (pos₁ w) P₁ P₂ P₃ y (ne_of_gt hDetStd)).1,
          hDivNonnegPos (show 0 < tetDet (pos₁ w, P₁, P₂, P₃) from hDetStd)]
        exact ⟨fun h => by linarith, fun h => by linarith⟩
      have h0_2 : 0 ≤ tetBary0 T₂ y ↔ inner ℝ n (y - P₁) ≤ 0 := by
        have hDetT₂' : tetDet (pos₂ w, P₁, P₂, P₃) ≠ 0 := by
          rw [← hT₂Eq]; exact ne_of_gt hDetT₂
        have hForm2 := (hBary0OppNormal (pos₂ w) P₁ P₂ P₃ y hDetT₂').1
        rw [← hT₂Eq] at hForm2
        rw [hForm2, hDivNonnegPos hDetT₂]
        exact ⟨fun h => by linarith, fun h => by linarith⟩
      constructor
      · rintro ⟨h0, _, _, _⟩
        exact ⟨h0_2.mpr (h0_1.mp h0), le_of_lt hy1_2, le_of_lt hy2_2, le_of_lt hy3_2⟩
      · rintro ⟨h0, _, _, _⟩
        exact ⟨h0_1.mpr (h0_2.mp h0), le_of_lt hy1_1, le_of_lt hy2_1, le_of_lt hy3_1⟩

    
    have hNotInOther : ∀ (pos : Fin N → R3),
        let T_k := evalCombTet pos q_rot
        0 < tetDet T_k →
        tetBary1 T_k x = α₁ → tetBary2 T_k x = α₂ → tetBary3 T_k x = α₃ →
        (∀ q₁ ∈ tets, ∀ q₂ ∈ tets,
          convexHull ℝ (pos '' ↑(tetFinset q₁)) ∩ convexHull ℝ (pos '' ↑(tetFinset q₂)) =
            convexHull ℝ (pos '' ↑(tetFinset q₁ ∩ tetFinset q₂))) →
        x ∈ convexHull ℝ (pos '' ↑(tetFinset q)) →
        ∀ q' ∈ tets, q' ≠ q → x ∉ convexHull ℝ (pos '' ↑(tetFinset q')) := by
      intro pos T_k hDetTk hb1x hb2x hb3x hConfK hxInQ q' hq' hne hxInQ'
      have hxInter : x ∈ convexHull ℝ (pos '' ↑(tetFinset q ∩ tetFinset q')) := by
        rw [← hConfK q hq q' hq']
        exact ⟨hxInQ, hxInQ'⟩
      let I := tetFinset q ∩ tetFinset q'
      obtain ⟨hv0B, hv1B, hv2B, hv3B⟩ := hTetVertBary T_k (ne_of_gt hDetTk)
      have hZeroPlaneConv : ∀ N_vec : R3, Convex ℝ {z : R3 | inner ℝ N_vec (z - T_k.1) = 0} := by
        intro N_vec z₁ hz₁ z₂ hz₂ a b _ _ hab
        change inner ℝ N_vec ((a • z₁ + b • z₂) - T_k.1) = 0
        have hSub : (a • z₁ + b • z₂) - T_k.1 = a • (z₁ - T_k.1) + b • (z₂ - T_k.1) := by
          have ha : a = 1 - b := by linarith
          rw [ha]; simp only [sub_smul, one_smul, smul_sub]; abel
        rw [hSub, inner_add_right, inner_smul_right, inner_smul_right, hz₁, hz₂]
        ring
      have hZeroMulBary : ∀ {N_vec : R3} {z : R3},
          inner ℝ N_vec (z - T_k.1) / tetDet T_k = 0 → inner ℝ N_vec (z - T_k.1) = 0 := by
        intro N_vec z hDiv
        have hMul : (inner ℝ N_vec (z - T_k.1) / tetDet T_k) * tetDet T_k = 0 * tetDet T_k :=
          congrArg (fun t => t * tetDet T_k) hDiv
        rwa [div_mul_cancel₀ _ (ne_of_gt hDetTk), zero_mul] at hMul
      have hu₁_I : u₁ ∈ I := by
        by_contra hnu₁
        have hSub : pos '' (↑I : Set (Fin N)) ⊆
            {z : R3 | inner ℝ (tetNormal1 T_k) (z - T_k.1) = 0} := by
          rintro _ ⟨v, hv, rfl⟩
          have hvq : v ∈ tetFinset q_rot := by rw [hFinRot]; exact (Finset.mem_inter.mp hv).1
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hvq
          rcases hvq with rfl | hvu₁ | rfl | rfl
          · exact hZeroMulBary hv0B.2.1
          · have hv_eq : v = u₁ := hvu₁
            exact False.elim (hnu₁ (hv_eq ▸ hv))
          · exact hZeroMulBary hv2B.2.1
          · exact hZeroMulBary hv3B.2.1
        have hxZ : inner ℝ (tetNormal1 T_k) (x - T_k.1) = 0 :=
          convexHull_min hSub (hZeroPlaneConv (tetNormal1 T_k)) hxInter
        have hb1Zero : tetBary1 T_k x = 0 := by unfold tetBary1; rw [hxZ, zero_div]
        linarith
      have hu₂_I : u₂ ∈ I := by
        by_contra hnu₂
        have hSub : pos '' (↑I : Set (Fin N)) ⊆
            {z : R3 | inner ℝ (tetNormal2 T_k) (z - T_k.1) = 0} := by
          rintro _ ⟨v, hv, rfl⟩
          have hvq : v ∈ tetFinset q_rot := by rw [hFinRot]; exact (Finset.mem_inter.mp hv).1
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hvq
          rcases hvq with rfl | rfl | hvu₂ | rfl
          · exact hZeroMulBary hv0B.2.2.1
          · exact hZeroMulBary hv1B.2.2.1
          · have hv_eq : v = u₂ := hvu₂
            exact False.elim (hnu₂ (hv_eq ▸ hv))
          · exact hZeroMulBary hv3B.2.2.1
        have hxZ : inner ℝ (tetNormal2 T_k) (x - T_k.1) = 0 :=
          convexHull_min hSub (hZeroPlaneConv (tetNormal2 T_k)) hxInter
        have hb2Zero : tetBary2 T_k x = 0 := by unfold tetBary2; rw [hxZ, zero_div]
        linarith
      have hu₃_I : u₃ ∈ I := by
        by_contra hnu₃
        have hSub : pos '' (↑I : Set (Fin N)) ⊆
            {z : R3 | inner ℝ (tetNormal3 T_k) (z - T_k.1) = 0} := by
          rintro _ ⟨v, hv, rfl⟩
          have hvq : v ∈ tetFinset q_rot := by rw [hFinRot]; exact (Finset.mem_inter.mp hv).1
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hvq
          rcases hvq with rfl | rfl | rfl | hvu₃
          · exact hZeroMulBary hv0B.2.2.2
          · exact hZeroMulBary hv1B.2.2.2
          · exact hZeroMulBary hv2B.2.2.2
          · have hv_eq : v = u₃ := hvu₃
            exact False.elim (hnu₃ (hv_eq ▸ hv))
        have hxZ : inner ℝ (tetNormal3 T_k) (x - T_k.1) = 0 :=
          convexHull_min hSub (hZeroPlaneConv (tetNormal3 T_k)) hxInter
        have hb3Zero : tetBary3 T_k x = 0 := by unfold tetBary3; rw [hxZ, zero_div]
        linarith
      have hfSubQ' : f ⊆ tetFinset q' := by
        intro z hz
        simp only [f, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact (Finset.mem_inter.mp hu₁_I).2
        · exact (Finset.mem_inter.mp hu₂_I).2
        · exact (Finset.mem_inter.mp hu₃_I).2
      exact hne (hUniqEq q' ⟨hq', hfSubQ'⟩)

    have hxInQ₂ : x ∈ convexHull ℝ (pos₂ '' ↑(tetFinset q)) := by
      rw [← hCellT₂, hTetCellMemIff T₂ hDetT₂ x]
      exact ⟨le_of_eq hBaryT₂AtX.1.symm,
        le_of_lt (hBaryT₂AtX.2.1.symm ▸ hα₁_pos),
        le_of_lt (hBaryT₂AtX.2.2.1.symm ▸ hα₂_pos),
        le_of_lt (hBaryT₂AtX.2.2.2.symm ▸ hα₃_pos)⟩

    let tets_other := tets.toFinset.erase q
    let F_other : Set R3 :=
      ⋃ q' ∈ tets_other,
        (convexHull ℝ (pos₁ '' ↑(tetFinset q')) ∪ convexHull ℝ (pos₂ '' ↑(tetFinset q')))
    have hClosedF : IsClosed F_other := by
      refine tets_other.finite_toSet.isClosed_biUnion fun q' _ => ?_
      exact ((hFinHullComp _ ((tetFinset q').finite_toSet.image pos₁)).isClosed).union
        ((hFinHullComp _ ((tetFinset q').finite_toSet.image pos₂)).isClosed)
    have hxNotF : x ∉ F_other := by
      intro hxF
      obtain ⟨q', hq'Mem, hxU⟩ := Set.mem_iUnion₂.mp hxF
      obtain ⟨hq'Ne, hq'Tets⟩ := Finset.mem_erase.mp hq'Mem
      have hq'In : q' ∈ tets := List.mem_toFinset.mp hq'Tets
      rcases hxU with hx1 | hx2
      · exact hNotInOther pos₁ hDetStd rfl rfl rfl hConf₁ hxq q' hq'In hq'Ne hx1
      · exact hNotInOther pos₂ hDetT₂ hBaryT₂AtX.2.1 hBaryT₂AtX.2.2.1 hBaryT₂AtX.2.2.2
          hConf₂ hxInQ₂ q' hq'In hq'Ne hx2
    obtain ⟨ε₂, hε₂, hBallF⟩ := Metric.isOpen_iff.mp hClosedF.isOpen_compl x hxNotF
    let ε := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    refine ⟨ε, hε, ?_⟩
    ext y
    simp only [Set.mem_inter_iff]
    constructor
    · rintro ⟨hyX₁, hyB⟩
      have hyB₁ : y ∈ Metric.ball x ε₁ :=
        Metric.ball_subset_ball (min_le_left ε₁ ε₂) hyB
      have hyB₂ : y ∈ Metric.ball x ε₂ :=
        Metric.ball_subset_ball (min_le_right ε₁ ε₂) hyB
      obtain ⟨q', hq', hyq'⟩ := Set.mem_iUnion₂.mp hyX₁
      by_cases hq'Eq : q' = q
      · subst hq'Eq
        exact ⟨Set.mem_biUnion hq ((hBallQEq y hyB₁).mp hyq'), hyB⟩
      · exfalso
        have hq'Mem : q' ∈ tets_other :=
          Finset.mem_erase.mpr ⟨hq'Eq, List.mem_toFinset.mpr hq'⟩
        exact hBallF hyB₂ (Set.mem_biUnion hq'Mem (Or.inl hyq'))
    · rintro ⟨hyX₂, hyB⟩
      have hyB₁ : y ∈ Metric.ball x ε₁ :=
        Metric.ball_subset_ball (min_le_left ε₁ ε₂) hyB
      have hyB₂ : y ∈ Metric.ball x ε₂ :=
        Metric.ball_subset_ball (min_le_right ε₁ ε₂) hyB
      obtain ⟨q', hq', hyq'⟩ := Set.mem_iUnion₂.mp hyX₂
      by_cases hq'Eq : q' = q
      · subst hq'Eq
        exact ⟨Set.mem_biUnion hq ((hBallQEq y hyB₁).mpr hyq'), hyB⟩
      · exfalso
        have hq'Mem : q' ∈ tets_other :=
          Finset.mem_erase.mpr ⟨hq'Eq, List.mem_toFinset.mpr hq'⟩
        exact hBallF hyB₂ (Set.mem_biUnion hq'Mem (Or.inr hyq'))

  
  
  
  have hGPSegAvoid : ∀ (segs : List (R3 × R3)) (z_end c : R3) (r : ℝ),
      0 < r →
      ∃ p ∈ Metric.ball c r,
        ∀ t : ℝ, t ≠ 1 → ∀ e ∈ segs, (1 - t) • p + t • z_end ∉ segment ℝ e.1 e.2 := by
    intro segs z_end c r hr
    obtain ⟨p, hpBall, hpAvoid⟩ :=
      hGPPoint c r hr (segs.map fun e => (z_end, e.1, e.2))
    refine ⟨p, hpBall, ?_⟩
    intro t ht1 e he hqSeg
    have hpNot : p ∉ affineSpan ℝ ({z_end, e.1, e.2} : Set R3) :=
      hpAvoid (z_end, e.1, e.2) (List.mem_map.mpr ⟨e, he, rfl⟩)
    let S_aff := affineSpan ℝ ({z_end, e.1, e.2} : Set R3)
    let q := (1 - t) • p + t • z_end
    have hzMem : z_end ∈ S_aff := subset_affineSpan ℝ _ (by simp)
    have hqMem : q ∈ S_aff := by
      rw [← convexHull_pair e.1 e.2] at hqSeg
      have hSub : ({e.1, e.2} : Set R3) ⊆ ({z_end, e.1, e.2} : Set R3) := by
        intro u hu; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢; tauto
      exact convexHull_subset_affineSpan _ (convexHull_mono hSub hqSeg)
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
    let μ : ℝ := -t / (1 - t)
    have hLineMem : AffineMap.lineMap q z_end μ ∈ S_aff :=
      AffineMap.lineMap_mem μ hqMem hzMem
    have hLineEq : AffineMap.lineMap q z_end μ = p := by
      rw [AffineMap.lineMap_apply_module]
      dsimp only [q]
      rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
      have hc1 : (1 - μ) * (1 - t) = 1 := by dsimp only [μ]; field_simp; ring
      have hc2 : (1 - μ) * t + μ = 0 := by dsimp only [μ]; field_simp; ring
      rw [hc1, hc2, one_smul, zero_smul, add_zero]
    rw [hLineEq] at hLineMem
    exact hpNot hLineMem

  have hGPRaySub : ∀ (Y₁ Y₂ : Set R3) (segs : List (R3 × R3)),
      IsCompact Y₁ → IsCompact Y₂ →
      Y₁ ⊆ closure (interior Y₁) →
      (∀ x ∈ (Y₁ \ interior Y₁) ∪ (Y₂ \ interior Y₂),
        (∀ e ∈ segs, x ∉ segment ℝ e.1 e.2) →
        ∃ ε : ℝ, 0 < ε ∧ Y₁ ∩ Metric.ball x ε = Y₂ ∩ Metric.ball x ε) →
      Y₁ ⊆ Y₂ := by
    intro Y₁ Y₂ segs hComp₁ hComp₂ hReg₁ hLoc
    have hClosed₁ : IsClosed Y₁ := hComp₁.isClosed
    have hClosed₂ : IsClosed Y₂ := hComp₂.isClosed
    suffices hIntSub : interior Y₁ ⊆ Y₂ from
      hReg₁.trans (closure_minimal hIntSub hClosed₂)
    intro p₀ hp₀
    rw [ ← hClosed₂.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨r₀, hr₀, hBallY₁⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp₀)
    let r := min ε r₀
    have hr : 0 < r := lt_min hε hr₀
    obtain ⟨R_max, hR_max⟩ := (hComp₁.union hComp₂).isBounded.exists_norm_le
    let M_out : ℝ := max R_max 0 + 2
    let p_out : R3 := BraidClosure.mkR3 M_out 0 0
    have hp_out_not : p_out ∉ Y₁ ∪ Y₂ := by
      intro hpMem
      have hNormLe : ‖p_out‖ ≤ R_max := hR_max p_out hpMem
      have hCoord0 : (p_out) 0 = M_out := (hMkR3 M_out 0 0).1
      have hCoordLe : |(p_out) 0| ≤ ‖p_out‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le p_out 0
      rw [hCoord0] at hCoordLe
      have hM_gt : R_max < M_out := by dsimp only [M_out]; linarith [le_max_left R_max 0]
      have hM_pos : 0 < M_out := by dsimp only [M_out]; linarith [le_max_right R_max 0]
      rw [abs_of_pos hM_pos] at hCoordLe
      linarith
    obtain ⟨p, hpBall, hpGP⟩ := hGPSegAvoid segs p_out p₀ r hr
    have hp_dist : dist p₀ p < ε := by
      rw [dist_comm]
      exact lt_of_lt_of_le (Metric.mem_ball.mp hpBall) (min_le_left ε r₀)
    have hpY₁ : p ∈ Y₁ :=
      hBallY₁ (Metric.ball_subset_ball (min_le_right ε r₀) hpBall)
    refine ⟨p, ?_, hp_dist⟩
    by_contra hpNotY₂
    let γ : ℝ → R3 := fun t => (1 - t) • p + t • p_out
    have hContγ : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    let D_raw : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | ¬ (γ t ∈ Y₁ ↔ γ t ∈ Y₂)}
    let T_diff : Set ℝ := closure D_raw
    have h0_mem : (0 : ℝ) ∈ D_raw := by
      refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
      have hγ0 : γ 0 = p := by dsimp only [γ]; simp
      rw [hγ0]
      intro hIff
      exact hpNotY₂ (hIff.mp hpY₁)
    have hT_ne : T_diff.Nonempty := ⟨0, subset_closure h0_mem⟩
    have hT_sub : T_diff ⊆ Set.Icc (0 : ℝ) 1 :=
      closure_minimal (fun _ ht => ht.1) isClosed_Icc
    have hCompT : IsCompact T_diff :=
      IsCompact.of_isClosed_subset isCompact_Icc isClosed_closure hT_sub
    let t_star : ℝ := sSup T_diff
    have ht_mem : t_star ∈ T_diff := hCompT.sSup_mem hT_ne
    obtain ⟨ht0, ht1⟩ := hT_sub ht_mem
    have hNoOut : ∀ s ∈ T_diff, γ s ∈ Y₁ ∪ Y₂ := by
      intro s hs
      by_contra hsOut
      let U_out : Set ℝ := γ ⁻¹' (Y₁ ∪ Y₂)ᶜ
      have hOpenOut : IsOpen U_out := (hClosed₁.union hClosed₂).isOpen_compl.preimage hContγ
      obtain ⟨t, htOut, htD⟩ := (mem_closure_iff.mp hs) U_out hOpenOut hsOut
      have h1 : γ t ∉ Y₁ := fun h => htOut (Or.inl h)
      have h2 : γ t ∉ Y₂ := fun h => htOut (Or.inr h)
      exact htD.2 ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩
    have ht_ne1 : t_star ≠ 1 := by
      intro hEq1
      have hγ1 : γ 1 = p_out := by dsimp only [γ]; simp
      have := hNoOut t_star ht_mem
      rw [hEq1, hγ1] at this
      exact hp_out_not this
    have ht_lt1 : t_star < 1 := lt_of_le_of_ne ht1 ht_ne1
    let x_star : R3 := γ t_star
    have hx_in_union : x_star ∈ Y₁ ∪ Y₂ := hNoOut t_star ht_mem
    have hx_not_both_int : ¬ (x_star ∈ interior Y₁ ∧ x_star ∈ interior Y₂) := by
      intro hBoth
      let U_in : Set ℝ := γ ⁻¹' (interior Y₁ ∩ interior Y₂)
      have hOpenIn : IsOpen U_in := (isOpen_interior.inter isOpen_interior).preimage hContγ
      obtain ⟨t, htIn, htD⟩ := (mem_closure_iff.mp ht_mem) U_in hOpenIn hBoth
      exact htD.2 ⟨fun _ => interior_subset htIn.2, fun _ => interior_subset htIn.1⟩
    have hx_not_int1_out2 : ¬ (x_star ∈ interior Y₁ ∧ x_star ∉ Y₂) := by
      intro hBad
      let W₁ : Set ℝ := γ ⁻¹' (interior Y₁ ∩ Y₂ᶜ)
      have hOpenW₁ : IsOpen W₁ := (isOpen_interior.inter hClosed₂.isOpen_compl).preimage hContγ
      obtain ⟨δ, hδ, hBallW₁⟩ := Metric.isOpen_iff.mp hOpenW₁ t_star hBad
      let η : ℝ := min (δ / 2) ((1 - t_star) / 2)
      have hη_pos : 0 < η := lt_min (half_pos hδ) (half_pos (by linarith))
      let t' : ℝ := t_star + η
      have ht'_Icc : t' ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨by linarith, ?_⟩
        have hη_le : η ≤ (1 - t_star) / 2 := min_le_right _ _
        linarith
      have ht'_ball : t' ∈ Metric.ball t_star δ := by
        rw [Metric.mem_ball, Real.dist_eq, show t' - t_star = η from add_sub_cancel_left _ _,
          abs_of_pos hη_pos]
        have hη_le : η ≤ δ / 2 := min_le_left _ _
        linarith
      obtain ⟨hγt'1, hγt'2⟩ := hBallW₁ ht'_ball
      have ht'_D : t' ∈ D_raw :=
        ⟨ht'_Icc, fun hIff => hγt'2 (hIff.mp (interior_subset hγt'1))⟩
      have ht'_le : t' ≤ t_star := le_csSup hCompT.bddAbove (subset_closure ht'_D)
      linarith
    have hx_not_int2_out1 : ¬ (x_star ∈ interior Y₂ ∧ x_star ∉ Y₁) := by
      intro hBad
      let W₂ : Set ℝ := γ ⁻¹' (interior Y₂ ∩ Y₁ᶜ)
      have hOpenW₂ : IsOpen W₂ := (isOpen_interior.inter hClosed₁.isOpen_compl).preimage hContγ
      obtain ⟨δ, hδ, hBallW₂⟩ := Metric.isOpen_iff.mp hOpenW₂ t_star hBad
      let η : ℝ := min (δ / 2) ((1 - t_star) / 2)
      have hη_pos : 0 < η := lt_min (half_pos hδ) (half_pos (by linarith))
      let t' : ℝ := t_star + η
      have ht'_Icc : t' ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨by linarith, ?_⟩
        have hη_le : η ≤ (1 - t_star) / 2 := min_le_right _ _
        linarith
      have ht'_ball : t' ∈ Metric.ball t_star δ := by
        rw [Metric.mem_ball, Real.dist_eq, show t' - t_star = η from add_sub_cancel_left _ _,
          abs_of_pos hη_pos]
        have hη_le : η ≤ δ / 2 := min_le_left _ _
        linarith
      obtain ⟨hγt'2, hγt'1⟩ := hBallW₂ ht'_ball
      have ht'_D : t' ∈ D_raw :=
        ⟨ht'_Icc, fun hIff => hγt'1 (hIff.mpr (interior_subset hγt'2))⟩
      have ht'_le : t' ≤ t_star := le_csSup hCompT.bddAbove (subset_closure ht'_D)
      linarith
    have hx_front : x_star ∈ (Y₁ \ interior Y₁) ∪ (Y₂ \ interior Y₂) := by
      rcases hx_in_union with hx1 | hx2
      · by_cases hi1 : x_star ∈ interior Y₁
        · have hx2 : x_star ∈ Y₂ := by
            by_contra hn2; exact hx_not_int1_out2 ⟨hi1, hn2⟩
          have hni2 : x_star ∉ interior Y₂ := fun hi2 => hx_not_both_int ⟨hi1, hi2⟩
          exact Or.inr ⟨hx2, hni2⟩
        · exact Or.inl ⟨hx1, hi1⟩
      · by_cases hi2 : x_star ∈ interior Y₂
        · have hx1 : x_star ∈ Y₁ := by
            by_contra hn1; exact hx_not_int2_out1 ⟨hi2, hn1⟩
          have hni1 : x_star ∉ interior Y₁ := fun hi1 => hx_not_both_int ⟨hi1, hi2⟩
          exact Or.inl ⟨hx1, hni1⟩
        · exact Or.inr ⟨hx2, hi2⟩
    obtain ⟨ε_s, hε_s, hBallEq⟩ := hLoc x_star hx_front (hpGP t_star ht_ne1)
    let U_ball : Set ℝ := γ ⁻¹' Metric.ball x_star ε_s
    have hOpenB : IsOpen U_ball := Metric.isOpen_ball.preimage hContγ
    obtain ⟨t, htB, htD⟩ :=
      (mem_closure_iff.mp ht_mem) U_ball hOpenB (Metric.mem_ball_self hε_s)
    have hEqAtT : γ t ∈ Y₁ ↔ γ t ∈ Y₂ := by
      have hMemEq := Set.ext_iff.mp hBallEq (γ t)
      simp only [Set.mem_inter_iff] at hMemEq
      exact ⟨fun h1 => (hMemEq.mp ⟨h1, htB⟩).1, fun h2 => (hMemEq.mpr ⟨h2, htB⟩).1⟩
    exact htD.2 hEqAtT

  have hGPFrontierSub : ∀ (X₁ B : Set R3) (segs : List (R3 × R3)),
      IsCompact X₁ → X₁ ⊆ closure (interior X₁) → IsClosed B →
      (∀ x ∈ X₁ \ interior X₁, (∀ e ∈ segs, x ∉ segment ℝ e.1 e.2) → x ∈ B) →
      X₁ \ interior X₁ ⊆ B := by
    intro X₁ B segs hComp₁ hReg₁ hClosedB hFrontB x₀ ⟨hx₀X₁, hx₀NotInt⟩
    by_contra hx₀NotB
    obtain ⟨r₀, hr₀, hBallB⟩ := Metric.isOpen_iff.mp hClosedB.isOpen_compl x₀ hx₀NotB
    have hNotSubX₁ : ¬ (Metric.ball x₀ r₀ ⊆ X₁) := fun hSub =>
      hx₀NotInt (interior_maximal hSub Metric.isOpen_ball (Metric.mem_ball_self hr₀))
    obtain ⟨y_out, hy_out_ball, hy_out_notX₁⟩ := Set.not_subset.mp hNotSubX₁
    obtain ⟨z_in, ⟨hz_in_ball, hz_in_int⟩⟩ :=
      (mem_closure_iff.mp (hReg₁ hx₀X₁)) (Metric.ball x₀ r₀) Metric.isOpen_ball
        (Metric.mem_ball_self hr₀)
    obtain ⟨ρ, hρ, hBallZ⟩ :=
      Metric.isOpen_iff.mp (Metric.isOpen_ball.inter isOpen_interior) z_in ⟨hz_in_ball, hz_in_int⟩
    obtain ⟨p, hpBall, hpGP⟩ := hGPSegAvoid segs y_out z_in ρ hρ
    obtain ⟨hpInBall0, hpInInt⟩ := hBallZ hpBall
    let γ : ℝ → R3 := fun t => (1 - t) • p + t • y_out
    have hContγ : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    let S_in : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ γ ⁻¹' X₁
    have hClosedS : IsClosed S_in := isClosed_Icc.inter (hComp₁.isClosed.preimage hContγ)
    have hCompS : IsCompact S_in :=
      IsCompact.of_isClosed_subset isCompact_Icc hClosedS (fun _ ht => ht.1)
    have h0_S : (0 : ℝ) ∈ S_in := by
      refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
      change γ 0 ∈ X₁
      have hγ0 : γ 0 = p := by dsimp only [γ]; simp
      rw [hγ0]
      exact interior_subset hpInInt
    let t₁ : ℝ := sSup S_in
    have ht₁_mem : t₁ ∈ S_in := hCompS.sSup_mem ⟨0, h0_S⟩
    obtain ⟨⟨ht₁_0, ht₁_1⟩, hγt₁_X₁⟩ := ht₁_mem
    have ht₁_ne1 : t₁ ≠ 1 := by
      intro hEq1
      have hγ1 : γ 1 = y_out := by dsimp only [γ]; simp
      have hMem1 : γ t₁ ∈ X₁ := hγt₁_X₁
      rw [hEq1, hγ1] at hMem1
      exact hy_out_notX₁ hMem1
    have ht₁_lt1 : t₁ < 1 := lt_of_le_of_ne ht₁_1 ht₁_ne1
    have hγt₁_not_int : γ t₁ ∉ interior X₁ := by
      intro hInt
      obtain ⟨δ, hδ, hBallInt⟩ :=
        Metric.isOpen_iff.mp (isOpen_interior.preimage hContγ) t₁ hInt
      let η : ℝ := min (δ / 2) ((1 - t₁) / 2)
      have hη_pos : 0 < η := lt_min (half_pos hδ) (half_pos (by linarith))
      let t' : ℝ := t₁ + η
      have ht'_Icc : t' ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨by linarith, ?_⟩
        have hη_le : η ≤ (1 - t₁) / 2 := min_le_right _ _
        linarith
      have ht'_ball : t' ∈ Metric.ball t₁ δ := by
        rw [Metric.mem_ball, Real.dist_eq, show t' - t₁ = η from add_sub_cancel_left _ _,
          abs_of_pos hη_pos]
        have hη_le : η ≤ δ / 2 := min_le_left _ _
        linarith
      have hγt'_int : γ t' ∈ interior X₁ := hBallInt ht'_ball
      have hγt'_X₁ : γ t' ∈ X₁ := interior_subset hγt'_int
      have ht'_S : t' ∈ S_in := ⟨ht'_Icc, hγt'_X₁⟩
      have ht'_le : t' ≤ t₁ := le_csSup hCompS.bddAbove ht'_S
      linarith
    have hγt₁_B : γ t₁ ∈ B :=
      hFrontB (γ t₁) ⟨hγt₁_X₁, hγt₁_not_int⟩ (hpGP t₁ ht₁_ne1)
    have hγt₁_ball0 : γ t₁ ∈ Metric.ball x₀ r₀ :=
      (convex_ball x₀ r₀) hpInBall0 hy_out_ball (by linarith) ht₁_0 (by ring)
    exact hBallB hγt₁_ball0 hγt₁_B

  
  
  
  have hAffEqConvex : ∀ (F₁ F₂ : R3 →ᵃ[ℝ] R3), Convex ℝ {z : R3 | F₁ z = F₂ z} := by
    intro F₁ F₂ z₁ hz₁ z₂ hz₂ a b _ _ hab
    change F₁ (a • z₁ + b • z₂) = F₂ (a • z₁ + b • z₂)
    have hcomb : a • z₁ + b • z₂ = b • (z₂ -ᵥ z₁) +ᵥ z₁ := by
      have ha : a = 1 - b := by linarith
      rw [ha, vsub_eq_sub, vadd_eq_add, sub_smul, one_smul, smul_sub]
      abel
    rw [hcomb, F₁.map_vadd, F₂.map_vadd, LinearMap.map_smul, LinearMap.map_smul,
      F₁.linear_apply_vsub, F₂.linear_apply_vsub, hz₁, hz₂]

  have hTetMapVert : ∀ (pos_src pos_dst : Fin N → R3) (q : Fin N × Fin N × Fin N × Fin N),
      0 < tetDet (evalCombTet pos_src q) → 0 < tetDet (evalCombTet pos_dst q) →
      ∀ v ∈ tetFinset q,
        tetAffineMap (evalCombTet pos_src q) (evalCombTet pos_dst q) (pos_src v) = pos_dst v := by
    intro pos_src pos_dst q hDetS hDetD v hv
    obtain ⟨hv0, hv1, hv2, hv3⟩ :=
      (hTetBasic (evalCombTet pos_src q) (evalCombTet pos_dst q) hDetS hDetD).2.2.2.1
    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact hv0
    · exact hv1
    · exact hv2
    · exact hv3

  have hPasteAndCubePA : ∀ (pos_src pos_dst : Fin N → R3),
      (∀ q ∈ tets, 0 < tetDet (evalCombTet pos_src q) ∧ 0 < tetDet (evalCombTet pos_dst q)) →
      (∀ q₁ ∈ tets, ∀ q₂ ∈ tets,
        convexHull ℝ (pos_src '' ↑(tetFinset q₁)) ∩ convexHull ℝ (pos_src '' ↑(tetFinset q₂)) =
          convexHull ℝ (pos_src '' ↑(tetFinset q₁ ∩ tetFinset q₂))) →
      (∀ q ∈ tets, ∀ x ∈ convexHull ℝ (pos_src '' ↑(tetFinset q)),
        x ∉ interior (⋃ r ∈ tets, convexHull ℝ (pos_src '' ↑(tetFinset r))) →
        tetAffineMap (evalCombTet pos_src q) (evalCombTet pos_dst q) x = x) →
      ∃ Φ : R3 → R3,
        Continuous Φ ∧
        (∀ q ∈ tets, ∀ x ∈ convexHull ℝ (pos_src '' ↑(tetFinset q)),
          Φ x = tetAffineMap (evalCombTet pos_src q) (evalCombTet pos_dst q) x) ∧
        (∀ x : R3, x ∉ (⋃ q ∈ tets, convexHull ℝ (pos_src '' ↑(tetFinset q))) → Φ x = x) ∧
        (∀ R : ℝ, 0 < R → IsPiecewiseAffineMapOn (closedCube3 R) Φ) := by
    intro pos_src pos_dst hDetSD hConfSrc hFrontFix
    let C_src : (Fin N × Fin N × Fin N × Fin N) → Set R3 :=
      fun q => convexHull ℝ (pos_src '' ↑(tetFinset q))
    let A_map : (Fin N × Fin N × Fin N × Fin N) → (R3 →ᵃ[ℝ] R3) :=
      fun q => tetAffineMap (evalCombTet pos_src q) (evalCombTet pos_dst q)
    let X_src : Set R3 := ⋃ q ∈ tets, C_src q

    have hOverlap : ∀ q₁ ∈ tets, ∀ q₂ ∈ tets, ∀ x ∈ C_src q₁, x ∈ C_src q₂ →
        A_map q₁ x = A_map q₂ x := by
      intro q₁ hq₁ q₂ hq₂ x hx₁ hx₂
      have hxInter : x ∈ convexHull ℝ (pos_src '' ↑(tetFinset q₁ ∩ tetFinset q₂)) := by
        rw [← hConfSrc q₁ hq₁ q₂ hq₂]
        exact ⟨hx₁, hx₂⟩
      have hSub : pos_src '' (↑(tetFinset q₁ ∩ tetFinset q₂) : Set (Fin N)) ⊆
          {z : R3 | A_map q₁ z = A_map q₂ z} := by
        rintro _ ⟨v, hv, rfl⟩
        obtain ⟨hv₁, hv₂⟩ := Finset.mem_inter.mp hv
        change A_map q₁ (pos_src v) = A_map q₂ (pos_src v)
        rw [hTetMapVert pos_src pos_dst q₁ (hDetSD q₁ hq₁).1 (hDetSD q₁ hq₁).2 v hv₁,
          hTetMapVert pos_src pos_dst q₂ (hDetSD q₂ hq₂).1 (hDetSD q₂ hq₂).2 v hv₂]
      exact convexHull_min hSub (hAffEqConvex (A_map q₁) (A_map q₂)) hxInter

    let Φ : R3 → R3 := fun x =>
      if h : ∃ q ∈ tets, x ∈ C_src q then A_map (Classical.choose h) x else x

    have hΦ_on : ∀ q ∈ tets, ∀ x ∈ C_src q, Φ x = A_map q x := by
      intro q hq x hx
      dsimp only [Φ]
      split_ifs with hEx
      · obtain ⟨hr, hxr⟩ := Classical.choose_spec hEx
        exact hOverlap (Classical.choose hEx) hr q hq x hxr hx
      · exact False.elim (hEx ⟨q, hq, hx⟩)

    have hΦ_out : ∀ x : R3, x ∉ X_src → Φ x = x := by
      intro x hxOut
      dsimp only [Φ]
      split_ifs with hEx
      · obtain ⟨q, hq, hx⟩ := hEx
        exact False.elim (hxOut (Set.mem_biUnion hq hx))
      · rfl

    have hListClosedCont : ∀ L : List (Fin N × Fin N × Fin N × Fin N),
        (∀ q ∈ L, q ∈ tets) →
        IsClosed (⋃ q ∈ L, C_src q) ∧ ContinuousOn Φ (⋃ q ∈ L, C_src q) := by
      intro L
      induction L with
      | nil =>
          intro _
          simp only [List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty]
          exact ⟨isClosed_empty, continuousOn_empty Φ⟩
      | cons q qs ih =>
          intro hSubL
          have hq : q ∈ tets := hSubL q (by simp)
          obtain ⟨hClosedQs, hContQs⟩ := ih (fun r hr => hSubL r (by simp [hr]))
          have hClosedQ : IsClosed (C_src q) :=
            (hFinHullComp _ ((tetFinset q).finite_toSet.image pos_src)).isClosed
          have hContQ : ContinuousOn Φ (C_src q) :=
            (A_map q).continuous_of_finiteDimensional.continuousOn.congr
              (fun x hx => hΦ_on q hq x hx)
          have hCons : (⋃ r ∈ q :: qs, C_src r) = C_src q ∪ ⋃ r ∈ qs, C_src r := by
            ext z; simp
          rw [hCons]
          exact ⟨hClosedQ.union hClosedQs,
            ContinuousOn.union_of_isClosed hContQ hContQs hClosedQ hClosedQs⟩

    obtain ⟨hClosedX, hContX⟩ := hListClosedCont tets (fun _ h => h)
    let Y_ext : Set R3 := (interior X_src)ᶜ
    have hClosedY : IsClosed Y_ext := isClosed_compl_iff.mpr isOpen_interior
    have hEqIdY : Set.EqOn Φ id Y_ext := by
      intro x hxY
      by_cases hxIn : x ∈ X_src
      · obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.mp hxIn
        rw [hΦ_on q hq x hxq]
        exact hFrontFix q hq x hxq hxY
      · exact hΦ_out x hxIn
    have hContY : ContinuousOn Φ Y_ext := continuous_id.continuousOn.congr hEqIdY
    have hUnionUniv : X_src ∪ Y_ext = Set.univ := by
      ext x
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      by_cases hx : x ∈ X_src
      · exact Or.inl hx
      · exact Or.inr (fun hInt => hx (interior_subset hInt))
    have hContUniv : ContinuousOn Φ Set.univ := by
      rw [← hUnionUniv]
      exact ContinuousOn.union_of_isClosed hContX hContY hClosedX hClosedY
    have hContΦ : Continuous Φ := continuousOn_univ.mp hContUniv

    refine ⟨Φ, hContΦ, hΦ_on, hΦ_out, ?_⟩
    intro R hR
    let planes : List (R3 × ℝ) :=
      tets.flatMap (fun q => tetCell (evalCombTet pos_src q))
    obtain ⟨cells, hPart, hSign⟩ := hSplitCube R hR planes
    refine ⟨hContΦ.continuousOn, cells, hPart, ?_⟩
    intro H hH
    have hPolyConv : Convex ℝ (polyCellSet H) := by
      intro x₁ hx₁ x₂ hx₂ a b ha hb hab p hp
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      calc a * inner ℝ p.1 x₁ + b * inner ℝ p.1 x₂
          ≤ a * p.2 + b * p.2 :=
            add_le_add (mul_le_mul_of_nonneg_left (hx₁ p hp) ha)
              (mul_le_mul_of_nonneg_left (hx₂ p hp) hb)
        _ = (a + b) * p.2 := by ring
        _ = p.2 := by rw [hab, one_mul]
    have hPolyClosed : ∀ L : PolyCell3, IsClosed (polyCellSet L) := by
      intro L
      induction L with
      | nil =>
          have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
          rw [hEq]; exact isClosed_univ
      | cons p ps ih =>
          have hEq : polyCellSet (p :: ps) =
              {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet ps := by
            ext x; simp [polyCellSet]
          rw [hEq]
          exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih
    by_cases hHit : ∃ q ∈ tets, ∃ y ∈ interior (polyCellSet H), y ∈ C_src q
    · obtain ⟨q, hq, y, hyIntH, hyCq⟩ := hHit
      let T_q := evalCombTet pos_src q
      have hDetTq : 0 < tetDet T_q := (hDetSD q hq).1
      have hyCellTq : y ∈ polyCellSet (tetCell T_q) := by
        rwa [hCellEqHull pos_src q hDetTq]
      obtain ⟨ε, hε, hBallH⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hyIntH)
      have hSubH : polyCellSet H ⊆ C_src q := by
        dsimp only [C_src]
        rw [← hCellEqHull pos_src q hDetTq]
        intro x hxH p hp
        have hpPlanes : p ∈ planes := List.mem_flatMap.mpr ⟨q, hq, hp⟩
        rcases hSign H hH p hpPlanes with hLe | hGe
        · exact hLe x hxH
        · exfalso
          have hp0 : p.1 ≠ 0 := hTetCellNormalsNe T_q hDetTq p hp
          have hNormPos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp0
          let δ := ε / (2 * ‖p.1‖)
          have hδ : 0 < δ := div_pos hε (mul_pos two_pos hNormPos)
          let z := y - δ • p.1
          have hzBall : z ∈ Metric.ball y ε := by
            rw [Metric.mem_ball, dist_eq_norm,
              show z - y = -(δ • p.1) from sub_sub_cancel_left y (δ • p.1),
              norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hδ)]
            have hEq : δ * ‖p.1‖ = ε / 2 := by dsimp only [δ]; field_simp
            linarith
          have hzGe : p.2 ≤ inner ℝ p.1 z := hGe z (hBallH hzBall)
          have hyLe : inner ℝ p.1 y ≤ p.2 := hyCellTq p hp
          have hzInner : inner ℝ p.1 z = inner ℝ p.1 y - δ * ‖p.1‖ ^ 2 := by
            dsimp only [z]
            rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
          have hPosTerm : 0 < δ * ‖p.1‖ ^ 2 := mul_pos hδ (sq_pos_of_pos hNormPos)
          linarith
      exact ⟨A_map q, fun x hxH => hΦ_on q hq x (hSubH hxH)⟩
    · refine ⟨AffineMap.id ℝ R3, ?_⟩
      have hEqInt : Set.EqOn Φ (AffineMap.id ℝ R3) (interior (polyCellSet H)) := by
        intro y hyIntH
        have hyOut : y ∉ X_src := by
          intro hyIn
          obtain ⟨q, hq, hyCq⟩ := Set.mem_iUnion₂.mp hyIn
          exact hHit ⟨q, hq, y, hyIntH, hyCq⟩
        exact hΦ_out y hyOut
      have hEqClos : Set.EqOn Φ (AffineMap.id ℝ R3) (closure (interior (polyCellSet H))) :=
        hEqInt.closure hContΦ continuous_id
      have hClosEq : closure (interior (polyCellSet H)) = polyCellSet H :=
        (hPolyConv.closure_interior_eq_closure_of_nonempty_interior (hPart.1 H hH)).trans
          (hPolyClosed H).closure_eq
      rwa [hClosEq] at hEqClos

  
  
  
  let C_dom : (Fin N × Fin N × Fin N × Fin N) → Set R3 :=
    fun q => convexHull ℝ (pos_dom '' ↑(tetFinset q))
  let C_tgt : (Fin N × Fin N × Fin N × Fin N) → Set R3 :=
    fun q => convexHull ℝ (pos_tgt '' ↑(tetFinset q))
  let X_dom : Set R3 := ⋃ q ∈ tets, C_dom q
  let X_tgt : Set R3 := ⋃ q ∈ tets, C_tgt q

  have hCompAndReg : ∀ (pos : Fin N → R3),
      (∀ q ∈ tets, 0 < tetDet (evalCombTet pos q)) →
      IsCompact (⋃ q ∈ tets, convexHull ℝ (pos '' ↑(tetFinset q))) ∧
      (⋃ q ∈ tets, convexHull ℝ (pos '' ↑(tetFinset q))) ⊆
        closure (interior (⋃ q ∈ tets, convexHull ℝ (pos '' ↑(tetFinset q)))) := by
    intro pos hDetPos
    have hComp : IsCompact (⋃ q ∈ tets, convexHull ℝ (pos '' ↑(tetFinset q))) := by
      have hEqFin : (⋃ q ∈ tets, convexHull ℝ (pos '' ↑(tetFinset q))) =
          ⋃ q ∈ tets.toFinset, convexHull ℝ (pos '' ↑(tetFinset q)) := by
        ext x; simp only [Set.mem_iUnion, List.mem_toFinset]
      rw [hEqFin]
      exact tets.toFinset.finite_toSet.isCompact_biUnion fun q _ =>
        hFinHullComp _ ((tetFinset q).finite_toSet.image pos)
    refine ⟨hComp, ?_⟩
    intro x hx
    obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.mp hx
    let C_q := convexHull ℝ (pos '' ↑(tetFinset q))
    have hDetQ : 0 < tetDet (evalCombTet pos q) := hDetPos q hq
    have hIntNe : (interior C_q).Nonempty := by
      dsimp only [C_q]
      rw [← hCellEqHull pos q hDetQ]
      exact (hTetBasic (evalCombTet pos q) (evalCombTet pos q) hDetQ hDetQ).2.1
    have hConvQ : Convex ℝ C_q := convex_convexHull ℝ _
    have hClosedQ : IsClosed C_q :=
      (hFinHullComp _ ((tetFinset q).finite_toSet.image pos)).isClosed
    have hClosQ : closure (interior C_q) = C_q :=
      (hConvQ.closure_interior_eq_closure_of_nonempty_interior hIntNe).trans hClosedQ.closure_eq
    have hxqClos : x ∈ closure (interior C_q) := by rwa [hClosQ]
    have hSubU : C_q ⊆ ⋃ r ∈ tets, convexHull ℝ (pos '' ↑(tetFinset r)) :=
      fun z hz => Set.mem_iUnion₂.mpr ⟨q, hq, hz⟩
    exact closure_mono (interior_mono hSubU) hxqClos

  obtain ⟨hCompDom, hRegDom⟩ := hCompAndReg pos_dom (fun q hq => (hDet q hq).1)
  obtain ⟨hCompTgt, hRegTgt⟩ := hCompAndReg pos_tgt (fun q hq => (hDet q hq).2)

  let B_faces : Finset (Finset (Fin N)) :=
    Finset.univ.filter (fun f =>
      f.card = 3 ∧ ∃! q : Fin N × Fin N × Fin N × Fin N, q ∈ tets ∧ f ⊆ tetFinset q)
  let B_bdry : Set R3 := ⋃ f ∈ B_faces, convexHull ℝ (pos_dom '' ↑f)
  have hClosedB : IsClosed B_bdry :=
    B_faces.finite_toSet.isClosed_biUnion fun f _ =>
      (hFinHullComp _ (f.finite_toSet.image pos_dom)).isClosed

  let tetPairs : (Fin N → R3) → (Fin N × Fin N × Fin N × Fin N) → List (R3 × R3) :=
    fun pos q =>
      let vs : List (Fin N) := [q.1, q.2.1, q.2.2.1, q.2.2.2]
      vs.flatMap (fun u => vs.map (fun v => (pos u, pos v)))
  let segs : List (R3 × R3) :=
    tets.flatMap (tetPairs pos_dom) ++ tets.flatMap (tetPairs pos_tgt)

  have hAvoidPairs : ∀ (x : R3),
      (∀ e ∈ segs, x ∉ segment ℝ e.1 e.2) →
      (∀ q ∈ tets, ∀ u ∈ tetFinset q, ∀ v ∈ tetFinset q,
        x ∉ segment ℝ (pos_dom u) (pos_dom v)) ∧
      (∀ q ∈ tets, ∀ u ∈ tetFinset q, ∀ v ∈ tetFinset q,
        x ∉ segment ℝ (pos_tgt u) (pos_tgt v)) := by
    intro x hAvoid
    have hMemVs : ∀ (q : Fin N × Fin N × Fin N × Fin N) (u : Fin N),
        u ∈ tetFinset q → u ∈ [q.1, q.2.1, q.2.2.1, q.2.2.2] := by
      intro q u hu
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
      simp [hu]
    refine ⟨?_, ?_⟩
    · intro q hq u hu v hv
      refine hAvoid (pos_dom u, pos_dom v) (List.mem_append.mpr (Or.inl ?_))
      exact List.mem_flatMap.mpr ⟨q, hq, List.mem_flatMap.mpr
        ⟨u, hMemVs q u hu, List.mem_map.mpr ⟨v, hMemVs q v hv, rfl⟩⟩⟩
    · intro q hq u hu v hv
      refine hAvoid (pos_tgt u, pos_tgt v) (List.mem_append.mpr (Or.inr ?_))
      exact List.mem_flatMap.mpr ⟨q, hq, List.mem_flatMap.mpr
        ⟨u, hMemVs q u hu, List.mem_map.mpr ⟨v, hMemVs q v hv, rfl⟩⟩⟩

  have hDetSwap : ∀ q ∈ tets,
      0 < tetDet (evalCombTet pos_tgt q) ∧ 0 < tetDet (evalCombTet pos_dom q) :=
    fun q hq => ⟨(hDet q hq).2, (hDet q hq).1⟩
  have hBdryFixSymm : ∀ f : Finset (Fin N), f.card = 3 →
      (∃! q : Fin N × Fin N × Fin N × Fin N, q ∈ tets ∧ f ⊆ tetFinset q) →
      ∀ v ∈ f, pos_tgt v = pos_dom v :=
    fun f hf3 hUniq v hv => (hBdryFix f hf3 hUniq v hv).symm

  have hLocBall : ∀ x ∈ (X_dom \ interior X_dom) ∪ (X_tgt \ interior X_tgt),
      (∀ e ∈ segs, x ∉ segment ℝ e.1 e.2) →
      ∃ ε : ℝ, 0 < ε ∧ X_dom ∩ Metric.ball x ε = X_tgt ∩ Metric.ball x ε := by
    intro x hx hAvoid
    obtain ⟨hAvDom, hAvTgt⟩ := hAvoidPairs x hAvoid
    rcases hx with hxDom | hxTgt
    · exact (hLocalDichotomy pos_dom pos_tgt hDet hDisjDom hConfDom hConfTgt hBdryFix
        x hxDom hAvDom).2
    · obtain ⟨ε, hε, hEq⟩ :=
        (hLocalDichotomy pos_tgt pos_dom hDetSwap hDisjTgt hConfTgt hConfDom hBdryFixSymm
          x hxTgt hAvTgt).2
      exact ⟨ε, hε, hEq.symm⟩

  have hLocBallSymm : ∀ x ∈ (X_tgt \ interior X_tgt) ∪ (X_dom \ interior X_dom),
      (∀ e ∈ segs, x ∉ segment ℝ e.1 e.2) →
      ∃ ε : ℝ, 0 < ε ∧ X_tgt ∩ Metric.ball x ε = X_dom ∩ Metric.ball x ε := by
    intro x hx hAvoid
    obtain ⟨ε, hε, hEq⟩ := hLocBall x hx.symm hAvoid
    exact ⟨ε, hε, hEq.symm⟩

  have hSuppEq : X_dom = X_tgt :=
    Set.Subset.antisymm
      (hGPRaySub X_dom X_tgt segs hCompDom hCompTgt hRegDom hLocBall)
      (hGPRaySub X_tgt X_dom segs hCompTgt hCompDom hRegTgt hLocBallSymm)

  have hFrontDom : X_dom \ interior X_dom ⊆ B_bdry := by
    refine hGPFrontierSub X_dom B_bdry segs hCompDom hRegDom hClosedB ?_
    intro x hxDom hAvoid
    obtain ⟨f, hf3, hUniq, hxHull⟩ :=
      (hLocalDichotomy pos_dom pos_tgt hDet hDisjDom hConfDom hConfTgt hBdryFix
        x hxDom (hAvoidPairs x hAvoid).1).1
    have hfMem : f ∈ B_faces := by
      simp only [B_faces, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hf3, hUniq⟩
    exact Set.mem_biUnion hfMem hxHull

  have hFrontTgt : X_tgt \ interior X_tgt ⊆ B_bdry := by
    rwa [← hSuppEq]

  have hBdryHullEq : ∀ f ∈ B_faces,
      convexHull ℝ (pos_dom '' ↑f) = convexHull ℝ (pos_tgt '' ↑f) := by
    intro f hf
    simp only [B_faces, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hImgEq : pos_dom '' (↑f : Set (Fin N)) = pos_tgt '' (↑f : Set (Fin N)) := by
      ext z
      simp only [Set.mem_image, Finset.mem_coe]
      exact exists_congr fun v => and_congr_right fun hv => by rw [hBdryFix f hf.1 hf.2 v hv]
    rw [hImgEq]

  have hFrontFixGen : ∀ (pos_src pos_dst : Fin N → R3),
      (∀ q ∈ tets, 0 < tetDet (evalCombTet pos_src q) ∧ 0 < tetDet (evalCombTet pos_dst q)) →
      (∀ q₁ ∈ tets, ∀ q₂ ∈ tets,
        convexHull ℝ (pos_src '' ↑(tetFinset q₁)) ∩ convexHull ℝ (pos_src '' ↑(tetFinset q₂)) =
          convexHull ℝ (pos_src '' ↑(tetFinset q₁ ∩ tetFinset q₂))) →
      (∀ f ∈ B_faces, ∀ v ∈ f, pos_src v = pos_dst v) →
      (∀ f ∈ B_faces, convexHull ℝ (pos_dom '' ↑f) = convexHull ℝ (pos_src '' ↑f)) →
      ((⋃ r ∈ tets, convexHull ℝ (pos_src '' ↑(tetFinset r))) \
        interior (⋃ r ∈ tets, convexHull ℝ (pos_src '' ↑(tetFinset r))) ⊆ B_bdry) →
      ∀ q ∈ tets, ∀ x ∈ convexHull ℝ (pos_src '' ↑(tetFinset q)),
        x ∉ interior (⋃ r ∈ tets, convexHull ℝ (pos_src '' ↑(tetFinset r))) →
        tetAffineMap (evalCombTet pos_src q) (evalCombTet pos_dst q) x = x := by
    intro pos_src pos_dst hDetSD hConfS hFixSD hHullSD hFrontSub q hq x hxq hxNotInt
    have hxB : x ∈ B_bdry := hFrontSub ⟨Set.mem_biUnion hq hxq, hxNotInt⟩
    obtain ⟨f, hfB, hxf⟩ := Set.mem_iUnion₂.mp hxB
    rw [hHullSD f hfB] at hxf
    have hfProps : f.card = 3 ∧
        ∃! q₀ : Fin N × Fin N × Fin N × Fin N, q₀ ∈ tets ∧ f ⊆ tetFinset q₀ := by
      simpa only [B_faces, Finset.mem_filter, Finset.mem_univ, true_and] using hfB
    obtain ⟨q₀, ⟨hq₀, hfSub₀⟩, _⟩ := hfProps.2
    have hxf_q₀ : x ∈ convexHull ℝ (pos_src '' ↑(tetFinset q₀)) := by
      refine convexHull_mono ?_ hxf
      rintro _ ⟨v, hv, rfl⟩
      exact Set.mem_image_of_mem pos_src (hfSub₀ hv)
    let A_q := tetAffineMap (evalCombTet pos_src q) (evalCombTet pos_dst q)
    let A_q₀ := tetAffineMap (evalCombTet pos_src q₀) (evalCombTet pos_dst q₀)
    have hAqEq : A_q x = A_q₀ x := by
      have hxInter : x ∈ convexHull ℝ (pos_src '' ↑(tetFinset q ∩ tetFinset q₀)) := by
        rw [← hConfS q hq q₀ hq₀]
        exact ⟨hxq, hxf_q₀⟩
      have hSubEq : pos_src '' (↑(tetFinset q ∩ tetFinset q₀) : Set (Fin N)) ⊆
          {z : R3 | A_q z = A_q₀ z} := by
        rintro _ ⟨v, hv, rfl⟩
        obtain ⟨hv₁, hv₂⟩ := Finset.mem_inter.mp hv
        change A_q (pos_src v) = A_q₀ (pos_src v)
        rw [hTetMapVert pos_src pos_dst q (hDetSD q hq).1 (hDetSD q hq).2 v hv₁,
          hTetMapVert pos_src pos_dst q₀ (hDetSD q₀ hq₀).1 (hDetSD q₀ hq₀).2 v hv₂]
      exact convexHull_min hSubEq (hAffEqConvex A_q A_q₀) hxInter
    have hAq₀Id : A_q₀ x = (AffineMap.id ℝ R3) x := by
      have hSubId : pos_src '' (↑f : Set (Fin N)) ⊆
          {z : R3 | A_q₀ z = (AffineMap.id ℝ R3) z} := by
        rintro _ ⟨v, hv, rfl⟩
        change A_q₀ (pos_src v) = pos_src v
        rw [hTetMapVert pos_src pos_dst q₀ (hDetSD q₀ hq₀).1 (hDetSD q₀ hq₀).2 v (hfSub₀ hv),
          ← hFixSD f hfB v hv]
      exact convexHull_min hSubId (hAffEqConvex A_q₀ (AffineMap.id ℝ R3)) hxf
    exact hAqEq.trans hAq₀Id

  have hFrontFixDom : ∀ q ∈ tets, ∀ x ∈ C_dom q, x ∉ interior X_dom →
      tetAffineMap (evalCombTet pos_dom q) (evalCombTet pos_tgt q) x = x := by
    refine hFrontFixGen pos_dom pos_tgt hDet hConfDom ?_ (fun _ _ => rfl) hFrontDom
    intro f hfB
    simp only [B_faces, Finset.mem_filter, Finset.mem_univ, true_and] at hfB
    exact hBdryFix f hfB.1 hfB.2

  have hFrontFixTgt : ∀ q ∈ tets, ∀ y ∈ C_tgt q, y ∉ interior X_tgt →
      tetAffineMap (evalCombTet pos_tgt q) (evalCombTet pos_dom q) y = y := by
    refine hFrontFixGen pos_tgt pos_dom hDetSwap hConfTgt ?_ hBdryHullEq hFrontTgt
    intro f hfB
    simp only [B_faces, Finset.mem_filter, Finset.mem_univ, true_and] at hfB
    exact hBdryFixSymm f hfB.1 hfB.2

  obtain ⟨Φ, hContΦ, hΦ_on, hΦ_out, hPA_Φ⟩ :=
    hPasteAndCubePA pos_dom pos_tgt hDet hConfDom hFrontFixDom
  obtain ⟨Φ_inv, hContΦinv, hΦinv_on, hΦinv_out, hPA_Φinv⟩ :=
    hPasteAndCubePA pos_tgt pos_dom hDetSwap hConfTgt hFrontFixTgt

  have hLeftInv : ∀ x : R3, Φ_inv (Φ x) = x := by
    intro x
    by_cases hx : x ∈ X_dom
    · obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.mp hx
      let T_q := evalCombTet pos_dom q
      let S_q := evalCombTet pos_tgt q
      obtain ⟨hDetT, hDetS⟩ := hDet q hq
      obtain ⟨_, _, hMaps, _, hInv⟩ := hTetBasic T_q S_q hDetT hDetS
      have hΦx : Φ x = tetAffineMap T_q S_q x := hΦ_on q hq x hxq
      have hΦxMem : Φ x ∈ C_tgt q := by
        rw [hΦx]
        dsimp only [C_tgt]
        rw [← hCellEqHull pos_tgt q hDetS]
        refine hMaps ?_
        rw [hCellEqHull pos_dom q hDetT]
        exact hxq
      rw [hΦinv_on q hq (Φ x) hΦxMem, hΦx]
      exact hInv x
    · have hxOutTgt : x ∉ X_tgt := by rwa [← hSuppEq]
      rw [hΦ_out x hx, hΦinv_out x hxOutTgt]

  have hRightInv : ∀ y : R3, Φ (Φ_inv y) = y := by
    intro y
    by_cases hy : y ∈ X_tgt
    · obtain ⟨q, hq, hyq⟩ := Set.mem_iUnion₂.mp hy
      let T_q := evalCombTet pos_dom q
      let S_q := evalCombTet pos_tgt q
      obtain ⟨hDetT, hDetS⟩ := hDet q hq
      obtain ⟨_, _, hMaps, _, hInv⟩ := hTetBasic S_q T_q hDetS hDetT
      have hΦinvy : Φ_inv y = tetAffineMap S_q T_q y := hΦinv_on q hq y hyq
      have hΦinvyMem : Φ_inv y ∈ C_dom q := by
        rw [hΦinvy]
        dsimp only [C_dom]
        rw [← hCellEqHull pos_dom q hDetT]
        refine hMaps ?_
        rw [hCellEqHull pos_tgt q hDetS]
        exact hyq
      rw [hΦ_on q hq (Φ_inv y) hΦinvyMem, hΦinvy]
      exact hInv y
    · have hyOutDom : y ∉ X_dom := by rwa [hSuppEq]
      rw [hΦinv_out y hy, hΦ_out y hyOutDom]

  refine ⟨Φ, Φ_inv,
    ⟨hContΦ, hContΦinv, hLeftInv, hRightInv, fun R hR => ⟨hPA_Φ R hR, hPA_Φinv R hR⟩⟩,
    hΦ_on, hΦinv_on, ?_⟩
  intro x hxOutDom
  have hxOutTgt : x ∉ X_tgt := by rwa [← hSuppEq]
  exact ⟨hΦ_out x hxOutDom, hΦinv_out x hxOutTgt⟩

