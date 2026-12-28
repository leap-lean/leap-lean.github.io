import ChallengeDeps
import Mathlib
import Submission.Shared.Part05
import Submission.ConwayDiagram.SharedPL.Part23

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem pl_homeo_proper_arc_pullback (Φ Φ_inv : ℝ × ℝ → ℝ × ℝ)
    (B : List (ℝ × ℝ))
    (hPL : IsOrientPreservingSq2PLHomeo Φ Φ_inv)
    (hB : IsProperSimpleArc2D B) :
    ∃ B' : List (ℝ × ℝ),
      IsProperSimpleArc2D B' ∧
      Φ '' polyArcSet2D B' = polyArcSet2D B ∧
      polyArcSet2D B' = Φ_inv '' polyArcSet2D B :=
by
  classical
  rcases hPL with
    ⟨_, _, _, hMaps_inv, _, hRightInv, hBdryIff, _, ⟨tgtTris, hSqTri_tgt, hAff_inv⟩, _⟩
  have hInj_inv : Set.InjOn Φ_inv (closedSquare2 1) := by
    intro q₁ hq₁ q₂ hq₂ hEq
    calc q₁ = Φ (Φ_inv q₁) := (hRightInv q₁ hq₁).symm
      _ = Φ (Φ_inv q₂) := by rw [hEq]
      _ = q₂ := hRightInv q₂ hq₂
  have hSqCov : closedSquare2 1 ⊆ ⋃ T ∈ tgtTris, triHull2D T := by
    intro q hq
    rw [hSqTri_tgt.2.2] at hq
    rcases hq with ⟨T, hT, hqT⟩
    exact Set.mem_iUnion₂.mpr ⟨T, hT, hqT⟩

  let IsSimpleArcLocal : List (ℝ × ℝ) → Prop := fun A =>
    2 ≤ A.length ∧
    A.Nodup ∧
    (∀ i : Fin (A.length - 2),
      segment ℝ (A[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
          (A[i.val + 1]'(Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.isLt : i.val + 2 < A.length))) ∩
        segment ℝ (A[i.val + 1]'(Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.isLt : i.val + 2 < A.length)))
          (A[i.val + 2]'(Nat.add_lt_of_lt_sub i.isLt)) ⊆
        {A[i.val + 1]'(Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.isLt : i.val + 2 < A.length))}) ∧
    (∀ i j : Fin (A.length - 1),
      i.val ≠ j.val → i.val + 1 ≠ j.val → j.val + 1 ≠ i.val →
      Disjoint
        (segment ℝ (A[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
          (A[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)))
        (segment ℝ (A[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))
          (A[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt))))
  let P_tri : (ℝ × ℝ) → (ℝ × ℝ) → Prop :=
    fun x y => ∃ T ∈ tgtTris, segment ℝ x y ⊆ triHull2D T

  have hGetCongr : ∀ {α : Type} (L : List α) {i j : ℕ} (h : i = j)
      (hi : i < L.length) (hj : j < L.length), L[i]'hi = L[j]'hj := by
    intro α L i j h hi hj
    subst h
    rfl

  have hVertInArc : ∀ (L : List (ℝ × ℝ)), 2 ≤ L.length → ∀ x ∈ L, x ∈ polyArcSet2D L := by
    intro L hLen x hx
    rcases List.mem_iff_getElem.mp hx with ⟨m, hm, rfl⟩
    by_cases hm1 : m < L.length - 1
    · rw [polyArcSet2D, Set.mem_iUnion]
      exact ⟨⟨m, hm1⟩, left_mem_segment ℝ _ _⟩
    · have hm_eq : m = (L.length - 2) + 1 := by omega
      rw [polyArcSet2D, Set.mem_iUnion]
      refine ⟨⟨L.length - 2, by omega⟩, ?_⟩
      dsimp only
      rw [hGetCongr L hm_eq hm (by omega)]
      exact right_mem_segment ℝ _ _

  have hRightEndAvoid : ∀ (L : List (ℝ × ℝ)) (hL : IsSimpleArcLocal L)
      (i : ℕ) (hi : i + 1 < L.length - 1),
      L[L.length - 1]'(by have := hL.1; omega) ∉
        segment ℝ (L[i]'(by omega)) (L[i + 1]'(by omega)) := by
    intro L hL i hi hz
    have hLen : 2 ≤ L.length := hL.1
    have hz_last : L[L.length - 1]'(by omega) ∈
        segment ℝ (L[L.length - 2]'(by omega)) (L[(L.length - 2) + 1]'(by omega)) := by
      rw [hGetCongr L (show L.length - 1 = (L.length - 2) + 1 by omega) (by omega) (by omega)]
      exact right_mem_segment ℝ _ _
    by_cases hadj : i + 1 = L.length - 2
    · have hi_lt2 : i < L.length - 2 := by omega
      have hSub := hL.2.2.1 ⟨i, hi_lt2⟩
      have hz2 : L[L.length - 1]'(by omega) ∈
          segment ℝ (L[i + 1]'(by omega)) (L[i + 2]'(by omega)) := by
        rw [hGetCongr L (by omega : i + 1 = L.length - 2) (by omega) (by omega),
            hGetCongr L (by omega : i + 2 = (L.length - 2) + 1) (by omega) (by omega)]
        exact hz_last
      have hEq : L[L.length - 1]'(by omega) = L[i + 1]'(by omega) := hSub ⟨hz, hz2⟩
      have hIdxEq := (List.Nodup.getElem_inj_iff hL.2.1).mp hEq
      omega
    · have hDisj := hL.2.2.2 ⟨i, by omega⟩ ⟨L.length - 2, by omega⟩
        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      exact Set.disjoint_left.mp hDisj hz hz_last

  have hLeftEndAvoid : ∀ (L : List (ℝ × ℝ)) (hL : IsSimpleArcLocal L)
      (j : ℕ), 0 < j → ∀ (hj : j < L.length - 1),
      L[0]'(by have := hL.1; omega) ∉
        segment ℝ (L[j]'(by omega)) (L[j + 1]'(by omega)) := by
    intro L hL j hj0 hj hz
    have hLen : 2 ≤ L.length := hL.1
    have hz0 : L[0]'(by omega) ∈ segment ℝ (L[0]'(by omega)) (L[1]'(by omega)) :=
      left_mem_segment ℝ _ _
    by_cases hadj : j = 1
    · subst hadj
      have h0_lt2 : 0 < L.length - 2 := by omega
      have hSub := hL.2.2.1 ⟨0, h0_lt2⟩
      have hEq : L[0]'(by omega) = L[1]'(by omega) := hSub ⟨hz0, hz⟩
      have hIdxEq := (List.Nodup.getElem_inj_iff hL.2.1).mp hEq
      omega
    · have hDisj := hL.2.2.2 ⟨0, by omega⟩ ⟨j, hj⟩
        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      exact Set.disjoint_left.mp hDisj hz0 hz

  
  have hSegSubdiv : ∀ (u v : ℝ × ℝ), u ≠ v →
      segment ℝ u v ⊆ (⋃ T ∈ tgtTris, triHull2D T) →
      ∃ L : List (ℝ × ℝ),
        IsSimpleArcLocal L ∧
        (∀ h0 : 0 < L.length,
          L[0]'h0 = u ∧ L[L.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) = v) ∧
        polyArcSet2D L = segment ℝ u v ∧
        (∀ k : Fin (L.length - 1),
          P_tri (L[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)))
                (L[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt))) := by
    intro u v huv hCov
    let ℓ : ℝ →ᵃ[ℝ] (ℝ × ℝ) := AffineMap.lineMap u v
    have hℓ0 : ℓ 0 = u := AffineMap.lineMap_apply_zero u v
    have hℓ1 : ℓ 1 = v := AffineMap.lineMap_apply_one u v
    have hInj_ℓ : Function.Injective ℓ := AffineMap.lineMap_injective ℝ huv
    have hCont_ℓ : Continuous ℓ := by
      have hEq : (⇑ℓ : ℝ → ℝ × ℝ) = fun s => (1 - s) • u + s • v := by
        funext s
        exact AffineMap.lineMap_apply_module u v s
      rw [hEq]
      exact ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hSubSeg : ∀ {a b : ℝ}, a ≤ b → segment ℝ (ℓ a) (ℓ b) = ⇑ℓ '' Set.Icc a b := by
      intro a b hab
      rw [← image_segment ℝ ℓ a b, segment_eq_Icc hab]
    have hSegUV : segment ℝ u v = ⇑ℓ '' Set.Icc (0 : ℝ) 1 := by
      rw [← hℓ0, ← hℓ1]
      exact hSubSeg (by norm_num)

    let I : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → Set ℝ :=
      fun T => Set.Icc (0 : ℝ) 1 ∩ (⇑ℓ ⁻¹' triHull2D T)
    have hI_props : ∀ T, (I T).Nonempty →
        sInf (I T) ∈ I T ∧ sSup (I T) ∈ I T ∧ I T = Set.Icc (sInf (I T)) (sSup (I T)) := by
      intro T hNe
      have hFin : ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)).Finite := Set.toFinite _
      have hCompT : IsCompact (triHull2D T) :=
        Set.Finite.isCompact_convexHull ℝ hFin
      have hCompI : IsCompact (I T) :=
        isCompact_Icc.inter_right (hCompT.isClosed.preimage hCont_ℓ)
      have hConvI : Convex ℝ (I T) :=
        (convex_Icc (0 : ℝ) 1).inter ((convex_convexHull ℝ _).affine_preimage ℓ)
      obtain ⟨hInfMem, hInfLe⟩ := hCompI.isLeast_sInf hNe
      obtain ⟨hSupMem, hSupGe⟩ := hCompI.isGreatest_sSup hNe
      refine ⟨hInfMem, hSupMem, Set.Subset.antisymm ?_ ?_⟩
      · intro s hs
        exact ⟨hInfLe hs, hSupGe hs⟩
      · exact hConvI.ordConnected.out hInfMem hSupMem

    let tris_ne := tgtTris.filter (fun T => decide (I T).Nonempty)
    let S_params : Finset ℝ :=
      insert (0 : ℝ) (insert (1 : ℝ)
        ((tris_ne.flatMap (fun T => [sInf (I T), sSup (I T)])).toFinset))
    let τ_list : List ℝ := S_params.sort (· ≤ ·)
    let L : List (ℝ × ℝ) := τ_list.map ℓ

    have h0_mem_S : (0 : ℝ) ∈ S_params := Finset.mem_insert_self 0 _
    have h1_mem_S : (1 : ℝ) ∈ S_params :=
      Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
    have hCard2 : 2 ≤ S_params.card := by
      have h1lt : 1 < S_params.card :=
        Finset.one_lt_card.mpr ⟨0, h0_mem_S, 1, h1_mem_S, by norm_num⟩
      omega
    have hτ_len_eq : τ_list.length = S_params.card := Finset.length_sort (· ≤ ·)
    have hτ_len2 : 2 ≤ τ_list.length := by omega
    have hL_len : L.length = τ_list.length := List.length_map _
    have hL_len2 : 2 ≤ L.length := by omega

    have hS_in_Icc : ∀ s ∈ S_params, s ∈ Set.Icc (0 : ℝ) 1 := by
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs1
      · exact ⟨le_rfl, zero_le_one⟩
      · rcases Finset.mem_insert.mp hs1 with rfl | hs2
        · exact ⟨zero_le_one, le_rfl⟩
        · rw [List.mem_toFinset, List.mem_flatMap] at hs2
          rcases hs2 with ⟨T, hT_ne, hT_end⟩
          have hNe : (I T).Nonempty := of_decide_eq_true (List.mem_filter.mp hT_ne).2
          obtain ⟨hInfM, hSupM, _⟩ := hI_props T hNe
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hT_end
          rcases hT_end with rfl | rfl
          · exact hInfM.1
          · exact hSupM.1

    have hτ_nodup : τ_list.Nodup := Finset.sort_nodup S_params (· ≤ ·)
    have hτ_pw_le : List.Pairwise (· ≤ ·) τ_list := Finset.pairwise_sort S_params (· ≤ ·)
    have hτ_pw_ne : List.Pairwise (· ≠ ·) τ_list := List.nodup_iff_pairwise_ne.mp hτ_nodup
    have hτ_lt : ∀ (i j : ℕ) (hi : i < τ_list.length) (hj : j < τ_list.length),
        i < j → τ_list[i]'hi < τ_list[j]'hj := by
      intro i j hi hj hij
      exact lt_of_le_of_ne
        (List.pairwise_iff_getElem.mp hτ_pw_le i j hi hj hij)
        (List.pairwise_iff_getElem.mp hτ_pw_ne i j hi hj hij)
    have hτ_le : ∀ (i j : ℕ) (hi : i < τ_list.length) (hj : j < τ_list.length),
        i ≤ j → τ_list[i]'hi ≤ τ_list[j]'hj := by
      intro i j hi hj hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (hτ_lt i j hi hj hlt)
    have hτ_in_Icc : ∀ (i : ℕ) (hi : i < τ_list.length),
        τ_list[i]'hi ∈ Set.Icc (0 : ℝ) 1 := by
      intro i hi
      have hmem : τ_list[i]'hi ∈ S_params :=
        (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
      exact hS_in_Icc _ hmem

    have hτ_first : τ_list[0]'(by omega) = 0 := by
      have h0_τ : (0 : ℝ) ∈ τ_list := (Finset.mem_sort (· ≤ ·)).mpr h0_mem_S
      rcases List.mem_iff_getElem.mp h0_τ with ⟨m, hm, hm_eq⟩
      have h0_le : (0 : ℝ) ≤ τ_list[0]'(by omega) := (hτ_in_Icc 0 (by omega)).1
      by_cases hm0 : m = 0
      · subst hm0
        exact hm_eq
      · exfalso
        have hlt := hτ_lt 0 m (by omega) hm (Nat.pos_of_ne_zero hm0)
        linarith
    have hτ_last : τ_list[τ_list.length - 1]'(by omega) = 1 := by
      have h1_τ : (1 : ℝ) ∈ τ_list := (Finset.mem_sort (· ≤ ·)).mpr h1_mem_S
      rcases List.mem_iff_getElem.mp h1_τ with ⟨m, hm, hm_eq⟩
      have h_le1 : τ_list[τ_list.length - 1]'(by omega) ≤ 1 :=
        (hτ_in_Icc (τ_list.length - 1) (by omega)).2
      by_cases hml : m = τ_list.length - 1
      · subst hml
        exact hm_eq
      · exfalso
        have hlt := hτ_lt m (τ_list.length - 1) hm (by omega) (by omega)
        linarith

    have hL_get : ∀ (k : ℕ) (hk : k < L.length) (hτ : k < τ_list.length),
        L[k]'hk = ℓ (τ_list[k]'hτ) := by
      intro k hk hτ
      dsimp [L]
      rw [List.getElem_map]

    have hEndsL : ∀ h0 : 0 < L.length,
        L[0]'h0 = u ∧ L[L.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) = v := by
      intro h0
      refine ⟨?_, ?_⟩
      · rw [hL_get 0 h0 (by omega), hτ_first, hℓ0]
      · rw [hL_get (L.length - 1) _ (by omega)]
        have hIdx : L.length - 1 = τ_list.length - 1 := by omega
        rw [hGetCongr τ_list hIdx (by omega) (by omega), hτ_last, hℓ1]

    have hTriSub : ∀ k : Fin (L.length - 1),
        P_tri (L[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)))
              (L[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)) := by
      intro k
      have hk0 : k.val < τ_list.length := by omega
      have hk1 : k.val + 1 < τ_list.length := by omega
      let a : ℝ := τ_list[k.val]'hk0
      let b : ℝ := τ_list[k.val + 1]'hk1
      have hab : a < b := hτ_lt k.val (k.val + 1) hk0 hk1 (Nat.lt_succ_self k.val)
      have ha0 : 0 ≤ a := (hτ_in_Icc k.val hk0).1
      have hb1 : b ≤ 1 := (hτ_in_Icc (k.val + 1) hk1).2
      let m : ℝ := (a + b) / 2
      have ham : a < m := by dsimp [m]; linarith
      have hmb : m < b := by dsimp [m]; linarith
      have hm_Icc : m ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hℓm_seg : ℓ m ∈ segment ℝ u v := by
        rw [hSegUV]
        exact Set.mem_image_of_mem _ hm_Icc
      obtain ⟨T, hT_mem, hℓm_T⟩ := Set.mem_iUnion₂.mp (hCov hℓm_seg)
      have hm_IT : m ∈ I T := ⟨hm_Icc, hℓm_T⟩
      have hNe : (I T).Nonempty := ⟨m, hm_IT⟩
      obtain ⟨hInfM, hSupM, hIT_eq⟩ := hI_props T hNe
      have hm_bounds : m ∈ Set.Icc (sInf (I T)) (sSup (I T)) := by rwa [← hIT_eq]
      have hT_ne : T ∈ tris_ne := List.mem_filter.mpr ⟨hT_mem, decide_eq_true hNe⟩
      have hInf_S : sInf (I T) ∈ S_params := by
        apply Finset.mem_insert_of_mem
        apply Finset.mem_insert_of_mem
        rw [List.mem_toFinset, List.mem_flatMap]
        exact ⟨T, hT_ne, by simp⟩
      have hSup_S : sSup (I T) ∈ S_params := by
        apply Finset.mem_insert_of_mem
        apply Finset.mem_insert_of_mem
        rw [List.mem_toFinset, List.mem_flatMap]
        exact ⟨T, hT_ne, by simp⟩
      rcases List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hInf_S) with ⟨r, hr, hr_eq⟩
      rcases List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hSup_S) with ⟨r', hr', hr'_eq⟩
      have hr_le_k : r ≤ k.val := by
        by_contra hnot
        have hk1_le_r : k.val + 1 ≤ r := by omega
        have hb_le_r : b ≤ τ_list[r]'hr := hτ_le (k.val + 1) r hk1 hr hk1_le_r
        linarith [hm_bounds.1]
      have hk1_le_r' : k.val + 1 ≤ r' := by
        by_contra hnot
        have hr'_le_k : r' ≤ k.val := by omega
        have hr'_le_a : τ_list[r']'hr' ≤ a := hτ_le r' k.val hr' hk0 hr'_le_k
        linarith [hm_bounds.2]
      have hInf_le_a : sInf (I T) ≤ a := by
        rw [← hr_eq]
        exact hτ_le r k.val hr hk0 hr_le_k
      have hb_le_Sup : b ≤ sSup (I T) := by
        rw [← hr'_eq]
        exact hτ_le (k.val + 1) r' hk1 hr' hk1_le_r'
      refine ⟨T, hT_mem, ?_⟩
      rw [hL_get k.val _ hk0, hL_get (k.val + 1) _ hk1, hSubSeg (le_of_lt hab)]
      rintro _ ⟨s, hs, rfl⟩
      have hs_IT : s ∈ I T := by
        rw [hIT_eq]
        exact ⟨le_trans hInf_le_a hs.1, le_trans hs.2 hb_le_Sup⟩
      exact hs_IT.2

    have hCoverPrefix : ∀ (n : ℕ), 1 ≤ n → ∀ (hn : n < τ_list.length),
        ∀ s ∈ Set.Icc (0 : ℝ) (τ_list[n]'hn),
        ∃ k : ℕ, ∃ hk : k < n,
          s ∈ Set.Icc (τ_list[k]'(by omega)) (τ_list[k + 1]'(by omega)) := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ m ih =>
        intro _ hm1 s hs
        by_cases hm0 : m = 0
        · subst hm0
          refine ⟨0, by omega, ?_⟩
          rw [hτ_first]
          exact hs
        · by_cases hs_le : s ≤ τ_list[m]'(by omega)
          · obtain ⟨k, hk, hsk⟩ := ih (by omega) (by omega) s ⟨hs.1, hs_le⟩
            exact ⟨k, by omega, hsk⟩
          · exact ⟨m, by omega, ⟨le_of_not_ge hs_le, hs.2⟩⟩

    have hIccUnion : (⋃ k : Fin (L.length - 1),
        Set.Icc (τ_list[k.val]'(by omega)) (τ_list[k.val + 1]'(by omega))) =
        Set.Icc (0 : ℝ) 1 := by
      ext s
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨k, hsk⟩
        have hk0 := (hτ_in_Icc k.val (by omega)).1
        have hk1 := (hτ_in_Icc (k.val + 1) (by omega)).2
        exact ⟨le_trans hk0 hsk.1, le_trans hsk.2 hk1⟩
      · intro hs
        have hs' : s ∈ Set.Icc (0 : ℝ) (τ_list[τ_list.length - 1]'(by omega)) := by
          rwa [hτ_last]
        obtain ⟨k, hk, hsk⟩ := hCoverPrefix (τ_list.length - 1) (by omega) (by omega) s hs'
        exact ⟨⟨k, by omega⟩, hsk⟩

    have hCarrierL : polyArcSet2D L = segment ℝ u v := by
      unfold polyArcSet2D
      have hSegEq : ∀ k : Fin (L.length - 1),
          segment ℝ (L[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)))
            (L[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)) =
          ⇑ℓ '' Set.Icc (τ_list[k.val]'(by omega)) (τ_list[k.val + 1]'(by omega)) := by
        intro k
        rw [hL_get k.val _ (by omega), hL_get (k.val + 1) _ (by omega)]
        exact hSubSeg (hτ_le k.val (k.val + 1) (by omega) (by omega) (Nat.le_succ _))
      simp_rw [hSegEq, ← Set.image_iUnion, hIccUnion, hSegUV]

    have hSimpleL : IsSimpleArcLocal L := by
      refine ⟨hL_len2, hτ_nodup.map hInj_ℓ, ?_, ?_⟩
      · intro i
        rw [hL_get i.val _ (by omega),
            hL_get (i.val + 1) _ (by omega),
            hL_get (i.val + 2) _ (by omega),
            hSubSeg (hτ_le i.val (i.val + 1) (by omega) (by omega) (Nat.le_succ _)),
            hSubSeg (hτ_le (i.val + 1) (i.val + 2) (by omega) (by omega) (Nat.le_succ _)),
            ← Set.image_inter hInj_ℓ]
        rintro _ ⟨s, ⟨hs1, hs2⟩, rfl⟩
        have hs_eq : s = τ_list[i.val + 1]'(by omega) := le_antisymm hs1.2 hs2.1
        rw [Set.mem_singleton_iff, hs_eq]
      · intro i j hij hij1 hji1
        rw [hL_get i.val _ (by omega),
            hL_get (i.val + 1) _ (by omega),
            hL_get j.val _ (by omega),
            hL_get (j.val + 1) _ (by omega),
            hSubSeg (hτ_le i.val (i.val + 1) (by omega) (by omega) (Nat.le_succ _)),
            hSubSeg (hτ_le j.val (j.val + 1) (by omega) (by omega) (Nat.le_succ _)),
            Set.disjoint_left]
        rintro _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, hEq⟩
        have hs_eq : s₁ = s₂ := hInj_ℓ hEq.symm
        subst hs_eq
        by_cases hlt : i.val < j.val
        · have hij_lt : i.val + 1 < j.val := by omega
          have hord := hτ_lt (i.val + 1) j.val (by omega) (by omega) hij_lt
          linarith [hs₁.2, hs₂.1]
        · have hji_lt : j.val + 1 < i.val := by omega
          have hord := hτ_lt (j.val + 1) i.val (by omega) (by omega) hji_lt
          linarith [hs₂.2, hs₁.1]

    exact ⟨L, hSimpleL, hEndsL, hCarrierL, hTriSub⟩

  
  have hSeamConcat : ∀ (L₁ L₂ : List (ℝ × ℝ))
      (hS₁ : IsSimpleArcLocal L₁) (hS₂ : IsSimpleArcLocal L₂),
      L₁[L₁.length - 1]'(by have := hS₁.1; omega) = L₂[0]'(by have := hS₂.1; omega) →
      polyArcSet2D L₁ ∩ polyArcSet2D L₂ ⊆ {L₂[0]'(by have := hS₂.1; omega)} →
      (∀ k : Fin (L₁.length - 1),
        P_tri (L₁[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)))
              (L₁[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt))) →
      (∀ k : Fin (L₂.length - 1),
        P_tri (L₂[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)))
              (L₂[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt))) →
      let R := L₁.dropLast ++ L₂
      IsSimpleArcLocal R ∧
      (∀ hR : 0 < R.length,
        R[0]'hR = L₁[0]'(by have := hS₁.1; omega) ∧
        R[R.length - 1]'(Nat.sub_lt hR Nat.zero_lt_one) =
          L₂[L₂.length - 1]'(by have := hS₂.1; omega)) ∧
      polyArcSet2D R = polyArcSet2D L₁ ∪ polyArcSet2D L₂ ∧
      (∀ k : Fin (R.length - 1),
        P_tri (R[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)))
              (R[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt))) := by
    intro L₁ L₂ hS₁ hS₂ hJoin hInter hP₁ hP₂
    let p : ℕ := L₁.length - 1
    let q : ℕ := L₂.length - 1
    have hp1 : 1 ≤ p := by have := hS₁.1; omega
    have hq1 : 1 ≤ q := by have := hS₂.1; omega
    let R : List (ℝ × ℝ) := L₁.dropLast ++ L₂
    have hDropLen : L₁.dropLast.length = p := List.length_dropLast
    have hRLen : R.length = p + q + 1 := by
      dsimp [R]
      rw [List.length_append, hDropLen]
      have := hS₂.1
      omega
    have hRLen2 : 2 ≤ R.length := by omega

    have hR_left : ∀ (k : ℕ) (hk : k ≤ p) (hR : k < R.length) (h1 : k < L₁.length),
        R[k]'hR = L₁[k]'h1 := by
      intro k hk hR h1
      dsimp [R]
      rcases lt_or_eq_of_le hk with hlt | rfl
      · rw [List.getElem_append_left (by omega)]
        exact List.getElem_dropLast (by omega)
      · rw [List.getElem_append_right (by omega)]
        have h0 : p - L₁.dropLast.length = 0 := by omega
        rw [hGetCongr L₂ h0 (by omega) (by omega)]
        exact hJoin.symm

    have hR_right : ∀ (k : ℕ) (hpk : p ≤ k) (hR : k < R.length) (h2 : k - p < L₂.length),
        R[k]'hR = L₂[k - p]'h2 := by
      intro k hpk hR h2
      dsimp [R]
      rw [List.getElem_append_right (by omega)]
      exact hGetCongr L₂ (by omega) (by omega) h2

    have hSegR_left : ∀ (k : ℕ) (hk : k < p) (hR0 : k < R.length) (hR1 : k + 1 < R.length),
        segment ℝ (R[k]'hR0) (R[k + 1]'hR1) =
          segment ℝ (L₁[k]'(by omega)) (L₁[k + 1]'(by omega)) := by
      intro k hk hR0 hR1
      rw [hR_left k (by omega) hR0 (by omega), hR_left (k + 1) (by omega) hR1 (by omega)]

    have hSegR_right : ∀ (k : ℕ) (hpk : p ≤ k) (hk : k < p + q)
        (hR0 : k < R.length) (hR1 : k + 1 < R.length),
        segment ℝ (R[k]'hR0) (R[k + 1]'hR1) =
          segment ℝ (L₂[k - p]'(by omega)) (L₂[(k - p) + 1]'(by omega)) := by
      intro k hpk hk hR0 hR1
      rw [hR_right k hpk hR0 (by omega), hR_right (k + 1) (by omega) hR1 (by omega),
          hGetCongr L₂ (show k + 1 - p = (k - p) + 1 by omega) (by omega) (by omega)]

    have hEndsR : ∀ hR : 0 < R.length,
        R[0]'hR = L₁[0]'(by have := hS₁.1; omega) ∧
        R[R.length - 1]'(Nat.sub_lt hR Nat.zero_lt_one) =
          L₂[L₂.length - 1]'(by have := hS₂.1; omega) := by
      intro hR
      refine ⟨hR_left 0 (by omega) hR (by have := hS₁.1; omega), ?_⟩
      rw [hR_right (R.length - 1) (by omega) (by omega) (by omega)]
      exact hGetCongr L₂ (by omega) (by omega) (by have := hS₂.1; omega)

    have hCarrierR : polyArcSet2D R = polyArcSet2D L₁ ∪ polyArcSet2D L₂ := by
      ext z
      simp only [polyArcSet2D, Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro ⟨k, hzk⟩
        by_cases hkp : k.val < p
        · left
          refine ⟨⟨k.val, by omega⟩, ?_⟩
          rwa [← hSegR_left k.val hkp _ _]
        · right
          have hpk : p ≤ k.val := Nat.le_of_not_lt hkp
          refine ⟨⟨k.val - p, by omega⟩, ?_⟩
          rwa [← hSegR_right k.val hpk (by omega) _ _]
      · rintro (⟨i, hzi⟩ | ⟨j, hzj⟩)
        · refine ⟨⟨i.val, by omega⟩, ?_⟩
          rwa [hSegR_left i.val i.isLt _ _]
        · refine ⟨⟨p + j.val, by omega⟩, ?_⟩
          rw [hSegR_right (p + j.val) (by omega) (by omega) _ _]
          simpa only [Nat.add_sub_cancel_left] using hzj

    have hPR : ∀ k : Fin (R.length - 1),
        P_tri (R[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)))
              (R[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)) := by
      intro k
      by_cases hkp : k.val < p
      · rw [hR_left k.val (by omega) _ (by omega),
            hR_left (k.val + 1) (by omega) _ (by omega)]
        exact hP₁ ⟨k.val, hkp⟩
      · have hpk : p ≤ k.val := Nat.le_of_not_lt hkp
        rw [hR_right k.val hpk _ (by omega),
            hR_right (k.val + 1) (by omega) _ (by omega),
            hGetCongr L₂ (show k.val + 1 - p = (k.val - p) + 1 by omega) (by omega) (by omega)]
        exact hP₂ ⟨k.val - p, by omega⟩

    have hNodupR : R.Nodup := by
      refine List.Nodup.append (hS₁.2.1.sublist (List.dropLast_sublist L₁)) hS₂.2.1 ?_
      intro x hx1 hx2
      rcases List.mem_iff_getElem.mp hx1 with ⟨a, ha, ha_eq⟩
      rw [List.getElem_dropLast ha] at ha_eq
      have hx_in1 : x ∈ polyArcSet2D L₁ :=
        hVertInArc L₁ hS₁.1 x (ha_eq ▸ List.getElem_mem _)
      have hx_in2 : x ∈ polyArcSet2D L₂ := hVertInArc L₂ hS₂.1 x hx2
      have hx_w : x = L₂[0]'(by have := hS₂.1; omega) := hInter ⟨hx_in1, hx_in2⟩
      have hLa_eq_Lp : L₁[a]'(by omega) = L₁[p]'(by omega) := by
        rw [ha_eq, hx_w]
        exact hJoin.symm
      have ha_eq_p := (List.Nodup.getElem_inj_iff hS₁.2.1).mp hLa_eq_Lp
      omega

    have hAdjR : ∀ i : Fin (R.length - 2),
        segment ℝ (R[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
            (R[i.val + 1]'(Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.isLt : i.val + 2 < R.length))) ∩
          segment ℝ (R[i.val + 1]'(Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.isLt : i.val + 2 < R.length)))
            (R[i.val + 2]'(Nat.add_lt_of_lt_sub i.isLt)) ⊆
          {R[i.val + 1]'(Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.isLt : i.val + 2 < R.length))} := by
      intro i
      by_cases hi1 : i.val + 1 < p
      · rw [hSegR_left i.val (by omega) _ _,
            hSegR_left (i.val + 1) hi1 _ _,
            hR_left (i.val + 1) (by omega) _ (by omega)]
        exact hS₁.2.2.1 ⟨i.val, by omega⟩
      · by_cases hi_eq : i.val + 1 = p
        · rw [hSegR_left i.val (by omega) _ _,
              hSegR_right (i.val + 1) (by omega) (by omega) _ _,
              hR_right (i.val + 1) (by omega) _ (by omega)]
          intro z ⟨hz1, hz2⟩
          have hz_in1 : z ∈ polyArcSet2D L₁ := by
            rw [polyArcSet2D, Set.mem_iUnion]
            exact ⟨⟨i.val, by omega⟩, hz1⟩
          have hz_in2 : z ∈ polyArcSet2D L₂ := by
            rw [polyArcSet2D, Set.mem_iUnion]
            refine ⟨⟨i.val + 1 - p, by omega⟩, hz2⟩
          have hzw : z = L₂[0]'(by have := hS₂.1; omega) := hInter ⟨hz_in1, hz_in2⟩
          rw [Set.mem_singleton_iff, hzw]
          exact hGetCongr L₂ (by omega) (by omega) (by omega)
        · have hpi : p ≤ i.val := by omega
          rw [hSegR_right i.val hpi (by omega) _ _,
              hSegR_right (i.val + 1) (by omega) (by omega) _ _,
              hR_right (i.val + 1) (by omega) _ (by omega)]
          have hSub := hS₂.2.2.1 ⟨i.val - p, by omega⟩
          intro z ⟨hz1, hz2⟩
          have hz2' : z ∈ segment ℝ (L₂[(i.val - p) + 1]'(by omega))
              (L₂[(i.val - p) + 2]'(by omega)) := by
            rw [hGetCongr L₂ (show (i.val - p) + 1 = i.val + 1 - p by omega) (by omega) (by omega),
                hGetCongr L₂ (show (i.val - p) + 2 = (i.val + 1 - p) + 1 by omega) (by omega) (by omega)]
            exact hz2
          have hz_eq : z = L₂[(i.val - p) + 1]'(by omega) := hSub ⟨hz1, hz2'⟩
          rw [Set.mem_singleton_iff, hz_eq]
          exact hGetCongr L₂ (by omega) (by omega) (by omega)

    have hDisjR_ord : ∀ (i j : ℕ) (hij2 : i + 2 ≤ j) (hj : j < p + q),
        Disjoint
          (segment ℝ (R[i]'(by omega)) (R[i + 1]'(by omega)))
          (segment ℝ (R[j]'(by omega)) (R[j + 1]'(by omega))) := by
      intro i j hij2 hj
      by_cases hjp : j < p
      · rw [hSegR_left i (by omega) _ _, hSegR_left j hjp _ _]
        exact hS₁.2.2.2 ⟨i, by omega⟩ ⟨j, hjp⟩
          (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      · by_cases hpi : p ≤ i
        · rw [hSegR_right i hpi (by omega) _ _, hSegR_right j (by omega) hj _ _]
          exact hS₂.2.2.2 ⟨i - p, by omega⟩ ⟨j - p, by omega⟩
            (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        · rw [hSegR_left i (by omega) _ _, hSegR_right j (by omega) hj _ _, Set.disjoint_left]
          intro z hzi hzj
          have hz1 : z ∈ polyArcSet2D L₁ := by
            rw [polyArcSet2D, Set.mem_iUnion]
            exact ⟨⟨i, by omega⟩, hzi⟩
          have hz2 : z ∈ polyArcSet2D L₂ := by
            rw [polyArcSet2D, Set.mem_iUnion]
            exact ⟨⟨j - p, by omega⟩, hzj⟩
          have hzw : z = L₂[0]'(by have := hS₂.1; omega) := hInter ⟨hz1, hz2⟩
          by_cases hi1_lt : i + 1 < p
          · have hzw1 : z = L₁[L₁.length - 1]'(by have := hS₁.1; omega) :=
              hzw.trans hJoin.symm
            rw [hzw1] at hzi
            exact hRightEndAvoid L₁ hS₁ i hi1_lt hzi
          · have hjp_gt : 0 < j - p := by omega
            rw [hzw] at hzj
            exact hLeftEndAvoid L₂ hS₂ (j - p) hjp_gt (by omega) hzj

    have hDisjR : ∀ i j : Fin (R.length - 1),
        i.val ≠ j.val → i.val + 1 ≠ j.val → j.val + 1 ≠ i.val →
        Disjoint
          (segment ℝ (R[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
            (R[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)))
          (segment ℝ (R[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))
            (R[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt))) := by
      intro i j hij hij1 hji1
      by_cases hlt : i.val < j.val
      · exact hDisjR_ord i.val j.val (by omega) (by omega)
      · exact (hDisjR_ord j.val i.val (by omega) (by omega)).symm

    exact ⟨⟨hRLen2, hNodupR, hAdjR, hDisjR⟩, hEndsR, hCarrierR, hPR⟩

  
  have hBLen2 : 2 ≤ B.length := hB.1
  let M : ℕ := B.length - 1
  have hM1 : 1 ≤ M := by omega

  have hEdgeEx : ∀ i : Fin M,
      ∃ L : List (ℝ × ℝ),
        IsSimpleArcLocal L ∧
        (∀ h0 : 0 < L.length,
          L[0]'h0 = B[i.val]'(by omega) ∧
          L[L.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) = B[i.val + 1]'(by omega)) ∧
        polyArcSet2D L = segment ℝ (B[i.val]'(by omega)) (B[i.val + 1]'(by omega)) ∧
        (∀ k : Fin (L.length - 1),
          P_tri (L[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)))
                (L[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt))) := by
    intro i
    have hNeEdge : B[i.val]'(by omega) ≠ B[i.val + 1]'(by omega) := by
      intro hEq
      have hIdx := (List.Nodup.getElem_inj_iff hB.2.1).mp hEq
      omega
    have hSegSubB : segment ℝ (B[i.val]'(by omega)) (B[i.val + 1]'(by omega)) ⊆
        polyArcSet2D B := by
      intro p hp
      rw [polyArcSet2D, Set.mem_iUnion]
      exact ⟨i, hp⟩
    exact hSegSubdiv _ _ hNeEdge (Set.Subset.trans hSegSubB (Set.Subset.trans hB.2.2.2.2.1 hSqCov))

  let sub : Fin M → List (ℝ × ℝ) := fun i => Classical.choose (hEdgeEx i)
  have hSubSpec : ∀ i : Fin M,
      IsSimpleArcLocal (sub i) ∧
      (∀ h0 : 0 < (sub i).length,
        (sub i)[0]'h0 = B[i.val]'(by omega) ∧
        (sub i)[(sub i).length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) = B[i.val + 1]'(by omega)) ∧
      polyArcSet2D (sub i) = segment ℝ (B[i.val]'(by omega)) (B[i.val + 1]'(by omega)) ∧
      (∀ k : Fin ((sub i).length - 1),
        P_tri ((sub i)[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)))
              ((sub i)[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt))) :=
    fun i => Classical.choose_spec (hEdgeEx i)

  
  have hPrefix : ∀ (d : ℕ) (hd : d < M),
      ∃ C : List (ℝ × ℝ),
        IsSimpleArcLocal C ∧
        (∀ h0 : 0 < C.length,
          C[0]'h0 = B[0]'(by omega) ∧
          C[C.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) = B[d + 1]'(by omega)) ∧
        polyArcSet2D C =
          (⋃ m : Fin (d + 1), segment ℝ (B[m.val]'(by omega)) (B[m.val + 1]'(by omega))) ∧
        (∀ k : Fin (C.length - 1),
          P_tri (C[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)))
                (C[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt))) := by
    intro d
    induction d with
    | zero =>
      intro hd0
      obtain ⟨hS0, hE0, hC0, hP0⟩ := hSubSpec ⟨0, hd0⟩
      refine ⟨sub ⟨0, hd0⟩, hS0, hE0, ?_, hP0⟩
      rw [hC0]
      ext z
      simp only [Set.mem_iUnion]
      constructor
      · intro hz
        exact ⟨⟨0, Nat.zero_lt_one⟩, hz⟩
      · rintro ⟨m, hzm⟩
        have hm0 : m.val = 0 := by omega
        simpa only [hm0] using hzm
    | succ d ih =>
      intro hd1
      obtain ⟨C, hSC, hEC, hCC, hPC⟩ := ih (by omega)
      let L₂ := sub ⟨d + 1, hd1⟩
      obtain ⟨hS2, hE2, hC2, hP2⟩ := hSubSpec ⟨d + 1, hd1⟩
      have hLenC2 : 2 ≤ C.length := hSC.1
      have hLenL2 : 2 ≤ L₂.length := hS2.1
      have hJoinC : C[C.length - 1]'(by omega) =
          L₂[0]'(by omega) := by
        rw [(hEC (by omega)).2, (hE2 (by omega)).1]
      have hInterC : polyArcSet2D C ∩ polyArcSet2D L₂ ⊆
          {L₂[0]'(by omega)} := by
        rw [hCC, hC2, (hE2 (by omega)).1]
        intro z ⟨hz1, hz2⟩
        rw [Set.mem_iUnion] at hz1
        rcases hz1 with ⟨m, hzm⟩
        by_cases hmd : m.val = d
        · have hd_lt2 : d < B.length - 2 := by omega
          have hzm' : z ∈ segment ℝ (B[d]'(by omega)) (B[d + 1]'(by omega)) := by
            simpa only [hmd] using hzm
          exact hB.2.2.1 ⟨d, hd_lt2⟩ ⟨hzm', hz2⟩
        · have hm_lt : m.val < d := by omega
          have hDisj := hB.2.2.2.1 ⟨m.val, by omega⟩ ⟨d + 1, hd1⟩
            (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          exact False.elim (Set.disjoint_left.mp hDisj hzm hz2)
      obtain ⟨hSR, hER, hCR, hPR⟩ :=
        hSeamConcat C L₂ hSC hS2 hJoinC hInterC hPC hP2
      refine ⟨C.dropLast ++ L₂, hSR, ?_, ?_, hPR⟩
      · intro hR0
        obtain ⟨hR_first, hR_last⟩ := hER hR0
        rw [hR_first, hR_last,
            (hEC (by have := hSC.1; omega)).1,
            (hE2 (by have := hS2.1; omega)).2]
        exact ⟨rfl, rfl⟩
      · rw [hCR, hCC, hC2]
        ext z
        simp only [Set.mem_union, Set.mem_iUnion]
        constructor
        · rintro (⟨m, hzm⟩ | hz_last)
          · exact ⟨⟨m.val, by omega⟩, hzm⟩
          · exact ⟨⟨d + 1, by omega⟩, hz_last⟩
        · rintro ⟨m, hzm⟩
          by_cases hmlt : m.val < d + 1
          · exact Or.inl ⟨⟨m.val, hmlt⟩, hzm⟩
          · have hmeq : m.val = d + 1 := by omega
            right
            simpa only [hmeq] using hzm

  obtain ⟨B_hat, hSHat, hEHat, hCHat_raw, hPHat⟩ := hPrefix (M - 1) (by omega)
  have hHatLen2 : 2 ≤ B_hat.length := hSHat.1
  have hCHat : polyArcSet2D B_hat = polyArcSet2D B := by
    rw [hCHat_raw]
    unfold polyArcSet2D
    ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨m, hzm⟩
      exact ⟨⟨m.val, by omega⟩, hzm⟩
    · rintro ⟨m, hzm⟩
      exact ⟨⟨m.val, by omega⟩, hzm⟩
  have hHatFirst : B_hat[0]'(by omega) = B[0]'(by omega) :=
    (hEHat (by omega)).1
  have hHatLast : B_hat[B_hat.length - 1]'(by omega) = B[B.length - 1]'(by omega) := by
    rw [(hEHat (by omega)).2]
    exact hGetCongr B (by omega) (by omega) (by omega)

  
  let B' : List (ℝ × ℝ) := B_hat.map Φ_inv
  have hLenB' : B'.length = B_hat.length := List.length_map _
  have hLen2B' : 2 ≤ B'.length := by omega

  have hHatSubSq : polyArcSet2D B_hat ⊆ closedSquare2 1 := by
    rw [hCHat]
    exact hB.2.2.2.2.1
  have hHatVertSq : ∀ q ∈ B_hat, q ∈ closedSquare2 1 :=
    fun q hq => hHatSubSq (hVertInArc B_hat hHatLen2 q hq)
  have hHatSegSq : ∀ (k : ℕ) (hk : k + 1 < B_hat.length),
      segment ℝ (B_hat[k]'(by omega)) (B_hat[k + 1]'hk) ⊆ closedSquare2 1 := by
    intro k hk q hq
    apply hHatSubSq
    rw [polyArcSet2D, Set.mem_iUnion]
    exact ⟨⟨k, by omega⟩, hq⟩

  have hSegImg : ∀ (k : ℕ) (hk : k + 1 < B_hat.length)
      (h0' : k < B'.length) (h1' : k + 1 < B'.length),
      segment ℝ (B'[k]'h0') (B'[k + 1]'h1') =
        Φ_inv '' segment ℝ (B_hat[k]'(by omega)) (B_hat[k + 1]'hk) := by
    intro k hk h0' h1'
    let u := B_hat[k]'(by omega)
    let v := B_hat[k + 1]'hk
    obtain ⟨T, hT_mem, hSubT⟩ := hPHat ⟨k, by omega⟩
    obtain ⟨A_T, hEqT⟩ := hAff_inv T hT_mem
    have hu_T : u ∈ triHull2D T := hSubT (left_mem_segment ℝ u v)
    have hv_T : v ∈ triHull2D T := hSubT (right_mem_segment ℝ u v)
    have hBk0 : B'[k]'h0' = A_T u := by
      dsimp [B']
      rw [List.getElem_map]
      exact hEqT hu_T
    have hBk1 : B'[k + 1]'h1' = A_T v := by
      dsimp [B']
      rw [List.getElem_map]
      exact hEqT hv_T
    calc segment ℝ (B'[k]'h0') (B'[k + 1]'h1')
        = segment ℝ (A_T u) (A_T v) := by rw [hBk0, hBk1]
      _ = ⇑A_T '' segment ℝ u v := (image_segment ℝ A_T u v).symm
      _ = Φ_inv '' segment ℝ u v := ((hEqT.mono hSubT).image_eq).symm

  have hPullSet_hat : polyArcSet2D B' = Φ_inv '' polyArcSet2D B_hat := by
    unfold polyArcSet2D
    rw [Set.image_iUnion]
    ext p
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨k, hpk⟩
      refine ⟨⟨k.val, by omega⟩, ?_⟩
      rwa [← hSegImg k.val (by omega) _ _]
    · rintro ⟨k, hpk⟩
      refine ⟨⟨k.val, by omega⟩, ?_⟩
      rwa [hSegImg k.val (by omega) _ _]

  have hPullSet : polyArcSet2D B' = Φ_inv '' polyArcSet2D B := by
    rw [hPullSet_hat, hCHat]

  have hFwdSet : Φ '' polyArcSet2D B' = polyArcSet2D B := by
    rw [hPullSet, ← Set.image_comp]
    calc (Φ ∘ Φ_inv) '' polyArcSet2D B
        = (fun q => q) '' polyArcSet2D B :=
          Set.image_congr (fun q hq => hRightInv q (hB.2.2.2.2.1 hq))
      _ = polyArcSet2D B := Set.image_id' _

  have hNodupB' : B'.Nodup :=
    hSHat.2.1.map_on (fun x hx y hy hEq => hInj_inv (hHatVertSq x hx) (hHatVertSq y hy) hEq)

  have hAdjB' : ∀ i : Fin (B'.length - 2),
      segment ℝ (B'[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
          (B'[i.val + 1]'(Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.isLt : i.val + 2 < B'.length))) ∩
        segment ℝ (B'[i.val + 1]'(Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.isLt : i.val + 2 < B'.length)))
          (B'[i.val + 2]'(Nat.add_lt_of_lt_sub i.isLt)) ⊆
        {B'[i.val + 1]'(Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.isLt : i.val + 2 < B'.length))} := by
    intro i
    rw [hSegImg i.val (by omega) _ _,
        hSegImg (i.val + 1) (by omega) _ _,
        ← hInj_inv.image_inter (hHatSegSq i.val (by omega)) (hHatSegSq (i.val + 1) (by omega))]
    rintro _ ⟨q, hq_inter, rfl⟩
    have hq_eq : q = B_hat[i.val + 1]'(by omega) :=
      hSHat.2.2.1 ⟨i.val, by omega⟩ hq_inter
    rw [Set.mem_singleton_iff, hq_eq]
    dsimp [B']
    rw [List.getElem_map]

  have hDisjB' : ∀ i j : Fin (B'.length - 1),
      i.val ≠ j.val → i.val + 1 ≠ j.val → j.val + 1 ≠ i.val →
      Disjoint
        (segment ℝ (B'[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
          (B'[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)))
        (segment ℝ (B'[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))
          (B'[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt))) := by
    intro i j hij hij1 hji1
    rw [hSegImg i.val (by omega) _ _, hSegImg j.val (by omega) _ _, Set.disjoint_left]
    rintro _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, hEq⟩
    have hq_eq : q₁ = q₂ :=
      hInj_inv (hHatSegSq i.val (by omega) hq₁) (hHatSegSq j.val (by omega) hq₂) hEq.symm
    subst hq_eq
    exact Set.disjoint_left.mp
      (hSHat.2.2.2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij hij1 hji1) hq₁ hq₂

  have hSubSqB' : polyArcSet2D B' ⊆ closedSquare2 1 := by
    rw [hPullSet]
    rintro _ ⟨q, hq, rfl⟩
    exact hMaps_inv (hB.2.2.2.2.1 hq)

  have hBdryB' : ∀ p ∈ polyArcSet2D B',
      max (|p.1|) (|p.2|) = 1 ↔
        (∃ h0 : 0 < B'.length, p = B'[0]'h0 ∨
          p = B'[B'.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one)) := by
    intro p hp
    have hp_img : p ∈ Φ_inv '' polyArcSet2D B := by rwa [← hPullSet]
    rcases hp_img with ⟨q, hq, rfl⟩
    have hq_sq : q ∈ closedSquare2 1 := hB.2.2.2.2.1 hq
    have hp_sq : Φ_inv q ∈ closedSquare2 1 := hMaps_inv hq_sq
    have hΦp : Φ (Φ_inv q) = q := hRightInv q hq_sq
    have hB0_sq : B[0]'(by omega) ∈ closedSquare2 1 :=
      hB.2.2.2.2.1 (hVertInArc B hBLen2 _ (List.getElem_mem _))
    have hBL_sq : B[B.length - 1]'(by omega) ∈ closedSquare2 1 :=
      hB.2.2.2.2.1 (hVertInArc B hBLen2 _ (List.getElem_mem _))
    have hB'0_eq : ∀ h0 : 0 < B'.length, B'[0]'h0 = Φ_inv (B[0]'(by omega)) := by
      intro h0
      dsimp [B']
      rw [List.getElem_map, hHatFirst]
    have hB'L_eq : ∀ h0 : 0 < B'.length,
        B'[B'.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) = Φ_inv (B[B.length - 1]'(by omega)) := by
      intro h0
      dsimp [B']
      rw [List.getElem_map,
          hGetCongr B_hat (show B'.length - 1 = B_hat.length - 1 by omega) (by omega) (by omega),
          hHatLast]
    constructor
    · intro hMax
      have hMaxQ : max (|q.1|) (|q.2|) = 1 := by
        rw [← hΦp]
        exact (hBdryIff (Φ_inv q) hp_sq).mpr hMax
      obtain ⟨h0B, hq_end⟩ := (hB.2.2.2.2.2 q hq).mp hMaxQ
      have h0B' : 0 < B'.length := by omega
      refine ⟨h0B', ?_⟩
      rw [hB'0_eq h0B', hB'L_eq h0B']
      rcases hq_end with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro ⟨h0B', hp_end⟩
      rw [hB'0_eq h0B', hB'L_eq h0B'] at hp_end
      have hq_end : q = B[0]'(by omega) ∨ q = B[B.length - 1]'(by omega) := by
        rcases hp_end with hEq | hEq
        · exact Or.inl (hInj_inv hq_sq hB0_sq hEq)
        · exact Or.inr (hInj_inv hq_sq hBL_sq hEq)
      have hMaxQ : max (|q.1|) (|q.2|) = 1 :=
        (hB.2.2.2.2.2 q hq).mpr ⟨by omega, hq_end⟩
      refine (hBdryIff (Φ_inv q) hp_sq).mp ?_
      rwa [hΦp]

  exact ⟨B', ⟨hLen2B', hNodupB', hAdjB', hDisjB', hSubSqB', hBdryB'⟩, hFwdSet, hPullSet⟩


theorem outermost_arc_three_slab_pl_homeo : ∀ (arcPairs : List (List (ℝ × ℝ) × List (ℝ × ℝ))),
      arcPairs ≠ [] →
      (∀ P ∈ arcPairs, IsProperSimpleArc2D P.1 ∧ IsProperSimpleArc2D P.2) →
      List.Pairwise Disjoint (arcPairs.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2])) →
      ∃ (Φ Φ_inv : ℝ × ℝ → ℝ × ℝ)
        (A₁ A₂ : List (ℝ × ℝ))
        (pairsLeft pairsMid pairsStraddle : List (List (ℝ × ℝ) × List (ℝ × ℝ))),
        IsOrientPreservingSq2PLHomeo Φ Φ_inv ∧
        ((A₁, A₂) ∈ arcPairs ∨ (A₂, A₁) ∈ arcPairs) ∧
        Φ '' polyArcSet2D (vertArc2D (1 / 2)) = polyArcSet2D A₁ ∧
        Φ '' polyArcSet2D (vertArc2D (-1 / 2)) = polyArcSet2D A₂ ∧
        pairsLeft.length + pairsMid.length + pairsStraddle.length + 1 = arcPairs.length ∧
        (∀ P ∈ pairsLeft,
          IsProperSimpleArc2D P.1 ∧ IsProperSimpleArc2D P.2 ∧
          polyArcSet2D P.1 ⊆ {p ∈ closedSquare2 1 | p.1 < -1 / 2} ∧
          polyArcSet2D P.2 ⊆ {p ∈ closedSquare2 1 | p.1 < -1 / 2}) ∧
        (∀ P ∈ pairsMid,
          IsProperSimpleArc2D P.1 ∧ IsProperSimpleArc2D P.2 ∧
          polyArcSet2D P.1 ⊆ {p ∈ closedSquare2 1 | -1 / 2 < p.1 ∧ p.1 < 1 / 2} ∧
          polyArcSet2D P.2 ⊆ {p ∈ closedSquare2 1 | -1 / 2 < p.1 ∧ p.1 < 1 / 2}) ∧
        (∀ P ∈ pairsStraddle,
          IsProperSimpleArc2D P.1 ∧ IsProperSimpleArc2D P.2 ∧
          polyArcSet2D P.1 ⊆ {p ∈ closedSquare2 1 | p.1 < -1 / 2} ∧
          polyArcSet2D P.2 ⊆ {p ∈ closedSquare2 1 | -1 / 2 < p.1 ∧ p.1 < 1 / 2}) ∧
        (∀ P' ∈ pairsLeft ++ pairsMid ++ pairsStraddle,
          ∃ P₀ ∈ arcPairs,
            (Φ '' polyArcSet2D P'.1 = polyArcSet2D P₀.1 ∧
             Φ '' polyArcSet2D P'.2 = polyArcSet2D P₀.2) ∨
            (Φ '' polyArcSet2D P'.1 = polyArcSet2D P₀.2 ∧
             Φ '' polyArcSet2D P'.2 = polyArcSet2D P₀.1)) ∧
        (let normCurves :=
          ([(vertArc2D (1 / 2), vertArc2D (-1 / 2))] ++
            pairsLeft ++ pairsMid ++ pairsStraddle).flatMap
            (fun P => [polyArcSet2D P.1, polyArcSet2D P.2])
         List.Pairwise Disjoint normCurves ∧
         (⋃ S ∈ normCurves, Φ '' S) =
           ⋃ S ∈ arcPairs.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2]), S) :=
by
  classical
  intro arcPairs hNe hProper hDisj
  have hWind : WindingEngineSpec := w_ray_engine_and_triangle
  have hMeisters : MeistersParabolaProp :=
    fun Q hQ => meisters_polygon_triangulation_and_parabola_homeo hWind Q hQ

  obtain ⟨idx_star, A₁, A₂, A₁_dir, A₂_dir, u_a1, u_b1, u_c2, u_d2,
      tris_far, tris_mid, tris_clean,
      hPair_star, hProp_A1, hProp_A2, hSet_A1, hSet_A2,
      hu0, hu8, hub, huc, hud, hua8, hEnd_A1, hEnd_A2,
      hSimp_far, hPT_far, hSimp_mid, hPT_mid, hSimp_clean, hPT_clean,
      hUnion_D, hInter_fm, hInter_mc, hDisj_fc, hDichot⟩ :=
    outermost_arc_three_region_jordan_partition hWind hMeisters arcPairs hNe hProper hDisj

  let D_far : Set (ℝ × ℝ) := ⋃ t ∈ tris_far, triHull2D t
  let D_mid : Set (ℝ × ℝ) := ⋃ t ∈ tris_mid, triHull2D t
  let D_clean : Set (ℝ × ℝ) := ⋃ t ∈ tris_clean, triHull2D t

  obtain ⟨Φ, Φ_inv, hPL, hImg_v1_dir, hImg_v2_dir, hSlab_far, hSlab_mid, _hSlab_clean⟩ :=
    three_slab_jordan_pl_homeo hWind hMeisters A₁_dir A₂_dir u_a1 u_b1 u_c2 u_d2
      tris_far tris_mid tris_clean hProp_A1 hProp_A2
      hu0 hu8 hub huc hud hua8 hEnd_A1 hEnd_A2
      hSimp_far hPT_far hSimp_mid hPT_mid hSimp_clean hPT_clean
      hUnion_D hInter_fm hInter_mc hDisj_fc

  have hLeftInv : ∀ p ∈ closedSquare2 1, Φ_inv (Φ p) = p := hPL.2.2.2.2.1

  have hMem_A12 : (A₁, A₂) ∈ arcPairs ∨ (A₂, A₁) ∈ arcPairs := by
    have hMem_idx : arcPairs[idx_star.val]'idx_star.isLt ∈ arcPairs := List.getElem_mem _
    rcases hPair_star with hEq | hEq
    · exact Or.inl (hEq.symm ▸ hMem_idx)
    · exact Or.inr (hEq.symm ▸ hMem_idx)

  have hImg_v1 : Φ '' polyArcSet2D (vertArc2D (1 / 2)) = polyArcSet2D A₁ :=
    hImg_v1_dir.trans hSet_A1
  have hImg_v2 : Φ '' polyArcSet2D (vertArc2D (-1 / 2)) = polyArcSet2D A₂ :=
    hImg_v2_dir.trans hSet_A2

  
  have hVertMem : ∀ (x₀ : ℝ) (p : ℝ × ℝ), p ∈ closedSquare2 1 → p.1 = x₀ →
      p ∈ polyArcSet2D (vertArc2D x₀) := by
    intro x₀ p hp hx0
    have hy : |p.2| ≤ 1 := hp.2
    rcases abs_le.mp hy with ⟨hy_lo, hy_hi⟩
    let α : ℝ := (p.2 + 1) / 2
    have hα0 : 0 ≤ α := by dsimp [α]; linarith
    have h1α0 : 0 ≤ 1 - α := by dsimp [α]; linarith
    have hseg : p ∈ segment ℝ (x₀, (-1 : ℝ)) (x₀, (1 : ℝ)) := by
      rw [segment_eq_image]
      refine ⟨α, ⟨hα0, by linarith⟩, ?_⟩
      ext <;> dsimp [α]
      · linarith
      · ring
    unfold polyArcSet2D vertArc2D
    rw [Set.mem_iUnion]
    refine ⟨⟨0, by simp⟩, ?_⟩
    simpa using hseg

  
  let U_left : Set (ℝ × ℝ) := {p ∈ closedSquare2 1 | p.1 < -1 / 2}
  let U_mid : Set (ℝ × ℝ) := {p ∈ closedSquare2 1 | -1 / 2 < p.1 ∧ p.1 < 1 / 2}

  have hPre_far : ∀ q ∈ D_far \ polyArcSet2D A₂_dir, Φ_inv q ∈ U_left := by
    rintro q ⟨hq_far, hq_not_A2⟩
    have hq_img : q ∈ Φ '' {p ∈ closedSquare2 1 | p.1 ≤ -1 / 2} := by
      rwa [hSlab_far]
    rcases hq_img with ⟨p, ⟨hp_sq, hp_le⟩, rfl⟩
    rw [hLeftInv p hp_sq]
    refine ⟨hp_sq, ?_⟩
    rcases lt_or_eq_of_le hp_le with hlt | heq
    · exact hlt
    · exfalso
      have hp_vert : p ∈ polyArcSet2D (vertArc2D (-1 / 2)) :=
        hVertMem (-1 / 2) p hp_sq heq
      have hΦp : Φ p ∈ polyArcSet2D A₂_dir := by
        rw [← hImg_v2_dir]
        exact Set.mem_image_of_mem Φ hp_vert
      exact hq_not_A2 hΦp

  have hPre_mid : ∀ q ∈ D_mid \ (polyArcSet2D A₁_dir ∪ polyArcSet2D A₂_dir),
      Φ_inv q ∈ U_mid := by
    rintro q ⟨hq_mid, hq_not⟩
    have hq_img : q ∈ Φ '' {p ∈ closedSquare2 1 | -1 / 2 ≤ p.1 ∧ p.1 ≤ 1 / 2} := by
      rwa [hSlab_mid]
    rcases hq_img with ⟨p, ⟨hp_sq, hp_lo, hp_hi⟩, rfl⟩
    rw [hLeftInv p hp_sq]
    refine ⟨hp_sq, ?_, ?_⟩
    · rcases lt_or_eq_of_le hp_lo with hlt | heq
      · exact hlt
      · exfalso
        have hp_vert : p ∈ polyArcSet2D (vertArc2D (-1 / 2)) :=
          hVertMem (-1 / 2) p hp_sq heq.symm
        have hΦp : Φ p ∈ polyArcSet2D A₂_dir := by
          rw [← hImg_v2_dir]
          exact Set.mem_image_of_mem Φ hp_vert
        exact hq_not (Or.inr hΦp)
    · rcases lt_or_eq_of_le hp_hi with hlt | heq
      · exact hlt
      · exfalso
        have hp_vert : p ∈ polyArcSet2D (vertArc2D (1 / 2)) :=
          hVertMem (1 / 2) p hp_sq heq
        have hΦp : Φ p ∈ polyArcSet2D A₁_dir := by
          rw [← hImg_v1_dir]
          exact Set.mem_image_of_mem Φ hp_vert
        exact hq_not (Or.inl hΦp)

  
  let pull1 : Fin arcPairs.length → List (ℝ × ℝ) := fun i =>
    Classical.choose
      (pl_homeo_proper_arc_pullback Φ Φ_inv (arcPairs[i.val]'i.isLt).1 hPL
        (hProper _ (List.getElem_mem _)).1)
  let pull2 : Fin arcPairs.length → List (ℝ × ℝ) := fun i =>
    Classical.choose
      (pl_homeo_proper_arc_pullback Φ Φ_inv (arcPairs[i.val]'i.isLt).2 hPL
        (hProper _ (List.getElem_mem _)).2)

  have hPull1_spec : ∀ i : Fin arcPairs.length,
      IsProperSimpleArc2D (pull1 i) ∧
      Φ '' polyArcSet2D (pull1 i) = polyArcSet2D (arcPairs[i.val]'i.isLt).1 ∧
      polyArcSet2D (pull1 i) = Φ_inv '' polyArcSet2D (arcPairs[i.val]'i.isLt).1 :=
    fun i => Classical.choose_spec
      (pl_homeo_proper_arc_pullback Φ Φ_inv (arcPairs[i.val]'i.isLt).1 hPL
        (hProper _ (List.getElem_mem _)).1)

  have hPull2_spec : ∀ i : Fin arcPairs.length,
      IsProperSimpleArc2D (pull2 i) ∧
      Φ '' polyArcSet2D (pull2 i) = polyArcSet2D (arcPairs[i.val]'i.isLt).2 ∧
      polyArcSet2D (pull2 i) = Φ_inv '' polyArcSet2D (arcPairs[i.val]'i.isLt).2 :=
    fun i => Classical.choose_spec
      (pl_homeo_proper_arc_pullback Φ Φ_inv (arcPairs[i.val]'i.isLt).2 hPL
        (hProper _ (List.getElem_mem _)).2)

  have hPull1_dichot : ∀ i : Fin arcPairs.length, i ≠ idx_star →
      polyArcSet2D (pull1 i) ⊆ U_left ∨ polyArcSet2D (pull1 i) ⊆ U_mid := by
    intro i hi
    rcases hDichot i hi (arcPairs[i.val]'i.isLt).1 (Or.inl rfl) with hSubF | hSubM
    · left
      rw [(hPull1_spec i).2.2]
      rintro _ ⟨q, hq, rfl⟩
      exact hPre_far q (hSubF hq)
    · right
      rw [(hPull1_spec i).2.2]
      rintro _ ⟨q, hq, rfl⟩
      exact hPre_mid q (hSubM hq)

  have hPull2_dichot : ∀ i : Fin arcPairs.length, i ≠ idx_star →
      polyArcSet2D (pull2 i) ⊆ U_left ∨ polyArcSet2D (pull2 i) ⊆ U_mid := by
    intro i hi
    rcases hDichot i hi (arcPairs[i.val]'i.isLt).2 (Or.inr rfl) with hSubF | hSubM
    · left
      rw [(hPull2_spec i).2.2]
      rintro _ ⟨q, hq, rfl⟩
      exact hPre_far q (hSubF hq)
    · right
      rw [(hPull2_spec i).2.2]
      rintro _ ⟨q, hq, rfl⟩
      exact hPre_mid q (hSubM hq)

  
  let b1 : Fin arcPairs.length → Bool := fun i =>
    @decide (polyArcSet2D (pull1 i) ⊆ U_left) (Classical.propDecidable _)
  let b2 : Fin arcPairs.length → Bool := fun i =>
    @decide (polyArcSet2D (pull2 i) ⊆ U_left) (Classical.propDecidable _)

  have hb1_true : ∀ i : Fin arcPairs.length, b1 i = true → polyArcSet2D (pull1 i) ⊆ U_left := by
    intro i h
    exact @of_decide_eq_true _ (Classical.propDecidable _) h
  have hb1_false : ∀ i : Fin arcPairs.length, i ≠ idx_star → b1 i = false →
      polyArcSet2D (pull1 i) ⊆ U_mid := by
    intro i hi h
    have hnot : ¬ (polyArcSet2D (pull1 i) ⊆ U_left) :=
      @of_decide_eq_false _ (Classical.propDecidable _) h
    exact (hPull1_dichot i hi).resolve_left hnot

  have hb2_true : ∀ i : Fin arcPairs.length, b2 i = true → polyArcSet2D (pull2 i) ⊆ U_left := by
    intro i h
    exact @of_decide_eq_true _ (Classical.propDecidable _) h
  have hb2_false : ∀ i : Fin arcPairs.length, i ≠ idx_star → b2 i = false →
      polyArcSet2D (pull2 i) ⊆ U_mid := by
    intro i hi h
    have hnot : ¬ (polyArcSet2D (pull2 i) ⊆ U_left) :=
      @of_decide_eq_false _ (Classical.propDecidable _) h
    exact (hPull2_dichot i hi).resolve_left hnot

  let normPair : Fin arcPairs.length → List (ℝ × ℝ) × List (ℝ × ℝ) := fun i =>
    if (!b1 i && b2 i) then (pull2 i, pull1 i) else (pull1 i, pull2 i)

  let remIndices : List (Fin arcPairs.length) :=
    (List.finRange arcPairs.length).erase idx_star
  let idxLeft : List (Fin arcPairs.length) :=
    remIndices.filter (fun i => b1 i && b2 i)
  let idxMid : List (Fin arcPairs.length) :=
    remIndices.filter (fun i => !b1 i && !b2 i)
  let idxStrad : List (Fin arcPairs.length) :=
    remIndices.filter (fun i => b1 i != b2 i)

  let pairsLeft : List (List (ℝ × ℝ) × List (ℝ × ℝ)) := idxLeft.map normPair
  let pairsMid : List (List (ℝ × ℝ) × List (ℝ × ℝ)) := idxMid.map normPair
  let pairsStraddle : List (List (ℝ × ℝ) × List (ℝ × ℝ)) := idxStrad.map normPair

  have hNodup_all : (List.finRange arcPairs.length).Nodup := List.nodup_finRange _
  have hMem_star_fin : idx_star ∈ List.finRange arcPairs.length := List.mem_finRange idx_star
  have hNodup_rem : remIndices.Nodup := hNodup_all.erase idx_star
  have hMem_rem_iff : ∀ i : Fin arcPairs.length, i ∈ remIndices ↔ i ≠ idx_star := by
    intro i
    constructor
    · intro hi hEq
      subst hEq
      exact hNodup_all.not_mem_erase hi
    · intro hne
      exact (List.mem_erase_of_ne hne).mpr (List.mem_finRange i)

  
  have hLen_rem : remIndices.length + 1 = arcPairs.length := by
    have hPos : 0 < arcPairs.length := List.length_pos_of_ne_nil hNe
    have hEr := List.length_erase_of_mem hMem_star_fin
    rw [List.length_finRange] at hEr
    dsimp [remIndices]
    omega

  have hLen_split1 :
      remIndices.length =
        (remIndices.filter (fun i => b1 i == b2 i)).length + idxStrad.length := by
    have h := List.length_eq_length_filter_add (l := remIndices) (fun i => b1 i == b2 i)
    have hEqStrad : remIndices.filter (fun i => !(b1 i == b2 i)) = idxStrad := by
      refine List.filter_congr ?_
      intro i _
      cases b1 i <;> cases b2 i <;> rfl
    rwa [hEqStrad] at h

  have hLen_split2 :
      (remIndices.filter (fun i => b1 i == b2 i)).length =
        idxLeft.length + idxMid.length := by
    let sameL := remIndices.filter (fun i => b1 i == b2 i)
    have h := List.length_eq_length_filter_add (l := sameL) b1
    have hEqL : sameL.filter b1 = idxLeft := by
      dsimp [sameL, idxLeft]
      rw [List.filter_filter]
      refine List.filter_congr ?_
      intro i _
      cases b1 i <;> cases b2 i <;> rfl
    have hEqM : sameL.filter (fun i => !b1 i) = idxMid := by
      dsimp [sameL, idxMid]
      rw [List.filter_filter]
      refine List.filter_congr ?_
      intro i _
      cases b1 i <;> cases b2 i <;> rfl
    rw [hEqL, hEqM] at h
    exact h

  have hLen_total :
      pairsLeft.length + pairsMid.length + pairsStraddle.length + 1 = arcPairs.length := by
    simp only [pairsLeft, pairsMid, pairsStraddle, List.length_map]
    omega

  
  have hProps_Left : ∀ P ∈ pairsLeft,
      IsProperSimpleArc2D P.1 ∧ IsProperSimpleArc2D P.2 ∧
      polyArcSet2D P.1 ⊆ U_left ∧ polyArcSet2D P.2 ⊆ U_left := by
    intro P hP
    rcases List.mem_map.mp hP with ⟨i, hi, rfl⟩
    rcases List.mem_filter.mp hi with ⟨_, hBool⟩
    have hb1 : b1 i = true := by cases h1 : b1 i <;> cases h2 : b2 i <;> simp_all
    have hb2 : b2 i = true := by cases h1 : b1 i <;> cases h2 : b2 i <;> simp_all
    have hNorm : normPair i = (pull1 i, pull2 i) := by simp [normPair, hb1, hb2]
    rw [hNorm]
    exact ⟨(hPull1_spec i).1, (hPull2_spec i).1, hb1_true i hb1, hb2_true i hb2⟩

  have hProps_Mid : ∀ P ∈ pairsMid,
      IsProperSimpleArc2D P.1 ∧ IsProperSimpleArc2D P.2 ∧
      polyArcSet2D P.1 ⊆ U_mid ∧ polyArcSet2D P.2 ⊆ U_mid := by
    intro P hP
    rcases List.mem_map.mp hP with ⟨i, hi, rfl⟩
    rcases List.mem_filter.mp hi with ⟨hi_rem, hBool⟩
    have hi_ne : i ≠ idx_star := (hMem_rem_iff i).mp hi_rem
    have hb1 : b1 i = false := by cases h1 : b1 i <;> cases h2 : b2 i <;> simp_all
    have hb2 : b2 i = false := by cases h1 : b1 i <;> cases h2 : b2 i <;> simp_all
    have hNorm : normPair i = (pull1 i, pull2 i) := by simp [normPair, hb1, hb2]
    rw [hNorm]
    exact ⟨(hPull1_spec i).1, (hPull2_spec i).1, hb1_false i hi_ne hb1, hb2_false i hi_ne hb2⟩

  have hProps_Strad : ∀ P ∈ pairsStraddle,
      IsProperSimpleArc2D P.1 ∧ IsProperSimpleArc2D P.2 ∧
      polyArcSet2D P.1 ⊆ U_left ∧ polyArcSet2D P.2 ⊆ U_mid := by
    intro P hP
    rcases List.mem_map.mp hP with ⟨i, hi, rfl⟩
    rcases List.mem_filter.mp hi with ⟨hi_rem, hBool⟩
    have hi_ne : i ≠ idx_star := (hMem_rem_iff i).mp hi_rem
    cases h1 : b1 i <;> cases h2 : b2 i
    · simp [h1, h2] at hBool
    · have hNorm : normPair i = (pull2 i, pull1 i) := by simp [normPair, h1, h2]
      rw [hNorm]
      exact ⟨(hPull2_spec i).1, (hPull1_spec i).1, hb2_true i h2, hb1_false i hi_ne h1⟩
    · have hNorm : normPair i = (pull1 i, pull2 i) := by simp [normPair, h1, h2]
      rw [hNorm]
      exact ⟨(hPull1_spec i).1, (hPull2_spec i).1, hb1_true i h1, hb2_false i hi_ne h2⟩
    · simp [h1, h2] at hBool

  have hNormPair_img : ∀ i : Fin arcPairs.length,
      (Φ '' polyArcSet2D (normPair i).1 = polyArcSet2D (arcPairs[i.val]'i.isLt).1 ∧
       Φ '' polyArcSet2D (normPair i).2 = polyArcSet2D (arcPairs[i.val]'i.isLt).2) ∨
      (Φ '' polyArcSet2D (normPair i).1 = polyArcSet2D (arcPairs[i.val]'i.isLt).2 ∧
       Φ '' polyArcSet2D (normPair i).2 = polyArcSet2D (arcPairs[i.val]'i.isLt).1) := by
    intro i
    dsimp [normPair]
    split_ifs
    · exact Or.inr ⟨(hPull2_spec i).2.1, (hPull1_spec i).2.1⟩
    · exact Or.inl ⟨(hPull1_spec i).2.1, (hPull2_spec i).2.1⟩

  have hAllRemPairs : ∀ P' ∈ pairsLeft ++ pairsMid ++ pairsStraddle,
      ∃ P₀ ∈ arcPairs,
        (Φ '' polyArcSet2D P'.1 = polyArcSet2D P₀.1 ∧
         Φ '' polyArcSet2D P'.2 = polyArcSet2D P₀.2) ∨
        (Φ '' polyArcSet2D P'.1 = polyArcSet2D P₀.2 ∧
         Φ '' polyArcSet2D P'.2 = polyArcSet2D P₀.1) := by
    intro P' hP'
    have hMapAppend :
        pairsLeft ++ pairsMid ++ pairsStraddle =
          (idxLeft ++ idxMid ++ idxStrad).map normPair := by
      simp [pairsLeft, pairsMid, pairsStraddle, List.map_append]
    rw [hMapAppend] at hP'
    rcases List.mem_map.mp hP' with ⟨i, _, rfl⟩
    exact ⟨arcPairs[i.val]'i.isLt, List.getElem_mem _, hNormPair_img i⟩

  
  let allOrdIdx : List (Fin arcPairs.length) := [idx_star] ++ idxLeft ++ idxMid ++ idxStrad
  let fullPair : Fin arcPairs.length → List (ℝ × ℝ) × List (ℝ × ℝ) := fun i =>
    if i = idx_star then (vertArc2D (1 / 2), vertArc2D (-1 / 2)) else normPair i

  have hNodup_L : idxLeft.Nodup := hNodup_rem.filter _
  have hNodup_M : idxMid.Nodup := hNodup_rem.filter _
  have hNodup_S : idxStrad.Nodup := hNodup_rem.filter _

  have hDisj_LM : ∀ a ∈ idxLeft, ∀ b ∈ idxMid, a ≠ b := by
    intro a ha b hb hEq
    subst hEq
    have hL := (List.mem_filter.mp ha).2
    have hM := (List.mem_filter.mp hb).2
    cases b1 a <;> cases b2 a <;> simp_all

  have hDisj_LMS : ∀ a ∈ idxLeft ++ idxMid, ∀ b ∈ idxStrad, a ≠ b := by
    intro a ha b hb hEq
    subst hEq
    have hS := (List.mem_filter.mp hb).2
    rcases List.mem_append.mp ha with haL | haM
    · have hL := (List.mem_filter.mp haL).2
      cases b1 a <;> cases b2 a <;> simp_all
    · have hM := (List.mem_filter.mp haM).2
      cases b1 a <;> cases b2 a <;> simp_all

  have hStar_not_LMS : ∀ b ∈ idxLeft ++ idxMid ++ idxStrad, idx_star ≠ b := by
    intro b hb hEq
    subst hEq
    rcases List.mem_append.mp hb with hbLM | hbS
    · rcases List.mem_append.mp hbLM with hbL | hbM
      · exact ((hMem_rem_iff idx_star).mp (List.mem_filter.mp hbL).1) rfl
      · exact ((hMem_rem_iff idx_star).mp (List.mem_filter.mp hbM).1) rfl
    · exact ((hMem_rem_iff idx_star).mp (List.mem_filter.mp hbS).1) rfl

  have hNodup_LM : (idxLeft ++ idxMid).Nodup :=
    List.nodup_append.mpr ⟨hNodup_L, hNodup_M, hDisj_LM⟩
  have hNodup_LMS : (idxLeft ++ idxMid ++ idxStrad).Nodup :=
    List.nodup_append.mpr ⟨hNodup_LM, hNodup_S, hDisj_LMS⟩
  have hNodup_ord : allOrdIdx.Nodup := by
    have hEq : allOrdIdx = [idx_star] ++ (idxLeft ++ idxMid ++ idxStrad) := by
      simp [allOrdIdx, List.append_assoc]
    rw [hEq]
    refine List.nodup_append.mpr ⟨List.nodup_singleton idx_star, hNodup_LMS, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton.mp ha]
    exact hStar_not_LMS b hb

  have hMem_ord : ∀ i : Fin arcPairs.length, i ∈ allOrdIdx := by
    intro i
    by_cases hEq : i = idx_star
    · subst hEq
      simp [allOrdIdx]
    · have hi_rem : i ∈ remIndices := (hMem_rem_iff i).mpr hEq
      dsimp only [allOrdIdx, idxLeft, idxMid, idxStrad]
      cases h1 : b1 i <;> cases h2 : b2 i <;> simp [hi_rem, h1, h2]

  have hPerm_idx : allOrdIdx.Perm (List.finRange arcPairs.length) :=
    (List.perm_ext_iff_of_nodup hNodup_ord hNodup_all).mpr
      (fun i => ⟨fun _ => List.mem_finRange i, fun _ => hMem_ord i⟩)

  have hAllPairs_eq :
      [(vertArc2D (1 / 2), vertArc2D (-1 / 2))] ++ pairsLeft ++ pairsMid ++ pairsStraddle =
        allOrdIdx.map fullPair := by
    have hL_eq : pairsLeft = idxLeft.map fullPair := by
      dsimp [pairsLeft]
      refine List.map_congr_left ?_
      intro i hi
      have hne : i ≠ idx_star := (hMem_rem_iff i).mp (List.mem_filter.mp hi).1
      simp [fullPair, hne]
    have hM_eq : pairsMid = idxMid.map fullPair := by
      dsimp [pairsMid]
      refine List.map_congr_left ?_
      intro i hi
      have hne : i ≠ idx_star := (hMem_rem_iff i).mp (List.mem_filter.mp hi).1
      simp [fullPair, hne]
    have hS_eq : pairsStraddle = idxStrad.map fullPair := by
      dsimp [pairsStraddle]
      refine List.map_congr_left ?_
      intro i hi
      have hne : i ≠ idx_star := (hMem_rem_iff i).mp (List.mem_filter.mp hi).1
      simp [fullPair, hne]
    simp [allOrdIdx, fullPair, hL_eq, hM_eq, hS_eq, List.map_append]

  let normCurves : List (Set (ℝ × ℝ)) :=
    ([(vertArc2D (1 / 2), vertArc2D (-1 / 2))] ++
      pairsLeft ++ pairsMid ++ pairsStraddle).flatMap
      (fun P => [polyArcSet2D P.1, polyArcSet2D P.2])
  let origCurves : List (Set (ℝ × ℝ)) :=
    arcPairs.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2])

  have hMapped_eq :
      normCurves.map (fun S => Φ '' S) =
        allOrdIdx.flatMap (fun i =>
          [Φ '' polyArcSet2D (fullPair i).1, Φ '' polyArcSet2D (fullPair i).2]) := by
    dsimp only [normCurves]
    rw [hAllPairs_eq, List.flatMap_map, List.map_flatMap]
    rfl

  have hOrig_eq :
      origCurves =
        (List.finRange arcPairs.length).flatMap (fun i =>
          [polyArcSet2D (arcPairs[i.val]'i.isLt).1,
           polyArcSet2D (arcPairs[i.val]'i.isLt).2]) := by
    dsimp only [origCurves]
    conv_lhs => rw [← List.map_getElem_finRange arcPairs]
    rw [List.flatMap_map]

  have hPair_perm : ∀ i ∈ allOrdIdx,
      ([Φ '' polyArcSet2D (fullPair i).1, Φ '' polyArcSet2D (fullPair i).2]).Perm
        [polyArcSet2D (arcPairs[i.val]'i.isLt).1,
         polyArcSet2D (arcPairs[i.val]'i.isLt).2] := by
    intro i _
    by_cases hEq : i = idx_star
    · subst hEq
      simp only [fullPair, ↓reduceIte, hImg_v1, hImg_v2]
      rcases hPair_star with hStar | hStar
      · rw [← hStar]
      · rw [← hStar]
        exact List.Perm.swap _ _ []
    · simp only [fullPair, hEq, ↓reduceIte]
      rcases hNormPair_img i with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2]
        exact List.Perm.swap _ _ []

  have hPerm_curves : (normCurves.map (fun S => Φ '' S)).Perm origCurves := by
    rw [hMapped_eq, hOrig_eq]
    exact List.Perm.flatMap hPerm_idx hPair_perm

  have hPairwise_mapped : List.Pairwise Disjoint (normCurves.map (fun S => Φ '' S)) :=
    hDisj.perm hPerm_curves.symm (fun {_ _} h => h.symm)

  have hPairwise_norm : List.Pairwise Disjoint normCurves := by
    have hpm := List.pairwise_map.mp hPairwise_mapped
    refine hpm.imp ?_
    intro S₁ S₂ hDisjImg
    rw [Set.disjoint_left] at hDisjImg ⊢
    intro p hp1 hp2
    exact hDisjImg (Set.mem_image_of_mem Φ hp1) (Set.mem_image_of_mem Φ hp2)

  have hUnion_eq : (⋃ S ∈ normCurves, Φ '' S) = (⋃ S ∈ origCurves, S) := by
    ext q
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨S, hS, hq⟩
      have hMemMap : Φ '' S ∈ normCurves.map (fun T => Φ '' T) := List.mem_map_of_mem hS
      exact ⟨Φ '' S, hPerm_curves.mem_iff.mp hMemMap, hq⟩
    · rintro ⟨T, hT, hq⟩
      have hMemMap : T ∈ normCurves.map (fun S => Φ '' S) := hPerm_curves.mem_iff.mpr hT
      rcases List.mem_map.mp hMemMap with ⟨S, hS, rfl⟩
      exact ⟨S, hS, hq⟩

  exact ⟨Φ, Φ_inv, A₁, A₂, pairsLeft, pairsMid, pairsStraddle,
    hPL, hMem_A12, hImg_v1, hImg_v2, hLen_total,
    hProps_Left, hProps_Mid, hProps_Strad, hAllRemPairs,
    hPairwise_norm, hUnion_eq⟩


theorem sq2_bdry_fixing_y_shear_pl_homeo : ∀ (ys zs : List ℝ) (ψ : ℝ → ℝ),
      2 ≤ ys.length →
      zs.length = ys.length →
      (∀ h0 : 0 < ys.length, ∀ hL : ys.length - 1 < ys.length,
        ys[0]'h0 = -1 ∧ ys[ys.length - 1]'hL = 1) →
      (∀ h0 : 0 < zs.length, ∀ hL : zs.length - 1 < zs.length,
        zs[0]'h0 = -1 ∧ zs[zs.length - 1]'hL = 1) →
      (∀ (k : ℕ) (hk : k + 1 < ys.length),
        ys[k]'(Nat.lt_of_succ_lt hk) < ys[k + 1]'hk) →
      (∀ (k : ℕ) (hk : k + 1 < zs.length),
        zs[k]'(Nat.lt_of_succ_lt hk) < zs[k + 1]'hk) →
      (∀ (k : ℕ) (hkY : k + 1 < ys.length) (hkZ : k + 1 < zs.length) (α : ℝ),
        α ∈ Set.Icc (0 : ℝ) 1 →
        ψ ((1 - α) * (ys[k]'(Nat.lt_of_succ_lt hkY)) + α * (ys[k + 1]'hkY)) =
          (1 - α) * (zs[k]'(Nat.lt_of_succ_lt hkZ)) + α * (zs[k + 1]'hkZ)) →
      ∃ (Ψ_y Ψ_y_inv : ℝ × ℝ → ℝ × ℝ),
        IsOrientPreservingSq2PLHomeo Ψ_y Ψ_y_inv ∧
        (∀ p ∈ closedSquare2 1, (Ψ_y p).1 = p.1 ∧ (Ψ_y_inv p).1 = p.1) ∧
        (∀ y ∈ Set.Icc (-1 : ℝ) 1,
          Ψ_y (-1 / 2, y) = (-1 / 2, ψ y) ∧ Ψ_y (1 / 2, y) = (1 / 2, y)) :=
by
  classical
  intro ys zs ψ hys2 hzs_len hys_end hzs_end hys_inc hzs_inc hAffψ

  have hDivNonneg : ∀ {u v : ℝ}, 0 < v → (0 ≤ u / v ↔ 0 ≤ u) := by
    intro u v hv
    constructor
    · intro h
      have h' := mul_nonneg h (le_of_lt hv)
      rwa [div_mul_cancel₀ u (ne_of_gt hv)] at h'
    · exact fun h => div_nonneg h (le_of_lt hv)

  have hDivPos : ∀ {u v : ℝ}, 0 < v → (0 < u / v ↔ 0 < u) :=
    fun hv => div_pos_iff_of_pos_right hv

  have hGetD : ∀ (ws : List ℝ) (k : ℕ) (hk : k < ws.length), ws.getD k 0 = ws[k]'hk := by
    intro ws k hk
    simp [List.getD, hk]

  have hMono : ∀ (N : ℕ) (f : ℕ → ℝ),
      (∀ m < N, f m ≤ f (m + 1)) →
      ∀ i j, i ≤ j → j ≤ N → f i ≤ f j := by
    intro N f hStep i j hij hjN
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      rw [hi0]
    | succ m ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact le_trans (ih (by omega) (by omega)) (hStep m (by omega))

  have hCover : ∀ (N : ℕ) (f : ℕ → ℝ),
      1 ≤ N →
      (∀ m < N, f m ≤ f (m + 1)) →
      ∀ y : ℝ, f 0 ≤ y → y ≤ f N → ∃ m < N, f m ≤ y ∧ y ≤ f (m + 1) := by
    intro N f hN1 hStep y hy0 hyN
    suffices hAux : ∀ n, 1 ≤ n → n ≤ N → y ≤ f n → ∃ m < n, f m ≤ y ∧ y ≤ f (m + 1) from
      hAux N hN1 le_rfl hyN
    intro n hn1 hnN hyn
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        exact ⟨0, Nat.zero_lt_one, hy0, hyn⟩
      · by_cases hle : y ≤ f k
        · obtain ⟨m, hm, hm0, hm1⟩ := ih (by omega) (by omega) hle
          exact ⟨m, by omega, hm0, hm1⟩
        · exact ⟨k, by omega, by linarith, hyn⟩

  let IsValidKnots : ℕ → List ℝ → Prop := fun r ws =>
    ws.length = r + 1 ∧
    1 ≤ r ∧
    (∀ h0 : 0 < ws.length, ws[0]'h0 = -1) ∧
    (∀ hL : r < ws.length, ws[r]'hL = 1) ∧
    (∀ (k : ℕ) (hk : k + 1 < ws.length), ws[k]'(Nat.lt_of_succ_lt hk) < ws[k + 1]'hk)

  have hKnotSeg : ∀ {r : ℕ} {ws : List ℝ}, IsValidKnots r ws →
      ∀ y ∈ Set.Icc (-1 : ℝ) 1,
        ∃ (k : ℕ) (hk : k + 1 < ws.length) (α : ℝ),
          α ∈ Set.Icc (0 : ℝ) 1 ∧
          y = (1 - α) * (ws[k]'(Nat.lt_of_succ_lt hk)) + α * (ws[k + 1]'hk) := by
    intro r ws hws y hy
    obtain ⟨hlen, hr1, h0, hr, hinc⟩ := hws
    let f : ℕ → ℝ := fun j => ws.getD j 0
    have hf0 : f 0 = -1 := by
      dsimp only [f]
      rw [hGetD ws 0 (by omega), h0 (by omega)]
    have hfr : f r = 1 := by
      dsimp only [f]
      rw [hGetD ws r (by omega), hr (by omega)]
    have hStep : ∀ m < r, f m ≤ f (m + 1) := by
      intro m hm
      dsimp only [f]
      rw [hGetD ws m (by omega), hGetD ws (m + 1) (by omega)]
      exact le_of_lt (hinc m (by omega))
    obtain ⟨k, hk_lt, hk_lo, hk_hi⟩ :=
      hCover r f hr1 hStep y (by linarith [hy.1]) (by linarith [hy.2])
    have hk1 : k + 1 < ws.length := by omega
    dsimp only [f] at hk_lo hk_hi
    rw [hGetD ws k (Nat.lt_of_succ_lt hk1)] at hk_lo
    rw [hGetD ws (k + 1) hk1] at hk_hi
    set u₀ : ℝ := ws[k]'(Nat.lt_of_succ_lt hk1)
    set u₁ : ℝ := ws[k + 1]'hk1
    have hdiff : 0 < u₁ - u₀ := by linarith [hinc k hk1]
    let α : ℝ := (y - u₀) / (u₁ - u₀)
    have hα0 : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hdiff)
    have hα1 : α ≤ 1 := (div_le_one hdiff).mpr (by linarith)
    refine ⟨k, hk1, α, ⟨hα0, hα1⟩, ?_⟩
    dsimp only [α]
    field_simp [ne_of_gt hdiff]
    ring

  have hTriBary : ∀ (v₀ v₁ v₂ : ℝ × ℝ),
      0 < det2D (v₁ - v₀) (v₂ - v₀) →
      let D := det2D (v₁ - v₀) (v₂ - v₀)
      let lam1 : ℝ × ℝ → ℝ := fun p => det2D (p - v₀) (v₂ - v₀) / D
      let lam2 : ℝ × ℝ → ℝ := fun p => det2D (v₁ - v₀) (p - v₀) / D
      let lam0 : ℝ × ℝ → ℝ := fun p => 1 - lam1 p - lam2 p
      (∀ p : ℝ × ℝ, p ∈ triHull2D (v₀, v₁, v₂) ↔ 0 ≤ lam0 p ∧ 0 ≤ lam1 p ∧ 0 ≤ lam2 p) ∧
      (∀ p : ℝ × ℝ, p ∈ interior (triHull2D (v₀, v₁, v₂)) ↔
        0 < lam0 p ∧ 0 < lam1 p ∧ 0 < lam2 p) := by
    rintro ⟨x₀, y₀⟩ ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hD
    dsimp only
    set D : ℝ := det2D ((x₁, y₁) - (x₀, y₀)) ((x₂, y₂) - (x₀, y₀))
    have hD_ne : D ≠ 0 := ne_of_gt hD
    let lam1 : ℝ × ℝ → ℝ := fun p => det2D (p - (x₀, y₀)) ((x₂, y₂) - (x₀, y₀)) / D
    let lam2 : ℝ × ℝ → ℝ := fun p => det2D ((x₁, y₁) - (x₀, y₀)) (p - (x₀, y₀)) / D
    let lam0 : ℝ × ℝ → ℝ := fun p => 1 - lam1 p - lam2 p
    have hRecon : ∀ p : ℝ × ℝ,
        lam0 p • (x₀, y₀) + lam1 p • (x₁, y₁) + lam2 p • (x₂, y₂) = p := by
      rintro ⟨px, py⟩
      ext <;>
      · dsimp only [lam0, lam1, lam2, Prod.smul_fst, Prod.smul_snd,
          Prod.fst_add, Prod.snd_add, smul_eq_mul]
        field_simp [hD_ne]
        dsimp [D, det2D]
        ring
    have hAff1 : ∀ (a b : ℝ) (p q : ℝ × ℝ), a + b = 1 →
        lam1 (a • p + b • q) = a * lam1 p + b * lam1 q := by
      rintro a b ⟨px, py⟩ ⟨qx, qy⟩ hab
      have ha : a = 1 - b := by linarith
      rw [ha]
      dsimp only [lam1]
      field_simp [hD_ne]
      dsimp [det2D]
      ring
    have hAff2 : ∀ (a b : ℝ) (p q : ℝ × ℝ), a + b = 1 →
        lam2 (a • p + b • q) = a * lam2 p + b * lam2 q := by
      rintro a b ⟨px, py⟩ ⟨qx, qy⟩ hab
      have ha : a = 1 - b := by linarith
      rw [ha]
      dsimp only [lam2]
      field_simp [hD_ne]
      dsimp [det2D]
      ring
    have hAff0 : ∀ (a b : ℝ) (p q : ℝ × ℝ), a + b = 1 →
        lam0 (a • p + b • q) = a * lam0 p + b * lam0 q := by
      intro a b p q hab
      dsimp only [lam0]
      rw [hAff1 a b p q hab, hAff2 a b p q hab]
      have ha : a = 1 - b := by linarith
      rw [ha]
      ring
    have hv0 : lam0 (x₀, y₀) = 1 ∧ lam1 (x₀, y₀) = 0 ∧ lam2 (x₀, y₀) = 0 := by
      have h1 : lam1 (x₀, y₀) = 0 := by dsimp [lam1, det2D]; ring
      have h2 : lam2 (x₀, y₀) = 0 := by dsimp [lam2, det2D]; ring
      exact ⟨by dsimp only [lam0]; rw [h1, h2]; norm_num, h1, h2⟩
    have hv1 : lam0 (x₁, y₁) = 0 ∧ lam1 (x₁, y₁) = 1 ∧ lam2 (x₁, y₁) = 0 := by
      have h1 : lam1 (x₁, y₁) = 1 := by dsimp only [lam1]; exact div_self hD_ne
      have h2 : lam2 (x₁, y₁) = 0 := by dsimp [lam2, det2D]; ring
      exact ⟨by dsimp only [lam0]; rw [h1, h2]; norm_num, h1, h2⟩
    have hv2 : lam0 (x₂, y₂) = 0 ∧ lam1 (x₂, y₂) = 0 ∧ lam2 (x₂, y₂) = 1 := by
      have h1 : lam1 (x₂, y₂) = 0 := by dsimp [lam1, det2D]; ring
      have h2 : lam2 (x₂, y₂) = 1 := by dsimp only [lam2]; exact div_self hD_ne
      exact ⟨by dsimp only [lam0]; rw [h1, h2]; norm_num, h1, h2⟩
    let c_T : ℝ × ℝ := (1 / 3 : ℝ) • (x₀, y₀) + (1 / 3 : ℝ) • (x₁, y₁) + (1 / 3 : ℝ) • (x₂, y₂)
    have hcT : lam0 c_T = 1 / 3 ∧ lam1 c_T = 1 / 3 ∧ lam2 c_T = 1 / 3 := by
      refine ⟨?_, ?_, ?_⟩ <;>
        (dsimp only [c_T, lam0, lam1, lam2]; field_simp [hD_ne]; dsimp [D, det2D]; ring)
    have hHullEq : triHull2D ((x₀, y₀), (x₁, y₁), (x₂, y₂)) =
        {p : ℝ × ℝ | 0 ≤ lam0 p ∧ 0 ≤ lam1 p ∧ 0 ≤ lam2 p} := by
      apply Set.Subset.antisymm
      · refine convexHull_min ?_ ?_
        · rintro p (rfl | rfl | rfl)
          · exact ⟨by linarith [hv0.1], by linarith [hv0.2.1], by linarith [hv0.2.2]⟩
          · exact ⟨by linarith [hv1.1], by linarith [hv1.2.1], by linarith [hv1.2.2]⟩
          · exact ⟨by linarith [hv2.1], by linarith [hv2.2.1], by linarith [hv2.2.2]⟩
        · intro p hp q hq a b ha hb hab
          refine ⟨?_, ?_, ?_⟩
          · change 0 ≤ lam0 (a • p + b • q)
            rw [hAff0 a b p q hab]
            exact add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1)
          · change 0 ≤ lam1 (a • p + b • q)
            rw [hAff1 a b p q hab]
            exact add_nonneg (mul_nonneg ha hp.2.1) (mul_nonneg hb hq.2.1)
          · change 0 ≤ lam2 (a • p + b • q)
            rw [hAff2 a b p q hab]
            exact add_nonneg (mul_nonneg ha hp.2.2) (mul_nonneg hb hq.2.2)
      · rintro p ⟨hp0, hp1, hp2⟩
        have h_in0 : (x₀, y₀) ∈ triHull2D ((x₀, y₀), (x₁, y₁), (x₂, y₂)) :=
          subset_convexHull ℝ _ (by simp)
        have h_in1 : (x₁, y₁) ∈ triHull2D ((x₀, y₀), (x₁, y₁), (x₂, y₂)) :=
          subset_convexHull ℝ _ (by simp)
        have h_in2 : (x₂, y₂) ∈ triHull2D ((x₀, y₀), (x₁, y₁), (x₂, y₂)) :=
          subset_convexHull ℝ _ (by simp)
        have hConv : Convex ℝ (triHull2D ((x₀, y₀), (x₁, y₁), (x₂, y₂))) :=
          convex_convexHull ℝ _
        by_cases hs : lam1 p + lam2 p = 0
        · have hl1 : lam1 p = 0 := by linarith
          have hl2 : lam2 p = 0 := by linarith
          have hl0 : lam0 p = 1 := by dsimp only [lam0]; linarith
          have hp_eq := (hRecon p).symm
          rw [hl0, hl1, hl2, one_smul, zero_smul, zero_smul, add_zero, add_zero] at hp_eq
          rw [hp_eq]
          exact h_in0
        · have hs_pos : 0 < lam1 p + lam2 p := by
            rcases lt_or_eq_of_le (add_nonneg hp1 hp2) with hlt | heq
            · exact hlt
            · exact absurd heq.symm hs
          set s : ℝ := lam1 p + lam2 p
          let q : ℝ × ℝ := (lam1 p / s) • (x₁, y₁) + (lam2 p / s) • (x₂, y₂)
          have hq_mem : q ∈ triHull2D ((x₀, y₀), (x₁, y₁), (x₂, y₂)) :=
            hConv h_in1 h_in2 (div_nonneg hp1 (le_of_lt hs_pos)) (div_nonneg hp2 (le_of_lt hs_pos))
              (by field_simp [ne_of_gt hs_pos]; rfl)
          have hp_comb : lam0 p • (x₀, y₀) + s • q = p := by
            calc lam0 p • (x₀, y₀) + s • q
                = lam0 p • (x₀, y₀) + lam1 p • (x₁, y₁) + lam2 p • (x₂, y₂) := by
                  ext <;> dsimp [q] <;> field_simp [ne_of_gt hs_pos] <;> ring
              _ = p := hRecon p
          rw [← hp_comb]
          exact hConv h_in0 hq_mem hp0 (le_of_lt hs_pos) (by dsimp only [lam0, s]; ring)
    have hCont1 : Continuous lam1 := by
      dsimp only [lam1, det2D, Prod.fst_sub, Prod.snd_sub]
      exact (((continuous_fst.sub continuous_const).mul continuous_const).sub
        ((continuous_snd.sub continuous_const).mul continuous_const)).div_const D
    have hCont2 : Continuous lam2 := by
      dsimp only [lam2, det2D, Prod.fst_sub, Prod.snd_sub]
      exact ((continuous_const.mul (continuous_snd.sub continuous_const)).sub
        (continuous_const.mul (continuous_fst.sub continuous_const))).div_const D
    have hCont0 : Continuous lam0 :=
      (continuous_const.sub hCont1).sub hCont2
    have hIntEq : interior (triHull2D ((x₀, y₀), (x₁, y₁), (x₂, y₂))) =
        {p : ℝ × ℝ | 0 < lam0 p ∧ 0 < lam1 p ∧ 0 < lam2 p} := by
      apply Set.Subset.antisymm
      · intro p hp
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
        have hden : 0 < 2 * (‖p - c_T‖ + 1) := by linarith [norm_nonneg (p - c_T)]
        let δ : ℝ := ε / (2 * (‖p - c_T‖ + 1))
        have hδ : 0 < δ := div_pos hε hden
        let q : ℝ × ℝ := (1 + δ) • p + (-δ) • c_T
        have hqp : q - p = δ • (p - c_T) := by
          ext <;> dsimp [q] <;> ring
        have hdist : dist q p < ε := by
          rw [dist_eq_norm, hqp, norm_smul, Real.norm_of_nonneg (le_of_lt hδ)]
          have h1 : δ * ‖p - c_T‖ ≤ δ * (‖p - c_T‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hδ)
          have h2 : δ * (‖p - c_T‖ + 1) = ε / 2 := by
            dsimp only [δ]
            field_simp [ne_of_gt (by linarith [norm_nonneg (p - c_T)] : (0 : ℝ) < ‖p - c_T‖ + 1)]
          linarith
        have hq_hull : q ∈ triHull2D ((x₀, y₀), (x₁, y₁), (x₂, y₂)) :=
          interior_subset (hBall (Metric.mem_ball.mpr hdist))
        rw [hHullEq] at hq_hull
        rcases hq_hull with ⟨hq0, hq1, hq2⟩
        have hab : (1 + δ) + (-δ) = 1 := by ring
        rw [hAff0 (1 + δ) (-δ) p c_T hab, hcT.1] at hq0
        rw [hAff1 (1 + δ) (-δ) p c_T hab, hcT.2.1] at hq1
        rw [hAff2 (1 + δ) (-δ) p c_T hab, hcT.2.2] at hq2
        have h1δ : 0 < 1 + δ := by linarith
        exact ⟨(mul_pos_iff_of_pos_left h1δ).mp (by linarith),
               (mul_pos_iff_of_pos_left h1δ).mp (by linarith),
               (mul_pos_iff_of_pos_left h1δ).mp (by linarith)⟩
      · refine interior_maximal ?_ ?_
        · intro p hp
          rw [hHullEq]
          exact ⟨le_of_lt hp.1, le_of_lt hp.2.1, le_of_lt hp.2.2⟩
        · exact (isOpen_lt continuous_const hCont0).inter
            ((isOpen_lt continuous_const hCont1).inter (isOpen_lt continuous_const hCont2))
    exact ⟨fun p => by rw [hHullEq]; rfl, fun p => by rw [hIntEq]; rfl⟩

  let sliceY : ℝ → ℝ → List ℝ → List ℝ → ℕ → ℝ → ℝ :=
    fun a b L R j x =>
      ((b - x) / (b - a)) * L.getD (j / 2) 0 +
      ((x - a) / (b - a)) * R.getD ((j + 1) / 2) 0

  have hSliceProps : ∀ {a b : ℝ} {r : ℕ} {L R : List ℝ},
      a < b → IsValidKnots r L → IsValidKnots r R →
      (∀ x : ℝ, sliceY a b L R 0 x = -1) ∧
      (∀ x : ℝ, sliceY a b L R (2 * r) x = 1) ∧
      (∀ (m : ℕ), m < 2 * r → ∀ (x : ℝ),
        let k := m / 2
        if m % 2 = 0 then
          sliceY a b L R (m + 1) x - sliceY a b L R m x =
            ((x - a) / (b - a)) * (R.getD (k + 1) 0 - R.getD k 0)
        else
          sliceY a b L R (m + 1) x - sliceY a b L R m x =
            ((b - x) / (b - a)) * (L.getD (k + 1) 0 - L.getD k 0)) ∧
      (∀ x ∈ Set.Icc a b, ∀ m < 2 * r, sliceY a b L R m x ≤ sliceY a b L R (m + 1) x) := by
    intro a b r L R hab hL hR
    have hba : b - a ≠ 0 := ne_of_gt (by linarith)
    have hba_pos : 0 < b - a := by linarith
    have h0 : ∀ x : ℝ, sliceY a b L R 0 x = -1 := by
      intro x
      dsimp only [sliceY]
      rw [hGetD L 0 (by have := hL.1; omega), hGetD R 0 (by have := hR.1; omega),
          hL.2.2.1 (by have := hL.1; omega), hR.2.2.1 (by have := hR.1; omega)]
      field_simp [hba]
      ring
    have h2r : ∀ x : ℝ, sliceY a b L R (2 * r) x = 1 := by
      intro x
      dsimp only [sliceY]
      rw [show (2 * r) / 2 = r by omega, show (2 * r + 1) / 2 = r by omega,
          hGetD L r (by have := hL.1; omega), hGetD R r (by have := hR.1; omega),
          hL.2.2.2.1 (by have := hL.1; omega), hR.2.2.2.1 (by have := hR.1; omega)]
      field_simp [hba]
      ring
    have hDiff : ∀ (m : ℕ), m < 2 * r → ∀ (x : ℝ),
        let k := m / 2
        if m % 2 = 0 then
          sliceY a b L R (m + 1) x - sliceY a b L R m x =
            ((x - a) / (b - a)) * (R.getD (k + 1) 0 - R.getD k 0)
        else
          sliceY a b L R (m + 1) x - sliceY a b L R m x =
            ((b - x) / (b - a)) * (L.getD (k + 1) 0 - L.getD k 0) := by
      intro m _ x
      dsimp only
      set k : ℕ := m / 2
      split_ifs with hev
      · have hj1 : (m + 1) / 2 = k := by omega
        have hj2 : (m + 1 + 1) / 2 = k + 1 := by omega
        dsimp only [sliceY]
        rw [show m / 2 = k from rfl, hj1, hj2]
        ring
      · have hj1 : (m + 1) / 2 = k + 1 := by omega
        have hj2 : (m + 1 + 1) / 2 = k + 1 := by omega
        dsimp only [sliceY]
        rw [show m / 2 = k from rfl, hj1, hj2]
        ring
    have hStep : ∀ x ∈ Set.Icc a b, ∀ m < 2 * r,
        sliceY a b L R m x ≤ sliceY a b L R (m + 1) x := by
      intro x hx m hm
      have hd := hDiff m hm x
      dsimp only at hd
      set k : ℕ := m / 2
      have hkL : k + 1 < L.length := by have := hL.1; omega
      have hkR : k + 1 < R.length := by have := hR.1; omega
      split_ifs at hd with hev
      · rw [hGetD R (k + 1) hkR, hGetD R k (Nat.lt_of_succ_lt hkR)] at hd
        have h1 : 0 ≤ (x - a) / (b - a) := div_nonneg (by linarith [hx.1]) (le_of_lt hba_pos)
        have h2 : 0 ≤ R[k + 1]'hkR - R[k]'(Nat.lt_of_succ_lt hkR) :=
          le_of_lt (by linarith [hR.2.2.2.2 k hkR])
        linarith [mul_nonneg h1 h2]
      · rw [hGetD L (k + 1) hkL, hGetD L k (Nat.lt_of_succ_lt hkL)] at hd
        have h1 : 0 ≤ (b - x) / (b - a) := div_nonneg (by linarith [hx.2]) (le_of_lt hba_pos)
        have h2 : 0 ≤ L[k + 1]'hkL - L[k]'(Nat.lt_of_succ_lt hkL) :=
          le_of_lt (by linarith [hL.2.2.2.2 k hkL])
        linarith [mul_nonneg h1 h2]
    exact ⟨h0, h2r, hDiff, hStep⟩

  have hSlabTris : ∀ (a b : ℝ) (r : ℕ) (L R : List ℝ),
      a < b → IsValidKnots r L → IsValidKnots r R →
      ∃ tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        tris.length = 2 * r ∧
        (∀ T ∈ tris, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) ∧
        (∀ T ∈ tris, interior (triHull2D T) ⊆ {p : ℝ × ℝ | a < p.1 ∧ p.1 < b}) ∧
        (∀ i j : Fin tris.length, i ≠ j →
          Disjoint (interior (triHull2D tris[i])) (interior (triHull2D tris[j]))) ∧
        {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ b ∧ |p.2| ≤ 1} =
          {p : ℝ × ℝ | ∃ T ∈ tris, p ∈ triHull2D T} ∧
        (∀ m : Fin tris.length,
          triHull2D tris[m] ⊆
            {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ b ∧
              sliceY a b L R m.val p.1 ≤ p.2 ∧ p.2 ≤ sliceY a b L R (m.val + 1) p.1}) := by
    intro a b r L R hab hL hR
    obtain ⟨hS0, hS2r, _, hSStep⟩ := hSliceProps hab hL hR
    have hba : 0 < b - a := by linarith
    have hba_ne : b - a ≠ 0 := ne_of_gt hba
    let triOf : Fin (2 * r) → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun m =>
      let k := m.val / 2
      have hkL : k + 1 < L.length := by have := m.isLt; have := hL.1; omega
      have hkR : k + 1 < R.length := by have := m.isLt; have := hR.1; omega
      if m.val % 2 = 0 then
        ((a, L[k]'(Nat.lt_of_succ_lt hkL)), (b, R[k]'(Nat.lt_of_succ_lt hkR)), (b, R[k + 1]'hkR))
      else
        ((a, L[k]'(Nat.lt_of_succ_lt hkL)), (b, R[k + 1]'hkR), (a, L[k + 1]'hkL))
    have hTriChar : ∀ m : Fin (2 * r),
        0 < det2D ((triOf m).2.1 - (triOf m).1) ((triOf m).2.2 - (triOf m).1) ∧
        (∀ p : ℝ × ℝ, p ∈ triHull2D (triOf m) ↔
          a ≤ p.1 ∧ p.1 ≤ b ∧
            sliceY a b L R m.val p.1 ≤ p.2 ∧ p.2 ≤ sliceY a b L R (m.val + 1) p.1) ∧
        (∀ p : ℝ × ℝ, p ∈ interior (triHull2D (triOf m)) ↔
          a < p.1 ∧ p.1 < b ∧
            sliceY a b L R m.val p.1 < p.2 ∧ p.2 < sliceY a b L R (m.val + 1) p.1) := by
      intro m
      set k : ℕ := m.val / 2
      have hkL : k + 1 < L.length := by have := m.isLt; have := hL.1; omega
      have hkR : k + 1 < R.length := by have := m.isLt; have := hR.1; omega
      dsimp only [triOf]
      split_ifs with hev
      · set l₀ : ℝ := L[k]'(Nat.lt_of_succ_lt hkL)
        set r₀ : ℝ := R[k]'(Nat.lt_of_succ_lt hkR)
        set r₁ : ℝ := R[k + 1]'hkR
        have hr_pos : 0 < r₁ - r₀ := by linarith [hR.2.2.2.2 k hkR]
        have hr_ne : r₁ - r₀ ≠ 0 := ne_of_gt hr_pos
        have hD_eq : det2D ((b, r₀) - (a, l₀)) ((b, r₁) - (a, l₀)) = (b - a) * (r₁ - r₀) := by
          dsimp [det2D]; ring
        have hD : 0 < det2D ((b, r₀) - (a, l₀)) ((b, r₁) - (a, l₀)) := by
          rw [hD_eq]; exact mul_pos hba hr_pos
        obtain ⟨hHullB, hIntB⟩ := hTriBary (a, l₀) (b, r₀) (b, r₁) hD
        have hj1 : (m.val + 1) / 2 = k := by omega
        have hj2 : (m.val + 1 + 1) / 2 = k + 1 := by omega
        have hs0_eq : ∀ x : ℝ, sliceY a b L R m.val x =
            ((b - x) / (b - a)) * l₀ + ((x - a) / (b - a)) * r₀ := by
          intro x; dsimp only [sliceY]
          rw [show m.val / 2 = k from rfl, hj1,
              hGetD L k (Nat.lt_of_succ_lt hkL), hGetD R k (Nat.lt_of_succ_lt hkR)]
        have hs1_eq : ∀ x : ℝ, sliceY a b L R (m.val + 1) x =
            ((b - x) / (b - a)) * l₀ + ((x - a) / (b - a)) * r₁ := by
          intro x; dsimp only [sliceY]
          rw [hj1, hj2, hGetD L k (Nat.lt_of_succ_lt hkL), hGetD R (k + 1) hkR]
        have hlam1_eq : ∀ p : ℝ × ℝ,
            det2D (p - (a, l₀)) ((b, r₁) - (a, l₀)) /
              det2D ((b, r₀) - (a, l₀)) ((b, r₁) - (a, l₀)) =
              (sliceY a b L R (m.val + 1) p.1 - p.2) / (r₁ - r₀) := by
          rintro ⟨px, py⟩
          rw [hD_eq, hs1_eq px]
          dsimp [det2D]
          field_simp [hba_ne, hr_ne]
          ring
        have hlam2_eq : ∀ p : ℝ × ℝ,
            det2D ((b, r₀) - (a, l₀)) (p - (a, l₀)) /
              det2D ((b, r₀) - (a, l₀)) ((b, r₁) - (a, l₀)) =
              (p.2 - sliceY a b L R m.val p.1) / (r₁ - r₀) := by
          rintro ⟨px, py⟩
          rw [hD_eq, hs0_eq px]
          dsimp [det2D]
          field_simp [hba_ne, hr_ne]
          ring
        have hlam0_eq : ∀ p : ℝ × ℝ,
            1 - (sliceY a b L R (m.val + 1) p.1 - p.2) / (r₁ - r₀) -
                (p.2 - sliceY a b L R m.val p.1) / (r₁ - r₀) =
              (b - p.1) / (b - a) := by
          rintro ⟨px, py⟩
          rw [hs0_eq px, hs1_eq px]
          dsimp only
          field_simp [hba_ne, hr_ne]
          ring
        refine ⟨hD, ?_, ?_⟩
        · intro p
          rw [hHullB p]
          dsimp only
          rw [hlam1_eq p, hlam2_eq p, hlam0_eq p,
              hDivNonneg hba, hDivNonneg hr_pos, hDivNonneg hr_pos]
          constructor
          · rintro ⟨hxb, hys1, hs0y⟩
            have hgap : 0 ≤ sliceY a b L R (m.val + 1) p.1 - sliceY a b L R m.val p.1 := by linarith
            rw [hs0_eq p.1, hs1_eq p.1,
                show ((b - p.1) / (b - a)) * l₀ + ((p.1 - a) / (b - a)) * r₁ -
                     (((b - p.1) / (b - a)) * l₀ + ((p.1 - a) / (b - a)) * r₀) =
                     ((p.1 - a) / (b - a)) * (r₁ - r₀) by ring] at hgap
            have hxa_div : 0 ≤ (p.1 - a) / (b - a) :=
              nonneg_of_mul_nonneg_left hgap hr_pos
            rw [hDivNonneg hba] at hxa_div
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
          · rintro ⟨_, hxb, hs0y, hys1⟩
            exact ⟨by linarith, by linarith, by linarith⟩
        · intro p
          rw [hIntB p]
          dsimp only
          rw [hlam1_eq p, hlam2_eq p, hlam0_eq p,
              hDivPos hba, hDivPos hr_pos, hDivPos hr_pos]
          constructor
          · rintro ⟨hxb, hys1, hs0y⟩
            have hgap : 0 < sliceY a b L R (m.val + 1) p.1 - sliceY a b L R m.val p.1 := by linarith
            rw [hs0_eq p.1, hs1_eq p.1,
                show ((b - p.1) / (b - a)) * l₀ + ((p.1 - a) / (b - a)) * r₁ -
                     (((b - p.1) / (b - a)) * l₀ + ((p.1 - a) / (b - a)) * r₀) =
                     ((p.1 - a) / (b - a)) * (r₁ - r₀) by ring] at hgap
            have hxa_div : 0 < (p.1 - a) / (b - a) :=
              (mul_pos_iff_of_pos_right hr_pos).mp hgap
            rw [hDivPos hba] at hxa_div
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
          · rintro ⟨_, hxb, hs0y, hys1⟩
            exact ⟨by linarith, by linarith, by linarith⟩
      · set l₀ : ℝ := L[k]'(Nat.lt_of_succ_lt hkL)
        set l₁ : ℝ := L[k + 1]'hkL
        set r₁ : ℝ := R[k + 1]'hkR
        have hl_pos : 0 < l₁ - l₀ := by linarith [hL.2.2.2.2 k hkL]
        have hl_ne : l₁ - l₀ ≠ 0 := ne_of_gt hl_pos
        have hD_eq : det2D ((b, r₁) - (a, l₀)) ((a, l₁) - (a, l₀)) = (b - a) * (l₁ - l₀) := by
          dsimp [det2D]; ring
        have hD : 0 < det2D ((b, r₁) - (a, l₀)) ((a, l₁) - (a, l₀)) := by
          rw [hD_eq]; exact mul_pos hba hl_pos
        obtain ⟨hHullB, hIntB⟩ := hTriBary (a, l₀) (b, r₁) (a, l₁) hD
        have hj1 : (m.val + 1) / 2 = k + 1 := by omega
        have hj2 : (m.val + 1 + 1) / 2 = k + 1 := by omega
        have hs0_eq : ∀ x : ℝ, sliceY a b L R m.val x =
            ((b - x) / (b - a)) * l₀ + ((x - a) / (b - a)) * r₁ := by
          intro x; dsimp only [sliceY]
          rw [show m.val / 2 = k from rfl, hj1,
              hGetD L k (Nat.lt_of_succ_lt hkL), hGetD R (k + 1) hkR]
        have hs1_eq : ∀ x : ℝ, sliceY a b L R (m.val + 1) x =
            ((b - x) / (b - a)) * l₁ + ((x - a) / (b - a)) * r₁ := by
          intro x; dsimp only [sliceY]
          rw [hj1, hj2, hGetD L (k + 1) hkL, hGetD R (k + 1) hkR]
        have hlam1_eq : ∀ p : ℝ × ℝ,
            det2D (p - (a, l₀)) ((a, l₁) - (a, l₀)) /
              det2D ((b, r₁) - (a, l₀)) ((a, l₁) - (a, l₀)) =
              (p.1 - a) / (b - a) := by
          rintro ⟨px, py⟩
          rw [hD_eq]
          dsimp [det2D]
          field_simp [hba_ne, hl_ne]
          ring
        have hlam2_eq : ∀ p : ℝ × ℝ,
            det2D ((b, r₁) - (a, l₀)) (p - (a, l₀)) /
              det2D ((b, r₁) - (a, l₀)) ((a, l₁) - (a, l₀)) =
              (p.2 - sliceY a b L R m.val p.1) / (l₁ - l₀) := by
          rintro ⟨px, py⟩
          rw [hD_eq, hs0_eq px]
          dsimp [det2D]
          field_simp [hba_ne, hl_ne]
          ring
        have hlam0_eq : ∀ p : ℝ × ℝ,
            1 - (p.1 - a) / (b - a) - (p.2 - sliceY a b L R m.val p.1) / (l₁ - l₀) =
              (sliceY a b L R (m.val + 1) p.1 - p.2) / (l₁ - l₀) := by
          rintro ⟨px, py⟩
          rw [hs0_eq px, hs1_eq px]
          dsimp only
          field_simp [hba_ne, hl_ne]
          ring
        refine ⟨hD, ?_, ?_⟩
        · intro p
          rw [hHullB p]
          dsimp only
          rw [hlam1_eq p, hlam2_eq p, hlam0_eq p,
              hDivNonneg hl_pos, hDivNonneg hba, hDivNonneg hl_pos]
          constructor
          · rintro ⟨hys1, hxa, hs0y⟩
            have hgap : 0 ≤ sliceY a b L R (m.val + 1) p.1 - sliceY a b L R m.val p.1 := by linarith
            rw [hs0_eq p.1, hs1_eq p.1,
                show ((b - p.1) / (b - a)) * l₁ + ((p.1 - a) / (b - a)) * r₁ -
                     (((b - p.1) / (b - a)) * l₀ + ((p.1 - a) / (b - a)) * r₁) =
                     ((b - p.1) / (b - a)) * (l₁ - l₀) by ring] at hgap
            have hxb_div : 0 ≤ (b - p.1) / (b - a) :=
              nonneg_of_mul_nonneg_left hgap hl_pos
            rw [hDivNonneg hba] at hxb_div
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
          · rintro ⟨hxa, _, hs0y, hys1⟩
            exact ⟨by linarith, by linarith, by linarith⟩
        · intro p
          rw [hIntB p]
          dsimp only
          rw [hlam1_eq p, hlam2_eq p, hlam0_eq p,
              hDivPos hl_pos, hDivPos hba, hDivPos hl_pos]
          constructor
          · rintro ⟨hys1, hxa, hs0y⟩
            have hgap : 0 < sliceY a b L R (m.val + 1) p.1 - sliceY a b L R m.val p.1 := by linarith
            rw [hs0_eq p.1, hs1_eq p.1,
                show ((b - p.1) / (b - a)) * l₁ + ((p.1 - a) / (b - a)) * r₁ -
                     (((b - p.1) / (b - a)) * l₀ + ((p.1 - a) / (b - a)) * r₁) =
                     ((b - p.1) / (b - a)) * (l₁ - l₀) by ring] at hgap
            have hxb_div : 0 < (b - p.1) / (b - a) :=
              (mul_pos_iff_of_pos_right hl_pos).mp hgap
            rw [hDivPos hba] at hxb_div
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
          · rintro ⟨hxa, _, hs0y, hys1⟩
            exact ⟨by linarith, by linarith, by linarith⟩

    let tris := List.ofFn triOf
    have hLen : tris.length = 2 * r := List.length_ofFn
    refine ⟨tris, hLen, ?_, ?_, ?_, ?_, ?_⟩
    · intro T hT
      rcases List.mem_ofFn.mp hT with ⟨m, rfl⟩
      exact (hTriChar m).1
    · intro T hT p hp
      rcases List.mem_ofFn.mp hT with ⟨m, rfl⟩
      have hp' := ((hTriChar m).2.2 p).mp hp
      exact ⟨hp'.1, hp'.2.1⟩
    · intro i j hij
      rw [Set.disjoint_left]
      intro p hpi hpj
      let i' : Fin (2 * r) := ⟨i.val, by omega⟩
      let j' : Fin (2 * r) := ⟨j.val, by omega⟩
      have hti : tris[i] = triOf i' := by simp [tris, i']
      have htj : tris[j] = triOf j' := by simp [tris, j']
      rw [hti] at hpi
      rw [htj] at hpj
      have hi_c := ((hTriChar i').2.2 p).mp hpi
      have hj_c := ((hTriChar j').2.2 p).mp hpj
      have hx_ab : p.1 ∈ Set.Icc a b := ⟨le_of_lt hi_c.1, le_of_lt hi_c.2.1⟩
      have hij_val : i.val ≠ j.val := Fin.val_ne_of_ne hij
      rcases lt_or_gt_of_ne hij_val with hlt | hgt
      · have hle_s : sliceY a b L R (i'.val + 1) p.1 ≤ sliceY a b L R j'.val p.1 :=
          hMono (2 * r) (fun q => sliceY a b L R q p.1) (hSStep p.1 hx_ab)
            (i'.val + 1) j'.val (by dsimp [i', j']; omega) (by dsimp [j']; omega)
        linarith [hi_c.2.2.2, hj_c.2.2.1]
      · have hle_s : sliceY a b L R (j'.val + 1) p.1 ≤ sliceY a b L R i'.val p.1 :=
          hMono (2 * r) (fun q => sliceY a b L R q p.1) (hSStep p.1 hx_ab)
            (j'.val + 1) i'.val (by dsimp [i', j']; omega) (by dsimp [i']; omega)
        linarith [hj_c.2.2.2, hi_c.2.2.1]
    · ext p
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hxa, hxb, hy_abs⟩
        rcases abs_le.mp hy_abs with ⟨hylo, hyhi⟩
        have hr1 : 1 ≤ 2 * r := by have := hL.2.1; omega
        obtain ⟨m, hm, hm0, hm1⟩ :=
          hCover (2 * r) (fun q => sliceY a b L R q p.1) hr1 (hSStep p.1 ⟨hxa, hxb⟩) p.2
            (by rw [hS0 p.1]; exact hylo) (by rw [hS2r p.1]; exact hyhi)
        let mFin : Fin (2 * r) := ⟨m, hm⟩
        have hm_mem : triOf mFin ∈ tris := List.mem_ofFn.mpr ⟨mFin, rfl⟩
        exact ⟨triOf mFin, hm_mem, ((hTriChar mFin).2.1 p).mpr ⟨hxa, hxb, hm0, hm1⟩⟩
      · rintro ⟨T, hT, hp⟩
        rcases List.mem_ofFn.mp hT with ⟨m, rfl⟩
        obtain ⟨hxa, hxb, hs0, hs1⟩ := ((hTriChar m).2.1 p).mp hp
        have hlo : -1 ≤ sliceY a b L R m.val p.1 := by
          rw [← hS0 p.1]
          exact hMono (2 * r) (fun q => sliceY a b L R q p.1) (hSStep p.1 ⟨hxa, hxb⟩)
            0 m.val (Nat.zero_le _) (by omega)
        have hhi : sliceY a b L R (m.val + 1) p.1 ≤ 1 := by
          rw [← hS2r p.1]
          exact hMono (2 * r) (fun q => sliceY a b L R q p.1) (hSStep p.1 ⟨hxa, hxb⟩)
            (m.val + 1) (2 * r) (by omega) le_rfl
        exact ⟨hxa, hxb, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · intro m p hp
      let m' : Fin (2 * r) := ⟨m.val, by omega⟩
      have htm : tris[m] = triOf m' := by simp [tris, m']
      rw [htm] at hp
      exact ((hTriChar m').2.1 p).mp hp

  let slopeMu : List ℝ → List ℝ → List ℝ → List ℝ → ℕ → ℝ :=
    fun A₁ B₁ A₂ B₂ m =>
      let k := m / 2
      if m % 2 = 0 then
        (B₂.getD (k + 1) 0 - B₂.getD k 0) / (B₁.getD (k + 1) 0 - B₁.getD k 0)
      else
        (A₂.getD (k + 1) 0 - A₂.getD k 0) / (A₁.getD (k + 1) 0 - A₁.getD k 0)

  let trapY : ℝ → ℝ → ℕ → List ℝ → List ℝ → List ℝ → List ℝ → (ℝ × ℝ) → ℝ :=
    fun a b r A₁ B₁ A₂ B₂ p =>
      -1 + ∑ m ∈ Finset.range (2 * r),
        slopeMu A₁ B₁ A₂ B₂ m *
          max (0 : ℝ) (min (sliceY a b A₁ B₁ (m + 1) p.1 - sliceY a b A₁ B₁ m p.1)
                           (p.2 - sliceY a b A₁ B₁ m p.1))

  have hMkAffEval : ∀ (c_x c_y c_0 : ℝ) (p : ℝ × ℝ),
      pcr_mkAff2D 1 0 c_x c_y 0 c_0 p = (p.1, c_x * p.1 + c_y * p.2 + c_0) := by
    intro c_x c_y c_0 p
    ext
    · dsimp [pcr_mkAff2D, pcr_mkLin2D]
      ring
    · dsimp [pcr_mkAff2D, pcr_mkLin2D]

  have hTrapCore : ∀ (a b : ℝ) (r : ℕ) (A₁ B₁ A₂ B₂ : List ℝ),
      a < b →
      IsValidKnots r A₁ → IsValidKnots r B₁ →
      IsValidKnots r A₂ → IsValidKnots r B₂ →
      let Φ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, trapY a b r A₁ B₁ A₂ B₂ p)
      let Φ_inv : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, trapY a b r A₂ B₂ A₁ B₁ q)
      let slab : Set (ℝ × ℝ) := {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ b ∧ |p.2| ≤ 1}
      Continuous Φ ∧
      Set.MapsTo Φ slab slab ∧
      (∀ p ∈ slab, Φ_inv (Φ p) = p) ∧
      (∀ m : ℕ, m < 2 * r →
        ∃ A_aff : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
          Set.EqOn Φ A_aff {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ b ∧
            sliceY a b A₁ B₁ m p.1 ≤ p.2 ∧ p.2 ≤ sliceY a b A₁ B₁ (m + 1) p.1}) ∧
      (∀ x ∈ Set.Icc a b, Φ (x, -1) = (x, -1) ∧ Φ (x, 1) = (x, 1)) ∧
      (∀ (k : ℕ) (hk1 : k + 1 < A₁.length) (hk2 : k + 1 < A₂.length) (α : ℝ),
        α ∈ Set.Icc (0 : ℝ) 1 →
        Φ (a, (1 - α) * (A₁[k]'(Nat.lt_of_succ_lt hk1)) + α * (A₁[k + 1]'hk1)) =
          (a, (1 - α) * (A₂[k]'(Nat.lt_of_succ_lt hk2)) + α * (A₂[k + 1]'hk2))) ∧
      (∀ (k : ℕ) (hk1 : k + 1 < B₁.length) (hk2 : k + 1 < B₂.length) (α : ℝ),
        α ∈ Set.Icc (0 : ℝ) 1 →
        Φ (b, (1 - α) * (B₁[k]'(Nat.lt_of_succ_lt hk1)) + α * (B₁[k + 1]'hk1)) =
          (b, (1 - α) * (B₂[k]'(Nat.lt_of_succ_lt hk2)) + α * (B₂[k + 1]'hk2))) := by
    intro a b r A₁ B₁ A₂ B₂ hab hA₁ hB₁ hA₂ hB₂
    dsimp only
    obtain ⟨hS1_0, hS1_2r, hS1_Diff, hS1_Step⟩ := hSliceProps hab hA₁ hB₁
    obtain ⟨hS2_0, hS2_2r, hS2_Diff, hS2_Step⟩ := hSliceProps hab hA₂ hB₂
    have hba : 0 < b - a := by linarith
    have hba_ne : b - a ≠ 0 := ne_of_gt hba
    have hContSlice : ∀ j : ℕ, Continuous (fun p : ℝ × ℝ => sliceY a b A₁ B₁ j p.1) := by
      intro j
      dsimp only [sliceY]
      exact (((continuous_const.sub continuous_fst).div_const (b - a)).mul continuous_const).add
        (((continuous_fst.sub continuous_const).div_const (b - a)).mul continuous_const)
    have hContΦ : Continuous (fun p : ℝ × ℝ => (p.1, trapY a b r A₁ B₁ A₂ B₂ p)) := by
      refine continuous_fst.prodMk ?_
      dsimp only [trapY]
      refine continuous_const.add (continuous_finsetSum _ fun m _ => ?_)
      exact continuous_const.mul (continuous_const.max
        (((hContSlice (m + 1)).sub (hContSlice m)).min
          (continuous_snd.sub (hContSlice m))))
    have hMuStep : ∀ m < 2 * r,
        0 < slopeMu A₁ B₁ A₂ B₂ m ∧
        slopeMu A₂ B₂ A₁ B₁ m * slopeMu A₁ B₁ A₂ B₂ m = 1 ∧
        ∀ x : ℝ,
          slopeMu A₁ B₁ A₂ B₂ m * (sliceY a b A₁ B₁ (m + 1) x - sliceY a b A₁ B₁ m x) =
            sliceY a b A₂ B₂ (m + 1) x - sliceY a b A₂ B₂ m x := by
      intro m hm
      set k : ℕ := m / 2
      have hkA1 : k + 1 < A₁.length := by have := hA₁.1; omega
      have hkB1 : k + 1 < B₁.length := by have := hB₁.1; omega
      have hkA2 : k + 1 < A₂.length := by have := hA₂.1; omega
      have hkB2 : k + 1 < B₂.length := by have := hB₂.1; omega
      have hd1 := hS1_Diff m hm
      have hd2 := hS2_Diff m hm
      dsimp only [slopeMu]
      split_ifs with hev
      · let b1_0 : ℝ := B₁.getD k 0
        let b1_1 : ℝ := B₁.getD (k + 1) 0
        let b2_0 : ℝ := B₂.getD k 0
        let b2_1 : ℝ := B₂.getD (k + 1) 0
        have hB1_pos : 0 < b1_1 - b1_0 := by
          dsimp only [b1_0, b1_1]
          rw [hGetD B₁ (k + 1) hkB1, hGetD B₁ k (Nat.lt_of_succ_lt hkB1)]
          linarith [hB₁.2.2.2.2 k hkB1]
        have hB2_pos : 0 < b2_1 - b2_0 := by
          dsimp only [b2_0, b2_1]
          rw [hGetD B₂ (k + 1) hkB2, hGetD B₂ k (Nat.lt_of_succ_lt hkB2)]
          linarith [hB₂.2.2.2.2 k hkB2]
        refine ⟨div_pos hB2_pos hB1_pos, ?_, ?_⟩
        · change ((b1_1 - b1_0) / (b2_1 - b2_0)) * ((b2_1 - b2_0) / (b1_1 - b1_0)) = 1
          field_simp [ne_of_gt hB1_pos, ne_of_gt hB2_pos]
        · intro x
          have h1x := hd1 x; dsimp only at h1x; rw [if_pos hev] at h1x
          have h2x := hd2 x; dsimp only at h2x; rw [if_pos hev] at h2x
          rw [h1x, h2x]
          change ((b2_1 - b2_0) / (b1_1 - b1_0)) * (((x - a) / (b - a)) * (b1_1 - b1_0)) =
            ((x - a) / (b - a)) * (b2_1 - b2_0)
          field_simp [ne_of_gt hB1_pos]
      · let a1_0 : ℝ := A₁.getD k 0
        let a1_1 : ℝ := A₁.getD (k + 1) 0
        let a2_0 : ℝ := A₂.getD k 0
        let a2_1 : ℝ := A₂.getD (k + 1) 0
        have hA1_pos : 0 < a1_1 - a1_0 := by
          dsimp only [a1_0, a1_1]
          rw [hGetD A₁ (k + 1) hkA1, hGetD A₁ k (Nat.lt_of_succ_lt hkA1)]
          linarith [hA₁.2.2.2.2 k hkA1]
        have hA2_pos : 0 < a2_1 - a2_0 := by
          dsimp only [a2_0, a2_1]
          rw [hGetD A₂ (k + 1) hkA2, hGetD A₂ k (Nat.lt_of_succ_lt hkA2)]
          linarith [hA₂.2.2.2.2 k hkA2]
        refine ⟨div_pos hA2_pos hA1_pos, ?_, ?_⟩
        · change ((a1_1 - a1_0) / (a2_1 - a2_0)) * ((a2_1 - a2_0) / (a1_1 - a1_0)) = 1
          field_simp [ne_of_gt hA1_pos, ne_of_gt hA2_pos]
        · intro x
          have h1x := hd1 x; dsimp only at h1x; rw [if_neg hev] at h1x
          have h2x := hd2 x; dsimp only at h2x; rw [if_neg hev] at h2x
          rw [h1x, h2x]
          change ((a2_1 - a2_0) / (a1_1 - a1_0)) * (((b - x) / (b - a)) * (a1_1 - a1_0)) =
            ((b - x) / (b - a)) * (a2_1 - a2_0)
          field_simp [ne_of_gt hA1_pos]
    have hStripEval : ∀ (C₁ D₁ C₂ D₂ : List ℝ),
        IsValidKnots r C₁ → IsValidKnots r D₁ →
        IsValidKnots r C₂ → IsValidKnots r D₂ →
        (∀ m < 2 * r, 0 < slopeMu C₁ D₁ C₂ D₂ m ∧
          ∀ x : ℝ, slopeMu C₁ D₁ C₂ D₂ m * (sliceY a b C₁ D₁ (m + 1) x - sliceY a b C₁ D₁ m x) =
            sliceY a b C₂ D₂ (m + 1) x - sliceY a b C₂ D₂ m x) →
        ∀ (m₀ : ℕ) (hm₀ : m₀ < 2 * r) (p : ℝ × ℝ),
          a ≤ p.1 → p.1 ≤ b →
          sliceY a b C₁ D₁ m₀ p.1 ≤ p.2 → p.2 ≤ sliceY a b C₁ D₁ (m₀ + 1) p.1 →
          trapY a b r C₁ D₁ C₂ D₂ p =
            sliceY a b C₂ D₂ m₀ p.1 + slopeMu C₁ D₁ C₂ D₂ m₀ * (p.2 - sliceY a b C₁ D₁ m₀ p.1) ∧
          sliceY a b C₂ D₂ m₀ p.1 ≤ trapY a b r C₁ D₁ C₂ D₂ p ∧
          trapY a b r C₁ D₁ C₂ D₂ p ≤ sliceY a b C₂ D₂ (m₀ + 1) p.1 := by
      intro C₁ D₁ C₂ D₂ hC₁ hD₁ hC₂ hD₂ hMuCD m₀ hm₀ p hxa hxb hylo hyhi
      obtain ⟨_, _, _, hSC1_Step⟩ := hSliceProps hab hC₁ hD₁
      obtain ⟨hSC2_0, _, _, _⟩ := hSliceProps hab hC₂ hD₂
      have hx_ab : p.1 ∈ Set.Icc a b := ⟨hxa, hxb⟩
      let term : ℕ → ℝ := fun m =>
        slopeMu C₁ D₁ C₂ D₂ m *
          max (0 : ℝ) (min (sliceY a b C₁ D₁ (m + 1) p.1 - sliceY a b C₁ D₁ m p.1)
                           (p.2 - sliceY a b C₁ D₁ m p.1))
      let rem : ℕ := 2 * r - (m₀ + 1)
      have hSplit : 2 * r = (m₀ + 1) + rem := by omega
      have hSumEq : ∑ m ∈ Finset.range (2 * r), term m =
          ((∑ m ∈ Finset.range m₀, term m) + term m₀) +
            ∑ d ∈ Finset.range rem, term (m₀ + 1 + d) := by
        rw [hSplit, Finset.sum_range_add, Finset.sum_range_succ]
      have hPre : ∑ m ∈ Finset.range m₀, term m = sliceY a b C₂ D₂ m₀ p.1 + 1 := by
        have hCong : ∀ m ∈ Finset.range m₀,
            term m = sliceY a b C₂ D₂ (m + 1) p.1 - sliceY a b C₂ D₂ m p.1 := by
          intro m hm_mem
          have hm_lt : m < m₀ := Finset.mem_range.mp hm_mem
          have hs_m_m1 : sliceY a b C₁ D₁ m p.1 ≤ sliceY a b C₁ D₁ (m + 1) p.1 :=
            hSC1_Step p.1 hx_ab m (by omega)
          have hs_m1_m0 : sliceY a b C₁ D₁ (m + 1) p.1 ≤ sliceY a b C₁ D₁ m₀ p.1 :=
            hMono (2 * r) (fun q => sliceY a b C₁ D₁ q p.1) (hSC1_Step p.1 hx_ab)
              (m + 1) m₀ (by omega) (by omega)
          dsimp only [term]
          rw [min_eq_left (by linarith), max_eq_right (by linarith)]
          exact (hMuCD m (by omega)).2 p.1
        rw [Finset.sum_congr rfl hCong,
            Finset.sum_range_sub (fun j => sliceY a b C₂ D₂ j p.1) m₀,
            hSC2_0 p.1]
        ring
      have hMid : term m₀ = slopeMu C₁ D₁ C₂ D₂ m₀ * (p.2 - sliceY a b C₁ D₁ m₀ p.1) := by
        dsimp only [term]
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      have hTail : ∑ d ∈ Finset.range rem, term (m₀ + 1 + d) = 0 := by
        refine Finset.sum_eq_zero fun d hd_mem => ?_
        have hd_lt : d < rem := Finset.mem_range.mp hd_mem
        have hm_lt : m₀ + 1 + d < 2 * r := by omega
        have hs_m01_m : sliceY a b C₁ D₁ (m₀ + 1) p.1 ≤ sliceY a b C₁ D₁ (m₀ + 1 + d) p.1 :=
          hMono (2 * r) (fun q => sliceY a b C₁ D₁ q p.1) (hSC1_Step p.1 hx_ab)
            (m₀ + 1) (m₀ + 1 + d) (by omega) (by omega)
        have hs_step : sliceY a b C₁ D₁ (m₀ + 1 + d) p.1 ≤ sliceY a b C₁ D₁ (m₀ + 1 + d + 1) p.1 :=
          hSC1_Step p.1 hx_ab (m₀ + 1 + d) hm_lt
        dsimp only [term]
        rw [min_eq_right (by linarith), max_eq_left (by linarith), mul_zero]
      have hVal : trapY a b r C₁ D₁ C₂ D₂ p =
          sliceY a b C₂ D₂ m₀ p.1 + slopeMu C₁ D₁ C₂ D₂ m₀ * (p.2 - sliceY a b C₁ D₁ m₀ p.1) := by
        change -1 + ∑ m ∈ Finset.range (2 * r), term m = _
        rw [hSumEq, hPre, hMid, hTail]
        ring
      have hMu_pos : 0 < slopeMu C₁ D₁ C₂ D₂ m₀ := (hMuCD m₀ hm₀).1
      have hLo2 : sliceY a b C₂ D₂ m₀ p.1 ≤ trapY a b r C₁ D₁ C₂ D₂ p := by
        rw [hVal]
        linarith [mul_nonneg (le_of_lt hMu_pos) (by linarith : 0 ≤ p.2 - sliceY a b C₁ D₁ m₀ p.1)]
      have hHi2 : trapY a b r C₁ D₁ C₂ D₂ p ≤ sliceY a b C₂ D₂ (m₀ + 1) p.1 := by
        rw [hVal]
        have hmul_le : slopeMu C₁ D₁ C₂ D₂ m₀ * (p.2 - sliceY a b C₁ D₁ m₀ p.1) ≤
            slopeMu C₁ D₁ C₂ D₂ m₀ * (sliceY a b C₁ D₁ (m₀ + 1) p.1 - sliceY a b C₁ D₁ m₀ p.1) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hMu_pos)
        rw [(hMuCD m₀ hm₀).2 p.1] at hmul_le
        linarith
      exact ⟨hVal, hLo2, hHi2⟩

    have hFwdEval := hStripEval A₁ B₁ A₂ B₂ hA₁ hB₁ hA₂ hB₂
      (fun m hm => ⟨(hMuStep m hm).1, (hMuStep m hm).2.2⟩)
    have hInvStep : ∀ m < 2 * r,
        0 < slopeMu A₂ B₂ A₁ B₁ m ∧
        ∀ x : ℝ, slopeMu A₂ B₂ A₁ B₁ m * (sliceY a b A₂ B₂ (m + 1) x - sliceY a b A₂ B₂ m x) =
          sliceY a b A₁ B₁ (m + 1) x - sliceY a b A₁ B₁ m x := by
      intro m hm
      obtain ⟨hPos, hProd, hEq⟩ := hMuStep m hm
      have hPosInv : 0 < slopeMu A₂ B₂ A₁ B₁ m := by
        by_contra hnp
        have hle : slopeMu A₂ B₂ A₁ B₁ m ≤ 0 := le_of_not_gt hnp
        have hmul_nonpos : slopeMu A₂ B₂ A₁ B₁ m * slopeMu A₁ B₁ A₂ B₂ m ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hPos)
        linarith
      refine ⟨hPosInv, fun x => ?_⟩
      calc slopeMu A₂ B₂ A₁ B₁ m * (sliceY a b A₂ B₂ (m + 1) x - sliceY a b A₂ B₂ m x)
          = slopeMu A₂ B₂ A₁ B₁ m *
              (slopeMu A₁ B₁ A₂ B₂ m * (sliceY a b A₁ B₁ (m + 1) x - sliceY a b A₁ B₁ m x)) := by
              rw [← hEq x]
        _ = (slopeMu A₂ B₂ A₁ B₁ m * slopeMu A₁ B₁ A₂ B₂ m) *
              (sliceY a b A₁ B₁ (m + 1) x - sliceY a b A₁ B₁ m x) := by ring
        _ = sliceY a b A₁ B₁ (m + 1) x - sliceY a b A₁ B₁ m x := by rw [hProd, one_mul]
    have hBwdEval := hStripEval A₂ B₂ A₁ B₁ hA₂ hB₂ hA₁ hB₁ hInvStep

    have hMapsAndInv : ∀ p : ℝ × ℝ,
        a ≤ p.1 ∧ p.1 ≤ b ∧ |p.2| ≤ 1 →
        (a ≤ p.1 ∧ p.1 ≤ b ∧ |trapY a b r A₁ B₁ A₂ B₂ p| ≤ 1) ∧
        (p.1, trapY a b r A₂ B₂ A₁ B₁ (p.1, trapY a b r A₁ B₁ A₂ B₂ p)) = p := by
      rintro ⟨x, y⟩ ⟨hxa, hxb, hy_abs⟩
      rcases abs_le.mp hy_abs with ⟨hylo, hyhi⟩
      have hr1 : 1 ≤ 2 * r := by have := hA₁.2.1; omega
      obtain ⟨m₀, hm₀, hm0_lo, hm0_hi⟩ :=
        hCover (2 * r) (fun q => sliceY a b A₁ B₁ q x) hr1 (hS1_Step x ⟨hxa, hxb⟩) y
          (by rw [hS1_0 x]; exact hylo) (by rw [hS1_2r x]; exact hyhi)
      obtain ⟨hVal, hz_lo, hz_hi⟩ := hFwdEval m₀ hm₀ (x, y) hxa hxb hm0_lo hm0_hi
      set z : ℝ := trapY a b r A₁ B₁ A₂ B₂ (x, y)
      have hz_ge : -1 ≤ z := by
        have h0_le : -1 ≤ sliceY a b A₂ B₂ m₀ x := by
          rw [← hS2_0 x]
          exact hMono (2 * r) (fun q => sliceY a b A₂ B₂ q x) (hS2_Step x ⟨hxa, hxb⟩)
            0 m₀ (Nat.zero_le _) (by omega)
        linarith
      have hz_le : z ≤ 1 := by
        have h_le1 : sliceY a b A₂ B₂ (m₀ + 1) x ≤ 1 := by
          rw [← hS2_2r x]
          exact hMono (2 * r) (fun q => sliceY a b A₂ B₂ q x) (hS2_Step x ⟨hxa, hxb⟩)
            (m₀ + 1) (2 * r) (by omega) le_rfl
        linarith
      obtain ⟨hInvVal, _, _⟩ := hBwdEval m₀ hm₀ (x, z) hxa hxb hz_lo hz_hi
      dsimp only at hVal hInvVal
      refine ⟨⟨hxa, hxb, abs_le.mpr ⟨hz_ge, hz_le⟩⟩, ?_⟩
      ext
      · rfl
      · dsimp only
        rw [hInvVal, hVal]
        have hProd := (hMuStep m₀ hm₀).2.1
        calc sliceY a b A₁ B₁ m₀ x +
            slopeMu A₂ B₂ A₁ B₁ m₀ *
              (sliceY a b A₂ B₂ m₀ x + slopeMu A₁ B₁ A₂ B₂ m₀ * (y - sliceY a b A₁ B₁ m₀ x) -
                sliceY a b A₂ B₂ m₀ x)
            = sliceY a b A₁ B₁ m₀ x +
              (slopeMu A₂ B₂ A₁ B₁ m₀ * slopeMu A₁ B₁ A₂ B₂ m₀) * (y - sliceY a b A₁ B₁ m₀ x) := by
              ring
          _ = sliceY a b A₁ B₁ m₀ x + 1 * (y - sliceY a b A₁ B₁ m₀ x) := by rw [hProd]
          _ = y := by ring

    refine ⟨hContΦ, fun p hp => (hMapsAndInv p hp).1, fun p hp => (hMapsAndInv p hp).2,
      ?_, ?_, ?_, ?_⟩
    · intro m₀ hm₀
      let l₁ := A₁.getD (m₀ / 2) 0
      let r₁ := B₁.getD ((m₀ + 1) / 2) 0
      let l₂ := A₂.getD (m₀ / 2) 0
      let r₂ := B₂.getD ((m₀ + 1) / 2) 0
      let μ := slopeMu A₁ B₁ A₂ B₂ m₀
      let c_x := ((r₂ - l₂) - μ * (r₁ - l₁)) / (b - a)
      let c_y := μ
      let c_0 := ((b * l₂ - a * r₂) - μ * (b * l₁ - a * r₁)) / (b - a)
      refine ⟨pcr_mkAff2D 1 0 c_x c_y 0 c_0, ?_⟩
      rintro ⟨x, y⟩ ⟨hxa, hxb, hylo, hyhi⟩
      dsimp only at hxa hxb hylo hyhi
      obtain ⟨hVal, _, _⟩ := hFwdEval m₀ hm₀ (x, y) hxa hxb hylo hyhi
      rw [hMkAffEval]
      ext
      · rfl
      · dsimp only
        rw [hVal]
        dsimp only [sliceY, c_x, c_y, c_0, l₁, r₁, l₂, r₂, μ]
        field_simp [hba_ne]
        ring
    · intro x hx
      have hr_pos : 0 < 2 * r := by have := hA₁.2.1; omega
      have h0_step : sliceY a b A₁ B₁ 0 x ≤ sliceY a b A₁ B₁ 1 x := hS1_Step x hx 0 hr_pos
      obtain ⟨hBotVal, _, _⟩ :=
        hFwdEval 0 hr_pos (x, -1) hx.1 hx.2 (by rw [hS1_0 x]) (by linarith [hS1_0 x])
      have hm_last : 2 * r - 1 < 2 * r := by omega
      have hlast_eq : 2 * r - 1 + 1 = 2 * r := by omega
      have hlast_step : sliceY a b A₁ B₁ (2 * r - 1) x ≤ sliceY a b A₁ B₁ (2 * r - 1 + 1) x :=
        hS1_Step x hx (2 * r - 1) hm_last
      obtain ⟨hTopVal, _, _⟩ :=
        hFwdEval (2 * r - 1) hm_last (x, 1) hx.1 hx.2
          (by rw [hlast_eq, hS1_2r x] at hlast_step; exact hlast_step)
          (by rw [hlast_eq, hS1_2r x])
      constructor
      · ext
        · rfl
        · dsimp only
          rw [hBotVal, hS1_0 x, hS2_0 x]
          ring
      · ext
        · rfl
        · dsimp only
          rw [hTopVal]
          have hStepLast := (hMuStep (2 * r - 1) hm_last).2.2 x
          rw [show (1 : ℝ) - sliceY a b A₁ B₁ (2 * r - 1) x =
                sliceY a b A₁ B₁ (2 * r - 1 + 1) x - sliceY a b A₁ B₁ (2 * r - 1) x by
                rw [hlast_eq, hS1_2r x],
              hStepLast, hlast_eq, hS2_2r x]
          ring
    · intro k hk1 hk2 α hα
      have hk_lt : k < r := by have := hA₁.1; omega
      have hm₀ : 2 * k + 1 < 2 * r := by omega
      have hsa_0 : ∀ (C D : List ℝ) (hC : k + 1 < C.length),
          sliceY a b C D (2 * k + 1) a = C[k]'(Nat.lt_of_succ_lt hC) := by
        intro C D hC
        dsimp only [sliceY]
        rw [show (2 * k + 1) / 2 = k by omega, hGetD C k (Nat.lt_of_succ_lt hC),
            sub_self, zero_div, zero_mul, add_zero, div_self hba_ne, one_mul]
      have hsa_1 : ∀ (C D : List ℝ) (hC : k + 1 < C.length),
          sliceY a b C D (2 * k + 1 + 1) a = C[k + 1]'hC := by
        intro C D hC
        dsimp only [sliceY]
        rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, hGetD C (k + 1) hC,
            sub_self, zero_div, zero_mul, add_zero, div_self hba_ne, one_mul]
      let u₀ : ℝ := A₁[k]'(Nat.lt_of_succ_lt hk1)
      let u₁ : ℝ := A₁[k + 1]'hk1
      let v₀ : ℝ := A₂[k]'(Nat.lt_of_succ_lt hk2)
      let v₁ : ℝ := A₂[k + 1]'hk2
      have hu_lt : u₀ < u₁ := hA₁.2.2.2.2 k hk1
      have hylo : u₀ ≤ (1 - α) * u₀ + α * u₁ := by nlinarith [hα.1, hα.2]
      have hyhi : (1 - α) * u₀ + α * u₁ ≤ u₁ := by nlinarith [hα.1, hα.2]
      obtain ⟨hVal, _, _⟩ :=
        hFwdEval (2 * k + 1) hm₀ (a, (1 - α) * u₀ + α * u₁) le_rfl (le_of_lt hab)
          (by rw [hsa_0 A₁ B₁ hk1]; exact hylo)
          (by rw [hsa_1 A₁ B₁ hk1]; exact hyhi)
      ext
      · rfl
      · dsimp only
        rw [hVal, hsa_0 A₁ B₁ hk1, hsa_0 A₂ B₂ hk2]
        dsimp only [slopeMu]
        rw [if_neg (by omega : ¬ ((2 * k + 1) % 2 = 0)),
            show (2 * k + 1) / 2 = k by omega,
            hGetD A₁ (k + 1) hk1, hGetD A₁ k (Nat.lt_of_succ_lt hk1),
            hGetD A₂ (k + 1) hk2, hGetD A₂ k (Nat.lt_of_succ_lt hk2)]
        change v₀ + ((v₁ - v₀) / (u₁ - u₀)) * ((1 - α) * u₀ + α * u₁ - u₀) =
          (1 - α) * v₀ + α * v₁
        have hu_ne : u₁ - u₀ ≠ 0 := ne_of_gt (by linarith)
        field_simp [hu_ne]
        ring
    · intro k hk1 hk2 α hα
      have hk_lt : k < r := by have := hB₁.1; omega
      have hm₀ : 2 * k < 2 * r := by omega
      have hsb_0 : ∀ (C D : List ℝ) (hD : k + 1 < D.length),
          sliceY a b C D (2 * k) b = D[k]'(Nat.lt_of_succ_lt hD) := by
        intro C D hD
        dsimp only [sliceY]
        rw [show (2 * k + 1) / 2 = k by omega, hGetD D k (Nat.lt_of_succ_lt hD),
            sub_self, zero_div, zero_mul, zero_add, div_self hba_ne, one_mul]
      have hsb_1 : ∀ (C D : List ℝ) (hD : k + 1 < D.length),
          sliceY a b C D (2 * k + 1) b = D[k + 1]'hD := by
        intro C D hD
        dsimp only [sliceY]
        rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, hGetD D (k + 1) hD,
            sub_self, zero_div, zero_mul, zero_add, div_self hba_ne, one_mul]
      let u₀ : ℝ := B₁[k]'(Nat.lt_of_succ_lt hk1)
      let u₁ : ℝ := B₁[k + 1]'hk1
      let v₀ : ℝ := B₂[k]'(Nat.lt_of_succ_lt hk2)
      let v₁ : ℝ := B₂[k + 1]'hk2
      have hu_lt : u₀ < u₁ := hB₁.2.2.2.2 k hk1
      have hylo : u₀ ≤ (1 - α) * u₀ + α * u₁ := by nlinarith [hα.1, hα.2]
      have hyhi : (1 - α) * u₀ + α * u₁ ≤ u₁ := by nlinarith [hα.1, hα.2]
      obtain ⟨hVal, _, _⟩ :=
        hFwdEval (2 * k) hm₀ (b, (1 - α) * u₀ + α * u₁) (le_of_lt hab) le_rfl
          (by rw [hsb_0 A₁ B₁ hk1]; exact hylo)
          (by rw [hsb_1 A₁ B₁ hk1]; exact hyhi)
      ext
      · rfl
      · dsimp only
        rw [hVal, hsb_0 A₁ B₁ hk1, hsb_0 A₂ B₂ hk2]
        dsimp only [slopeMu]
        rw [if_pos (by omega : (2 * k) % 2 = 0),
            show (2 * k) / 2 = k by omega,
            hGetD B₁ (k + 1) hk1, hGetD B₁ k (Nat.lt_of_succ_lt hk1),
            hGetD B₂ (k + 1) hk2, hGetD B₂ k (Nat.lt_of_succ_lt hk2)]
        change v₀ + ((v₁ - v₀) / (u₁ - u₀)) * ((1 - α) * u₀ + α * u₁ - u₀) =
          (1 - α) * v₀ + α * v₁
        have hu_ne : u₁ - u₀ ≠ 0 := ne_of_gt (by linarith)
        field_simp [hu_ne]
        ring

  have hAppendTris : ∀ {a m c : ℝ}
      {tris₁ tris₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))},
      a < m → m < c →
      (∀ T ∈ tris₁, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) →
      (∀ T ∈ tris₁, interior (triHull2D T) ⊆ {p : ℝ × ℝ | a < p.1 ∧ p.1 < m}) →
      (∀ i j : Fin tris₁.length, i ≠ j →
        Disjoint (interior (triHull2D tris₁[i])) (interior (triHull2D tris₁[j]))) →
      {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ m ∧ |p.2| ≤ 1} =
        {p : ℝ × ℝ | ∃ T ∈ tris₁, p ∈ triHull2D T} →
      (∀ T ∈ tris₂, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) →
      (∀ T ∈ tris₂, interior (triHull2D T) ⊆ {p : ℝ × ℝ | m < p.1 ∧ p.1 < c}) →
      (∀ i j : Fin tris₂.length, i ≠ j →
        Disjoint (interior (triHull2D tris₂[i])) (interior (triHull2D tris₂[j]))) →
      {p : ℝ × ℝ | m ≤ p.1 ∧ p.1 ≤ c ∧ |p.2| ≤ 1} =
        {p : ℝ × ℝ | ∃ T ∈ tris₂, p ∈ triHull2D T} →
      (∀ T ∈ tris₁ ++ tris₂, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) ∧
      (∀ T ∈ tris₁ ++ tris₂, interior (triHull2D T) ⊆ {p : ℝ × ℝ | a < p.1 ∧ p.1 < c}) ∧
      (∀ i j : Fin (tris₁ ++ tris₂).length, i ≠ j →
        Disjoint (interior (triHull2D (tris₁ ++ tris₂)[i]))
                 (interior (triHull2D (tris₁ ++ tris₂)[j]))) ∧
      {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ c ∧ |p.2| ≤ 1} =
        {p : ℝ × ℝ | ∃ T ∈ tris₁ ++ tris₂, p ∈ triHull2D T} := by
    intro a m c tris₁ tris₂ ham hmc hDet₁ hInt₁ hDisj₁ hCov₁ hDet₂ hInt₂ hDisj₂ hCov₂
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro T hT
      rcases List.mem_append.mp hT with h1 | h2
      · exact hDet₁ T h1
      · exact hDet₂ T h2
    · intro T hT p hp
      rcases List.mem_append.mp hT with h1 | h2
      · have h := hInt₁ T h1 hp; exact ⟨h.1, by linarith [h.2]⟩
      · have h := hInt₂ T h2 hp; exact ⟨by linarith [h.1], h.2⟩
    · intro i j hij
      have hi_len : i.val < tris₁.length + tris₂.length := by
        simpa only [List.length_append] using i.isLt
      have hj_len : j.val < tris₁.length + tris₂.length := by
        simpa only [List.length_append] using j.isLt
      by_cases hi : i.val < tris₁.length
      · by_cases hj : j.val < tris₁.length
        · let i₁ : Fin tris₁.length := ⟨i.val, hi⟩
          let j₁ : Fin tris₁.length := ⟨j.val, hj⟩
          have heq_i : (tris₁ ++ tris₂)[i] = tris₁[i₁] :=
            List.getElem_append_left hi
          have heq_j : (tris₁ ++ tris₂)[j] = tris₁[j₁] :=
            List.getElem_append_left hj
          rw [heq_i, heq_j]
          refine hDisj₁ i₁ j₁ ?_
          intro h
          have hv : i₁.val = j₁.val := congrArg Fin.val h
          exact hij (Fin.ext hv)
        · rw [Set.disjoint_left]
          intro p hpi hpj
          have heq_i : (tris₁ ++ tris₂)[i] = tris₁[i.val]'hi :=
            List.getElem_append_left hi
          have heq_j : (tris₁ ++ tris₂)[j] = tris₂[j.val - tris₁.length]'(by omega) :=
            List.getElem_append_right (Nat.le_of_not_lt hj)
          rw [heq_i] at hpi
          rw [heq_j] at hpj
          have h1 := hInt₁ _ (List.getElem_mem _) hpi
          have h2 := hInt₂ _ (List.getElem_mem _) hpj
          linarith [h1.2, h2.1]
      · by_cases hj : j.val < tris₁.length
        · rw [Set.disjoint_left]
          intro p hpi hpj
          have heq_i : (tris₁ ++ tris₂)[i] = tris₂[i.val - tris₁.length]'(by omega) :=
            List.getElem_append_right (Nat.le_of_not_lt hi)
          have heq_j : (tris₁ ++ tris₂)[j] = tris₁[j.val]'hj :=
            List.getElem_append_left hj
          rw [heq_i] at hpi
          rw [heq_j] at hpj
          have h1 := hInt₂ _ (List.getElem_mem _) hpi
          have h2 := hInt₁ _ (List.getElem_mem _) hpj
          linarith [h1.1, h2.2]
        · let i₂ : Fin tris₂.length := ⟨i.val - tris₁.length, by omega⟩
          let j₂ : Fin tris₂.length := ⟨j.val - tris₁.length, by omega⟩
          have heq_i : (tris₁ ++ tris₂)[i] = tris₂[i₂] :=
            List.getElem_append_right (Nat.le_of_not_lt hi)
          have heq_j : (tris₁ ++ tris₂)[j] = tris₂[j₂] :=
            List.getElem_append_right (Nat.le_of_not_lt hj)
          rw [heq_i, heq_j]
          refine hDisj₂ i₂ j₂ ?_
          intro h
          have hv : i.val - tris₁.length = j.val - tris₁.length := congrArg Fin.val h
          exact hij (Fin.ext (by omega))
    · ext p
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hxa, hxc, hy⟩
        rcases le_total p.1 m with hxm | hmx
        · have hp1 : p ∈ {q : ℝ × ℝ | a ≤ q.1 ∧ q.1 ≤ m ∧ |q.2| ≤ 1} := ⟨hxa, hxm, hy⟩
          rw [hCov₁] at hp1
          rcases hp1 with ⟨T, hT, hpT⟩
          exact ⟨T, List.mem_append_left _ hT, hpT⟩
        · have hp2 : p ∈ {q : ℝ × ℝ | m ≤ q.1 ∧ q.1 ≤ c ∧ |q.2| ≤ 1} := ⟨hmx, hxc, hy⟩
          rw [hCov₂] at hp2
          rcases hp2 with ⟨T, hT, hpT⟩
          exact ⟨T, List.mem_append_right _ hT, hpT⟩
      · rintro ⟨T, hT, hpT⟩
        rcases List.mem_append.mp hT with h1 | h2
        · have hp1 : p ∈ {q : ℝ × ℝ | ∃ U ∈ tris₁, q ∈ triHull2D U} := ⟨T, h1, hpT⟩
          rw [← hCov₁] at hp1
          exact ⟨hp1.1, by linarith [hp1.2.1], hp1.2.2⟩
        · have hp2 : p ∈ {q : ℝ × ℝ | ∃ U ∈ tris₂, q ∈ triHull2D U} := ⟨T, h2, hpT⟩
          rw [← hCov₂] at hp2
          exact ⟨by linarith [hp2.1], hp2.2.1, hp2.2.2⟩

  have hPerimBdry : ∀ s : ℝ,
      sqPerimParam 1 s ∈ closedSquare2 1 ∧
      max (|(sqPerimParam 1 s).1|) (|(sqPerimParam 1 s).2|) = 1 := by
    intro s
    dsimp only [sqPerimParam, closedSquare2, Set.mem_ofPred_eq]
    rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 0))]
    set u : ℝ := s - 8 * 1 * (Int.floor (s / (8 * 1)) : ℝ)
    have hu0 : 0 ≤ u := by
      have h := Int.floor_le (s / (8 * 1))
      dsimp only [u]; linarith
    have hu8 : u < 8 := by
      have h := Int.lt_floor_add_one (s / (8 * 1))
      dsimp only [u]; linarith
    split_ifs with h1 h2 h3 <;> dsimp only
    · have habs : |-(1 : ℝ) + u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact ⟨⟨by norm_num, habs⟩, by rw [abs_one, max_eq_left habs]⟩
    · have habs : |3 * 1 - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact ⟨⟨habs, by norm_num⟩, by rw [abs_one, max_eq_right habs]⟩
    · have habs : |5 * 1 - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hm1 : |(-1 : ℝ)| = 1 := by norm_num
      exact ⟨⟨by norm_num, habs⟩, by rw [hm1, max_eq_left habs]⟩
    · have habs : |-7 * (1 : ℝ) + u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hm1 : |(-1 : ℝ)| = 1 := by norm_num
      exact ⟨⟨habs, by norm_num⟩, by rw [hm1, max_eq_right habs]⟩

  let r : ℕ := ys.length - 1
  have hr1 : 1 ≤ r := by omega
  have hys_valid : IsValidKnots r ys := by
    refine ⟨by omega, hr1, ?_, ?_, hys_inc⟩
    · intro h0; exact (hys_end h0 (by omega)).1
    · intro hL; exact (hys_end (by omega) hL).2
  have hzs_valid : IsValidKnots r zs := by
    refine ⟨by omega, hr1, ?_, ?_, hzs_inc⟩
    · intro h0; exact (hzs_end h0 (by omega)).1
    · intro hL
      have hL' : zs.length - 1 < zs.length := by omega
      have heq_idx : r = zs.length - 1 := by omega
      simpa only [heq_idx] using (hzs_end (by omega) hL').2
  let eList : List ℝ := [-1, 1]
  have he_valid : IsValidKnots 1 eList := by
    refine ⟨rfl, le_rfl, fun _ => rfl, fun _ => rfl, ?_⟩
    intro k hk
    have hk0 : k = 0 := by
      simp only [eList, List.length_cons, List.length_nil] at hk
      omega
    subst hk0
    change (-1 : ℝ) < 1
    norm_num

  obtain ⟨tris_d1, hlen_d1, hdet_d1, hint_d1, hdisj_d1, hcov_d1, hsub_d1⟩ :=
    hSlabTris (-1) (-1 / 2) r ys ys (by norm_num) hys_valid hys_valid
  obtain ⟨tris_d2, hlen_d2, hdet_d2, hint_d2, hdisj_d2, hcov_d2, hsub_d2⟩ :=
    hSlabTris (-1 / 2) 0 r ys ys (by norm_num) hys_valid hys_valid
  obtain ⟨tris_3, hlen_3, hdet_3, hint_3, hdisj_3, hcov_3, hsub_3⟩ :=
    hSlabTris 0 1 1 eList eList (by norm_num) he_valid he_valid
  obtain ⟨tris_t1, hlen_t1, hdet_t1, hint_t1, hdisj_t1, hcov_t1, hsub_t1⟩ :=
    hSlabTris (-1) (-1 / 2) r ys zs (by norm_num) hys_valid hzs_valid
  obtain ⟨tris_t2, hlen_t2, hdet_t2, hint_t2, hdisj_t2, hcov_t2, hsub_t2⟩ :=
    hSlabTris (-1 / 2) 0 r zs ys (by norm_num) hzs_valid hys_valid

  let Φ₁ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, trapY (-1) (-1 / 2) r ys ys ys zs p)
  let Φ₁_inv : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, trapY (-1) (-1 / 2) r ys zs ys ys q)
  let Φ₂ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, trapY (-1 / 2) 0 r ys ys zs ys p)
  let Φ₂_inv : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, trapY (-1 / 2) 0 r zs ys ys ys q)

  obtain ⟨hCont_Φ₁, hMaps_Φ₁, hLeft_Φ₁, hAff_Φ₁, hTB_Φ₁, hWallL_Φ₁, hWallR_Φ₁⟩ :=
    hTrapCore (-1) (-1 / 2) r ys ys ys zs (by norm_num) hys_valid hys_valid hys_valid hzs_valid
  obtain ⟨hCont_Φ₁inv, hMaps_Φ₁inv, hRight_Φ₁, hAff_Φ₁inv, hTB_Φ₁inv, hWallL_Φ₁inv, hWallR_Φ₁inv⟩ :=
    hTrapCore (-1) (-1 / 2) r ys zs ys ys (by norm_num) hys_valid hzs_valid hys_valid hys_valid
  obtain ⟨hCont_Φ₂, hMaps_Φ₂, hLeft_Φ₂, hAff_Φ₂, hTB_Φ₂, hWallL_Φ₂, hWallR_Φ₂⟩ :=
    hTrapCore (-1 / 2) 0 r ys ys zs ys (by norm_num) hys_valid hys_valid hzs_valid hys_valid
  obtain ⟨hCont_Φ₂inv, hMaps_Φ₂inv, hRight_Φ₂, hAff_Φ₂inv, hTB_Φ₂inv, hWallL_Φ₂inv, hWallR_Φ₂inv⟩ :=
    hTrapCore (-1 / 2) 0 r zs ys ys ys (by norm_num) hzs_valid hys_valid hys_valid hys_valid

  have hSeamNeg1 : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      Φ₁ (-1, y) = (-1, y) ∧ Φ₁_inv (-1, y) = (-1, y) := by
    intro y hy
    obtain ⟨k, hkY, α, hα, rfl⟩ := hKnotSeg hys_valid y hy
    exact ⟨hWallL_Φ₁ k hkY hkY α hα, hWallL_Φ₁inv k hkY hkY α hα⟩

  have hSeamHalfFwd : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      Φ₁ (-1 / 2, y) = (-1 / 2, ψ y) ∧ Φ₂ (-1 / 2, y) = (-1 / 2, ψ y) := by
    intro y hy
    obtain ⟨k, hkY, α, hα, hy_eq⟩ := hKnotSeg hys_valid y hy
    have hkZ : k + 1 < zs.length := by omega
    have hψ : ψ y = (1 - α) * (zs[k]'(Nat.lt_of_succ_lt hkZ)) + α * (zs[k + 1]'hkZ) := by
      rw [hy_eq]
      exact hAffψ k hkY hkZ α hα
    rw [hψ, hy_eq]
    exact ⟨hWallR_Φ₁ k hkY hkZ α hα, hWallL_Φ₂ k hkY hkZ α hα⟩

  have hSeamHalfInv : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      Φ₁_inv (-1 / 2, z) = Φ₂_inv (-1 / 2, z) := by
    intro z hz
    obtain ⟨k, hkZ, α, hα, rfl⟩ := hKnotSeg hzs_valid z hz
    have hkY : k + 1 < ys.length := by omega
    exact (hWallR_Φ₁inv k hkZ hkY α hα).trans (hWallL_Φ₂inv k hkZ hkY α hα).symm

  have hSeamZero : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      Φ₂ (0, y) = (0, y) ∧ Φ₂_inv (0, y) = (0, y) := by
    intro y hy
    obtain ⟨k, hkY, α, hα, rfl⟩ := hKnotSeg hys_valid y hy
    exact ⟨hWallR_Φ₂ k hkY hkY α hα, hWallR_Φ₂inv k hkY hkY α hα⟩

  let Ψ_y : ℝ × ℝ → ℝ × ℝ := fun p =>
    if p.1 ≤ -1 / 2 then Φ₁ p
    else if p.1 ≤ 0 then Φ₂ p
    else p

  let Ψ_y_inv : ℝ × ℝ → ℝ × ℝ := fun q =>
    if q.1 ≤ -1 / 2 then Φ₁_inv q
    else if q.1 ≤ 0 then Φ₂_inv q
    else q

  let S₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | -1 ≤ p.1 ∧ p.1 ≤ -1 / 2 ∧ |p.2| ≤ 1}
  let S₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | -1 / 2 ≤ p.1 ∧ p.1 ≤ 0 ∧ |p.2| ≤ 1}
  let S₃ : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ |p.2| ≤ 1}

  have hClosed_S₁ : IsClosed S₁ :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        (isClosed_le continuous_snd.abs continuous_const))
  have hClosed_S₂ : IsClosed S₂ :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        (isClosed_le continuous_snd.abs continuous_const))
  have hClosed_S₃ : IsClosed S₃ :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        (isClosed_le continuous_snd.abs continuous_const))

  have hSqUnion : closedSquare2 1 = (S₁ ∪ S₂) ∪ S₃ := by
    ext ⟨px, py⟩
    simp only [closedSquare2, S₁, S₂, S₃, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨hpx, hpy⟩
      rcases abs_le.mp hpx with ⟨hxlo, hxhi⟩
      by_cases h1 : px ≤ -1 / 2
      · exact Or.inl (Or.inl ⟨hxlo, h1, hpy⟩)
      · by_cases h2 : px ≤ 0
        · exact Or.inl (Or.inr ⟨by linarith, h2, hpy⟩)
        · exact Or.inr ⟨by linarith, hxhi, hpy⟩
    · rintro ((⟨hx1, hx2, hpy⟩ | ⟨hx1, hx2, hpy⟩) | ⟨hx1, hx2, hpy⟩)
      · exact ⟨abs_le.mpr ⟨hx1, by linarith⟩, hpy⟩
      · exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, hpy⟩
      · exact ⟨abs_le.mpr ⟨by linarith, hx2⟩, hpy⟩

  have hEqOn_Ψ₁ : Set.EqOn Ψ_y Φ₁ S₁ := by
    intro p hp
    dsimp only [Ψ_y]
    exact if_pos hp.2.1

  have hEqOn_Ψ₂ : Set.EqOn Ψ_y Φ₂ S₂ := by
    rintro ⟨px, py⟩ ⟨hx1, hx2, hpy⟩
    dsimp only [Ψ_y]
    split_ifs with hle
    · have hpx : px = -1 / 2 := le_antisymm hle hx1
      subst hpx
      have hy_icc : py ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hpy
      exact ((hSeamHalfFwd py hy_icc).1).trans ((hSeamHalfFwd py hy_icc).2).symm
    · rfl

  have hEqOn_Ψ₃ : Set.EqOn Ψ_y id S₃ := by
    rintro ⟨px, py⟩ ⟨hx1, _, hpy⟩
    dsimp only [Ψ_y, id]
    split_ifs with h1 h2
    · linarith
    · have hpx : px = 0 := le_antisymm h2 hx1
      subst hpx
      exact (hSeamZero py (abs_le.mp hpy)).1
    · rfl

  have hEqOn_Ψinv₁ : Set.EqOn Ψ_y_inv Φ₁_inv S₁ := by
    intro q hq
    dsimp only [Ψ_y_inv]
    exact if_pos hq.2.1

  have hEqOn_Ψinv₂ : Set.EqOn Ψ_y_inv Φ₂_inv S₂ := by
    rintro ⟨qx, qy⟩ ⟨hx1, hx2, hqy⟩
    dsimp only [Ψ_y_inv]
    split_ifs with hle
    · have hqx : qx = -1 / 2 := le_antisymm hle hx1
      subst hqx
      exact hSeamHalfInv qy (abs_le.mp hqy)
    · rfl

  have hEqOn_Ψinv₃ : Set.EqOn Ψ_y_inv id S₃ := by
    rintro ⟨qx, qy⟩ ⟨hx1, _, hqy⟩
    dsimp only [Ψ_y_inv, id]
    split_ifs with h1 h2
    · linarith
    · have hqx : qx = 0 := le_antisymm h2 hx1
      subst hqx
      exact (hSeamZero qy (abs_le.mp hqy)).2
    · rfl

  have hContOn_Ψ : ContinuousOn Ψ_y (closedSquare2 1) := by
    rw [hSqUnion]
    exact ((hCont_Φ₁.continuousOn.congr hEqOn_Ψ₁).union_of_isClosed
      (hCont_Φ₂.continuousOn.congr hEqOn_Ψ₂) hClosed_S₁ hClosed_S₂).union_of_isClosed
      (continuousOn_id.congr hEqOn_Ψ₃) (hClosed_S₁.union hClosed_S₂) hClosed_S₃

  have hContOn_Ψinv : ContinuousOn Ψ_y_inv (closedSquare2 1) := by
    rw [hSqUnion]
    exact ((hCont_Φ₁inv.continuousOn.congr hEqOn_Ψinv₁).union_of_isClosed
      (hCont_Φ₂inv.continuousOn.congr hEqOn_Ψinv₂) hClosed_S₁ hClosed_S₂).union_of_isClosed
      (continuousOn_id.congr hEqOn_Ψinv₃) (hClosed_S₁.union hClosed_S₂) hClosed_S₃

  have hFstAll : ∀ p : ℝ × ℝ, (Ψ_y p).1 = p.1 ∧ (Ψ_y_inv p).1 = p.1 := by
    intro p
    constructor <;> dsimp only [Ψ_y, Ψ_y_inv, Φ₁, Φ₁_inv, Φ₂, Φ₂_inv] <;>
      split_ifs <;> rfl

  have hMaps_Ψ : Set.MapsTo Ψ_y (closedSquare2 1) (closedSquare2 1) := by
    intro p hp
    rw [hSqUnion] at hp ⊢
    rcases hp with (hp1 | hp2) | hp3
    · rw [hEqOn_Ψ₁ hp1]; exact Or.inl (Or.inl (hMaps_Φ₁ hp1))
    · rw [hEqOn_Ψ₂ hp2]; exact Or.inl (Or.inr (hMaps_Φ₂ hp2))
    · rw [hEqOn_Ψ₃ hp3]; exact Or.inr hp3

  have hMaps_Ψinv : Set.MapsTo Ψ_y_inv (closedSquare2 1) (closedSquare2 1) := by
    intro q hq
    rw [hSqUnion] at hq ⊢
    rcases hq with (hq1 | hq2) | hq3
    · rw [hEqOn_Ψinv₁ hq1]; exact Or.inl (Or.inl (hMaps_Φ₁inv hq1))
    · rw [hEqOn_Ψinv₂ hq2]; exact Or.inl (Or.inr (hMaps_Φ₂inv hq2))
    · rw [hEqOn_Ψinv₃ hq3]; exact Or.inr hq3

  have hLeft_Ψ : ∀ p ∈ closedSquare2 1, Ψ_y_inv (Ψ_y p) = p := by
    intro p hp
    rw [hSqUnion] at hp
    rcases hp with (hp1 | hp2) | hp3
    · rw [hEqOn_Ψ₁ hp1, hEqOn_Ψinv₁ (hMaps_Φ₁ hp1)]
      exact hLeft_Φ₁ p hp1
    · rw [hEqOn_Ψ₂ hp2, hEqOn_Ψinv₂ (hMaps_Φ₂ hp2)]
      exact hLeft_Φ₂ p hp2
    · rw [hEqOn_Ψ₃ hp3]
      exact hEqOn_Ψinv₃ hp3

  have hRight_Ψ : ∀ q ∈ closedSquare2 1, Ψ_y (Ψ_y_inv q) = q := by
    intro q hq
    rw [hSqUnion] at hq
    rcases hq with (hq1 | hq2) | hq3
    · rw [hEqOn_Ψinv₁ hq1, hEqOn_Ψ₁ (hMaps_Φ₁inv hq1)]
      exact hRight_Φ₁ q hq1
    · rw [hEqOn_Ψinv₂ hq2, hEqOn_Ψ₂ (hMaps_Φ₂inv hq2)]
      exact hRight_Φ₂ q hq2
    · rw [hEqOn_Ψinv₃ hq3]
      exact hEqOn_Ψ₃ hq3

  have hFixBdry : ∀ p ∈ closedSquare2 1,
      max (|p.1|) (|p.2|) = 1 → Ψ_y p = p ∧ Ψ_y_inv p = p := by
    rintro ⟨px, py⟩ ⟨hpx_abs, hpy_abs⟩ hmax
    dsimp only at hpx_abs hpy_abs hmax
    rcases abs_le.mp hpx_abs with ⟨hxlo, hxhi⟩
    rcases abs_le.mp hpy_abs with ⟨hylo, hyhi⟩
    have hcase : |px| = 1 ∨ |py| = 1 := by
      rcases max_choice (|px|) (|py|) with hm | hm
      · exact Or.inl (hm.symm.trans hmax)
      · exact Or.inr (hm.symm.trans hmax)
    rcases hcase with hx1 | hy1
    · rcases le_or_gt 0 px with hpos | hneg
      · have hpx1 : px = 1 := by rwa [abs_of_nonneg hpos] at hx1
        subst hpx1
        have hp3 : ((1 : ℝ), py) ∈ S₃ := ⟨by norm_num, le_rfl, hpy_abs⟩
        exact ⟨hEqOn_Ψ₃ hp3, hEqOn_Ψinv₃ hp3⟩
      · have hpxm1 : px = -1 := by rw [abs_of_neg hneg] at hx1; linarith
        subst hpxm1
        have hp1 : ((-1 : ℝ), py) ∈ S₁ := ⟨le_rfl, by norm_num, hpy_abs⟩
        rw [hEqOn_Ψ₁ hp1, hEqOn_Ψinv₁ hp1]
        exact hSeamNeg1 py ⟨hylo, hyhi⟩
    · have hy_pm : py = 1 ∨ py = -1 := by
        rcases le_or_gt 0 py with hpos | hneg
        · rw [abs_of_nonneg hpos] at hy1; exact Or.inl hy1
        · rw [abs_of_neg hneg] at hy1; exact Or.inr (by linarith)
      have hp_sq : (px, py) ∈ closedSquare2 1 := ⟨hpx_abs, hpy_abs⟩
      rw [hSqUnion] at hp_sq
      rcases hp_sq with (hp1 | hp2) | hp3
      · rw [hEqOn_Ψ₁ hp1, hEqOn_Ψinv₁ hp1]
        rcases hy_pm with rfl | rfl
        · exact ⟨(hTB_Φ₁ px ⟨hp1.1, hp1.2.1⟩).2, (hTB_Φ₁inv px ⟨hp1.1, hp1.2.1⟩).2⟩
        · exact ⟨(hTB_Φ₁ px ⟨hp1.1, hp1.2.1⟩).1, (hTB_Φ₁inv px ⟨hp1.1, hp1.2.1⟩).1⟩
      · rw [hEqOn_Ψ₂ hp2, hEqOn_Ψinv₂ hp2]
        rcases hy_pm with rfl | rfl
        · exact ⟨(hTB_Φ₂ px ⟨hp2.1, hp2.2.1⟩).2, (hTB_Φ₂inv px ⟨hp2.1, hp2.2.1⟩).2⟩
        · exact ⟨(hTB_Φ₂ px ⟨hp2.1, hp2.2.1⟩).1, (hTB_Φ₂inv px ⟨hp2.1, hp2.2.1⟩).1⟩
      · exact ⟨hEqOn_Ψ₃ hp3, hEqOn_Ψinv₃ hp3⟩

  have hMaxIff : ∀ p ∈ closedSquare2 1,
      max (|(Ψ_y p).1|) (|(Ψ_y p).2|) = 1 ↔ max (|p.1|) (|p.2|) = 1 := by
    intro p hp
    constructor
    · intro hmax
      have hfix := (hFixBdry (Ψ_y p) (hMaps_Ψ hp) hmax).2
      have hp_eq : Ψ_y p = p := hfix.symm.trans (hLeft_Ψ p hp)
      rwa [hp_eq] at hmax
    · intro hmax
      rw [(hFixBdry p hp hmax).1]
      exact hmax

  have hSlabSqEq : {p : ℝ × ℝ | -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ |p.2| ≤ 1} = closedSquare2 1 := by
    ext p
    simp only [closedSquare2, Set.mem_ofPred_eq, abs_le]
    tauto

  obtain ⟨hdet_d12, hint_d12, hdisj_d12, hcov_d12⟩ :=
    hAppendTris (by norm_num) (by norm_num) hdet_d1 hint_d1 hdisj_d1 hcov_d1
      hdet_d2 hint_d2 hdisj_d2 hcov_d2
  obtain ⟨hdet_dom, _, hdisj_dom, hcov_dom⟩ :=
    hAppendTris (by norm_num) (by norm_num) hdet_d12 hint_d12 hdisj_d12 hcov_d12
      hdet_3 hint_3 hdisj_3 hcov_3
  have hTri_dom : IsSquareTri2 ((tris_d1 ++ tris_d2) ++ tris_3) :=
    ⟨hdet_dom, hdisj_dom, hSlabSqEq.symm.trans hcov_dom⟩

  obtain ⟨hdet_t12, hint_t12, hdisj_t12, hcov_t12⟩ :=
    hAppendTris (by norm_num) (by norm_num) hdet_t1 hint_t1 hdisj_t1 hcov_t1
      hdet_t2 hint_t2 hdisj_t2 hcov_t2
  obtain ⟨hdet_tgt, _, hdisj_tgt, hcov_tgt⟩ :=
    hAppendTris (by norm_num) (by norm_num) hdet_t12 hint_t12 hdisj_t12 hcov_t12
      hdet_3 hint_3 hdisj_3 hcov_3
  have hTri_tgt : IsSquareTri2 ((tris_t1 ++ tris_t2) ++ tris_3) :=
    ⟨hdet_tgt, hdisj_tgt, hSlabSqEq.symm.trans hcov_tgt⟩

  have hPA_dom : ∀ T ∈ (tris_d1 ++ tris_d2) ++ tris_3,
      ∃ A : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn Ψ_y A (triHull2D T) := by
    intro T hT
    rcases List.mem_append.mp hT with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp h1
        let mFin : Fin tris_d1.length := ⟨m, hm⟩
        obtain ⟨A, hA⟩ := hAff_Φ₁ mFin.val (by omega)
        refine ⟨A, fun p hp => ?_⟩
        have hp' : p ∈ triHull2D tris_d1[mFin] := hp
        have hp_sub := hsub_d1 mFin hp'
        have hp_S1 : p ∈ S₁ := by
          have hp_ex : p ∈ {q : ℝ × ℝ | ∃ U ∈ tris_d1, q ∈ triHull2D U} :=
            ⟨tris_d1[mFin], List.getElem_mem _, hp'⟩
          rwa [← hcov_d1] at hp_ex
        exact (hEqOn_Ψ₁ hp_S1).trans (hA hp_sub)
      · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp h2
        let mFin : Fin tris_d2.length := ⟨m, hm⟩
        obtain ⟨A, hA⟩ := hAff_Φ₂ mFin.val (by omega)
        refine ⟨A, fun p hp => ?_⟩
        have hp' : p ∈ triHull2D tris_d2[mFin] := hp
        have hp_sub := hsub_d2 mFin hp'
        have hp_S2 : p ∈ S₂ := by
          have hp_ex : p ∈ {q : ℝ × ℝ | ∃ U ∈ tris_d2, q ∈ triHull2D U} :=
            ⟨tris_d2[mFin], List.getElem_mem _, hp'⟩
          rwa [← hcov_d2] at hp_ex
        exact (hEqOn_Ψ₂ hp_S2).trans (hA hp_sub)
    · refine ⟨AffineMap.id ℝ (ℝ × ℝ), fun p hp => ?_⟩
      have hp_S3 : p ∈ S₃ := by
        have hp_ex : p ∈ {q : ℝ × ℝ | ∃ U ∈ tris_3, q ∈ triHull2D U} := ⟨T, h3, hp⟩
        rwa [← hcov_3] at hp_ex
      exact hEqOn_Ψ₃ hp_S3

  have hPA_tgt : ∀ T ∈ (tris_t1 ++ tris_t2) ++ tris_3,
      ∃ B : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn Ψ_y_inv B (triHull2D T) := by
    intro T hT
    rcases List.mem_append.mp hT with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp h1
        let mFin : Fin tris_t1.length := ⟨m, hm⟩
        obtain ⟨B, hB⟩ := hAff_Φ₁inv mFin.val (by omega)
        refine ⟨B, fun q hq => ?_⟩
        have hq' : q ∈ triHull2D tris_t1[mFin] := hq
        have hq_sub := hsub_t1 mFin hq'
        have hq_S1 : q ∈ S₁ := by
          have hq_ex : q ∈ {p : ℝ × ℝ | ∃ U ∈ tris_t1, p ∈ triHull2D U} :=
            ⟨tris_t1[mFin], List.getElem_mem _, hq'⟩
          rwa [← hcov_t1] at hq_ex
        exact (hEqOn_Ψinv₁ hq_S1).trans (hB hq_sub)
      · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp h2
        let mFin : Fin tris_t2.length := ⟨m, hm⟩
        obtain ⟨B, hB⟩ := hAff_Φ₂inv mFin.val (by omega)
        refine ⟨B, fun q hq => ?_⟩
        have hq' : q ∈ triHull2D tris_t2[mFin] := hq
        have hq_sub := hsub_t2 mFin hq'
        have hq_S2 : q ∈ S₂ := by
          have hq_ex : q ∈ {p : ℝ × ℝ | ∃ U ∈ tris_t2, p ∈ triHull2D U} :=
            ⟨tris_t2[mFin], List.getElem_mem _, hq'⟩
          rwa [← hcov_t2] at hq_ex
        exact (hEqOn_Ψinv₂ hq_S2).trans (hB hq_sub)
    · refine ⟨AffineMap.id ℝ (ℝ × ℝ), fun q hq => ?_⟩
      have hq_S3 : q ∈ S₃ := by
        have hq_ex : q ∈ {p : ℝ × ℝ | ∃ U ∈ tris_3, p ∈ triHull2D U} := ⟨T, h3, hq⟩
        rwa [← hcov_3] at hq_ex
      exact hEqOn_Ψinv₃ hq_S3

  refine ⟨Ψ_y, Ψ_y_inv,
    ⟨hContOn_Ψ, hContOn_Ψinv, hMaps_Ψ, hMaps_Ψinv, hLeft_Ψ, hRight_Ψ, hMaxIff,
      ⟨(tris_d1 ++ tris_d2) ++ tris_3, hTri_dom, hPA_dom⟩,
      ⟨(tris_t1 ++ tris_t2) ++ tris_3, hTri_tgt, hPA_tgt⟩,
      ⟨fun t => t, continuousOn_id, by norm_num, fun t _ => ?_⟩⟩,
    fun p _ => hFstAll p,
    fun y hy => ?_⟩
  · obtain ⟨hq_sq, hq_max⟩ := hPerimBdry (8 * t)
    exact (hFixBdry _ hq_sq hq_max).1
  · constructor
    · have hp1 : ((-1 / 2 : ℝ), y) ∈ S₁ :=
        ⟨by norm_num, le_rfl, abs_le.mpr ⟨hy.1, hy.2⟩⟩
      rw [hEqOn_Ψ₁ hp1]
      exact (hSeamHalfFwd y hy).1
    · dsimp only [Ψ_y]
      rw [if_neg (by norm_num : ¬ ((1 / 2 : ℝ) ≤ -1 / 2)),
          if_neg (by norm_num : ¬ ((1 / 2 : ℝ) ≤ 0))]


theorem nobs_collar_clean_strip_cramer_flow : ∀ (σ_side_sel : Bool) (σ_ori ρ₁ ρ₀ η_out η_in ε₀ σ_side : ℝ)
      (cells_X₂ : List PolyCell3) (Φ₂₁ : R3 → R3),
      (σ_ori = 1 ∨ σ_ori = -1) →
      ρ₁ ∈ Set.Ioc (0 : ℝ) (1 / 8) →
      ρ₀ ∈ Set.Ioc (0 : ℝ) (1 / 8) →
      0 < η_in → η_in ≤ η_out → η_out ≤ 1 / 2 →
      0 < ε₀ → ε₀ ≤ η_in / 4 →
      (σ_side = 1 ∨ σ_side = -1) →
      (let σ := nobsSideSign σ_side_sel
       let X₂ := {x : R3 | x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ nobsCollar2D σ ρ₀ ∧ |x 2| ≤ ε₀}
       IsPolyCellPartition X₂ cells_X₂ →
       IsPiecewiseAffineMapOn X₂ Φ₂₁ →
       Set.InjOn Φ₂₁ X₂ →
       (∀ x ∈ X₂, |(Φ₂₁ x) 2| ≤ η_out ∧ (Φ₂₁ x) 0 ∈ Set.Icc (1 / 2 - ρ₁ / 2) (3 / 4)) →
       (∀ y ∈ Set.Icc (-1 : ℝ) 1,
         Φ₂₁ (mkCubePt (-1 / 2, y) 0) = mkCubePt (1 / 2, σ_ori * y) 0) →
       (∀ x ∈ X₂,
         ((Φ₂₁ x) 1 = -σ_ori ↔ x 1 = -1) ∧
         ((Φ₂₁ x) 1 = σ_ori ↔ x 1 = 1) ∧
         (|(Φ₂₁ x) 1| < 1 ↔ |x 1| < 1)) →
       (∀ q ∈ nobsCollar2D σ ρ₀, q.1 ≠ -1 / 2 →
         0 < σ_side * (Φ₂₁ (mkCubePt q 0)) 2) →
       ∃ (s_star ε_slab δ₀ κ u_lo_half u_hi_half : ℝ)
         (q₀ p₀ vDom vTgt : List (ℝ × ℝ))
         (α_line γ_line δ_line : ℕ → ℝ),
         0 < s_star ∧ 0 < ε_slab ∧ s_star + ε_slab ≤ ε₀ ∧ 2 * s_star ≤ ρ₀ ∧
         0 < δ₀ ∧ 4 * (s_star + ε_slab) < δ₀ ∧ δ₀ + s_star + ε_slab ≤ η_in ∧
         (κ = 1 ∨ κ = -1) ∧
         0 < u_lo_half ∧ u_lo_half < u_hi_half ∧ u_hi_half ≤ ρ₀ / 4 ∧
         2 ≤ q₀.length ∧ p₀.length = q₀.length ∧
         vDom.length = q₀.length ∧ vTgt.length = q₀.length ∧
         (let N := q₀.length - 1
          α_line 0 = 0 ∧ γ_line 0 = 0 ∧ δ_line 0 = -1 ∧
          α_line N = 0 ∧ γ_line N = 0 ∧ δ_line N = 1 ∧
          (vDom.getD 0 (0, 0)).2 = 0 ∧ (vDom.getD N (0, 0)).2 = 0 ∧
          (∀ k : ℕ, k < N →
            ∀ s ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab),
            ∀ u ∈ Set.Icc u_lo_half u_hi_half,
              α_line k * u + γ_line k * s + δ_line k <
                α_line (k + 1) * u + γ_line (k + 1) * s + δ_line (k + 1)) ∧
          (∀ m : Fin q₀.length,
            ∀ s ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab),
              let qm := q₀.getD m.val (0, 0) + (s - s_star) • vDom.getD m.val (0, 0)
              let um := σ * (qm.1 + 1 / 2)
              um ∈ Set.Ioo u_lo_half u_hi_half ∧
              qm.2 = α_line m.val * um + γ_line m.val * s + δ_line m.val)) ∧
         (∀ k : Fin (q₀.length - 1),
           ∃ ν_d : ℝ,
             vDom.getD (k.val + 1) (0, 0) - vDom.getD k.val (0, 0) =
               ν_d • (q₀.getD (k.val + 1) (0, 0) - q₀.getD k.val (0, 0))) ∧
         (∀ k : Fin (q₀.length - 1),
           ∃ A_k : R3 →ᵃ[ℝ] R3,
             (∀ s ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab),
              ∀ p ∈ closedSquare2 1,
                u_lo_half ≤ σ * (p.1 + 1 / 2) →
                σ * (p.1 + 1 / 2) ≤ u_hi_half →
                α_line k.val * (σ * (p.1 + 1 / 2)) + γ_line k.val * s + δ_line k.val ≤ p.2 →
                p.2 ≤ α_line (k.val + 1) * (σ * (p.1 + 1 / 2)) + γ_line (k.val + 1) * s + δ_line (k.val + 1) →
                mkCubePt p s ∈ X₂ ∧ Φ₂₁ (mkCubePt p s) = A_k (mkCubePt p s)) ∧
             (∀ s ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab),
              ∀ α ∈ Set.Icc (0 : ℝ) 1,
                let q_a := q₀.getD k.val (0, 0) + (s - s_star) • vDom.getD k.val (0, 0)
                let q_b := q₀.getD (k.val + 1) (0, 0) + (s - s_star) • vDom.getD (k.val + 1) (0, 0)
                let p_a := p₀.getD k.val (0, 0) + (s - s_star) • vTgt.getD k.val (0, 0)
                let p_b := p₀.getD (k.val + 1) (0, 0) + (s - s_star) • vTgt.getD (k.val + 1) (0, 0)
                let x_pt := mkCubePt ((1 - α) • q_a + α • q_b) s
                x_pt ∈ X₂ ∧ Φ₂₁ x_pt = A_k x_pt ∧
                A_k x_pt = mkCubePt ((1 - α) • p_a + α • p_b) (σ_side * (δ₀ + κ * s)))) ∧
         (∀ q ∈ nobsCollar2D σ ρ₀,
          ∀ s ∈ Set.Icc (-(s_star + ε_slab)) (s_star + ε_slab),
            (σ * (q.1 + 1 / 2) ≤ u_lo_half →
              |σ_side * (Φ₂₁ (mkCubePt q s)) 2| < δ₀ / 4) ∧
            (u_hi_half ≤ σ * (q.1 + 1 / 2) →
              3 * δ₀ < σ_side * (Φ₂₁ (mkCubePt q s)) 2)) ∧
         (∀ s₁ ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab),
          ∀ q ∈ nobsCollar2D σ ρ₀,
          ∀ s₂ ∈ Set.Icc (-(s_star + ε_slab)) (s_star + ε_slab),
            0 ≤ σ * (q.1 + 1 / 2) →
            σ * (q.1 + 1 / 2) ≤ ρ₀ / 2 →
            δ₀ ≤ σ_side * (Φ₂₁ (mkCubePt q s₂)) 2 - κ * s₂ →
            s₁ ≠ s₂ →
            σ_side * (Φ₂₁ (mkCubePt q s₂)) 2 = δ₀ + κ * s₁ →
            (let ps₁ := List.zipWith (fun p v => p + (s₁ - s_star) • v) p₀ vTgt
             ∃ ps₂ : List (ℝ × ℝ),
               2 ≤ ps₂.length ∧
               ((Φ₂₁ (mkCubePt q s₂)) 0, (Φ₂₁ (mkCubePt q s₂)) 1) ∈ polyArcSet2D ps₂ ∧
               Disjoint (polyArcSet2D ps₂) (polyArcSet2D ps₁) ∧
               (ps₂.getD 0 (0, 0)).1 < (ps₁.getD 0 (0, 0)).1 ∧
               (∀ j : Fin (ps₂.length - 1), ∀ α ∈ Set.Icc (0 : ℝ) 1,
                 let w := (1 - α) • ps₂.getD j.val (0, 0) + α • ps₂.getD (j.val + 1) (0, 0)
                 w.1 ≤ 3 / 4 ∧ |w.2| ≤ 1 ∧
                 (w.2 = -σ_ori ↔ (j.val = 0 ∧ α = 0)) ∧
                 (w.2 = σ_ori ↔ (j.val + 1 = ps₂.length - 1 ∧ α = 1)))))) :=
by
  classical
  intro σ_side_sel σ_ori ρ₁ ρ₀ η_out η_in ε₀ σ_side _cells_X₂ Φ₂₁
  intro hσ_ori hρ₁ hρ₀ hη_in hη_le hη_out_le hε₀ hε₀_le hσ_side
  intro σ X₂ _hPart_X₂ hPA_Φ₂₁ hInj_Φ₂₁ hMaps_Φ₂₁ hId_Φ₂₁ hY_Φ₂₁ hSign_Φ₂₁

  
  
  
  have hη_in_le : η_in ≤ 1 / 2 := le_trans hη_le hη_out_le
  have hε₀_le1 : ε₀ ≤ 1 := by linarith only [hε₀_le, hη_in_le]
  have hσ_cases : σ = 1 ∨ σ = -1 := by
    cases σ_side_sel <;> simp [σ, nobsSideSign]
  have hσ_sq : σ * σ = 1 := by
    rcases hσ_cases with h | h <;> rw [h] <;> ring
  have hσ_abs : |σ| = 1 := by
    rcases hσ_cases with h | h <;> rw [h] <;> norm_num
  have hσ_ne : σ ≠ 0 := by
    rcases hσ_cases with h | h <;> linarith only [h]
  have hσ_ori_abs : |σ_ori| = 1 := by
    rcases hσ_ori with h | h <;> rw [h] <;> norm_num
  have hσ_side_sq : σ_side * σ_side = 1 := by
    rcases hσ_side with h | h <;> rw [h] <;> ring
  have hσ_side_abs : |σ_side| = 1 := by
    rcases hσ_side with h | h <;> rw [h] <;> norm_num

  have hMk_0 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 0 = p.1 := fun _ _ => rfl
  have hMk_1 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 1 = p.2 := fun _ _ => rfl
  have hMk_2 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 2 = z := fun _ _ => rfl
  have hMk_inj : ∀ {p₁ p₂ : ℝ × ℝ} {z₁ z₂ : ℝ},
      mkCubePt p₁ z₁ = mkCubePt p₂ z₂ → p₁ = p₂ ∧ z₁ = z₂ := by
    intro p₁ p₂ z₁ z₂ h
    exact ⟨Prod.ext (congrArg (fun v : R3 => v 0) h) (congrArg (fun v : R3 => v 1) h),
           congrArg (fun v : R3 => v 2) h⟩
  have hMk_smul_add : ∀ (α : ℝ) (p₁ p₂ : ℝ × ℝ) (z₁ z₂ : ℝ),
      (1 - α) • mkCubePt p₁ z₁ + α • mkCubePt p₂ z₂ =
        mkCubePt ((1 - α) • p₁ + α • p₂) ((1 - α) * z₁ + α * z₂) := by
    intro α p₁ p₂ z₁ z₂
    ext i; fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3]
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hGetD_eq_getElem : ∀ {α : Type} (l : List α) (i : ℕ) (hi : i < l.length) (d : α),
      l.getD i d = l[i]'hi := by
    intro α l i hi d
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

  have hFoldr_min : ∀ (L : List ℝ) (init : ℝ),
      0 < init → (∀ x ∈ L, 0 < x) →
      0 < L.foldr min init ∧ L.foldr min init ≤ init ∧ ∀ x ∈ L, L.foldr min init ≤ x := by
    intro L init hinit hL
    induction L with
    | nil => exact ⟨hinit, le_rfl, fun _ hx => False.elim (List.not_mem_nil hx)⟩
    | cons a tl ih =>
      have ha : 0 < a := hL a List.mem_cons_self
      obtain ⟨hpos_tl, hle_init, hle_mem⟩ :=
        ih (fun x hx => hL x (List.mem_cons_of_mem a hx))
      simp only [List.foldr_cons]
      refine ⟨lt_min ha hpos_tl, le_trans (min_le_right _ _) hle_init, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxtl
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (hle_mem x hxtl)

  obtain ⟨hCont_Φ, cells_Φ, hPart_Φ, hAff_Φ⟩ := hPA_Φ₂₁

  let Ψ_coord : ℝ → ℝ → ℝ → R3 := fun u y s =>
    mkCubePt (-1 / 2 + σ * u, y) s

  have hΨ_decomp : ∀ u y s : ℝ,
      Ψ_coord u y s = mkCubePt (-1 / 2, 0) 0 +
        (σ * u) • BraidClosure.mkR3 1 0 0 +
        y • BraidClosure.mkR3 0 1 0 +
        s • BraidClosure.mkR3 0 0 1 := by
    intro u y s
    ext i; fin_cases i <;> simp [Ψ_coord, mkCubePt, BraidClosure.mkR3] <;> ring

  have hCont_Ψ_prod : Continuous (fun p : ℝ × (ℝ × ℝ) => Ψ_coord p.1 p.2.1 p.2.2) := by
    have hEq : (fun p : ℝ × (ℝ × ℝ) => Ψ_coord p.1 p.2.1 p.2.2) =
        fun p : ℝ × (ℝ × ℝ) => mkCubePt (-1 / 2, 0) 0 +
          (σ * p.1) • BraidClosure.mkR3 1 0 0 +
          p.2.1 • BraidClosure.mkR3 0 1 0 +
          p.2.2 • BraidClosure.mkR3 0 0 1 := by
      funext p; exact hΨ_decomp p.1 p.2.1 p.2.2
    rw [hEq]
    exact (((continuous_const.add
      ((continuous_const.mul continuous_fst).smul continuous_const)).add
      ((continuous_fst.comp continuous_snd).smul continuous_const)).add
      ((continuous_snd.comp continuous_snd).smul continuous_const))

  have hΨ_col : ∀ {u y : ℝ}, u ∈ Set.Icc (0 : ℝ) ρ₀ → y ∈ Set.Icc (-1 : ℝ) 1 →
      (-1 / 2 + σ * u, y) ∈ nobsCollar2D σ ρ₀ := by
    intro u y hu hy
    have h1 : |-1 / 2 + σ * u| ≤ 1 := by
      have hρ2 := hρ₀.2; have hu1 := hu.1; have hu2 := hu.2
      rcases hσ_cases with h | h <;> rw [h] <;>
        exact abs_le.mpr ⟨by linarith only [hu1, hu2, hρ2], by linarith only [hu1, hu2, hρ2]⟩
    refine ⟨⟨h1, abs_le.mpr hy⟩, ?_, ?_⟩
    · have : σ * ((-1 / 2 + σ * u) + 1 / 2) = (σ * σ) * u := by ring
      rw [this, hσ_sq, one_mul]; exact hu.1
    · have : σ * ((-1 / 2 + σ * u) + 1 / 2) = (σ * σ) * u := by ring
      rw [this, hσ_sq, one_mul]; exact hu.2

  have hΨ_in_X2 : ∀ {u y s : ℝ},
      u ∈ Set.Icc (0 : ℝ) ρ₀ → y ∈ Set.Icc (-1 : ℝ) 1 → s ∈ Set.Icc (-ε₀) ε₀ →
      Ψ_coord u y s ∈ X₂ := by
    intro u y s hu hy hs
    have hcol := hΨ_col hu hy
    have hs_abs : |s| ≤ ε₀ := abs_le.mpr hs
    refine ⟨?_, by rw [hMk_0, hMk_1]; exact hcol, by rw [hMk_2]; exact hs_abs⟩
    intro i; fin_cases i
    · exact hcol.1.1
    · exact hcol.1.2
    · exact le_trans hs_abs hε₀_le1

  have hΨ_of_q : ∀ (q : ℝ × ℝ) (s : ℝ),
      Ψ_coord (σ * (q.1 + 1 / 2)) q.2 s = mkCubePt q s := by
    intro q s
    have hq1 : -1 / 2 + σ * (σ * (q.1 + 1 / 2)) = q.1 := by
      calc -1 / 2 + σ * (σ * (q.1 + 1 / 2))
          = -1 / 2 + (σ * σ) * (q.1 + 1 / 2) := by ring
        _ = q.1 := by rw [hσ_sq]; ring
    dsimp [Ψ_coord]; rw [hq1]

  have hΨ_lineMap : ∀ (θ u₁ y₁ s₁ u₂ y₂ s₂ : ℝ),
      Ψ_coord ((1 - θ) * u₁ + θ * u₂) ((1 - θ) * y₁ + θ * y₂) ((1 - θ) * s₁ + θ * s₂) =
        AffineMap.lineMap (Ψ_coord u₁ y₁ s₁) (Ψ_coord u₂ y₂ s₂) θ := by
    intro θ u₁ y₁ s₁ u₂ y₂ s₂
    rw [AffineMap.lineMap_apply_module]
    ext i; fin_cases i <;> simp [Ψ_coord, mkCubePt, BraidClosure.mkR3] <;> ring

  have hInner_Ψ : ∀ (n : R3) (d u y s : ℝ),
      inner ℝ n (Ψ_coord u y s) ≤ d ↔
        (σ * n 0) * u + n 1 * y + n 2 * s ≤ d + (1 / 2) * n 0 := by
    intro n d u y s
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    have h0 : (Ψ_coord u y s).ofLp 0 = -1 / 2 + σ * u := rfl
    have h1 : (Ψ_coord u y s).ofLp 1 = y := rfl
    have h2 : (Ψ_coord u y s).ofLp 2 = s := rfl
    have hn0 : n.ofLp 0 = n 0 := rfl
    have hn1 : n.ofLp 1 = n 1 := rfl
    have hn2 : n.ofLp 2 = n 2 := rfl
    rw [h0, h1, h2, hn0, hn1, hn2]
    simp only [RCLike.inner_apply, conj_trivial]
    constructor <;> intro h <;> linarith only [h]

  have hR3_ext : ∀ {u v : R3}, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hPlanes₃_ex : ∃ planes₃ : List (ℝ × ℝ × ℝ × ℝ),
      ((0 : ℝ), (1 : ℝ), (0 : ℝ), (-1 : ℝ)) ∈ planes₃ ∧
      ((0 : ℝ), (1 : ℝ), (0 : ℝ), (1 : ℝ)) ∈ planes₃ ∧
      (∀ H ∈ cells_Φ, ∀ nd ∈ H,
        (σ * nd.1 0, nd.1 1, nd.1 2, nd.2 + (1 / 2) * nd.1 0) ∈ planes₃) :=
    ⟨[(0, 1, 0, -1), (0, 1, 0, 1)] ++
        (cells_Φ.flatten.map (fun nd => (σ * nd.1 0, nd.1 1, nd.1 2, nd.2 + (1 / 2) * nd.1 0))),
     by simp,
     by simp,
     fun H hH nd hnd =>
       List.mem_append_right _ (List.mem_map.mpr ⟨nd, List.mem_flatten.mpr ⟨H, hH, hnd⟩, rfl⟩)⟩
  obtain ⟨planes₃, hp_bot_mem, hp_top_mem, hCell_plane_mem⟩ := hPlanes₃_ex

  
  
  
  have hStage1 : ∃ (δ₀ u_lo_half u_hi_half ε₁ : ℝ),
      0 < δ₀ ∧ δ₀ ≤ η_in / 3 ∧
      0 < u_lo_half ∧ u_lo_half < u_hi_half ∧ u_hi_half ≤ ρ₀ / 4 ∧
      0 < ε₁ ∧ ε₁ ≤ ε₀ ∧ ε₁ ≤ δ₀ / 6 ∧ ε₁ ≤ ρ₀ / 3 ∧
      (∀ q ∈ nobsCollar2D σ ρ₀, ∀ s ∈ Set.Icc (-ε₁) ε₁,
        (σ * (q.1 + 1 / 2) ≤ u_lo_half → |σ_side * (Φ₂₁ (mkCubePt q s)) 2| < δ₀ / 4) ∧
        (u_hi_half ≤ σ * (q.1 + 1 / 2) → 3 * δ₀ < σ_side * (Φ₂₁ (mkCubePt q s)) 2)) ∧
      (∀ p₁ ∈ planes₃, ∀ p₂ ∈ planes₃,
        p₁.1 * p₂.2.1 - p₂.1 * p₁.2.1 ≠ 0 →
        ∀ s ∈ Set.Icc (-ε₁) ε₁,
        ∀ u ∈ Set.Icc u_lo_half u_hi_half,
        ∀ y : ℝ,
          ¬ (p₁.1 * u + p₁.2.1 * y + p₁.2.2.1 * s = p₁.2.2.2 ∧
             p₂.1 * u + p₂.2.1 * y + p₂.2.2.1 * s = p₂.2.2.2)) := by
    let det2p : (ℝ × ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ × ℝ) → ℝ :=
      fun p₁ p₂ => p₁.1 * p₂.2.1 - p₂.1 * p₁.2.1
    let u0_pair : (ℝ × ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ × ℝ) → ℝ :=
      fun p₁ p₂ => (p₁.2.2.2 * p₂.2.1 - p₂.2.2.2 * p₁.2.1) / det2p p₁ p₂
    let wu_pair : (ℝ × ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ × ℝ) → ℝ :=
      fun p₁ p₂ => ((-p₁.2.2.1) * p₂.2.1 - (-p₂.2.2.1) * p₁.2.1) / det2p p₁ p₂

    let v2_pos_u : List ℝ :=
      planes₃.flatMap fun p₁ =>
        planes₃.filterMap fun p₂ =>
          if det2p p₁ p₂ ≠ 0 ∧ 0 < u0_pair p₁ p₂ then some (u0_pair p₁ p₂) else none

    have hv2_pos : ∀ x ∈ v2_pos_u, 0 < x := by
      intro x hx
      rcases List.mem_flatMap.mp hx with ⟨p₁, _, hx₂⟩
      rcases List.mem_filterMap.mp hx₂ with ⟨p₂, _, hif⟩
      split_ifs at hif with hcond
      injection hif with hEq; rw [← hEq]; exact hcond.2

    let u_min : ℝ := v2_pos_u.foldr min (ρ₀ / 4)
    obtain ⟨hu_min_pos, hu_min_le_ρ04, hu_min_le_mem⟩ :=
      hFoldr_min v2_pos_u (ρ₀ / 4) (by linarith only [hρ₀.1]) hv2_pos

    let u_hi_half : ℝ := u_min / 2
    have hu_hi_pos : 0 < u_hi_half := by dsimp [u_hi_half]; linarith only [hu_min_pos]
    have hu_hi_le_ρ04 : u_hi_half ≤ ρ₀ / 4 := by
      dsimp [u_hi_half]; linarith only [hu_min_pos, hu_min_le_ρ04]
    have hu_hi_le_ρ0 : u_hi_half ≤ ρ₀ := by linarith only [hu_hi_le_ρ04, hρ₀.1]

    let B₃ : Set (ℝ × (ℝ × ℝ)) :=
      Set.Icc (0 : ℝ) ρ₀ ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-ε₀) ε₀)
    let ζ : ℝ × (ℝ × ℝ) → ℝ :=
      fun p => σ_side * (Φ₂₁ (Ψ_coord p.1 p.2.1 p.2.2)) 2

    have hCompact_B3 : IsCompact B₃ :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hMaps_Ψ_B3 : Set.MapsTo (fun p : ℝ × (ℝ × ℝ) => Ψ_coord p.1 p.2.1 p.2.2) B₃ X₂ := by
      rintro ⟨u, y, s⟩ ⟨hu, hy, hs⟩; exact hΨ_in_X2 hu hy hs
    have hCont_ζ : ContinuousOn ζ B₃ :=
      ((hCont_coord 2).comp_continuousOn
        (hCont_Φ.comp hCont_Ψ_prod.continuousOn hMaps_Ψ_B3)).const_smul σ_side

    let R_hi : Set (ℝ × ℝ) := Set.Icc u_hi_half ρ₀ ×ˢ Set.Icc (-1 : ℝ) 1
    have hCompact_Rhi : IsCompact R_hi := isCompact_Icc.prod isCompact_Icc
    have hNonempty_Rhi : R_hi.Nonempty :=
      ⟨(u_hi_half, 0), ⟨le_rfl, hu_hi_le_ρ0⟩, ⟨by norm_num, by norm_num⟩⟩
    have hCont_ζ0 : ContinuousOn (fun q : ℝ × ℝ => ζ (q.1, (q.2, 0))) R_hi := by
      refine hCont_ζ.comp
        (continuous_fst.prodMk (continuous_snd.prodMk (continuous_const (y := (0 : ℝ))))).continuousOn ?_
      rintro ⟨u, y⟩ ⟨hu, hy⟩
      exact ⟨⟨le_trans (le_of_lt hu_hi_pos) hu.1, hu.2⟩, hy,
        ⟨by linarith only [hε₀], le_of_lt hε₀⟩⟩

    obtain ⟨qm_min, hqm_mem, hqm_isMin⟩ :=
      hCompact_Rhi.exists_isMinOn hNonempty_Rhi hCont_ζ0
    have hqm_min_le : ∀ p ∈ R_hi, ζ (qm_min.1, (qm_min.2, 0)) ≤ ζ (p.1, (p.2, 0)) :=
      isMinOn_iff.mp hqm_isMin

    let m_half : ℝ := ζ (qm_min.1, (qm_min.2, 0))
    have hm_half_pos : 0 < m_half := by
      have hu_qm : u_hi_half ≤ qm_min.1 ∧ qm_min.1 ≤ ρ₀ := hqm_mem.1
      have hy_qm : qm_min.2 ∈ Set.Icc (-1 : ℝ) 1 := hqm_mem.2
      have hcol : (-1 / 2 + σ * qm_min.1, qm_min.2) ∈ nobsCollar2D σ ρ₀ :=
        hΨ_col ⟨le_trans (le_of_lt hu_hi_pos) hu_qm.1, hu_qm.2⟩ hy_qm
      have hne : (-1 / 2 + σ * qm_min.1 : ℝ) ≠ -1 / 2 := by
        intro hEq
        have hmul : σ * qm_min.1 = 0 := by linarith only [hEq]
        rcases mul_eq_zero.mp hmul with hσ0 | hq0
        · exact hσ_ne hσ0
        · linarith only [hq0, hu_qm.1, hu_hi_pos]
      exact hSign_Φ₂₁ _ hcol hne

    let δ₀ : ℝ := min (m_half / 5) (η_in / 3)
    have hδ₀_pos : 0 < δ₀ := lt_min (by linarith only [hm_half_pos]) (by linarith only [hη_in])
    have hδ₀_le_m5 : 5 * δ₀ ≤ m_half := by
      have : δ₀ ≤ m_half / 5 := min_le_left _ _; linarith only [this]
    have hδ₀_le_η3 : δ₀ ≤ η_in / 3 := min_le_right _ _

    have hUC_ζ : UniformContinuousOn ζ B₃ :=
      hCompact_B3.uniformContinuousOn_of_continuous hCont_ζ
    obtain ⟨r_uc, hr_uc_pos, hr_uc_spec⟩ :=
      Metric.uniformContinuousOn_iff.mp hUC_ζ (δ₀ / 5) (by linarith only [hδ₀_pos])

    let u_lo_half : ℝ := min (r_uc / 2) (u_min / 4) / 2
    have hu_lo_pos : 0 < u_lo_half := by
      dsimp [u_lo_half]
      have : 0 < min (r_uc / 2) (u_min / 4) :=
        lt_min (by linarith only [hr_uc_pos]) (by linarith only [hu_min_pos])
      linarith only [this]
    have hu_lo_lt_hi : u_lo_half < u_hi_half := by
      have hle : min (r_uc / 2) (u_min / 4) ≤ u_min / 4 := min_le_right _ _
      dsimp [u_lo_half, u_hi_half]; linarith only [hle, hu_min_pos]
    have hu_lo_lt_ruc : u_lo_half < r_uc := by
      have hle : min (r_uc / 2) (u_min / 4) ≤ r_uc / 2 := min_le_left _ _
      dsimp [u_lo_half]; linarith only [hle, hr_uc_pos]

    let L_arr : List ℝ :=
      planes₃.flatMap fun p₁ =>
        planes₃.filterMap fun p₂ =>
          if det2p p₁ p₂ ≠ 0 then some (u_lo_half / (2 * (|wu_pair p₁ p₂| + 1))) else none

    have hL_arr_pos : ∀ x ∈ L_arr, 0 < x := by
      intro x hx
      rcases List.mem_flatMap.mp hx with ⟨p₁, _, hx₂⟩
      rcases List.mem_filterMap.mp hx₂ with ⟨p₂, _, hif⟩
      split_ifs at hif with hcond
      injection hif with hEq; rw [← hEq]
      exact div_pos hu_lo_pos (by linarith only [abs_nonneg (wu_pair p₁ p₂)])

    let ε_arr : ℝ := L_arr.foldr min 1
    obtain ⟨hε_arr_pos, _, hε_arr_le_mem⟩ := hFoldr_min L_arr 1 zero_lt_one hL_arr_pos

    let ε₁ : ℝ := min (min ε_arr (r_uc / 2)) (min ε₀ (min (δ₀ / 6) (ρ₀ / 3)))
    have hε₁_pos : 0 < ε₁ :=
      lt_min (lt_min hε_arr_pos (by linarith only [hr_uc_pos]))
        (lt_min hε₀ (lt_min (by linarith only [hδ₀_pos]) (by linarith only [hρ₀.1])))
    have hε₁_le_arr : ε₁ ≤ ε_arr := le_trans (min_le_left _ _) (min_le_left _ _)
    have hε₁_le_ruc2 : ε₁ ≤ r_uc / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hε₁_le_ε₀ : ε₁ ≤ ε₀ := le_trans (min_le_right _ _) (min_le_left _ _)
    have hε₁_le_δ06 : ε₁ ≤ δ₀ / 6 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hε₁_le_ρ03 : ε₁ ≤ ρ₀ / 3 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))

    refine ⟨δ₀, u_lo_half, u_hi_half, ε₁, hδ₀_pos, hδ₀_le_η3, hu_lo_pos, hu_lo_lt_hi,
      hu_hi_le_ρ04, hε₁_pos, hε₁_le_ε₀, hε₁_le_δ06, hε₁_le_ρ03, ?_, ?_⟩
    · intro q hq s hs
      let u := σ * (q.1 + 1 / 2)
      have hu_Icc : u ∈ Set.Icc (0 : ℝ) ρ₀ := ⟨hq.2.1, hq.2.2⟩
      have hy_Icc : q.2 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hq.1.2
      have hs_ε₀ : s ∈ Set.Icc (-ε₀) ε₀ :=
        ⟨by linarith only [hs.1, hε₁_le_ε₀], by linarith only [hs.2, hε₁_le_ε₀]⟩
      have hs_abs_lt : |s| < r_uc := by
        have habs : |s| ≤ ε₁ := abs_le.mpr hs
        linarith only [habs, hε₁_le_ruc2, hr_uc_pos]
      have hζ_eq : ζ (u, (q.2, s)) = σ_side * (Φ₂₁ (mkCubePt q s)) 2 := by
        dsimp [ζ]; rw [hΨ_of_q]
      constructor
      · intro hulo
        have hp_mem : (u, (q.2, s)) ∈ B₃ := ⟨hu_Icc, hy_Icc, hs_ε₀⟩
        have hp0_mem : ((0 : ℝ), (q.2, (0 : ℝ))) ∈ B₃ :=
          ⟨⟨le_rfl, le_of_lt hρ₀.1⟩, hy_Icc, ⟨by linarith only [hε₀], le_of_lt hε₀⟩⟩
        have hdist : dist (u, (q.2, s)) (0, (q.2, 0)) < r_uc := by
          rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
          dsimp only
          rw [sub_zero, sub_self, abs_zero, sub_zero, abs_of_nonneg hu_Icc.1]
          exact max_lt (lt_of_le_of_lt hulo hu_lo_lt_ruc) (max_lt hr_uc_pos hs_abs_lt)
        have hdiff : |ζ (u, (q.2, s)) - ζ (0, (q.2, 0))| < δ₀ / 5 := by
          simpa only [Real.dist_eq] using hr_uc_spec _ hp_mem _ hp0_mem hdist
        have hζ0 : ζ (0, (q.2, 0)) = 0 := by
          dsimp [ζ, Ψ_coord]
          rw [mul_zero, add_zero, hId_Φ₂₁ q.2 hy_Icc, hMk_2, mul_zero]
        rw [hζ0, sub_zero, hζ_eq] at hdiff
        linarith only [hdiff, hδ₀_pos]
      · intro huhi
        have hp_mem : (u, (q.2, s)) ∈ B₃ := ⟨hu_Icc, hy_Icc, hs_ε₀⟩
        have hp0_mem : (u, (q.2, (0 : ℝ))) ∈ B₃ :=
          ⟨hu_Icc, hy_Icc, ⟨by linarith only [hε₀], le_of_lt hε₀⟩⟩
        have hdist : dist (u, (q.2, s)) (u, (q.2, 0)) < r_uc := by
          rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
          dsimp only
          simp only [sub_self, abs_zero, sub_zero]
          exact max_lt hr_uc_pos (max_lt hr_uc_pos hs_abs_lt)
        have hdiff : |ζ (u, (q.2, s)) - ζ (u, (q.2, 0))| < δ₀ / 5 := by
          simpa only [Real.dist_eq] using hr_uc_spec _ hp_mem _ hp0_mem hdist
        have hge_m : m_half ≤ ζ (u, (q.2, 0)) :=
          hqm_min_le (u, q.2) ⟨⟨huhi, hu_Icc.2⟩, hy_Icc⟩
        have hlo := (abs_lt.mp hdiff).1
        rw [hζ_eq] at hlo
        linarith only [hlo, hge_m, hδ₀_le_m5, hδ₀_pos]
    · rintro p₁ hp₁ p₂ hp₂ hdet s hs u hu y ⟨heq₁, heq₂⟩
      have hdet' : det2p p₁ p₂ ≠ 0 := hdet
      have hCramer : u = u0_pair p₁ p₂ + s * wu_pair p₁ p₂ := by
        have hlin : u * det2p p₁ p₂ =
            (p₁.2.2.2 * p₂.2.1 - p₂.2.2.2 * p₁.2.1) +
              s * ((-p₁.2.2.1) * p₂.2.1 - (-p₂.2.2.1) * p₁.2.1) := by
          dsimp [det2p]; linear_combination p₂.2.1 * heq₁ - p₁.2.1 * heq₂
        dsimp [u0_pair, wu_pair]
        rw [← mul_div_assoc, ← add_div, eq_div_iff hdet']
        exact hlin
      have hstep_mem : u_lo_half / (2 * (|wu_pair p₁ p₂| + 1)) ∈ L_arr := by
        refine List.mem_flatMap.mpr ⟨p₁, hp₁, List.mem_filterMap.mpr ⟨p₂, hp₂, ?_⟩⟩
        simp [hdet']
      have hε₁_le_step : ε₁ ≤ u_lo_half / (2 * (|wu_pair p₁ p₂| + 1)) :=
        le_trans hε₁_le_arr (hε_arr_le_mem _ hstep_mem)
      have hden_pos : 0 < 2 * (|wu_pair p₁ p₂| + 1) := by
        linarith only [abs_nonneg (wu_pair p₁ p₂)]
      have hmul_le : ε₁ * (2 * (|wu_pair p₁ p₂| + 1)) ≤ u_lo_half :=
        (le_div_iff₀ hden_pos).mp hε₁_le_step
      have hs_abs : |s| ≤ ε₁ := abs_le.mpr hs
      have hsw_abs : |s * wu_pair p₁ p₂| < u_lo_half / 2 := by
        rw [abs_mul]
        have hnn1 : 0 ≤ |s| := abs_nonneg s
        have hnn2 : 0 ≤ |wu_pair p₁ p₂| := abs_nonneg _
        nlinarith only [hmul_le, hs_abs, hε₁_pos, hu_lo_pos, hnn1, hnn2]
      rcases abs_lt.mp hsw_abs with ⟨hsw_lo, hsw_hi⟩
      by_cases hu0_pos : 0 < u0_pair p₁ p₂
      · have hu0_mem : u0_pair p₁ p₂ ∈ v2_pos_u := by
          refine List.mem_flatMap.mpr ⟨p₁, hp₁, List.mem_filterMap.mpr ⟨p₂, hp₂, ?_⟩⟩
          simp [hdet', hu0_pos]
        have hu0_ge : u_min ≤ u0_pair p₁ p₂ := hu_min_le_mem _ hu0_mem
        have hu_hi := hu.2
        dsimp [u_hi_half] at hu_hi hu_lo_lt_hi
        linarith only [hCramer, hu0_ge, hsw_lo, hu_hi, hu_lo_lt_hi, hu_lo_pos]
      · have hu0_le : u0_pair p₁ p₂ ≤ 0 := not_lt.mp hu0_pos
        have hu_lo := hu.1
        linarith only [hCramer, hu0_le, hsw_hi, hu_lo, hu_lo_pos]

  obtain ⟨δ₀, u_lo_half, u_hi_half, ε₁, hδ₀_pos, hδ₀_le_η3, hu_lo_pos, hu_lo_lt_hi,
    hu_hi_le_ρ04, hε₁_pos, hε₁_le_ε₀, hε₁_le_δ06, hε₁_le_ρ03, hOuter_ε₁, hNo_inter⟩ := hStage1

  let u_mid : ℝ := (u_lo_half + u_hi_half) / 2
  have hu_mid_Ioo : u_mid ∈ Set.Ioo u_lo_half u_hi_half :=
    ⟨by dsimp [u_mid]; linarith only [hu_lo_lt_hi],
     by dsimp [u_mid]; linarith only [hu_lo_lt_hi]⟩
  have hu_mid_Icc : u_mid ∈ Set.Icc u_lo_half u_hi_half :=
    ⟨le_of_lt hu_mid_Ioo.1, le_of_lt hu_mid_Ioo.2⟩
  have hu_clean_sub : ∀ {u : ℝ}, u ∈ Set.Icc u_lo_half u_hi_half → u ∈ Set.Icc (0 : ℝ) ρ₀ :=
    fun hu => ⟨by linarith only [hu.1, hu_lo_pos],
               by linarith only [hu.2, hu_hi_le_ρ04, hρ₀.1]⟩

  
  have hPlane_line_iff : ∀ (p : ℝ × ℝ × ℝ × ℝ), p.2.1 ≠ 0 → ∀ u y s : ℝ,
      y = (-p.1 / p.2.1) * u + (p.2.2.2 - p.2.2.1 * s) / p.2.1 ↔
        p.1 * u + p.2.1 * y + p.2.2.1 * s = p.2.2.2 := by
    intro p hb u y s
    rw [div_mul_eq_mul_div, ← add_div, eq_div_iff hb]
    constructor <;> intro h <;> linarith only [h]

  have hAct_of_lt1 : ∀ p ∈ planes₃, p.2.1 ≠ 0 →
      ∀ s ∈ Set.Icc (-ε₁) ε₁, ∀ u' ∈ Set.Icc u_lo_half u_hi_half,
      |(-p.1 / p.2.1) * u' + (p.2.2.2 - p.2.2.1 * s) / p.2.1| < 1 →
      |(-p.1 / p.2.1) * u_mid + (p.2.2.2 - p.2.2.1 * s) / p.2.1| ≤ 1 := by
    intro p hp hb s hs u' hu' hlt
    let α := -p.1 / p.2.1
    let β := (p.2.2.2 - p.2.2.1 * s) / p.2.1
    change |α * u' + β| < 1 at hlt
    change |α * u_mid + β| ≤ 1
    by_contra hgt
    have hgt' : 1 < |α * u_mid + β| := not_le.mp hgt
    rcases abs_lt.mp hlt with ⟨hy'_lo, hy'_hi⟩
    rcases lt_abs.mp hgt' with hym_hi | hym_lo
    · have hdiff_pos : 0 < (α * u_mid + β) - (α * u' + β) := by linarith only [hy'_hi, hym_hi]
      have hα_ne : α ≠ 0 := by
        intro h0; rw [h0] at hdiff_pos; linarith only [hdiff_pos]
      have hp1_ne : p.1 ≠ 0 := by
        intro h0; apply hα_ne; dsimp [α]; rw [h0, neg_zero, zero_div]
      let θ := (1 - (α * u' + β)) / ((α * u_mid + β) - (α * u' + β))
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith only [hy'_hi]) (le_of_lt hdiff_pos)
      have hθ1 : θ ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith only [hym_hi])
      let u'' := (1 - θ) * u' + θ * u_mid
      have hu'' : u'' ∈ Set.Icc u_lo_half u_hi_half :=
        ⟨by dsimp [u'']; nlinarith only [hθ0, hθ1, hu'.1, hu_mid_Icc.1],
         by dsimp [u'']; nlinarith only [hθ0, hθ1, hu'.2, hu_mid_Icc.2]⟩
      have hy'' : (1 : ℝ) = α * u'' + β := by
        have hmul : θ * ((α * u_mid + β) - (α * u' + β)) = 1 - (α * u' + β) :=
          div_mul_cancel₀ _ (ne_of_gt hdiff_pos)
        dsimp [u'']; linear_combination -hmul
      have hp_eq := (hPlane_line_iff p hb u'' 1 s).mp hy''
      exact hNo_inter p hp (0, 1, 0, 1) hp_top_mem (by simp [hp1_ne]) s hs u'' hu'' 1
        ⟨hp_eq, by ring⟩
    · have hym_lt : α * u_mid + β < -1 := by linarith only [hym_lo]
      have hdiff_pos : 0 < (α * u' + β) - (α * u_mid + β) := by linarith only [hy'_lo, hym_lt]
      have hα_ne : α ≠ 0 := by
        intro h0; rw [h0] at hdiff_pos; linarith only [hdiff_pos]
      have hp1_ne : p.1 ≠ 0 := by
        intro h0; apply hα_ne; dsimp [α]; rw [h0, neg_zero, zero_div]
      let θ := ((α * u' + β) - (-1)) / ((α * u' + β) - (α * u_mid + β))
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith only [hy'_lo]) (le_of_lt hdiff_pos)
      have hθ1 : θ ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith only [hym_lt])
      let u'' := (1 - θ) * u' + θ * u_mid
      have hu'' : u'' ∈ Set.Icc u_lo_half u_hi_half :=
        ⟨by dsimp [u'']; nlinarith only [hθ0, hθ1, hu'.1, hu_mid_Icc.1],
         by dsimp [u'']; nlinarith only [hθ0, hθ1, hu'.2, hu_mid_Icc.2]⟩
      have hy'' : (-1 : ℝ) = α * u'' + β := by
        have hmul : θ * ((α * u' + β) - (α * u_mid + β)) = (α * u' + β) - (-1) :=
          div_mul_cancel₀ _ (ne_of_gt hdiff_pos)
        dsimp [u'']; linear_combination hmul
      have hp_eq := (hPlane_line_iff p hb u'' (-1) s).mp hy''
      exact hNo_inter p hp (0, 1, 0, -1) hp_bot_mem (by simp [hp1_ne]) s hs u'' hu'' (-1)
        ⟨hp_eq, by ring⟩

  
  
  
  have hStage2 : ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧
      (∀ s₁ ∈ Set.Icc (-ε₁) ε₁, ∀ s₂ ∈ Set.Icc (-ε₁) ε₁,
       ∀ c ∈ Set.Icc (δ₀ / 2) (3 * δ₀ / 2),
       ∀ q ∈ nobsCollar2D σ ρ₀,
       ∀ u₁_bot ∈ Set.Ioo u_lo_half u_hi_half,
         0 < κ * (s₁ - s₂) →
         σ * (q.1 + 1 / 2) ∈ Set.Ioo u_lo_half u_hi_half →
         σ_side * (Φ₂₁ (mkCubePt q s₂)) 2 = c →
         σ_side * (Φ₂₁ (mkCubePt (-1 / 2 + σ * u₁_bot, -1) s₁)) 2 = c →
         ∃ ps₂ : List (ℝ × ℝ),
           2 ≤ ps₂.length ∧
           ((Φ₂₁ (mkCubePt q s₂)) 0, (Φ₂₁ (mkCubePt q s₂)) 1) ∈ polyArcSet2D ps₂ ∧
           (∀ w ∈ polyArcSet2D ps₂,
             ∃ q' : ℝ × ℝ, mkCubePt q' s₂ ∈ X₂ ∧ Φ₂₁ (mkCubePt q' s₂) = mkCubePt w (σ_side * c)) ∧
           (ps₂.getD 0 (0, 0)).1 < (Φ₂₁ (mkCubePt (-1 / 2 + σ * u₁_bot, -1) s₁)) 0 ∧
           (∀ j : Fin (ps₂.length - 1), ∀ α ∈ Set.Icc (0 : ℝ) 1,
             let w := (1 - α) • ps₂.getD j.val (0, 0) + α • ps₂.getD (j.val + 1) (0, 0)
             w.1 ≤ 3 / 4 ∧ |w.2| ≤ 1 ∧
             (w.2 = -σ_ori ↔ (j.val = 0 ∧ α = 0)) ∧
             (w.2 = σ_ori ↔ (j.val + 1 = ps₂.length - 1 ∧ α = 1)))) := by
    
    have hTrap2D : ∀ s ∈ Set.Icc (-ε₁) ε₁,
        ∃ (M : ℕ) (L_fn : Fin (M + 1) → ℝ × ℝ) (A_fn2 : Fin M → (R3 →ᵃ[ℝ] R3)),
          1 ≤ M ∧
          L_fn ⟨0, by omega⟩ = (0, -1) ∧
          L_fn ⟨M, by omega⟩ = (0, 1) ∧
          (∀ j : ℕ, (hj : j < M) → ∀ u ∈ Set.Icc u_lo_half u_hi_half,
            (L_fn ⟨j, by omega⟩).1 * u + (L_fn ⟨j, by omega⟩).2 <
              (L_fn ⟨j + 1, by omega⟩).1 * u + (L_fn ⟨j + 1, by omega⟩).2) ∧
          (∀ j : Fin M, ∀ u ∈ Set.Icc u_lo_half u_hi_half, ∀ y : ℝ,
            (L_fn ⟨j.val, by omega⟩).1 * u + (L_fn ⟨j.val, by omega⟩).2 ≤ y →
            y ≤ (L_fn ⟨j.val + 1, by omega⟩).1 * u + (L_fn ⟨j.val + 1, by omega⟩).2 →
            Ψ_coord u y s ∈ X₂ ∧ Φ₂₁ (Ψ_coord u y s) = (A_fn2 j) (Ψ_coord u y s)) := by
      intro s hs
      let raw_s : Finset (ℝ × ℝ) :=
        ((planes₃.filter (fun p => decide (p.2.1 ≠ 0))).map
          (fun p => (-p.1 / p.2.1, (p.2.2.2 - p.2.2.1 * s) / p.2.1))).toFinset
      let ev2 : ℝ × ℝ → ℝ := fun L => L.1 * u_mid + L.2
      let S_lines : Finset (ℝ × ℝ) := raw_s.filter (fun L => |ev2 L| ≤ 1)

      have hRaw_unpack : ∀ L ∈ raw_s, ∃ p ∈ planes₃,
          p.2.1 ≠ 0 ∧ L = (-p.1 / p.2.1, (p.2.2.2 - p.2.2.1 * s) / p.2.1) := by
        intro L hL
        rcases List.mem_map.mp (List.mem_toFinset.mp hL) with ⟨p, hp_f, hEq⟩
        rcases List.mem_filter.mp hp_f with ⟨hp_mem, hb_dec⟩
        exact ⟨p, hp_mem, of_decide_eq_true hb_dec, hEq.symm⟩

      have hBot_S : ((0 : ℝ), (-1 : ℝ)) ∈ S_lines := by
        refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr
          ⟨(0, 1, 0, -1), List.mem_filter.mpr
            ⟨hp_bot_mem, decide_eq_true (by norm_num : ((0 : ℝ), (1 : ℝ), (0 : ℝ), (-1 : ℝ)).2.1 ≠ 0)⟩,
            by norm_num⟩), ?_⟩
        dsimp [ev2]; norm_num

      have hTop_S : ((0 : ℝ), (1 : ℝ)) ∈ S_lines := by
        refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr
          ⟨(0, 1, 0, 1), List.mem_filter.mpr
            ⟨hp_top_mem, decide_eq_true (by norm_num : ((0 : ℝ), (1 : ℝ), (0 : ℝ), (1 : ℝ)).2.1 ≠ 0)⟩,
            by norm_num⟩), ?_⟩
        dsimp [ev2]; norm_num

      have hNoCross_raw : ∀ L₁ ∈ raw_s, ∀ L₂ ∈ raw_s, ∀ u ∈ Set.Icc u_lo_half u_hi_half,
          L₁.1 * u + L₁.2 = L₂.1 * u + L₂.2 → L₁ = L₂ := by
        intro L₁ hL₁ L₂ hL₂ u hu hEq
        obtain ⟨p₁, hp₁, hb₁, rfl⟩ := hRaw_unpack L₁ hL₁
        obtain ⟨p₂, hp₂, hb₂, rfl⟩ := hRaw_unpack L₂ hL₂
        let y := (-p₁.1 / p₁.2.1) * u + (p₁.2.2.2 - p₁.2.2.1 * s) / p₁.2.1
        have heq₁ : p₁.1 * u + p₁.2.1 * y + p₁.2.2.1 * s = p₁.2.2.2 :=
          (hPlane_line_iff p₁ hb₁ u y s).mp rfl
        have heq₂ : p₂.1 * u + p₂.2.1 * y + p₂.2.2.1 * s = p₂.2.2.2 :=
          (hPlane_line_iff p₂ hb₂ u y s).mp hEq
        have hα_eq : -p₁.1 / p₁.2.1 = -p₂.1 / p₂.2.1 := by
          by_contra hne
          have hdet : p₁.1 * p₂.2.1 - p₂.1 * p₁.2.1 ≠ 0 := by
            intro h0; apply hne
            rw [div_eq_div_iff hb₁ hb₂]; linarith only [h0]
          exact hNo_inter p₁ hp₁ p₂ hp₂ hdet s hs u hu y ⟨heq₁, heq₂⟩
        have hβ_eq : (p₁.2.2.2 - p₁.2.2.1 * s) / p₁.2.1 =
            (p₂.2.2.2 - p₂.2.2.1 * s) / p₂.2.1 := by
          dsimp only at hEq; rw [hα_eq] at hEq; linarith only [hEq]
        exact Prod.ext hα_eq hβ_eq

      have hInj_ev2 : Set.InjOn ev2 (S_lines : Set (ℝ × ℝ)) := fun L₁ h₁ L₂ h₂ hEq =>
        hNoCross_raw L₁ (Finset.mem_filter.mp h₁).1 L₂ (Finset.mem_filter.mp h₂).1
          u_mid hu_mid_Icc hEq

      have hLt_of_ev2 : ∀ L₁ ∈ S_lines, ∀ L₂ ∈ S_lines, ev2 L₁ < ev2 L₂ →
          ∀ u ∈ Set.Icc u_lo_half u_hi_half, L₁.1 * u + L₁.2 < L₂.1 * u + L₂.2 := by
        intro L₁ h₁ L₂ h₂ hlt_mid u hu
        by_contra hnot
        have hle : L₂.1 * u + L₂.2 ≤ L₁.1 * u + L₁.2 := not_lt.mp hnot
        let g_mid := ev2 L₂ - ev2 L₁
        let g_u := (L₂.1 * u + L₂.2) - (L₁.1 * u + L₁.2)
        have hg_mid_pos : 0 < g_mid := by dsimp [g_mid]; linarith only [hlt_mid]
        have hden_pos : 0 < g_mid - g_u := by dsimp [g_u]; linarith only [hg_mid_pos, hle]
        let θ := g_mid / (g_mid - g_u)
        have hθ0 : 0 ≤ θ := div_nonneg (le_of_lt hg_mid_pos) (le_of_lt hden_pos)
        have hθ1 : θ ≤ 1 := (div_le_one hden_pos).mpr (by dsimp [g_u]; linarith only [hle])
        let u' := (1 - θ) * u_mid + θ * u
        have hu' : u' ∈ Set.Icc u_lo_half u_hi_half :=
          ⟨by dsimp [u']; nlinarith only [hθ0, hθ1, hu_mid_Icc.1, hu.1],
           by dsimp [u']; nlinarith only [hθ0, hθ1, hu_mid_Icc.2, hu.2]⟩
        have hEq_u' : L₁.1 * u' + L₁.2 = L₂.1 * u' + L₂.2 := by
          have hmul : θ * (g_mid - g_u) = g_mid := div_mul_cancel₀ _ (ne_of_gt hden_pos)
          dsimp [u', g_mid, g_u, ev2] at hmul ⊢; linear_combination hmul
        have hL_eq := hNoCross_raw L₁ (Finset.mem_filter.mp h₁).1
          L₂ (Finset.mem_filter.mp h₂).1 u' hu' hEq_u'
        rw [hL_eq] at hlt_mid; exact lt_irrefl _ hlt_mid

      let V_s : Finset ℝ := S_lines.image ev2
      have hm1_V : (-1 : ℝ) ∈ V_s :=
        Finset.mem_image.mpr ⟨(0, -1), hBot_S, by dsimp [ev2]; ring⟩
      have hp1_V : (1 : ℝ) ∈ V_s :=
        Finset.mem_image.mpr ⟨(0, 1), hTop_S, by dsimp [ev2]; ring⟩
      have hcard_V : 2 ≤ V_s.card := by
        have hsub : ({(-1 : ℝ), 1} : Finset ℝ) ⊆ V_s := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact hm1_V
          · rw [Finset.mem_singleton.mp hx1]; exact hp1_V
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_pair (by norm_num)] at hc

      let M : ℕ := V_s.card - 1
      have hM_pos : 1 ≤ M := by dsimp [M]; omega
      have hV_card_eq : V_s.card = M + 1 := by dsimp [M]; omega
      let iso : Fin (M + 1) ≃o V_s := V_s.orderIsoOfFin hV_card_eq

      let L_fn : Fin (M + 1) → ℝ × ℝ := fun i =>
        Classical.choose (Finset.mem_image.mp (iso i).2)
      have hL_spec : ∀ i : Fin (M + 1), L_fn i ∈ S_lines ∧ ev2 (L_fn i) = (iso i).val :=
        fun i => Classical.choose_spec (Finset.mem_image.mp (iso i).2)

      have hV_bounds : ∀ v ∈ V_s, -1 ≤ v ∧ v ≤ 1 := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨L, hL, rfl⟩
        exact abs_le.mp (Finset.mem_filter.mp hL).2

      have hL0_eq : L_fn ⟨0, by omega⟩ = (0, -1) := by
        let i0 : Fin (M + 1) := ⟨0, by omega⟩
        change L_fn i0 = (0, -1)
        apply hInj_ev2 (hL_spec i0).1 hBot_S
        have hge : -1 ≤ (iso i0).val := (hV_bounds _ (iso i0).2).1
        let idx_m1 := iso.symm ⟨-1, hm1_V⟩
        have hle : (iso i0).val ≤ (iso idx_m1).val :=
          iso.monotone (Nat.zero_le idx_m1.val)
        have hiso_m1 : (iso idx_m1).val = -1 :=
          congrArg Subtype.val (iso.apply_symm_apply ⟨-1, hm1_V⟩)
        rw [hiso_m1] at hle
        have hev_eq : (iso i0).val = -1 := le_antisymm hle hge
        rw [(hL_spec i0).2, hev_eq]
        dsimp [ev2]; ring

      have hLM_eq : L_fn ⟨M, by omega⟩ = (0, 1) := by
        let iM : Fin (M + 1) := ⟨M, by omega⟩
        change L_fn iM = (0, 1)
        apply hInj_ev2 (hL_spec iM).1 hTop_S
        have hle : (iso iM).val ≤ 1 := (hV_bounds _ (iso iM).2).2
        let idx_p1 := iso.symm ⟨1, hp1_V⟩
        have hge : (iso idx_p1).val ≤ (iso iM).val :=
          iso.monotone (Nat.le_of_lt_succ idx_p1.isLt)
        have hiso_p1 : (iso idx_p1).val = 1 :=
          congrArg Subtype.val (iso.apply_symm_apply ⟨1, hp1_V⟩)
        rw [hiso_p1] at hge
        have hev_eq : (iso iM).val = 1 := le_antisymm hle hge
        rw [(hL_spec iM).2, hev_eq]
        dsimp [ev2]; ring

      have hOrd_step : ∀ j : ℕ, (hj : j < M) → ∀ u ∈ Set.Icc u_lo_half u_hi_half,
          (L_fn ⟨j, by omega⟩).1 * u + (L_fn ⟨j, by omega⟩).2 <
            (L_fn ⟨j + 1, by omega⟩).1 * u + (L_fn ⟨j + 1, by omega⟩).2 := by
        intro j hj u hu
        refine hLt_of_ev2 _ (hL_spec _).1 _ (hL_spec _).1 ?_ u hu
        rw [(hL_spec _).2, (hL_spec _).2]
        exact iso.strictMono (show (⟨j, by omega⟩ : Fin (M + 1)) < ⟨j + 1, by omega⟩ by
          change j < j + 1; omega)

      have hOrd_le : ∀ a b : Fin (M + 1), a ≤ b → ∀ u ∈ Set.Icc u_lo_half u_hi_half,
          (L_fn a).1 * u + (L_fn a).2 ≤ (L_fn b).1 * u + (L_fn b).2 := by
        intro a b hab u hu
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · refine le_of_lt (hLt_of_ev2 _ (hL_spec a).1 _ (hL_spec b).1 ?_ u hu)
          rw [(hL_spec a).2, (hL_spec b).2]
          exact iso.strictMono hlt

      have hChamber_ex : ∀ j : Fin M, ∃ A_j : R3 →ᵃ[ℝ] R3,
          ∀ u ∈ Set.Icc u_lo_half u_hi_half, ∀ y : ℝ,
            (L_fn ⟨j.val, by omega⟩).1 * u + (L_fn ⟨j.val, by omega⟩).2 ≤ y →
            y ≤ (L_fn ⟨j.val + 1, by omega⟩).1 * u + (L_fn ⟨j.val + 1, by omega⟩).2 →
            Ψ_coord u y s ∈ X₂ ∧ Φ₂₁ (Ψ_coord u y s) = A_j (Ψ_coord u y s) := by
        intro j
        let j0 : Fin (M + 1) := ⟨j.val, by omega⟩
        let j1 : Fin (M + 1) := ⟨j.val + 1, by omega⟩
        have hlt_mid : ev2 (L_fn j0) < ev2 (L_fn j1) := hOrd_step j.val j.isLt u_mid hu_mid_Icc
        let y_c : ℝ := (ev2 (L_fn j0) + ev2 (L_fn j1)) / 2
        have hyc_gt : (L_fn j0).1 * u_mid + (L_fn j0).2 < y_c := by
          dsimp [y_c, ev2] at hlt_mid ⊢; linarith only [hlt_mid]
        have hyc_lt : y_c < (L_fn j1).1 * u_mid + (L_fn j1).2 := by
          dsimp [y_c, ev2] at hlt_mid ⊢; linarith only [hlt_mid]
        have hyc_Icc : y_c ∈ Set.Icc (-1 : ℝ) 1 := by
          have h0 := hOrd_le ⟨0, by omega⟩ j0 (Nat.zero_le _) u_mid hu_mid_Icc
          have h1 := hOrd_le j1 ⟨M, by omega⟩ (Nat.le_of_lt_succ j1.isLt) u_mid hu_mid_Icc
          rw [hL0_eq] at h0; rw [hLM_eq] at h1
          exact ⟨by linarith only [h0, hyc_gt], by linarith only [hyc_lt, h1]⟩
        have hs_ε₀ : s ∈ Set.Icc (-ε₀) ε₀ :=
          ⟨by linarith only [hs.1, hε₁_le_ε₀], by linarith only [hs.2, hε₁_le_ε₀]⟩
        have hxc_X2 : Ψ_coord u_mid y_c s ∈ X₂ :=
          hΨ_in_X2 (hu_clean_sub hu_mid_Icc) hyc_Icc hs_ε₀
        have hxc_part : ∃ H ∈ cells_Φ, Ψ_coord u_mid y_c s ∈ polyCellSet H := by
          rw [hPart_Φ.2.2] at hxc_X2; exact hxc_X2
        obtain ⟨H_j, hH_j_mem, hxc_Hj⟩ := hxc_part
        obtain ⟨A_j, hAj_eq⟩ := hAff_Φ H_j hH_j_mem
        refine ⟨A_j, ?_⟩
        intro u hu y hylo hyhi
        have hy_Icc : y ∈ Set.Icc (-1 : ℝ) 1 := by
          have h0 := hOrd_le ⟨0, by omega⟩ j0 (Nat.zero_le _) u hu
          have h1 := hOrd_le j1 ⟨M, by omega⟩ (Nat.le_of_lt_succ j1.isLt) u hu
          rw [hL0_eq] at h0; rw [hLM_eq] at h1
          exact ⟨by linarith only [h0, hylo], by linarith only [hyhi, h1]⟩
        have hx_X2 : Ψ_coord u y s ∈ X₂ := hΨ_in_X2 (hu_clean_sub hu) hy_Icc hs_ε₀
        refine ⟨hx_X2, hAj_eq ?_⟩
        intro nd hnd
        rw [hInner_Ψ]
        let p : ℝ × ℝ × ℝ × ℝ := (σ * nd.1 0, nd.1 1, nd.1 2, nd.2 + (1 / 2) * nd.1 0)
        have hp_mem : p ∈ planes₃ := hCell_plane_mem H_j hH_j_mem nd hnd
        have hcenter_le : p.1 * u_mid + p.2.1 * y_c + p.2.2.1 * s ≤ p.2.2.2 :=
          (hInner_Ψ nd.1 nd.2 u_mid y_c s).mp (hxc_Hj nd hnd)
        
        have hOpen_le : ∀ u' y' : ℝ,
            u_lo_half < u' → u' < u_hi_half →
            (L_fn j0).1 * u' + (L_fn j0).2 < y' →
            y' < (L_fn j1).1 * u' + (L_fn j1).2 →
            p.1 * u' + p.2.1 * y' + p.2.2.1 * s ≤ p.2.2.2 := by
          intro u' y' hu'1 hu'2 hy'1 hy'2
          by_contra hgt
          have hE1 : 0 < (p.1 * u' + p.2.1 * y' + p.2.2.1 * s) - p.2.2.2 := by
            linarith only [not_le.mp hgt]
          let E0 := p.2.2.2 - (p.1 * u_mid + p.2.1 * y_c + p.2.2.1 * s)
          let E1 := (p.1 * u' + p.2.1 * y' + p.2.2.1 * s) - p.2.2.2
          have hE0 : 0 ≤ E0 := by dsimp [E0]; linarith only [hcenter_le]
          have hden : 0 < E0 + E1 := by linarith only [hE0, hE1]
          let θ := E0 / (E0 + E1)
          have hθ0 : 0 ≤ θ := div_nonneg hE0 (le_of_lt hden)
          have hθ1 : θ < 1 := (div_lt_one hden).mpr (by linarith only [hE1])
          let u'' := (1 - θ) * u_mid + θ * u'
          let y'' := (1 - θ) * y_c + θ * y'
          have hu''_lo : u_lo_half < u'' := by
            dsimp [u'']; nlinarith only [hθ0, hθ1, hu_mid_Ioo.1, hu'1]
          have hu''_hi : u'' < u_hi_half := by
            dsimp [u'']; nlinarith only [hθ0, hθ1, hu_mid_Ioo.2, hu'2]
          have hu''_Icc : u'' ∈ Set.Icc u_lo_half u_hi_half := ⟨le_of_lt hu''_lo, le_of_lt hu''_hi⟩
          have hy''_lo : (L_fn j0).1 * u'' + (L_fn j0).2 < y'' := by
            dsimp [u'', y'']; nlinarith only [hθ0, hθ1, hyc_gt, hy'1]
          have hy''_hi : y'' < (L_fn j1).1 * u'' + (L_fn j1).2 := by
            dsimp [u'', y'']; nlinarith only [hθ0, hθ1, hyc_lt, hy'2]
          have hp_zero : p.1 * u'' + p.2.1 * y'' + p.2.2.1 * s = p.2.2.2 := by
            have hmul : θ * (E0 + E1) = E0 := div_mul_cancel₀ _ (ne_of_gt hden)
            dsimp [u'', y'', E0, E1] at hmul ⊢; linear_combination hmul
          by_cases hb0 : p.2.1 = 0
          · by_cases ha0 : p.1 = 0
            · rw [ha0, hb0] at hE1 hcenter_le; linarith only [hE1, hcenter_le]
            · rw [hb0, zero_mul, add_zero] at hp_zero
              exact hNo_inter p hp_mem (0, 1, 0, -1) hp_bot_mem (by simp [ha0]) s hs u'' hu''_Icc (-1)
                ⟨by rw [hb0]; linarith only [hp_zero], by ring⟩
          · let L_p : ℝ × ℝ := (-p.1 / p.2.1, (p.2.2.2 - p.2.2.1 * s) / p.2.1)
            have hy''_eq : y'' = L_p.1 * u'' + L_p.2 :=
              (hPlane_line_iff p hb0 u'' y'' s).mpr hp_zero
            have hy''_abs_lt : |L_p.1 * u'' + L_p.2| < 1 := by
              rw [← hy''_eq]
              have h0 := hOrd_le ⟨0, by omega⟩ j0 (Nat.zero_le _) u'' hu''_Icc
              have h1 := hOrd_le j1 ⟨M, by omega⟩ (Nat.le_of_lt_succ j1.isLt) u'' hu''_Icc
              rw [hL0_eq] at h0; rw [hLM_eq] at h1
              exact abs_lt.mpr ⟨by linarith only [h0, hy''_lo], by linarith only [hy''_hi, h1]⟩
            have hact_mid : |ev2 L_p| ≤ 1 :=
              hAct_of_lt1 p hp_mem hb0 s hs u'' hu''_Icc hy''_abs_lt
            have hLp_S : L_p ∈ S_lines := by
              refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr
                ⟨p, List.mem_filter.mpr ⟨hp_mem, decide_eq_true hb0⟩, rfl⟩), hact_mid⟩
            have hLp_V : ev2 L_p ∈ V_s := Finset.mem_image_of_mem ev2 hLp_S
            let idx := iso.symm ⟨ev2 L_p, hLp_V⟩
            have hLp_eq : L_p = L_fn idx := by
              apply hInj_ev2 hLp_S (hL_spec idx).1
              rw [(hL_spec idx).2]
              exact (congrArg Subtype.val (iso.apply_symm_apply ⟨ev2 L_p, hLp_V⟩)).symm
            by_cases hle_j : idx.val ≤ j.val
            · have hle_u := hOrd_le idx j0 hle_j u'' hu''_Icc
              rw [← hLp_eq, ← hy''_eq] at hle_u
              linarith only [hle_u, hy''_lo]
            · have hge_j1 : j1.val ≤ idx.val := by dsimp [j1]; omega
              have hge_u := hOrd_le j1 idx hge_j1 u'' hu''_Icc
              rw [← hLp_eq, ← hy''_eq] at hge_u
              linarith only [hge_u, hy''_hi]
        
        change p.1 * u + p.2.1 * y + p.2.2.1 * s ≤ p.2.2.2
        by_contra hgt_cl
        let δ_pos := (p.1 * u + p.2.1 * y + p.2.2.1 * s) - p.2.2.2
        have hδ_pos : 0 < δ_pos := by dsimp [δ_pos]; linarith only [not_le.mp hgt_cl]
        let step_M := |p.1 * (u_mid - u) + p.2.1 * (y_c - y)| + 1
        have hstep_pos : 0 < 2 * step_M := by
          dsimp [step_M]; linarith only [abs_nonneg (p.1 * (u_mid - u) + p.2.1 * (y_c - y))]
        let θ := min (1 / 2) (δ_pos / (2 * step_M))
        have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hδ_pos hstep_pos)
        have hθ_lt1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have hθ_le_div : θ ≤ δ_pos / (2 * step_M) := min_le_right _ _
        have hθ_mul : θ * (2 * step_M) ≤ δ_pos := (le_div_iff₀ hstep_pos).mp hθ_le_div
        let u_t := (1 - θ) * u + θ * u_mid
        let y_t := (1 - θ) * y + θ * y_c
        have hopen_ineq := hOpen_le u_t y_t
          (by dsimp [u_t]; nlinarith only [hθ_pos, hθ_lt1, hu.1, hu_mid_Ioo.1])
          (by dsimp [u_t]; nlinarith only [hθ_pos, hθ_lt1, hu.2, hu_mid_Ioo.2])
          (by dsimp [u_t, y_t]; nlinarith only [hθ_pos, hθ_lt1, hylo, hyc_gt])
          (by dsimp [u_t, y_t]; nlinarith only [hθ_pos, hθ_lt1, hyhi, hyc_lt])
        have hlin_val : p.1 * u_t + p.2.1 * y_t + p.2.2.1 * s =
            p.2.2.2 + δ_pos + θ * (p.1 * (u_mid - u) + p.2.1 * (y_c - y)) := by
          dsimp [u_t, y_t, δ_pos]; ring
        have habs_lo := (abs_le.mp (le_refl |p.1 * (u_mid - u) + p.2.1 * (y_c - y)|)).1
        have hstep_def : |p.1 * (u_mid - u) + p.2.1 * (y_c - y)| = step_M - 1 := by
          dsimp [step_M]; ring
        rw [hstep_def] at habs_lo
        nlinarith only [hopen_ineq, hlin_val, habs_lo, hθ_pos, hθ_mul, hδ_pos]

      refine ⟨M, L_fn, fun j => Classical.choose (hChamber_ex j),
        hM_pos, hL0_eq, hLM_eq, hOrd_step,
        fun j => Classical.choose_spec (hChamber_ex j)⟩

    
    let z_lo_bot : ℝ → ℝ := fun s => σ_side * (Φ₂₁ (Ψ_coord u_lo_half (-1) s)) 2
    let z_hi_bot : ℝ → ℝ := fun s => σ_side * (Φ₂₁ (Ψ_coord u_hi_half (-1) s)) 2
    let θ_bot : ℝ → ℝ → ℝ := fun s c => (c - z_lo_bot s) / (z_hi_bot s - z_lo_bot s)
    let u_bot : ℝ → ℝ → ℝ := fun s c =>
      (1 - θ_bot s c) * u_lo_half + θ_bot s c * u_hi_half
    let x_bot_tgt : ℝ → ℝ → ℝ := fun s c =>
      (Φ₂₁ (Ψ_coord (u_bot s c) (-1) s)) 0

    have hz_bot_bounds : ∀ s ∈ Set.Icc (-ε₁) ε₁,
        z_lo_bot s < δ₀ / 4 ∧ 3 * δ₀ < z_hi_bot s := by
      intro s hs
      have hcol_lo : (-1 / 2 + σ * u_lo_half, (-1 : ℝ)) ∈ nobsCollar2D σ ρ₀ :=
        hΨ_col (hu_clean_sub ⟨le_rfl, le_of_lt hu_lo_lt_hi⟩) ⟨le_rfl, by norm_num⟩
      have hcol_hi : (-1 / 2 + σ * u_hi_half, (-1 : ℝ)) ∈ nobsCollar2D σ ρ₀ :=
        hΨ_col (hu_clean_sub ⟨le_of_lt hu_lo_lt_hi, le_rfl⟩) ⟨le_rfl, by norm_num⟩
      have h_lo := (hOuter_ε₁ _ hcol_lo s hs).1 (by
        have : σ * ((-1 / 2 + σ * u_lo_half) + 1 / 2) = (σ * σ) * u_lo_half := by ring
        rw [this, hσ_sq, one_mul])
      have h_hi := (hOuter_ε₁ _ hcol_hi s hs).2 (by
        have : σ * ((-1 / 2 + σ * u_hi_half) + 1 / 2) = (σ * σ) * u_hi_half := by ring
        rw [this, hσ_sq, one_mul])
      exact ⟨(abs_lt.mp h_lo).2, h_hi⟩

    have hu_bot_spec : ∀ s ∈ Set.Icc (-ε₁) ε₁, ∀ c ∈ Set.Icc (δ₀ / 2) (3 * δ₀ / 2),
        u_bot s c ∈ Set.Ioo u_lo_half u_hi_half ∧
        Ψ_coord (u_bot s c) (-1) s ∈ X₂ ∧
        Φ₂₁ (Ψ_coord (u_bot s c) (-1) s) = mkCubePt (x_bot_tgt s c, -σ_ori) (σ_side * c) ∧
        (∀ u₁ ∈ Set.Ioo u_lo_half u_hi_half,
          σ_side * (Φ₂₁ (Ψ_coord u₁ (-1) s)) 2 = c → u₁ = u_bot s c) := by
      intro s hs c hc
      obtain ⟨hz_lo, hz_hi⟩ := hz_bot_bounds s hs
      have hden_pos : 0 < z_hi_bot s - z_lo_bot s := by linarith only [hz_lo, hz_hi, hδ₀_pos]
      have hθ_Ioo : θ_bot s c ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos (by linarith only [hz_lo, hc.1, hδ₀_pos]) hden_pos,
         (div_lt_one hden_pos).mpr (by linarith only [hz_hi, hc.2, hδ₀_pos])⟩
      have hub_Ioo : u_bot s c ∈ Set.Ioo u_lo_half u_hi_half :=
        ⟨by dsimp [u_bot]; nlinarith only [hθ_Ioo.1, hθ_Ioo.2, hu_lo_lt_hi],
         by dsimp [u_bot]; nlinarith only [hθ_Ioo.1, hθ_Ioo.2, hu_lo_lt_hi]⟩
      obtain ⟨M, L_fn, A_fn2, hM_pos, hL0, _, hOrd_step, hCh_aff⟩ := hTrap2D s hs
      have hBot_aff : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
          let u_θ := (1 - θ) * u_lo_half + θ * u_hi_half
          Ψ_coord u_θ (-1) s ∈ X₂ ∧
          Φ₂₁ (Ψ_coord u_θ (-1) s) =
            (1 - θ) • Φ₂₁ (Ψ_coord u_lo_half (-1) s) + θ • Φ₂₁ (Ψ_coord u_hi_half (-1) s) := by
        intro θ hθ
        let u_θ := (1 - θ) * u_lo_half + θ * u_hi_half
        have hu_θ : u_θ ∈ Set.Icc u_lo_half u_hi_half :=
          ⟨by dsimp [u_θ]; nlinarith only [hθ.1, hθ.2, hu_lo_lt_hi],
           by dsimp [u_θ]; nlinarith only [hθ.1, hθ.2, hu_lo_lt_hi]⟩
        have h_on_0 : ∀ u' ∈ Set.Icc u_lo_half u_hi_half,
            Ψ_coord u' (-1) s ∈ X₂ ∧
            Φ₂₁ (Ψ_coord u' (-1) s) = (A_fn2 ⟨0, hM_pos⟩) (Ψ_coord u' (-1) s) := by
          intro u' hu'
          apply hCh_aff ⟨0, hM_pos⟩ u' hu' (-1)
          · rw [hL0]; norm_num
          · have hlt := hOrd_step 0 hM_pos u' hu'
            rw [hL0] at hlt; linarith only [hlt]
        obtain ⟨hx_θ, hA_θ⟩ := h_on_0 u_θ hu_θ
        have hA_lo := (h_on_0 u_lo_half ⟨le_rfl, le_of_lt hu_lo_lt_hi⟩).2
        have hA_hi := (h_on_0 u_hi_half ⟨le_of_lt hu_lo_lt_hi, le_rfl⟩).2
        refine ⟨hx_θ, ?_⟩
        have hlm := hΨ_lineMap θ u_lo_half (-1) s u_hi_half (-1) s
        simp only [show (1 - θ) * (-1 : ℝ) + θ * (-1) = -1 by ring,
                   show (1 - θ) * s + θ * s = s by ring] at hlm
        change Φ₂₁ (Ψ_coord u_θ (-1) s) = _
        rw [hA_θ, hA_lo, hA_hi, show u_θ = (1 - θ) * u_lo_half + θ * u_hi_half from rfl,
            hlm, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
      obtain ⟨hx_ub, hΦ_ub⟩ := hBot_aff (θ_bot s c) ⟨le_of_lt hθ_Ioo.1, le_of_lt hθ_Ioo.2⟩
      have hz_ub : (Φ₂₁ (Ψ_coord (u_bot s c) (-1) s)) 2 = σ_side * c := by
        have h2 := congrArg (fun v : R3 => σ_side * v 2) hΦ_ub
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h2
        have hmul : θ_bot s c * (z_hi_bot s - z_lo_bot s) = c - z_lo_bot s :=
          div_mul_cancel₀ _ (ne_of_gt hden_pos)
        have hσz : σ_side * (Φ₂₁ (Ψ_coord (u_bot s c) (-1) s)) 2 = c := by
          dsimp [u_bot] at h2 ⊢
          dsimp [z_lo_bot, z_hi_bot] at hmul
          linear_combination h2 + hmul
        calc (Φ₂₁ (Ψ_coord (u_bot s c) (-1) s)) 2
            = (σ_side * σ_side) * (Φ₂₁ (Ψ_coord (u_bot s c) (-1) s)) 2 := by
                rw [hσ_side_sq, one_mul]
          _ = σ_side * c := by rw [mul_assoc, hσz]
      have hy_ub : (Φ₂₁ (Ψ_coord (u_bot s c) (-1) s)) 1 = -σ_ori :=
        (hY_Φ₂₁ _ hx_ub).1.mpr rfl
      have hmk_ub : Φ₂₁ (Ψ_coord (u_bot s c) (-1) s) =
          mkCubePt (x_bot_tgt s c, -σ_ori) (σ_side * c) := by
        ext i; fin_cases i
        · rfl
        · exact hy_ub
        · exact hz_ub
      refine ⟨hub_Ioo, hx_ub, hmk_ub, ?_⟩
      intro u₁ hu₁ hz₁
      let θ₁ := (u₁ - u_lo_half) / (u_hi_half - u_lo_half)
      have hdu_pos : 0 < u_hi_half - u_lo_half := by linarith only [hu_lo_lt_hi]
      have hθ₁_Icc : θ₁ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith only [hu₁.1]) (le_of_lt hdu_pos),
         (div_le_one hdu_pos).mpr (by linarith only [hu₁.2])⟩
      have hu₁_eq : (1 - θ₁) * u_lo_half + θ₁ * u_hi_half = u₁ := by
        have hmul : θ₁ * (u_hi_half - u_lo_half) = u₁ - u_lo_half :=
          div_mul_cancel₀ _ (ne_of_gt hdu_pos)
        linear_combination hmul
      have hΦ₁ := (hBot_aff θ₁ hθ₁_Icc).2
      rw [show (1 - θ₁) * u_lo_half + θ₁ * u_hi_half = u₁ from hu₁_eq] at hΦ₁
      have h2 := congrArg (fun v : R3 => σ_side * v 2) hΦ₁
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h2
      rw [hz₁] at h2
      have hθ_eq : θ₁ = θ_bot s c := by
        rw [eq_div_iff (ne_of_gt hden_pos)]
        dsimp [z_lo_bot, z_hi_bot]; linear_combination -h2
      rw [← hu₁_eq, hθ_eq]

    have hInj_xbot : ∀ c ∈ Set.Icc (δ₀ / 2) (3 * δ₀ / 2),
        Set.InjOn (fun s => x_bot_tgt s c) (Set.Icc (-ε₁) ε₁) := by
      intro c hc s₁ hs₁ s₂ hs₂ hEq
      dsimp only at hEq
      obtain ⟨_, hx₁, hmk₁, _⟩ := hu_bot_spec s₁ hs₁ c hc
      obtain ⟨_, hx₂, hmk₂, _⟩ := hu_bot_spec s₂ hs₂ c hc
      have hΦ_eq : Φ₂₁ (Ψ_coord (u_bot s₁ c) (-1) s₁) = Φ₂₁ (Ψ_coord (u_bot s₂ c) (-1) s₂) := by
        rw [hmk₁, hmk₂, hEq]
      exact (hMk_inj (hInj_Φ₂₁ hx₁ hx₂ hΦ_eq)).2

    have hCont_zlo : ContinuousOn z_lo_bot (Set.Icc (-ε₁) ε₁) := by
      refine ((hCont_coord 2).comp_continuousOn (hCont_Φ.comp ?_ ?_)).const_smul σ_side
      · change ContinuousOn
          ((fun p : ℝ × (ℝ × ℝ) => Ψ_coord p.1 p.2.1 p.2.2) ∘
            (fun s : ℝ => (u_lo_half, ((-1 : ℝ), s)))) (Set.Icc (-ε₁) ε₁)
        exact (hCont_Ψ_prod.comp
          ((continuous_const (y := u_lo_half)).prodMk
            ((continuous_const (y := (-1 : ℝ))).prodMk continuous_id))).continuousOn
      · intro s hs
        exact hΨ_in_X2 (hu_clean_sub ⟨le_rfl, le_of_lt hu_lo_lt_hi⟩) ⟨le_rfl, by norm_num⟩
          ⟨by linarith only [hs.1, hε₁_le_ε₀], by linarith only [hs.2, hε₁_le_ε₀]⟩

    have hCont_zhi : ContinuousOn z_hi_bot (Set.Icc (-ε₁) ε₁) := by
      refine ((hCont_coord 2).comp_continuousOn (hCont_Φ.comp ?_ ?_)).const_smul σ_side
      · change ContinuousOn
          ((fun p : ℝ × (ℝ × ℝ) => Ψ_coord p.1 p.2.1 p.2.2) ∘
            (fun s : ℝ => (u_hi_half, ((-1 : ℝ), s)))) (Set.Icc (-ε₁) ε₁)
        exact (hCont_Ψ_prod.comp
          ((continuous_const (y := u_hi_half)).prodMk
            ((continuous_const (y := (-1 : ℝ))).prodMk continuous_id))).continuousOn
      · intro s hs
        exact hΨ_in_X2 (hu_clean_sub ⟨le_of_lt hu_lo_lt_hi, le_rfl⟩) ⟨le_rfl, by norm_num⟩
          ⟨by linarith only [hs.1, hε₁_le_ε₀], by linarith only [hs.2, hε₁_le_ε₀]⟩

    let R_sc : Set (ℝ × ℝ) := Set.Icc (-ε₁) ε₁ ×ˢ Set.Icc (δ₀ / 2) (3 * δ₀ / 2)
    have hCont_ubot : ContinuousOn (fun sc : ℝ × ℝ => u_bot sc.1 sc.2) R_sc := by
      have hCont_θ : ContinuousOn (fun sc : ℝ × ℝ => θ_bot sc.1 sc.2) R_sc := by
        refine ContinuousOn.div
          (continuousOn_snd.sub (hCont_zlo.comp continuousOn_fst (fun sc hsc => hsc.1)))
          ((hCont_zhi.comp continuousOn_fst (fun sc hsc => hsc.1)).sub
            (hCont_zlo.comp continuousOn_fst (fun sc hsc => hsc.1))) ?_
        intro sc hsc
        obtain ⟨hlo, hhi⟩ := hz_bot_bounds sc.1 hsc.1
        linarith only [hlo, hhi, hδ₀_pos]
      exact (((continuousOn_const (c := (1 : ℝ))).sub hCont_θ).mul
          (continuousOn_const (c := u_lo_half))).add
        (hCont_θ.mul (continuousOn_const (c := u_hi_half)))

    have hCont_xbot : ContinuousOn (fun sc : ℝ × ℝ => x_bot_tgt sc.1 sc.2) R_sc := by
      refine (hCont_coord 0).comp_continuousOn (hCont_Φ.comp ?_ ?_)
      · change ContinuousOn
          ((fun p : ℝ × (ℝ × ℝ) => Ψ_coord p.1 p.2.1 p.2.2) ∘
            (fun sc : ℝ × ℝ => (u_bot sc.1 sc.2, ((-1 : ℝ), sc.1)))) R_sc
        exact hCont_Ψ_prod.comp_continuousOn
          (hCont_ubot.prodMk ((continuousOn_const (c := (-1 : ℝ))).prodMk continuousOn_fst))
      · rintro ⟨s, c⟩ ⟨hs, hc⟩
        exact (hu_bot_spec s hs c hc).2.1

    have hδ₀_in_Icc : δ₀ ∈ Set.Icc (δ₀ / 2) (3 * δ₀ / 2) :=
      ⟨by linarith only [hδ₀_pos], by linarith only [hδ₀_pos]⟩

    have hCont_s_δ₀ : ContinuousOn (fun s => x_bot_tgt s δ₀) (Set.Icc (-ε₁) ε₁) := by
      change ContinuousOn ((fun sc : ℝ × ℝ => x_bot_tgt sc.1 sc.2) ∘ (fun s : ℝ => (s, δ₀)))
        (Set.Icc (-ε₁) ε₁)
      exact hCont_xbot.comp (continuous_id.prodMk (continuous_const (y := δ₀))).continuousOn
        (fun s hs => ⟨hs, hδ₀_in_Icc⟩)

    have hMono_or_Anti := ContinuousOn.strictMonoOn_of_injOn_Icc'
      (by linarith only [hε₁_pos] : -ε₁ ≤ ε₁) hCont_s_δ₀ (hInj_xbot δ₀ hδ₀_in_Icc)

    let κ : ℝ := if StrictMonoOn (fun s => x_bot_tgt s δ₀) (Set.Icc (-ε₁) ε₁) then 1 else -1
    have hκ_cases : κ = 1 ∨ κ = -1 := by
      dsimp [κ]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

    have hxbot_lt_δ₀ : ∀ s₁ ∈ Set.Icc (-ε₁) ε₁, ∀ s₂ ∈ Set.Icc (-ε₁) ε₁,
        0 < κ * (s₁ - s₂) → x_bot_tgt s₂ δ₀ < x_bot_tgt s₁ δ₀ := by
      intro s₁ hs₁ s₂ hs₂ hκ_pos
      dsimp [κ] at hκ_pos
      split_ifs at hκ_pos with hMono
      · exact hMono hs₂ hs₁ (by linarith only [hκ_pos])
      · have hAnti : StrictAntiOn (fun s => x_bot_tgt s δ₀) (Set.Icc (-ε₁) ε₁) :=
          hMono_or_Anti.resolve_left hMono
        exact hAnti hs₁ hs₂ (by linarith only [hκ_pos])

    have hxbot_lt_all : ∀ s₁ ∈ Set.Icc (-ε₁) ε₁, ∀ s₂ ∈ Set.Icc (-ε₁) ε₁,
        ∀ c ∈ Set.Icc (δ₀ / 2) (3 * δ₀ / 2),
        0 < κ * (s₁ - s₂) → x_bot_tgt s₂ c < x_bot_tgt s₁ c := by
      intro s₁ hs₁ s₂ hs₂ c hc hκ_pos
      have hlt0 := hxbot_lt_δ₀ s₁ hs₁ s₂ hs₂ hκ_pos
      have hs_ne : s₁ ≠ s₂ := fun hEq => by rw [hEq, sub_self, mul_zero] at hκ_pos; exact lt_irrefl 0 hκ_pos
      by_contra hnot
      have hle : x_bot_tgt s₁ c ≤ x_bot_tgt s₂ c := not_lt.mp hnot
      let g : ℝ → ℝ := fun c' => x_bot_tgt s₁ c' - x_bot_tgt s₂ c'
      have hCont_g1 : ContinuousOn (fun c' => x_bot_tgt s₁ c') (Set.Icc (δ₀ / 2) (3 * δ₀ / 2)) := by
        change ContinuousOn ((fun sc : ℝ × ℝ => x_bot_tgt sc.1 sc.2) ∘ (fun c' : ℝ => (s₁, c')))
          (Set.Icc (δ₀ / 2) (3 * δ₀ / 2))
        exact hCont_xbot.comp ((continuous_const (y := s₁)).prodMk continuous_id).continuousOn
          (fun c' hc' => ⟨hs₁, hc'⟩)
      have hCont_g2 : ContinuousOn (fun c' => x_bot_tgt s₂ c') (Set.Icc (δ₀ / 2) (3 * δ₀ / 2)) := by
        change ContinuousOn ((fun sc : ℝ × ℝ => x_bot_tgt sc.1 sc.2) ∘ (fun c' : ℝ => (s₂, c')))
          (Set.Icc (δ₀ / 2) (3 * δ₀ / 2))
        exact hCont_xbot.comp ((continuous_const (y := s₂)).prodMk continuous_id).continuousOn
          (fun c' hc' => ⟨hs₂, hc'⟩)
      have hCont_g : ContinuousOn g (Set.Icc (δ₀ / 2) (3 * δ₀ / 2)) := hCont_g1.sub hCont_g2
      have hg_δ₀ : 0 ≤ g δ₀ := by dsimp [g]; linarith only [hlt0]
      have hg_c : g c ≤ 0 := by dsimp [g]; linarith only [hle]
      rcases le_total c δ₀ with hc_le | hδ_le
      · have hsub : Set.Icc c δ₀ ⊆ Set.Icc (δ₀ / 2) (3 * δ₀ / 2) :=
          fun x hx => ⟨le_trans hc.1 hx.1, le_trans hx.2 hδ₀_in_Icc.2⟩
        obtain ⟨c_star, hc_star, hzero⟩ :=
          intermediate_value_Icc hc_le (hCont_g.mono hsub) ⟨hg_c, hg_δ₀⟩
        exact hs_ne (hInj_xbot c_star (hsub hc_star) hs₁ hs₂ (sub_eq_zero.mp hzero))
      · have hsub : Set.Icc δ₀ c ⊆ Set.Icc (δ₀ / 2) (3 * δ₀ / 2) :=
          fun x hx => ⟨le_trans hδ₀_in_Icc.1 hx.1, le_trans hx.2 hc.2⟩
        obtain ⟨c_star, hc_star, hzero⟩ :=
          intermediate_value_Icc' hδ_le (hCont_g.mono hsub) ⟨hg_c, hg_δ₀⟩
        exact hs_ne (hInj_xbot c_star (hsub hc_star) hs₁ hs₂ (sub_eq_zero.mp hzero))

    
    refine ⟨κ, hκ_cases, ?_⟩
    intro s₁ hs₁ s₂ hs₂ c hc q hq u₁_bot hu₁_bot hκ_pos hu_q hz_q hz_u1
    
    have hu₁_eq_bot : u₁_bot = u_bot s₁ c :=
      (hu_bot_spec s₁ hs₁ c hc).2.2.2 u₁_bot hu₁_bot hz_u1
    have hx₁_tgt_eq : (Φ₂₁ (mkCubePt (-1 / 2 + σ * u₁_bot, -1) s₁)) 0 = x_bot_tgt s₁ c := by
      change (Φ₂₁ (Ψ_coord u₁_bot (-1) s₁)) 0 = x_bot_tgt s₁ c
      rw [hu₁_eq_bot]

    
    obtain ⟨M, L_fn, A_fn2, hM_pos, hL0, hLM, hOrd_step, hCh_aff⟩ := hTrap2D s₂ hs₂

    have hCrease_root : ∀ m : Fin (M + 1),
        ∃ u_m ∈ Set.Ioo u_lo_half u_hi_half,
          let y_m := (L_fn m).1 * u_m + (L_fn m).2
          Ψ_coord u_m y_m s₂ ∈ X₂ ∧
          σ_side * (Φ₂₁ (Ψ_coord u_m y_m s₂)) 2 = c ∧
          (m.val = 0 → u_m = u_bot s₂ c) := by
      intro m
      let jm : Fin M := ⟨min m.val (M - 1), by omega⟩
      have hjm_val : jm.val = min m.val (M - 1) := rfl
      have h_on_jm : ∀ u' ∈ Set.Icc u_lo_half u_hi_half,
          let y' := (L_fn m).1 * u' + (L_fn m).2
          Ψ_coord u' y' s₂ ∈ X₂ ∧
          Φ₂₁ (Ψ_coord u' y' s₂) = (A_fn2 jm) (Ψ_coord u' y' s₂) := by
        intro u' hu'
        by_cases hm_lt : m.val < M
        · have hjm : jm.val = m.val := by rw [hjm_val]; exact Nat.min_eq_left (by omega)
          apply hCh_aff jm u' hu' ((L_fn m).1 * u' + (L_fn m).2)
          · have hidx : (⟨jm.val, by omega⟩ : Fin (M + 1)) = m := Fin.ext hjm
            rw [hidx]
          · have hlt := hOrd_step m.val hm_lt u' hu'
            have hidx : (⟨jm.val + 1, by omega⟩ : Fin (M + 1)) = ⟨m.val + 1, by omega⟩ :=
              Fin.ext (by simp only [hjm])
            rw [hidx]; exact le_of_lt hlt
        · have hm_eq : m.val = M := by omega
          have hjm : jm.val = M - 1 := by rw [hjm_val]; exact Nat.min_eq_right (by omega)
          apply hCh_aff jm u' hu' ((L_fn m).1 * u' + (L_fn m).2)
          · have hlt := hOrd_step (M - 1) (by omega) u' hu'
            have hidx0 : (⟨jm.val, by omega⟩ : Fin (M + 1)) = ⟨M - 1, by omega⟩ := Fin.ext hjm
            have hidx1 : (⟨M - 1 + 1, by omega⟩ : Fin (M + 1)) = m :=
              Fin.ext (by simp only; omega)
            rw [hidx0]; rw [hidx1] at hlt; exact le_of_lt hlt
          · have hidx1 : (⟨jm.val + 1, by omega⟩ : Fin (M + 1)) = m :=
              Fin.ext (by simp only [hjm]; omega)
            rw [hidx1]

      let y_lo := (L_fn m).1 * u_lo_half + (L_fn m).2
      let y_hi := (L_fn m).1 * u_hi_half + (L_fn m).2
      have hx_lo := (h_on_jm u_lo_half ⟨le_rfl, le_of_lt hu_lo_lt_hi⟩).1
      have hx_hi := (h_on_jm u_hi_half ⟨le_of_lt hu_lo_lt_hi, le_rfl⟩).1
      let zm_lo := σ_side * (Φ₂₁ (Ψ_coord u_lo_half y_lo s₂)) 2
      let zm_hi := σ_side * (Φ₂₁ (Ψ_coord u_hi_half y_hi s₂)) 2
      have hzm_lo : zm_lo < δ₀ / 4 := by
        have hcol : (-1 / 2 + σ * u_lo_half, y_lo) ∈ nobsCollar2D σ ρ₀ := hx_lo.2.1
        have h := (hOuter_ε₁ _ hcol s₂ hs₂).1 (by
          have : σ * ((-1 / 2 + σ * u_lo_half) + 1 / 2) = (σ * σ) * u_lo_half := by ring
          rw [this, hσ_sq, one_mul])
        exact (abs_lt.mp h).2
      have hzm_hi : 3 * δ₀ < zm_hi := by
        have hcol : (-1 / 2 + σ * u_hi_half, y_hi) ∈ nobsCollar2D σ ρ₀ := hx_hi.2.1
        exact (hOuter_ε₁ _ hcol s₂ hs₂).2 (by
          have : σ * ((-1 / 2 + σ * u_hi_half) + 1 / 2) = (σ * σ) * u_hi_half := by ring
          rw [this, hσ_sq, one_mul])
      have hden_pos : 0 < zm_hi - zm_lo := by linarith only [hzm_lo, hzm_hi, hδ₀_pos]
      let θ_m := (c - zm_lo) / (zm_hi - zm_lo)
      have hθ_Ioo : θ_m ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos (by linarith only [hzm_lo, hc.1, hδ₀_pos]) hden_pos,
         (div_lt_one hden_pos).mpr (by linarith only [hzm_hi, hc.2, hδ₀_pos])⟩
      let u_m := (1 - θ_m) * u_lo_half + θ_m * u_hi_half
      have hum_Ioo : u_m ∈ Set.Ioo u_lo_half u_hi_half :=
        ⟨by dsimp [u_m]; nlinarith only [hθ_Ioo.1, hθ_Ioo.2, hu_lo_lt_hi],
         by dsimp [u_m]; nlinarith only [hθ_Ioo.1, hθ_Ioo.2, hu_lo_lt_hi]⟩
      obtain ⟨hx_m, hA_m⟩ := h_on_jm u_m ⟨le_of_lt hum_Ioo.1, le_of_lt hum_Ioo.2⟩
      have hA_lo := (h_on_jm u_lo_half ⟨le_rfl, le_of_lt hu_lo_lt_hi⟩).2
      have hA_hi := (h_on_jm u_hi_half ⟨le_of_lt hu_lo_lt_hi, le_rfl⟩).2
      have hlm := hΨ_lineMap θ_m u_lo_half y_lo s₂ u_hi_half y_hi s₂
      have hy_lin : (1 - θ_m) * y_lo + θ_m * y_hi = (L_fn m).1 * u_m + (L_fn m).2 := by
        dsimp [y_lo, y_hi, u_m]; ring
      have hs_lin : (1 - θ_m) * s₂ + θ_m * s₂ = s₂ := by ring
      rw [hy_lin, hs_lin] at hlm
      have hΦ_lin : Φ₂₁ (Ψ_coord u_m ((L_fn m).1 * u_m + (L_fn m).2) s₂) =
          (1 - θ_m) • Φ₂₁ (Ψ_coord u_lo_half y_lo s₂) +
            θ_m • Φ₂₁ (Ψ_coord u_hi_half y_hi s₂) := by
        rw [hA_m, hA_lo, hA_hi, show u_m = (1 - θ_m) * u_lo_half + θ_m * u_hi_half from rfl,
            hlm, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
      have hz_m : σ_side * (Φ₂₁ (Ψ_coord u_m ((L_fn m).1 * u_m + (L_fn m).2) s₂)) 2 = c := by
        have h2 := congrArg (fun v : R3 => σ_side * v 2) hΦ_lin
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h2
        have hmul : θ_m * (zm_hi - zm_lo) = c - zm_lo :=
          div_mul_cancel₀ _ (ne_of_gt hden_pos)
        dsimp [zm_lo, zm_hi] at hmul; linear_combination h2 + hmul
      refine ⟨u_m, hum_Ioo, hx_m, hz_m, ?_⟩
      intro hm0
      have hm_eq0 : m = ⟨0, by omega⟩ := Fin.ext hm0
      have hy_m_eq : (L_fn m).1 * u_m + (L_fn m).2 = -1 := by
        rw [hm_eq0, hL0]; ring
      rw [hy_m_eq] at hz_m
      exact (hu_bot_spec s₂ hs₂ c hc).2.2.2 u_m hum_Ioo hz_m

    let um_fn : Fin (M + 1) → ℝ := fun m => Classical.choose (hCrease_root m)
    have hum_spec : ∀ m : Fin (M + 1),
        um_fn m ∈ Set.Ioo u_lo_half u_hi_half ∧
        Ψ_coord (um_fn m) ((L_fn m).1 * um_fn m + (L_fn m).2) s₂ ∈ X₂ ∧
        σ_side * (Φ₂₁ (Ψ_coord (um_fn m) ((L_fn m).1 * um_fn m + (L_fn m).2) s₂)) 2 = c ∧
        (m.val = 0 → um_fn m = u_bot s₂ c) :=
      fun m => Classical.choose_spec (hCrease_root m)

    let qm_s2 : Fin (M + 1) → ℝ × ℝ := fun m =>
      (-1 / 2 + σ * um_fn m, (L_fn m).1 * um_fn m + (L_fn m).2)
    let pm_s2 : Fin (M + 1) → ℝ × ℝ := fun m =>
      ((Φ₂₁ (mkCubePt (qm_s2 m) s₂)) 0, (Φ₂₁ (mkCubePt (qm_s2 m) s₂)) 1)
    let ps₂ : List (ℝ × ℝ) := List.ofFn pm_s2

    have hps₂_len : ps₂.length = M + 1 := List.length_ofFn
    have hps₂_getD : ∀ (m : ℕ) (hm : m < M + 1), ps₂.getD m (0, 0) = pm_s2 ⟨m, hm⟩ := by
      intro m hm
      have hm' : m < ps₂.length := by rw [hps₂_len]; exact hm
      rw [hGetD_eq_getElem ps₂ m hm' (0, 0), List.getElem_ofFn]

    
    have hSeg_ps2 : ∀ (j : Fin M) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
        let j0 : Fin (M + 1) := ⟨j.val, by omega⟩
        let j1 : Fin (M + 1) := ⟨j.val + 1, by omega⟩
        let q_α := (1 - α) • qm_s2 j0 + α • qm_s2 j1
        let w_α := (1 - α) • pm_s2 j0 + α • pm_s2 j1
        mkCubePt q_α s₂ ∈ X₂ ∧
        Φ₂₁ (mkCubePt q_α s₂) = mkCubePt w_α (σ_side * c) := by
      intro j α hα
      let j0 : Fin (M + 1) := ⟨j.val, by omega⟩
      let j1 : Fin (M + 1) := ⟨j.val + 1, by omega⟩
      let u0 := um_fn j0; let y0 := (L_fn j0).1 * u0 + (L_fn j0).2
      let u1 := um_fn j1; let y1 := (L_fn j1).1 * u1 + (L_fn j1).2
      have hu0 : u0 ∈ Set.Icc u_lo_half u_hi_half :=
        ⟨le_of_lt (hum_spec j0).1.1, le_of_lt (hum_spec j0).1.2⟩
      have hu1 : u1 ∈ Set.Icc u_lo_half u_hi_half :=
        ⟨le_of_lt (hum_spec j1).1.1, le_of_lt (hum_spec j1).1.2⟩
      have hy0_hi : y0 ≤ (L_fn j1).1 * u0 + (L_fn j1).2 :=
        le_of_lt (hOrd_step j.val j.isLt u0 hu0)
      have hy1_lo : (L_fn j0).1 * u1 + (L_fn j0).2 ≤ y1 :=
        le_of_lt (hOrd_step j.val j.isLt u1 hu1)
      let u_α := (1 - α) * u0 + α * u1
      let y_α := (1 - α) * y0 + α * y1
      have hu_α : u_α ∈ Set.Icc u_lo_half u_hi_half :=
        ⟨by dsimp [u_α]; nlinarith only [hα.1, hα.2, hu0.1, hu1.1],
         by dsimp [u_α]; nlinarith only [hα.1, hα.2, hu0.2, hu1.2]⟩
      have hy_α_lo : (L_fn j0).1 * u_α + (L_fn j0).2 ≤ y_α := by
        dsimp [u_α, y_α, y0]; nlinarith only [hα.1, hα.2, hy1_lo]
      have hy_α_hi : y_α ≤ (L_fn j1).1 * u_α + (L_fn j1).2 := by
        dsimp [u_α, y_α, y1]; nlinarith only [hα.1, hα.2, hy0_hi]
      obtain ⟨hx_α, hA_α⟩ := hCh_aff j u_α hu_α y_α hy_α_lo hy_α_hi
      have hA_0 := (hCh_aff j u0 hu0 y0 (le_refl y0) hy0_hi).2
      have hA_1 := (hCh_aff j u1 hu1 y1 hy1_lo (le_refl y1)).2
      have hq_eq : mkCubePt ((1 - α) • qm_s2 j0 + α • qm_s2 j1) s₂ = Ψ_coord u_α y_α s₂ := by
        ext i; fin_cases i <;> simp [Ψ_coord, mkCubePt, BraidClosure.mkR3, qm_s2, u_α, y_α, u0, u1, y0, y1] <;> ring
      dsimp only
      rw [hq_eq]
      refine ⟨hx_α, ?_⟩
      have hlm := hΨ_lineMap α u0 y0 s₂ u1 y1 s₂
      simp only [show (1 - α) * s₂ + α * s₂ = s₂ by ring] at hlm
      have hΦ_lin : Φ₂₁ (Ψ_coord u_α y_α s₂) =
          (1 - α) • Φ₂₁ (Ψ_coord u0 y0 s₂) + α • Φ₂₁ (Ψ_coord u1 y1 s₂) := by
        rw [hA_α, hA_0, hA_1, show u_α = (1 - α) * u0 + α * u1 from rfl,
            show y_α = (1 - α) * y0 + α * y1 from rfl,
            hlm, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
      have hz0 : (Φ₂₁ (Ψ_coord u0 y0 s₂)) 2 = σ_side * c := by
        calc (Φ₂₁ (Ψ_coord u0 y0 s₂)) 2
            = (σ_side * σ_side) * (Φ₂₁ (Ψ_coord u0 y0 s₂)) 2 := by rw [hσ_side_sq, one_mul]
          _ = σ_side * c := by rw [mul_assoc, (hum_spec j0).2.2.1]
      have hz1 : (Φ₂₁ (Ψ_coord u1 y1 s₂)) 2 = σ_side * c := by
        calc (Φ₂₁ (Ψ_coord u1 y1 s₂)) 2
            = (σ_side * σ_side) * (Φ₂₁ (Ψ_coord u1 y1 s₂)) 2 := by rw [hσ_side_sq, one_mul]
          _ = σ_side * c := by rw [mul_assoc, (hum_spec j1).2.2.1]
      rw [hΦ_lin]
      ext i; fin_cases i
      · simp [pm_s2, qm_s2, Ψ_coord, mkCubePt, BraidClosure.mkR3, u0, y0, u1, y1, j0, j1]
      · simp [pm_s2, qm_s2, Ψ_coord, mkCubePt, BraidClosure.mkR3, u0, y0, u1, y1, j0, j1]
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change (1 - α) * (Φ₂₁ (Ψ_coord u0 y0 s₂)) 2 + α * (Φ₂₁ (Ψ_coord u1 y1 s₂)) 2 = σ_side * c
        rw [hz0, hz1]; ring

    refine ⟨ps₂, by rw [hps₂_len]; omega, ?_, ?_, ?_, ?_⟩
    · 
      let u_q := σ * (q.1 + 1 / 2)
      have huq_Icc : u_q ∈ Set.Icc u_lo_half u_hi_half := ⟨le_of_lt hu_q.1, le_of_lt hu_q.2⟩
      have hyq_Icc : q.2 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hq.1.2
      
      have hFind_j : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hrM : r ≤ M),
          q.2 ≤ (L_fn ⟨r, by omega⟩).1 * u_q + (L_fn ⟨r, by omega⟩).2 →
          ∃ j : Fin M,
            (L_fn ⟨j.val, by omega⟩).1 * u_q + (L_fn ⟨j.val, by omega⟩).2 ≤ q.2 ∧
            q.2 ≤ (L_fn ⟨j.val + 1, by omega⟩).1 * u_q + (L_fn ⟨j.val + 1, by omega⟩).2 := by
        intro r
        induction r with
        | zero => intro hr1; omega
        | succ r' ih =>
          intro hr1 hrM hhi_r
          by_cases hr'0 : r' = 0
          · subst hr'0
            refine ⟨⟨0, by omega⟩, ?_, hhi_r⟩
            rw [hL0]; linarith only [hyq_Icc.1]
          · rcases le_total q.2 ((L_fn ⟨r', by omega⟩).1 * u_q + (L_fn ⟨r', by omega⟩).2) with hle | hge
            · exact ih (by omega) (by omega) hle
            · exact ⟨⟨r', by omega⟩, hge, hhi_r⟩
      obtain ⟨j, hj_lo, hj_hi⟩ := hFind_j M hM_pos le_rfl (by rw [hLM]; linarith only [hyq_Icc.2])
      let j0 : Fin (M + 1) := ⟨j.val, by omega⟩
      let j1 : Fin (M + 1) := ⟨j.val + 1, by omega⟩
      let u_a := um_fn j0; let y_a := (L_fn j0).1 * u_a + (L_fn j0).2
      let u_b := um_fn j1; let y_b := (L_fn j1).1 * u_b + (L_fn j1).2
      have hua_Icc : u_a ∈ Set.Icc u_lo_half u_hi_half :=
        ⟨le_of_lt (hum_spec j0).1.1, le_of_lt (hum_spec j0).1.2⟩
      have hub_Icc : u_b ∈ Set.Icc u_lo_half u_hi_half :=
        ⟨le_of_lt (hum_spec j1).1.1, le_of_lt (hum_spec j1).1.2⟩
      have hgap_a : 0 < (L_fn j1).1 * u_a + (L_fn j1).2 - y_a := by
        have := hOrd_step j.val j.isLt u_a hua_Icc; dsimp [y_a]; linarith only [this]
      have hgap_b : 0 < y_b - ((L_fn j0).1 * u_b + (L_fn j0).2) := by
        have := hOrd_step j.val j.isLt u_b hub_Icc; dsimp [y_b]; linarith only [this]
      have hD_ab : 0 < (u_b - u_a) ^ 2 + (y_b - y_a) ^ 2 := by
        by_cases hdu : u_b = u_a
        · have hdy : 0 < y_b - y_a := by rw [hdu] at hgap_b; exact hgap_b
          nlinarith only [hdy]
        · have : 0 < (u_b - u_a) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hdu)
          have : 0 ≤ (y_b - y_a) ^ 2 := sq_nonneg _
          linarith
      
      let A_j := A_fn2 j
      let g_u : ℝ := σ_side * (A_j.linear (BraidClosure.mkR3 σ 0 0)) 2
      let g_y : ℝ := σ_side * (A_j.linear (BraidClosure.mkR3 0 1 0)) 2
      let g_0 : ℝ := σ_side * (A_j (mkCubePt (-1 / 2, 0) s₂)) 2
      have hAj_z : ∀ u' y' : ℝ,
          σ_side * (A_j (Ψ_coord u' y' s₂)) 2 = g_u * u' + g_y * y' + g_0 := by
        intro u' y'
        have hv : Ψ_coord u' y' s₂ =
            (u' • BraidClosure.mkR3 σ 0 0 + y' • BraidClosure.mkR3 0 1 0) +ᵥ
              mkCubePt (-1 / 2, 0) s₂ := by
          ext i; fin_cases i <;> simp [Ψ_coord, mkCubePt, BraidClosure.mkR3, vadd_eq_add] <;> ring
        have hm := AffineMap.map_vadd A_j (mkCubePt (-1 / 2, 0) s₂)
          (u' • BraidClosure.mkR3 σ 0 0 + y' • BraidClosure.mkR3 0 1 0)
        rw [← hv, map_add, map_smul, map_smul] at hm
        have h2 := congrArg (fun v : R3 => σ_side * v 2) hm
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h2
        dsimp [g_u, g_y, g_0]; linear_combination h2
      have hgrad_ne : g_u ≠ 0 ∨ g_y ≠ 0 := by
        by_contra hboth
        rcases not_or.mp hboth with ⟨hgu1, hgy1⟩
        have hgu0 : g_u = 0 := not_not.mp hgu1
        have hgy0 : g_y = 0 := not_not.mp hgy1
        let y_l := (L_fn j0).1 * u_lo_half + (L_fn j0).2
        let y_h := (L_fn j0).1 * u_hi_half + (L_fn j0).2
        obtain ⟨hx_l, hA_l⟩ := hCh_aff j u_lo_half ⟨le_rfl, le_of_lt hu_lo_lt_hi⟩ y_l le_rfl
          (le_of_lt (hOrd_step j.val j.isLt u_lo_half ⟨le_rfl, le_of_lt hu_lo_lt_hi⟩))
        obtain ⟨hx_h, hA_h⟩ := hCh_aff j u_hi_half ⟨le_of_lt hu_lo_lt_hi, le_rfl⟩ y_h le_rfl
          (le_of_lt (hOrd_step j.val j.isLt u_hi_half ⟨le_of_lt hu_lo_lt_hi, le_rfl⟩))
        have hzl : σ_side * (Φ₂₁ (Ψ_coord u_lo_half y_l s₂)) 2 < δ₀ / 4 :=
          (abs_lt.mp ((hOuter_ε₁ _ hx_l.2.1 s₂ hs₂).1 (by
            change σ * ((-1 / 2 + σ * u_lo_half) + 1 / 2) ≤ u_lo_half
            have : σ * ((-1 / 2 + σ * u_lo_half) + 1 / 2) = (σ * σ) * u_lo_half := by ring
            rw [this, hσ_sq, one_mul]))).2
        have hzh : 3 * δ₀ < σ_side * (Φ₂₁ (Ψ_coord u_hi_half y_h s₂)) 2 :=
          (hOuter_ε₁ _ hx_h.2.1 s₂ hs₂).2 (by
            change u_hi_half ≤ σ * ((-1 / 2 + σ * u_hi_half) + 1 / 2)
            have : σ * ((-1 / 2 + σ * u_hi_half) + 1 / 2) = (σ * σ) * u_hi_half := by ring
            rw [this, hσ_sq, one_mul])
        rw [hA_l, hAj_z, hgu0, hgy0] at hzl
        rw [hA_h, hAj_z, hgu0, hgy0] at hzh
        linarith only [hzl, hzh, hδ₀_pos]
      have hza_c : g_u * u_a + g_y * y_a + g_0 = c := by
        rw [← hAj_z, ← (hCh_aff j u_a hua_Icc y_a le_rfl (by linarith only [hgap_a])).2]
        exact (hum_spec j0).2.2.1
      have hzb_c : g_u * u_b + g_y * y_b + g_0 = c := by
        rw [← hAj_z, ← (hCh_aff j u_b hub_Icc y_b (by linarith only [hgap_b]) le_rfl).2]
        exact (hum_spec j1).2.2.1
      have hzq_c : g_u * u_q + g_y * q.2 + g_0 = c := by
        rw [← hAj_z, ← (hCh_aff j u_q huq_Icc q.2 hj_lo hj_hi).2, hΨ_of_q]
        exact hz_q
      have hker_ab : g_u * (u_b - u_a) + g_y * (y_b - y_a) = 0 := by
        linear_combination hzb_c - hza_c
      have hker_aq : g_u * (u_q - u_a) + g_y * (q.2 - y_a) = 0 := by
        linear_combination hzq_c - hza_c
      have hcross : (u_q - u_a) * (y_b - y_a) - (q.2 - y_a) * (u_b - u_a) = 0 := by
        rcases hgrad_ne with hgu | hgy
        · apply mul_left_cancel₀ hgu
          linear_combination (y_b - y_a) * hker_aq - (q.2 - y_a) * hker_ab
        · apply mul_left_cancel₀ hgy
          linear_combination -(u_b - u_a) * hker_aq + (u_q - u_a) * hker_ab
      let α := ((u_q - u_a) * (u_b - u_a) + (q.2 - y_a) * (y_b - y_a)) /
        ((u_b - u_a) ^ 2 + (y_b - y_a) ^ 2)
      have huq_interp : u_q = (1 - α) * u_a + α * u_b := by
        have hmul : α * ((u_b - u_a) ^ 2 + (y_b - y_a) ^ 2) =
            (u_q - u_a) * (u_b - u_a) + (q.2 - y_a) * (y_b - y_a) :=
          div_mul_cancel₀ _ (ne_of_gt hD_ab)
        have h1 : (u_q - ((1 - α) * u_a + α * u_b)) * ((u_b - u_a) ^ 2 + (y_b - y_a) ^ 2) = 0 := by
          linear_combination -(u_b - u_a) * hmul + (y_b - y_a) * hcross
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (ne_of_gt hD_ab))
      have hyq_interp : q.2 = (1 - α) * y_a + α * y_b := by
        have hmul : α * ((u_b - u_a) ^ 2 + (y_b - y_a) ^ 2) =
            (u_q - u_a) * (u_b - u_a) + (q.2 - y_a) * (y_b - y_a) :=
          div_mul_cancel₀ _ (ne_of_gt hD_ab)
        have h1 : (q.2 - ((1 - α) * y_a + α * y_b)) * ((u_b - u_a) ^ 2 + (y_b - y_a) ^ 2) = 0 := by
          linear_combination -(y_b - y_a) * hmul - (u_b - u_a) * hcross
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (ne_of_gt hD_ab))
      have hα0 : 0 ≤ α := by
        have hid : q.2 - ((L_fn j0).1 * u_q + (L_fn j0).2) =
            α * (y_b - ((L_fn j0).1 * u_b + (L_fn j0).2)) := by
          rw [huq_interp, hyq_interp]; dsimp [y_a]; ring
        have hnn : 0 ≤ α * (y_b - ((L_fn j0).1 * u_b + (L_fn j0).2)) := by
          linarith only [hj_lo, hid]
        exact nonneg_of_mul_nonneg_left hnn hgap_b
      have hα1 : α ≤ 1 := by
        have hid : (L_fn j1).1 * u_q + (L_fn j1).2 - q.2 =
            (1 - α) * ((L_fn j1).1 * u_a + (L_fn j1).2 - y_a) := by
          rw [huq_interp, hyq_interp]; dsimp [y_b]; ring
        have hnn : 0 ≤ (1 - α) * ((L_fn j1).1 * u_a + (L_fn j1).2 - y_a) := by
          linarith only [hj_hi, hid]
        have := nonneg_of_mul_nonneg_left hnn hgap_a
        linarith only [this]
      have hq_seg : q = (1 - α) • qm_s2 j0 + α • qm_s2 j1 := by
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, qm_s2]
          have hq1 : q.1 = -1 / 2 + σ * u_q := by
            have := congrArg (fun v : R3 => v 0) (hΨ_of_q q s₂); exact this.symm
          rw [hq1, huq_interp]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, qm_s2]
          exact hyq_interp
      have hΦ_q := (hSeg_ps2 j α ⟨hα0, hα1⟩).2
      rw [show (1 - α) • qm_s2 ⟨j.val, by omega⟩ + α • qm_s2 ⟨j.val + 1, by omega⟩ = q from
        hq_seg.symm] at hΦ_q
      have hxy_eq : ((Φ₂₁ (mkCubePt q s₂)) 0, (Φ₂₁ (mkCubePt q s₂)) 1) =
          (1 - α) • pm_s2 j0 + α • pm_s2 j1 := by
        rw [hΦ_q, hMk_0, hMk_1]
      rw [hxy_eq]
      refine Set.mem_iUnion.mpr ⟨⟨j.val, by rw [hps₂_len]; omega⟩, ?_⟩
      simp only [ps₂, List.getElem_ofFn, segment_eq_image]
      exact ⟨α, ⟨hα0, hα1⟩, rfl⟩
    · 
      intro w hw
      rcases Set.mem_iUnion.mp hw with ⟨idx, hseg⟩
      have hj_lt : idx.val < M :=
        Nat.lt_of_lt_of_eq idx.isLt (by rw [hps₂_len]; omega)
      simp only [ps₂, List.getElem_ofFn, segment_eq_image] at hseg
      rcases hseg with ⟨α, hα, rfl⟩
      obtain ⟨hx_α, hΦ_α⟩ := hSeg_ps2 ⟨idx.val, hj_lt⟩ α hα
      exact ⟨_, hx_α, hΦ_α⟩
    · 
      let z0 : Fin (M + 1) := ⟨0, by omega⟩
      rw [hx₁_tgt_eq, hps₂_getD 0 (by omega)]
      change (pm_s2 z0).1 < x_bot_tgt s₁ c
      have hu0_eq : um_fn z0 = u_bot s₂ c := (hum_spec z0).2.2.2 rfl
      have hqm0 : mkCubePt (qm_s2 z0) s₂ = Ψ_coord (u_bot s₂ c) (-1) s₂ := by
        dsimp [qm_s2]; rw [show L_fn z0 = (0, -1) from hL0, hu0_eq]; simp [Ψ_coord]
      have hp0_eq : (pm_s2 z0).1 = x_bot_tgt s₂ c := by
        dsimp [pm_s2]; rw [hqm0]
      rw [hp0_eq]
      exact hxbot_lt_all s₁ hs₁ s₂ hs₂ c hc hκ_pos
    · 
      intro j α hα
      let jv : ℕ := j.val
      have hj_lt : jv < M := by
        have h1 : jv < ps₂.length - 1 := j.isLt
        rw [hps₂_len] at h1; omega
      have hlen_sub : ps₂.length - 1 = M := by rw [hps₂_len]; omega
      let j0 : Fin (M + 1) := ⟨jv, by omega⟩
      let j1 : Fin (M + 1) := ⟨jv + 1, by omega⟩
      change (let w := (1 - α) • ps₂.getD jv (0, 0) + α • ps₂.getD (jv + 1) (0, 0)
        w.1 ≤ 3 / 4 ∧ |w.2| ≤ 1 ∧
        (w.2 = -σ_ori ↔ (jv = 0 ∧ α = 0)) ∧
        (w.2 = σ_ori ↔ (jv + 1 = ps₂.length - 1 ∧ α = 1)))
      rw [hps₂_getD jv (by omega), hps₂_getD (jv + 1) (by omega), hlen_sub]
      obtain ⟨hx_α, hΦ_α⟩ := hSeg_ps2 ⟨jv, hj_lt⟩ α hα
      dsimp only at hx_α hΦ_α ⊢
      let q_α := (1 - α) • qm_s2 j0 + α • qm_s2 j1
      let w_α := (1 - α) • pm_s2 j0 + α • pm_s2 j1
      change w_α.1 ≤ 3 / 4 ∧ |w_α.2| ≤ 1 ∧
        (w_α.2 = -σ_ori ↔ (jv = 0 ∧ α = 0)) ∧
        (w_α.2 = σ_ori ↔ (jv + 1 = M ∧ α = 1))
      have hw1 : w_α.1 ≤ 3 / 4 := by
        have hm := (hMaps_Φ₂₁ _ hx_α).2.2
        rwa [hΦ_α, hMk_0] at hm
      obtain ⟨hy_neg, hy_pos, hy_lt⟩ := hY_Φ₂₁ _ hx_α
      rw [hΦ_α, hMk_1, hMk_1] at hy_neg hy_pos hy_lt
      have hw2 : |w_α.2| ≤ 1 := by
        have hq2_le : |q_α.2| ≤ 1 := hx_α.1 1
        rcases lt_or_eq_of_le hq2_le with hlt | heq
        · exact le_of_lt (hy_lt.mpr hlt)
        · rcases abs_eq (zero_le_one' ℝ) |>.mp heq with h1 | hm1
          · rw [hy_pos.mpr h1, hσ_ori_abs]
          · rw [hy_neg.mpr hm1, abs_neg, hσ_ori_abs]
      have hu0_Icc : um_fn j0 ∈ Set.Icc u_lo_half u_hi_half :=
        ⟨le_of_lt (hum_spec j0).1.1, le_of_lt (hum_spec j0).1.2⟩
      have hu1_Icc : um_fn j1 ∈ Set.Icc u_lo_half u_hi_half :=
        ⟨le_of_lt (hum_spec j1).1.1, le_of_lt (hum_spec j1).1.2⟩
      let u_α := (1 - α) * um_fn j0 + α * um_fn j1
      have hu_α_Icc : u_α ∈ Set.Icc u_lo_half u_hi_half :=
        ⟨by dsimp [u_α]; nlinarith only [hα.1, hα.2, hu0_Icc.1, hu1_Icc.1],
         by dsimp [u_α]; nlinarith only [hα.1, hα.2, hu0_Icc.2, hu1_Icc.2]⟩
      have hLine_gt0 : ∀ (m : Fin (M + 1)), 0 < m.val → ∀ u' ∈ Set.Icc u_lo_half u_hi_half,
          -1 < (L_fn m).1 * u' + (L_fn m).2 := by
        intro m hm_pos u' hu'
        have hAux : ∀ r : ℕ, (hr : r ≤ M) → 0 < r →
            -1 < (L_fn ⟨r, by omega⟩).1 * u' + (L_fn ⟨r, by omega⟩).2 := by
          intro r
          induction r with
          | zero => intro _ h0; omega
          | succ r' ih =>
            intro hr _
            have hstep := hOrd_step r' (by omega) u' hu'
            by_cases hr'0 : r' = 0
            · subst hr'0; rw [hL0] at hstep; linarith only [hstep]
            · have prev := ih (by omega) (by omega); linarith only [prev, hstep]
        exact hAux m.val (by omega) hm_pos
      have hLine_ltM : ∀ (m : Fin (M + 1)), m.val < M → ∀ u' ∈ Set.Icc u_lo_half u_hi_half,
          (L_fn m).1 * u' + (L_fn m).2 < 1 := by
        intro m hm_lt u' hu'
        have hAux : ∀ d : ℕ, ∀ r : ℕ, (hrd : r + d = M) → 0 < d →
            (L_fn ⟨r, by omega⟩).1 * u' + (L_fn ⟨r, by omega⟩).2 < 1 := by
          intro d
          induction d with
          | zero => intro _ _ h0; omega
          | succ d' ih =>
            intro r hrd _
            have hstep := hOrd_step r (by omega) u' hu'
            by_cases hd'0 : d' = 0
            · subst hd'0
              have hr1 : (⟨r + 1, by omega⟩ : Fin (M + 1)) = ⟨M, by omega⟩ :=
                Fin.ext (by simp only; omega)
              rw [hr1, hLM] at hstep; linarith only [hstep]
            · have nxt := ih (r + 1) (by omega) (by omega); linarith only [hstep, nxt]
        exact hAux (M - m.val) m.val (by omega) (by omega)
      refine ⟨hw1, hw2, ?_, ?_⟩
      · rw [hy_neg]
        change q_α.2 = -1 ↔ jv = 0 ∧ α = 0
        constructor
        · intro hqm1
          have hgap1 := hOrd_step jv hj_lt (um_fn j1) hu1_Icc
          have hid : q_α.2 - ((L_fn j0).1 * u_α + (L_fn j0).2) =
              α * ((L_fn j1).1 * um_fn j1 + (L_fn j1).2 -
                ((L_fn j0).1 * um_fn j1 + (L_fn j0).2)) := by
            dsimp [q_α, qm_s2, u_α]; ring
          have hge_m1 : -1 ≤ (L_fn j0).1 * u_α + (L_fn j0).2 := by
            by_cases hj0 : jv = 0
            · have heq0 : j0 = ⟨0, by omega⟩ := Fin.ext hj0
              rw [heq0, hL0]; norm_num
            · exact le_of_lt (hLine_gt0 j0 (by dsimp [j0]; omega) u_α hu_α_Icc)
          have hα_eq0 : α = 0 := by
            by_contra hα_ne
            have hα_pos : 0 < α := lt_of_le_of_ne hα.1 (Ne.symm hα_ne)
            nlinarith only [hqm1, hid, hge_m1, hα_pos, hgap1]
          have hj_eq0 : jv = 0 := by
            by_contra hj_ne
            have hgt := hLine_gt0 j0 (by dsimp [j0]; omega) u_α hu_α_Icc
            rw [hα_eq0, zero_mul] at hid
            linarith only [hqm1, hid, hgt]
          exact ⟨hj_eq0, hα_eq0⟩
        · rintro ⟨hj0, rfl⟩
          have heq0 : j0 = ⟨0, by omega⟩ := Fin.ext hj0
          change ((1 - (0 : ℝ)) • qm_s2 j0 + (0 : ℝ) • qm_s2 j1).2 = -1
          simp only [sub_zero, one_smul, zero_smul, add_zero]
          dsimp [qm_s2]; rw [heq0, hL0]; ring
      · rw [hy_pos]
        change q_α.2 = 1 ↔ jv + 1 = M ∧ α = 1
        constructor
        · intro hqp1
          have hgap0 := hOrd_step jv hj_lt (um_fn j0) hu0_Icc
          have hid : (L_fn j1).1 * u_α + (L_fn j1).2 - q_α.2 =
              (1 - α) * ((L_fn j1).1 * um_fn j0 + (L_fn j1).2 -
                ((L_fn j0).1 * um_fn j0 + (L_fn j0).2)) := by
            dsimp [q_α, qm_s2, u_α]; ring
          have hle_p1 : (L_fn j1).1 * u_α + (L_fn j1).2 ≤ 1 := by
            by_cases hjM : jv + 1 = M
            · have heqM : j1 = ⟨M, by omega⟩ := Fin.ext hjM
              rw [heqM, hLM]; norm_num
            · exact le_of_lt (hLine_ltM j1 (by dsimp [j1]; omega) u_α hu_α_Icc)
          have hα_eq1 : α = 1 := by
            by_contra hα_ne
            have h1α_pos : 0 < 1 - α := sub_pos.mpr (lt_of_le_of_ne hα.2 hα_ne)
            nlinarith only [hqp1, hid, hle_p1, h1α_pos, hgap0]
          have hj_eqM : jv + 1 = M := by
            by_contra hj_ne
            have hlt := hLine_ltM j1 (by dsimp [j1]; omega) u_α hu_α_Icc
            rw [hα_eq1, sub_self, zero_mul] at hid
            linarith only [hqp1, hid, hlt]
          exact ⟨hj_eqM, hα_eq1⟩
        · rintro ⟨hjM, rfl⟩
          have heqM : j1 = ⟨M, by omega⟩ := Fin.ext hjM
          change ((1 - (1 : ℝ)) • qm_s2 j0 + (1 : ℝ) • qm_s2 j1).2 = 1
          simp only [sub_self, zero_smul, zero_add, one_smul]
          dsimp [qm_s2]; rw [heqM, hLM]; ring

  obtain ⟨κ, hκ_cases, hCross_gen⟩ := hStage2

  
  
  
  have hStage3 : ∃ (s_star ε_slab : ℝ) (N_ch : ℕ) (α_line γ_line δ_line : ℕ → ℝ)
      (A_fn : Fin N_ch → (R3 →ᵃ[ℝ] R3)),
      0 < s_star ∧ 0 < ε_slab ∧
      s_star < ε₁ / 2 ∧ ε_slab ≤ s_star / 2 ∧ s_star + ε_slab < ε₁ ∧
      1 ≤ N_ch ∧
      α_line 0 = 0 ∧ γ_line 0 = 0 ∧ δ_line 0 = -1 ∧
      α_line N_ch = 0 ∧ γ_line N_ch = 0 ∧ δ_line N_ch = 1 ∧
      (∀ k : ℕ, k < N_ch →
        ∀ s ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab),
        ∀ u ∈ Set.Icc u_lo_half u_hi_half,
          α_line k * u + γ_line k * s + δ_line k <
            α_line (k + 1) * u + γ_line (k + 1) * s + δ_line (k + 1)) ∧
      (∀ k : Fin N_ch,
        ∀ s ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab),
        ∀ u ∈ Set.Icc u_lo_half u_hi_half,
        ∀ y : ℝ,
          α_line k.val * u + γ_line k.val * s + δ_line k.val ≤ y →
          y ≤ α_line (k.val + 1) * u + γ_line (k.val + 1) * s + δ_line (k.val + 1) →
          Ψ_coord u y s ∈ X₂ ∧ Φ₂₁ (Ψ_coord u y s) = (A_fn k) (Ψ_coord u y s)) := by
    let Lines_cand : Finset (ℝ × ℝ × ℝ) :=
      ((planes₃.filter (fun p => decide (p.2.1 ≠ 0))).map
        (fun p => (-p.1 / p.2.1, -p.2.2.1 / p.2.1, p.2.2.2 / p.2.1))).toFinset

    have hCand_eval_eq : ∀ (p : ℝ × ℝ × ℝ × ℝ) (u s : ℝ),
        (-p.1 / p.2.1) * u + (-p.2.2.1 / p.2.1) * s + p.2.2.2 / p.2.1 =
          (-p.1 / p.2.1) * u + (p.2.2.2 - p.2.2.1 * s) / p.2.1 := by
      intro p u s; ring

    have hCand_unpack : ∀ L ∈ Lines_cand, ∃ p ∈ planes₃,
        p.2.1 ≠ 0 ∧ L = (-p.1 / p.2.1, -p.2.2.1 / p.2.1, p.2.2.2 / p.2.1) := by
      intro L hL
      rcases List.mem_map.mp (List.mem_toFinset.mp hL) with ⟨p, hp_f, hEq⟩
      rcases List.mem_filter.mp hp_f with ⟨hp_mem, hb_dec⟩
      exact ⟨p, hp_mem, of_decide_eq_true hb_dec, hEq.symm⟩

    have hBot_cand : ((0 : ℝ), (0 : ℝ), (-1 : ℝ)) ∈ Lines_cand :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨(0, 1, 0, -1),
        List.mem_filter.mpr ⟨hp_bot_mem,
          decide_eq_true (by norm_num : ((0 : ℝ), (1 : ℝ), (0 : ℝ), (-1 : ℝ)).2.1 ≠ 0)⟩,
        by norm_num⟩)

    have hTop_cand : ((0 : ℝ), (0 : ℝ), (1 : ℝ)) ∈ Lines_cand :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨(0, 1, 0, 1),
        List.mem_filter.mpr ⟨hp_top_mem,
          decide_eq_true (by norm_num : ((0 : ℝ), (1 : ℝ), (0 : ℝ), (1 : ℝ)).2.1 ≠ 0)⟩,
        by norm_num⟩)

    let bad_horiz : List ℝ :=
      planes₃.filterMap fun p =>
        if p.1 = 0 ∧ p.2.1 = 0 ∧ p.2.2.1 ≠ 0 then some (p.2.2.2 / p.2.2.1) else none
    let bad_cross : List ℝ :=
      Lines_cand.toList.flatMap fun L₁ =>
        Lines_cand.toList.filterMap fun L₂ =>
          if L₁.2.1 ≠ L₂.2.1 then
            some (-((L₁.1 - L₂.1) * u_mid + (L₁.2.2 - L₂.2.2)) / (L₁.2.1 - L₂.2.1))
          else none
    let S_bad : Finset ℝ := (bad_horiz ++ bad_cross).toFinset

    
    have hs_star_ex : ∃ s_star : ℝ, 0 < s_star ∧ s_star < ε₁ / 2 ∧ s_star ∉ S_bad := by
      have hK_ex : ∃ K_bad : ℕ, K_bad = S_bad.card := ⟨S_bad.card, rfl⟩
      obtain ⟨K_bad, hK_eq⟩ := hK_ex
      let cand_fn : Fin (K_bad + 1) → ℝ :=
        fun j => (((j.val : ℝ) + 1) / ((K_bad : ℝ) + 2)) * (ε₁ / 2)
      have hK_den_pos : 0 < (K_bad : ℝ) + 2 :=
        add_pos_of_nonneg_of_pos (Nat.cast_nonneg K_bad) (by norm_num)
      have hcand_inj : Function.Injective cand_fn := by
        intro i j hij
        dsimp [cand_fn] at hij
        have h1 : (((i.val : ℝ) + 1) / ((K_bad : ℝ) + 2)) =
            (((j.val : ℝ) + 1) / ((K_bad : ℝ) + 2)) :=
          mul_right_cancel₀ (by linarith only [hε₁_pos]) hij
        have h2 : ((i.val : ℝ) + 1) * ((K_bad : ℝ) + 2) =
            ((j.val : ℝ) + 1) * ((K_bad : ℝ) + 2) :=
          (div_eq_div_iff (ne_of_gt hK_den_pos) (ne_of_gt hK_den_pos)).mp h1
        have h3 : (i.val : ℝ) + 1 = (j.val : ℝ) + 1 :=
          mul_right_cancel₀ (ne_of_gt hK_den_pos) h2
        have h4 : (i.val : ℝ) = (j.val : ℝ) := by linarith only [h3]
        exact Fin.ext (Nat.cast_injective h4)
      let C_set : Finset ℝ := Finset.univ.image cand_fn
      have hC_card : S_bad.card < C_set.card := by
        rw [Finset.card_image_of_injective _ hcand_inj, Finset.card_fin, ← hK_eq]
        omega
      obtain ⟨s_star, hs_C, hs_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hC_card
      rcases Finset.mem_image.mp hs_C with ⟨j_star, _, hcand_eq⟩
      have hj_num_pos : 0 < (j_star.val : ℝ) + 1 :=
        add_pos_of_nonneg_of_pos (Nat.cast_nonneg j_star.val) zero_lt_one
      have hs_star_pos : 0 < s_star := by
        rw [← hcand_eq]; dsimp [cand_fn]
        exact mul_pos (div_pos hj_num_pos hK_den_pos) (by linarith only [hε₁_pos])
      have hs_star_lt : s_star < ε₁ / 2 := by
        rw [← hcand_eq]; dsimp [cand_fn]
        have hj_lt : (j_star.val : ℝ) + 1 < (K_bad : ℝ) + 2 := by
          exact_mod_cast (show j_star.val + 1 < K_bad + 2 by omega)
        have hdiv_lt1 : (((j_star.val : ℝ) + 1) / ((K_bad : ℝ) + 2)) < 1 :=
          (div_lt_one hK_den_pos).mpr hj_lt
        nlinarith only [hdiv_lt1, hε₁_pos]
      exact ⟨s_star, hs_star_pos, hs_star_lt, hs_not_bad⟩
    obtain ⟨s_star, hs_star_pos, hs_star_lt, hs_not_bad⟩ := hs_star_ex
    have hs_star_ε₁ : s_star ∈ Set.Icc (-ε₁) ε₁ :=
      ⟨by linarith only [hs_star_pos, hε₁_pos], by linarith only [hs_star_lt, hε₁_pos]⟩

    
    let ev_star : ℝ × ℝ × ℝ → ℝ := fun L => L.1 * u_mid + L.2.1 * s_star + L.2.2
    let Lines_act : Finset (ℝ × ℝ × ℝ) := Lines_cand.filter (fun L => |ev_star L| ≤ 1)

    have hBot_act : ((0 : ℝ), (0 : ℝ), (-1 : ℝ)) ∈ Lines_act := by
      refine Finset.mem_filter.mpr ⟨hBot_cand, ?_⟩
      dsimp [ev_star]; norm_num
    have hTop_act : ((0 : ℝ), (0 : ℝ), (1 : ℝ)) ∈ Lines_act := by
      refine Finset.mem_filter.mpr ⟨hTop_cand, ?_⟩
      dsimp [ev_star]; norm_num

    have hInj_ev_star : Set.InjOn ev_star (Lines_act : Set (ℝ × ℝ × ℝ)) := by
      intro L₁ h₁ L₂ h₂ hEq
      have hL₁ : L₁ ∈ Lines_cand := (Finset.mem_filter.mp h₁).1
      have hL₂ : L₂ ∈ Lines_cand := (Finset.mem_filter.mp h₂).1
      obtain ⟨p₁, hp₁, hb₁, rfl⟩ := hCand_unpack L₁ hL₁
      obtain ⟨p₂, hp₂, hb₂, rfl⟩ := hCand_unpack L₂ hL₂
      dsimp only [ev_star] at hEq
      let y := (-p₁.1 / p₁.2.1) * u_mid + (-p₁.2.2.1 / p₁.2.1) * s_star + p₁.2.2.2 / p₁.2.1
      have heq₁ : p₁.1 * u_mid + p₁.2.1 * y + p₁.2.2.1 * s_star = p₁.2.2.2 := by
        apply (hPlane_line_iff p₁ hb₁ u_mid y s_star).mp
        dsimp [y]; exact hCand_eval_eq p₁ u_mid s_star
      have heq₂ : p₂.1 * u_mid + p₂.2.1 * y + p₂.2.2.1 * s_star = p₂.2.2.2 := by
        apply (hPlane_line_iff p₂ hb₂ u_mid y s_star).mp
        rw [← hCand_eval_eq p₂ u_mid s_star]
        dsimp [y]; exact hEq
      have hα_eq : -p₁.1 / p₁.2.1 = -p₂.1 / p₂.2.1 := by
        by_contra hne
        have hdet : p₁.1 * p₂.2.1 - p₂.1 * p₁.2.1 ≠ 0 := by
          intro h0; apply hne
          rw [div_eq_div_iff hb₁ hb₂]; linarith only [h0]
        exact hNo_inter p₁ hp₁ p₂ hp₂ hdet s_star hs_star_ε₁ u_mid hu_mid_Icc y ⟨heq₁, heq₂⟩
      have hγ_eq : -p₁.2.2.1 / p₁.2.1 = -p₂.2.2.1 / p₂.2.1 := by
        by_contra hγ_ne
        let L1c : ℝ × ℝ × ℝ := (-p₁.1 / p₁.2.1, -p₁.2.2.1 / p₁.2.1, p₁.2.2.2 / p₁.2.1)
        let L2c : ℝ × ℝ × ℝ := (-p₂.1 / p₂.2.1, -p₂.2.2.1 / p₂.2.1, p₂.2.2.2 / p₂.2.1)
        have hs_root : s_star =
            -((L1c.1 - L2c.1) * u_mid + (L1c.2.2 - L2c.2.2)) / (L1c.2.1 - L2c.2.1) := by
          rw [eq_div_iff (sub_ne_zero.mpr hγ_ne)]
          dsimp [L1c, L2c]; linarith only [hEq]
        have hmem_bad : s_star ∈ S_bad := by
          rw [hs_root]
          refine List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨L1c, Finset.mem_toList.mpr hL₁, List.mem_filterMap.mpr
              ⟨L2c, Finset.mem_toList.mpr hL₂, if_pos hγ_ne⟩⟩))
        exact hs_not_bad hmem_bad
      have hδ_eq : p₁.2.2.2 / p₁.2.1 = p₂.2.2.2 / p₂.2.1 := by
        rw [hα_eq, hγ_eq] at hEq; linarith only [hEq]
      exact Prod.ext hα_eq (Prod.ext hγ_eq hδ_eq)

    let V_act : Finset ℝ := Lines_act.image ev_star
    have hm1_V : (-1 : ℝ) ∈ V_act :=
      Finset.mem_image.mpr ⟨(0, 0, -1), hBot_act, by dsimp [ev_star]; ring⟩
    have hp1_V : (1 : ℝ) ∈ V_act :=
      Finset.mem_image.mpr ⟨(0, 0, 1), hTop_act, by dsimp [ev_star]; ring⟩
    have hcard_V : 2 ≤ V_act.card := by
      have hsub : ({(-1 : ℝ), 1} : Finset ℝ) ⊆ V_act := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact hm1_V
        · rw [Finset.mem_singleton.mp hx1]; exact hp1_V
      have hc := Finset.card_le_card hsub
      rwa [Finset.card_pair (by norm_num)] at hc

    let N_ch : ℕ := V_act.card - 1
    have hN_pos : 1 ≤ N_ch := by dsimp [N_ch]; omega
    have hV_card_eq : V_act.card = N_ch + 1 := by dsimp [N_ch]; omega
    let iso_act : Fin (N_ch + 1) ≃o V_act := V_act.orderIsoOfFin hV_card_eq

    let L_act : Fin (N_ch + 1) → ℝ × ℝ × ℝ := fun i =>
      Classical.choose (Finset.mem_image.mp (iso_act i).2)
    have hL_act_spec : ∀ i : Fin (N_ch + 1),
        L_act i ∈ Lines_act ∧ ev_star (L_act i) = (iso_act i).val :=
      fun i => Classical.choose_spec (Finset.mem_image.mp (iso_act i).2)

    have hV_bounds : ∀ v ∈ V_act, -1 ≤ v ∧ v ≤ 1 := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨L, hL, rfl⟩
      exact abs_le.mp (Finset.mem_filter.mp hL).2

    have hL_act_0 : L_act ⟨0, by omega⟩ = (0, 0, -1) := by
      let i0 : Fin (N_ch + 1) := ⟨0, by omega⟩
      change L_act i0 = (0, 0, -1)
      apply hInj_ev_star (hL_act_spec i0).1 hBot_act
      have hge : -1 ≤ (iso_act i0).val := (hV_bounds _ (iso_act i0).2).1
      let idx_m1 := iso_act.symm ⟨-1, hm1_V⟩
      have hle : (iso_act i0).val ≤ (iso_act idx_m1).val :=
        iso_act.monotone (Nat.zero_le idx_m1.val)
      have hiso_m1 : (iso_act idx_m1).val = -1 :=
        congrArg Subtype.val (iso_act.apply_symm_apply ⟨-1, hm1_V⟩)
      rw [hiso_m1] at hle
      have hev_eq : (iso_act i0).val = -1 := le_antisymm hle hge
      rw [(hL_act_spec i0).2, hev_eq]; dsimp [ev_star]; ring

    have hL_act_N : L_act ⟨N_ch, by omega⟩ = (0, 0, 1) := by
      let iN : Fin (N_ch + 1) := ⟨N_ch, by omega⟩
      change L_act iN = (0, 0, 1)
      apply hInj_ev_star (hL_act_spec iN).1 hTop_act
      have hle : (iso_act iN).val ≤ 1 := (hV_bounds _ (iso_act iN).2).2
      let idx_p1 := iso_act.symm ⟨1, hp1_V⟩
      have hge : (iso_act idx_p1).val ≤ (iso_act iN).val :=
        iso_act.monotone (Nat.le_of_lt_succ idx_p1.isLt)
      have hiso_p1 : (iso_act idx_p1).val = 1 :=
        congrArg Subtype.val (iso_act.apply_symm_apply ⟨1, hp1_V⟩)
      rw [hiso_p1] at hge
      have hev_eq : (iso_act iN).val = 1 := le_antisymm hle hge
      rw [(hL_act_spec iN).2, hev_eq]; dsimp [ev_star]; ring

    
    let r_bad : List ℝ := S_bad.toList.map (fun sb => |s_star - sb| / 2)
    let r_inact : List ℝ :=
      (Lines_cand \ Lines_act).toList.map
        (fun L => (|ev_star L| - 1) / (2 * (|L.2.1| + 1)))
    let r_gap : List ℝ :=
      (Finset.univ : Finset (Fin N_ch)).toList.map fun k =>
        let k0 : Fin (N_ch + 1) := ⟨k.val, by omega⟩
        let k1 : Fin (N_ch + 1) := ⟨k.val + 1, by omega⟩
        (ev_star (L_act k1) - ev_star (L_act k0)) /
          (2 * (|(L_act k1).2.1 - (L_act k0).2.1| + 1))

    let init_slab : ℝ := min (s_star / 2) ((ε₁ - s_star) / 2)
    have hinit_slab_pos : 0 < init_slab :=
      lt_min (by linarith only [hs_star_pos]) (by linarith only [hs_star_lt, hε₁_pos])

    have hr_all_pos : ∀ x ∈ r_bad ++ r_inact ++ r_gap, 0 < x := by
      intro x hx
      rcases List.mem_append.mp hx with hx12 | hx3
      · rcases List.mem_append.mp hx12 with hx1 | hx2
        · rcases List.mem_map.mp hx1 with ⟨sb, hsb_mem, rfl⟩
          have hsb : sb ∈ S_bad := Finset.mem_toList.mp hsb_mem
          have hne : s_star ≠ sb := fun hEq => hs_not_bad (hEq ▸ hsb)
          exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
        · rcases List.mem_map.mp hx2 with ⟨L, hL_mem, rfl⟩
          rcases Finset.mem_sdiff.mp (Finset.mem_toList.mp hL_mem) with ⟨_, hnot_act⟩
          have hL_cand : L ∈ Lines_cand :=
            (Finset.mem_sdiff.mp (Finset.mem_toList.mp hL_mem)).1
          have hgt1 : 1 < |ev_star L| :=
            not_le.mp (fun hle => hnot_act (Finset.mem_filter.mpr ⟨hL_cand, hle⟩))
          exact div_pos (by linarith only [hgt1]) (by linarith only [abs_nonneg L.2.1])
      · rcases List.mem_map.mp hx3 with ⟨k, _, rfl⟩
        let k0 : Fin (N_ch + 1) := ⟨k.val, by omega⟩
        let k1 : Fin (N_ch + 1) := ⟨k.val + 1, by omega⟩
        have hlt : ev_star (L_act k0) < ev_star (L_act k1) := by
          rw [(hL_act_spec k0).2, (hL_act_spec k1).2]
          exact iso_act.strictMono (show k0 < k1 by change k.val < k.val + 1; omega)
        exact div_pos (by linarith only [hlt])
          (by linarith only [abs_nonneg ((L_act k1).2.1 - (L_act k0).2.1)])

    have hε_slab_ex : ∃ ε_slab : ℝ,
        0 < ε_slab ∧ ε_slab ≤ init_slab ∧
        ∀ x ∈ r_bad ++ r_inact ++ r_gap, ε_slab ≤ x :=
      ⟨(r_bad ++ r_inact ++ r_gap).foldr min init_slab,
       hFoldr_min (r_bad ++ r_inact ++ r_gap) init_slab hinit_slab_pos hr_all_pos⟩
    obtain ⟨ε_slab, hε_slab_pos, hε_slab_le_init, hε_slab_le_mem⟩ := hε_slab_ex

    have hε_slab_le_s2 : ε_slab ≤ s_star / 2 :=
      le_trans hε_slab_le_init (min_le_left _ _)
    have hε_slab_le_rem : ε_slab ≤ (ε₁ - s_star) / 2 :=
      le_trans hε_slab_le_init (min_le_right _ _)
    have hslab_lt_ε₁ : s_star + ε_slab < ε₁ := by
      linarith only [hs_star_lt, hε_slab_le_rem, hε₁_pos]
    have hslab_in_ε₁ : ∀ {s : ℝ}, s ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab) →
        s ∈ Set.Icc (-ε₁) ε₁ :=
      fun hs => ⟨by linarith only [hs.1, hε_slab_le_s2, hs_star_pos, hε₁_pos],
                 by linarith only [hs.2, hslab_lt_ε₁]⟩

    
    have hslab_not_bad : ∀ {s : ℝ}, s ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab) →
        s ∉ S_bad := by
      intro s hs hsb
      have hmem : |s_star - s| / 2 ∈ r_bad ++ r_inact ++ r_gap :=
        List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨s, Finset.mem_toList.mpr hsb, rfl⟩))
      have hle : ε_slab ≤ |s_star - s| / 2 := hε_slab_le_mem _ hmem
      have habs : |s_star - s| ≤ ε_slab :=
        abs_le.mpr ⟨by linarith only [hs.2], by linarith only [hs.1]⟩
      linarith only [hle, habs, hε_slab_pos]

    
    have hSlab_act : ∀ L ∈ Lines_cand,
        ∀ s ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab),
        ∀ u' ∈ Set.Icc u_lo_half u_hi_half,
          |L.1 * u' + L.2.1 * s + L.2.2| < 1 → L ∈ Lines_act := by
      intro L hL s hs u' hu' hlt1
      obtain ⟨p, hp, hb0, hLp⟩ := hCand_unpack L hL
      have hmid_le1 : |L.1 * u_mid + L.2.1 * s + L.2.2| ≤ 1 := by
        rw [hLp] at hlt1 ⊢
        dsimp only at hlt1 ⊢
        rw [hCand_eval_eq] at hlt1 ⊢
        exact hAct_of_lt1 p hp hb0 s (hslab_in_ε₁ hs) u' hu' hlt1
      by_contra hnot_act
      have hgt1 : 1 < |ev_star L| :=
        not_le.mp (fun hle => hnot_act (Finset.mem_filter.mpr ⟨hL, hle⟩))
      have hsdiff : L ∈ Lines_cand \ Lines_act := Finset.mem_sdiff.mpr ⟨hL, hnot_act⟩
      have hmem : (|ev_star L| - 1) / (2 * (|L.2.1| + 1)) ∈ r_bad ++ r_inact ++ r_gap :=
        List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨L, Finset.mem_toList.mpr hsdiff, rfl⟩))
      have hle_step : ε_slab ≤ (|ev_star L| - 1) / (2 * (|L.2.1| + 1)) :=
        hε_slab_le_mem _ hmem
      have hden_pos : 0 < 2 * (|L.2.1| + 1) := by linarith only [abs_nonneg L.2.1]
      have hmul_le : ε_slab * (2 * (|L.2.1| + 1)) ≤ |ev_star L| - 1 :=
        (le_div_iff₀ hden_pos).mp hle_step
      have hs_diff : |s - s_star| ≤ ε_slab :=
        abs_le.mpr ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
      have hdrift : |L.2.1 * (s - s_star)| < (|ev_star L| - 1) / 2 := by
        rw [abs_mul]
        have hnn1 : 0 ≤ |L.2.1| := abs_nonneg _
        have hnn2 : 0 ≤ |s - s_star| := abs_nonneg _
        nlinarith only [hmul_le, hs_diff, hε_slab_pos, hgt1, hnn1, hnn2]
      rcases abs_lt.mp hdrift with ⟨hdr_lo, hdr_hi⟩
      rcases abs_le.mp hmid_le1 with ⟨hm_lo, hm_hi⟩
      have hrel : L.1 * u_mid + L.2.1 * s + L.2.2 =
          ev_star L + L.2.1 * (s - s_star) := by dsimp [ev_star]; ring
      rcases lt_abs.mp hgt1 with hev_pos | hev_neg
      · have habs_ev : |ev_star L| = ev_star L := abs_of_pos (by linarith only [hev_pos])
        rw [habs_ev] at hdr_lo
        linarith only [hm_hi, hrel, hdr_lo, hev_pos]
      · have habs_ev : |ev_star L| = -ev_star L := abs_of_neg (by linarith only [hev_neg])
        rw [habs_ev] at hdr_hi
        linarith only [hm_lo, hrel, hdr_hi, hev_neg]

    
    have hOrd3D_step : ∀ (k : ℕ) (hk : k < N_ch),
        ∀ s ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab),
        ∀ u ∈ Set.Icc u_lo_half u_hi_half,
          (L_act ⟨k, by omega⟩).1 * u + (L_act ⟨k, by omega⟩).2.1 * s +
              (L_act ⟨k, by omega⟩).2.2 <
            (L_act ⟨k + 1, by omega⟩).1 * u + (L_act ⟨k + 1, by omega⟩).2.1 * s +
              (L_act ⟨k + 1, by omega⟩).2.2 := by
      intro k hk s hs u hu
      let k_fin : Fin N_ch := ⟨k, hk⟩
      let k0 : Fin (N_ch + 1) := ⟨k, by omega⟩
      let k1 : Fin (N_ch + 1) := ⟨k + 1, by omega⟩
      have hlt_star : ev_star (L_act k0) < ev_star (L_act k1) := by
        rw [(hL_act_spec k0).2, (hL_act_spec k1).2]
        exact iso_act.strictMono (show k0 < k1 by change k < k + 1; omega)
      have hmem : (ev_star (L_act k1) - ev_star (L_act k0)) /
          (2 * (|(L_act k1).2.1 - (L_act k0).2.1| + 1)) ∈ r_bad ++ r_inact ++ r_gap :=
        List.mem_append_right _ (List.mem_map.mpr
          ⟨k_fin, Finset.mem_toList.mpr (Finset.mem_univ k_fin), rfl⟩)
      have hle_step := hε_slab_le_mem _ hmem
      have hden_pos : 0 < 2 * (|(L_act k1).2.1 - (L_act k0).2.1| + 1) := by
        linarith only [abs_nonneg ((L_act k1).2.1 - (L_act k0).2.1)]
      have hmul_le : ε_slab * (2 * (|(L_act k1).2.1 - (L_act k0).2.1| + 1)) ≤
          ev_star (L_act k1) - ev_star (L_act k0) :=
        (le_div_iff₀ hden_pos).mp hle_step
      have hs_diff : |s - s_star| ≤ ε_slab :=
        abs_le.mpr ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
      have hdrift : |((L_act k1).2.1 - (L_act k0).2.1) * (s - s_star)| <
          (ev_star (L_act k1) - ev_star (L_act k0)) / 2 := by
        rw [abs_mul]
        have hnn1 : 0 ≤ |(L_act k1).2.1 - (L_act k0).2.1| := abs_nonneg _
        have hnn2 : 0 ≤ |s - s_star| := abs_nonneg _
        nlinarith only [hmul_le, hs_diff, hε_slab_pos, hlt_star, hnn1, hnn2]
      let g_mid := ((L_act k1).1 * u_mid + (L_act k1).2.1 * s + (L_act k1).2.2) -
        ((L_act k0).1 * u_mid + (L_act k0).2.1 * s + (L_act k0).2.2)
      have hg_mid_pos : 0 < g_mid := by
        have hrel : g_mid = (ev_star (L_act k1) - ev_star (L_act k0)) +
            ((L_act k1).2.1 - (L_act k0).2.1) * (s - s_star) := by
          dsimp [g_mid, ev_star]; ring
        have hdr_lo := (abs_lt.mp hdrift).1
        linarith only [hrel, hdr_lo, hlt_star]
      change (L_act k0).1 * u + (L_act k0).2.1 * s + (L_act k0).2.2 <
        (L_act k1).1 * u + (L_act k1).2.1 * s + (L_act k1).2.2
      by_contra hnot
      have hle_u : (L_act k1).1 * u + (L_act k1).2.1 * s + (L_act k1).2.2 ≤
          (L_act k0).1 * u + (L_act k0).2.1 * s + (L_act k0).2.2 := not_lt.mp hnot
      by_cases hα_eq : (L_act k0).1 = (L_act k1).1
      · have heq_diff : ((L_act k1).1 * u + (L_act k1).2.1 * s + (L_act k1).2.2) -
            ((L_act k0).1 * u + (L_act k0).2.1 * s + (L_act k0).2.2) = g_mid := by
          dsimp [g_mid]; rw [hα_eq]; ring
        linarith only [hle_u, heq_diff, hg_mid_pos]
      · let g_u := ((L_act k1).1 * u + (L_act k1).2.1 * s + (L_act k1).2.2) -
          ((L_act k0).1 * u + (L_act k0).2.1 * s + (L_act k0).2.2)
        have hden_g : 0 < g_mid - g_u := by dsimp [g_u]; linarith only [hg_mid_pos, hle_u]
        let θ := g_mid / (g_mid - g_u)
        have hθ0 : 0 ≤ θ := div_nonneg (le_of_lt hg_mid_pos) (le_of_lt hden_g)
        have hθ1 : θ ≤ 1 := (div_le_one hden_g).mpr (by dsimp [g_u]; linarith only [hle_u])
        let u' := (1 - θ) * u_mid + θ * u
        have hu' : u' ∈ Set.Icc u_lo_half u_hi_half :=
          ⟨by dsimp [u']; nlinarith only [hθ0, hθ1, hu_mid_Icc.1, hu.1],
           by dsimp [u']; nlinarith only [hθ0, hθ1, hu_mid_Icc.2, hu.2]⟩
        have hEq_u' : (L_act k0).1 * u' + (L_act k0).2.1 * s + (L_act k0).2.2 =
            (L_act k1).1 * u' + (L_act k1).2.1 * s + (L_act k1).2.2 := by
          have hmul : θ * (g_mid - g_u) = g_mid := div_mul_cancel₀ _ (ne_of_gt hden_g)
          dsimp [u', g_mid, g_u] at hmul ⊢; linear_combination hmul
        obtain ⟨p₀, hp₀, hb₀, hLp₀⟩ :=
          hCand_unpack _ (Finset.mem_filter.mp (hL_act_spec k0).1).1
        obtain ⟨p₁, hp₁, hb₁, hLp₁⟩ :=
          hCand_unpack _ (Finset.mem_filter.mp (hL_act_spec k1).1).1
        let y' := (L_act k0).1 * u' + (L_act k0).2.1 * s + (L_act k0).2.2
        have heq₀ : p₀.1 * u' + p₀.2.1 * y' + p₀.2.2.1 * s = p₀.2.2.2 := by
          apply (hPlane_line_iff p₀ hb₀ u' y' s).mp
          rw [← hCand_eval_eq]; dsimp [y']; rw [hLp₀]
        have heq₁ : p₁.1 * u' + p₁.2.1 * y' + p₁.2.2.1 * s = p₁.2.2.2 := by
          apply (hPlane_line_iff p₁ hb₁ u' y' s).mp
          rw [← hCand_eval_eq]; dsimp [y']; rw [hEq_u', hLp₁]
        have hdet : p₀.1 * p₁.2.1 - p₁.1 * p₀.2.1 ≠ 0 := by
          intro h0; apply hα_eq
          rw [hLp₀, hLp₁]; dsimp only
          rw [div_eq_div_iff hb₀ hb₁]; linarith only [h0]
        exact hNo_inter p₀ hp₀ p₁ hp₁ hdet s (hslab_in_ε₁ hs) u' hu' y' ⟨heq₀, heq₁⟩

    have hOrd3D_le : ∀ a b : Fin (N_ch + 1), a ≤ b →
        ∀ s ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab),
        ∀ u ∈ Set.Icc u_lo_half u_hi_half,
          (L_act a).1 * u + (L_act a).2.1 * s + (L_act a).2.2 ≤
            (L_act b).1 * u + (L_act b).2.1 * s + (L_act b).2.2 := by
      intro a b hab s hs u hu
      have hAux : ∀ (r : ℕ) (hr : r ≤ N_ch) (l : ℕ) (hlr : l ≤ r),
          (L_act ⟨l, by omega⟩).1 * u + (L_act ⟨l, by omega⟩).2.1 * s + (L_act ⟨l, by omega⟩).2.2 ≤
            (L_act ⟨r, by omega⟩).1 * u + (L_act ⟨r, by omega⟩).2.1 * s + (L_act ⟨r, by omega⟩).2.2 := by
        intro r
        induction r with
        | zero =>
          intro hr l hlr
          have hl0 : l = 0 := by omega
          subst hl0; exact le_rfl
        | succ r' ih =>
          intro hr l hlr
          rcases eq_or_lt_of_le hlr with rfl | hlt
          · exact le_rfl
          · have hprev := ih (by omega) l (by omega)
            have hstep := hOrd3D_step r' (by omega) s hs u hu
            linarith only [hprev, hstep]
      exact hAux b.val (by omega) a.val hab

    
    have hChamber3D_ex : ∀ k : Fin N_ch, ∃ A_k : R3 →ᵃ[ℝ] R3,
        ∀ s ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab),
        ∀ u ∈ Set.Icc u_lo_half u_hi_half,
        ∀ y : ℝ,
          (L_act ⟨k.val, by omega⟩).1 * u + (L_act ⟨k.val, by omega⟩).2.1 * s +
              (L_act ⟨k.val, by omega⟩).2.2 ≤ y →
          y ≤ (L_act ⟨k.val + 1, by omega⟩).1 * u + (L_act ⟨k.val + 1, by omega⟩).2.1 * s +
              (L_act ⟨k.val + 1, by omega⟩).2.2 →
          Ψ_coord u y s ∈ X₂ ∧ Φ₂₁ (Ψ_coord u y s) = A_k (Ψ_coord u y s) := by
      intro k
      let k0 : Fin (N_ch + 1) := ⟨k.val, by omega⟩
      let k1 : Fin (N_ch + 1) := ⟨k.val + 1, by omega⟩
      have hs_star_slab : s_star ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab) :=
        ⟨by linarith only [hε_slab_pos], by linarith only [hε_slab_pos]⟩
      have hlt_mid : ev_star (L_act k0) < ev_star (L_act k1) :=
        hOrd3D_step k.val k.isLt s_star hs_star_slab u_mid hu_mid_Icc
      let y_c : ℝ := (ev_star (L_act k0) + ev_star (L_act k1)) / 2
      have hyc_gt : (L_act k0).1 * u_mid + (L_act k0).2.1 * s_star + (L_act k0).2.2 < y_c := by
        dsimp [y_c, ev_star] at hlt_mid ⊢; linarith only [hlt_mid]
      have hyc_lt : y_c < (L_act k1).1 * u_mid + (L_act k1).2.1 * s_star + (L_act k1).2.2 := by
        dsimp [y_c, ev_star] at hlt_mid ⊢; linarith only [hlt_mid]
      have hyc_Icc : y_c ∈ Set.Icc (-1 : ℝ) 1 := by
        have h0 := hOrd3D_le ⟨0, by omega⟩ k0 (Nat.zero_le _) s_star hs_star_slab u_mid hu_mid_Icc
        have h1 := hOrd3D_le k1 ⟨N_ch, by omega⟩ (Nat.le_of_lt_succ k1.isLt)
          s_star hs_star_slab u_mid hu_mid_Icc
        rw [hL_act_0] at h0; rw [hL_act_N] at h1
        exact ⟨by linarith only [h0, hyc_gt], by linarith only [hyc_lt, h1]⟩
      have hs_star_ε₀ : s_star ∈ Set.Icc (-ε₀) ε₀ :=
        ⟨by linarith only [hs_star_ε₁.1, hε₁_le_ε₀], by linarith only [hs_star_ε₁.2, hε₁_le_ε₀]⟩
      have hxc_X2 : Ψ_coord u_mid y_c s_star ∈ X₂ :=
        hΨ_in_X2 (hu_clean_sub hu_mid_Icc) hyc_Icc hs_star_ε₀
      have hxc_part : ∃ H ∈ cells_Φ, Ψ_coord u_mid y_c s_star ∈ polyCellSet H := by
        rw [hPart_Φ.2.2] at hxc_X2; exact hxc_X2
      obtain ⟨H_k, hH_k_mem, hxc_Hk⟩ := hxc_part
      obtain ⟨A_k, hAk_eq⟩ := hAff_Φ H_k hH_k_mem
      refine ⟨A_k, ?_⟩
      intro s hs u hu y hylo hyhi
      have hy_Icc : y ∈ Set.Icc (-1 : ℝ) 1 := by
        have h0 := hOrd3D_le ⟨0, by omega⟩ k0 (Nat.zero_le _) s hs u hu
        have h1 := hOrd3D_le k1 ⟨N_ch, by omega⟩ (Nat.le_of_lt_succ k1.isLt) s hs u hu
        rw [hL_act_0] at h0; rw [hL_act_N] at h1
        exact ⟨by linarith only [h0, hylo], by linarith only [hyhi, h1]⟩
      have hs_ε₁ := hslab_in_ε₁ hs
      have hs_ε₀ : s ∈ Set.Icc (-ε₀) ε₀ :=
        ⟨by linarith only [hs_ε₁.1, hε₁_le_ε₀], by linarith only [hs_ε₁.2, hε₁_le_ε₀]⟩
      have hx_X2 : Ψ_coord u y s ∈ X₂ := hΨ_in_X2 (hu_clean_sub hu) hy_Icc hs_ε₀
      refine ⟨hx_X2, hAk_eq ?_⟩
      intro nd hnd
      rw [hInner_Ψ]
      let p : ℝ × ℝ × ℝ × ℝ := (σ * nd.1 0, nd.1 1, nd.1 2, nd.2 + (1 / 2) * nd.1 0)
      have hp_mem : p ∈ planes₃ := hCell_plane_mem H_k hH_k_mem nd hnd
      have hcenter_le : p.1 * u_mid + p.2.1 * y_c + p.2.2.1 * s_star ≤ p.2.2.2 :=
        (hInner_Ψ nd.1 nd.2 u_mid y_c s_star).mp (hxc_Hk nd hnd)
      
      have hOpen3D_le : ∀ u' y' s' : ℝ,
          s_star - ε_slab < s' → s' < s_star + ε_slab →
          u_lo_half < u' → u' < u_hi_half →
          (L_act k0).1 * u' + (L_act k0).2.1 * s' + (L_act k0).2.2 < y' →
          y' < (L_act k1).1 * u' + (L_act k1).2.1 * s' + (L_act k1).2.2 →
          p.1 * u' + p.2.1 * y' + p.2.2.1 * s' ≤ p.2.2.2 := by
        intro u' y' s' hs'1 hs'2 hu'1 hu'2 hy'1 hy'2
        by_contra hgt
        let E0 := p.2.2.2 - (p.1 * u_mid + p.2.1 * y_c + p.2.2.1 * s_star)
        let E1 := (p.1 * u' + p.2.1 * y' + p.2.2.1 * s') - p.2.2.2
        have hE0 : 0 ≤ E0 := by dsimp [E0]; linarith only [hcenter_le]
        have hE1 : 0 < E1 := by dsimp [E1]; linarith only [not_le.mp hgt]
        have hden : 0 < E0 + E1 := by linarith only [hE0, hE1]
        let θ := E0 / (E0 + E1)
        have hθ0 : 0 ≤ θ := div_nonneg hE0 (le_of_lt hden)
        have hθ1 : θ < 1 := (div_lt_one hden).mpr (by linarith only [hE1])
        let u'' := (1 - θ) * u_mid + θ * u'
        let y'' := (1 - θ) * y_c + θ * y'
        let s'' := (1 - θ) * s_star + θ * s'
        have hu''_Icc : u'' ∈ Set.Icc u_lo_half u_hi_half :=
          ⟨by dsimp [u'']; nlinarith only [hθ0, hθ1, hu_mid_Ioo.1, hu'1],
           by dsimp [u'']; nlinarith only [hθ0, hθ1, hu_mid_Ioo.2, hu'2]⟩
        have hs''_slab : s'' ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab) :=
          ⟨by dsimp [s'']; nlinarith only [hθ0, hθ1, hε_slab_pos, hs'1],
           by dsimp [s'']; nlinarith only [hθ0, hθ1, hε_slab_pos, hs'2]⟩
        have hy''_lo : (L_act k0).1 * u'' + (L_act k0).2.1 * s'' + (L_act k0).2.2 < y'' := by
          dsimp [u'', y'', s'']; nlinarith only [hθ0, hθ1, hyc_gt, hy'1]
        have hy''_hi : y'' < (L_act k1).1 * u'' + (L_act k1).2.1 * s'' + (L_act k1).2.2 := by
          dsimp [u'', y'', s'']; nlinarith only [hθ0, hθ1, hyc_lt, hy'2]
        have hp_zero : p.1 * u'' + p.2.1 * y'' + p.2.2.1 * s'' = p.2.2.2 := by
          have hmul : θ * (E0 + E1) = E0 := div_mul_cancel₀ _ (ne_of_gt hden)
          dsimp [u'', y'', s'', E0, E1] at hmul ⊢; linear_combination hmul
        by_cases hb0 : p.2.1 = 0
        · by_cases ha0 : p.1 = 0
          · by_cases hc0 : p.2.2.1 = 0
            · dsimp [E1] at hE1; rw [ha0, hb0, hc0] at hcenter_le hE1
              linarith only [hcenter_le, hE1]
            · rw [ha0, hb0, zero_mul, zero_mul, zero_add, zero_add] at hp_zero
              have hs''_eq : s'' = p.2.2.2 / p.2.2.1 :=
                (eq_div_iff hc0).mpr (by linarith only [hp_zero])
              have hs''_bad : s'' ∈ S_bad := by
                rw [hs''_eq]
                refine List.mem_toFinset.mpr (List.mem_append_left _
                  (List.mem_filterMap.mpr ⟨p, hp_mem, if_pos ⟨ha0, hb0, hc0⟩⟩))
              exact hslab_not_bad hs''_slab hs''_bad
          · rw [hb0, zero_mul, add_zero] at hp_zero
            exact hNo_inter p hp_mem (0, 1, 0, -1) hp_bot_mem (by simp [ha0])
              s'' (hslab_in_ε₁ hs''_slab) u'' hu''_Icc (-1)
              ⟨by rw [hb0]; linarith only [hp_zero], by ring⟩
        · let L_p : ℝ × ℝ × ℝ := (-p.1 / p.2.1, -p.2.2.1 / p.2.1, p.2.2.2 / p.2.1)
          have hLp_cand : L_p ∈ Lines_cand :=
            List.mem_toFinset.mpr (List.mem_map.mpr
              ⟨p, List.mem_filter.mpr ⟨hp_mem, decide_eq_true hb0⟩, rfl⟩)
          have hy''_eq : y'' = L_p.1 * u'' + L_p.2.1 * s'' + L_p.2.2 := by
            dsimp [L_p]; rw [hCand_eval_eq]
            exact (hPlane_line_iff p hb0 u'' y'' s'').mpr hp_zero
          have hy''_abs_lt : |L_p.1 * u'' + L_p.2.1 * s'' + L_p.2.2| < 1 := by
            rw [← hy''_eq]
            have h0 := hOrd3D_le ⟨0, by omega⟩ k0 (Nat.zero_le _) s'' hs''_slab u'' hu''_Icc
            have h1 := hOrd3D_le k1 ⟨N_ch, by omega⟩ (Nat.le_of_lt_succ k1.isLt)
              s'' hs''_slab u'' hu''_Icc
            rw [hL_act_0] at h0; rw [hL_act_N] at h1
            exact abs_lt.mpr ⟨by linarith only [h0, hy''_lo], by linarith only [hy''_hi, h1]⟩
          have hLp_act : L_p ∈ Lines_act :=
            hSlab_act L_p hLp_cand s'' hs''_slab u'' hu''_Icc hy''_abs_lt
          have hLp_V : ev_star L_p ∈ V_act := Finset.mem_image_of_mem ev_star hLp_act
          let idx := iso_act.symm ⟨ev_star L_p, hLp_V⟩
          have hLp_eq : L_p = L_act idx := by
            apply hInj_ev_star hLp_act (hL_act_spec idx).1
            rw [(hL_act_spec idx).2]
            exact (congrArg Subtype.val (iso_act.apply_symm_apply ⟨ev_star L_p, hLp_V⟩)).symm
          by_cases hle_k : idx.val ≤ k.val
          · have hle_u := hOrd3D_le idx k0 hle_k s'' hs''_slab u'' hu''_Icc
            rw [← hLp_eq, ← hy''_eq] at hle_u
            linarith only [hle_u, hy''_lo]
          · have hge_k1 : k1.val ≤ idx.val := by dsimp [k1]; omega
            have hge_u := hOrd3D_le k1 idx hge_k1 s'' hs''_slab u'' hu''_Icc
            rw [← hLp_eq, ← hy''_eq] at hge_u
            linarith only [hge_u, hy''_hi]
      
      change p.1 * u + p.2.1 * y + p.2.2.1 * s ≤ p.2.2.2
      by_contra hgt_cl
      let δ_pos := (p.1 * u + p.2.1 * y + p.2.2.1 * s) - p.2.2.2
      have hδ_pos : 0 < δ_pos := by dsimp [δ_pos]; linarith only [not_le.mp hgt_cl]
      let step_M := |p.1 * (u_mid - u) + p.2.1 * (y_c - y) + p.2.2.1 * (s_star - s)| + 1
      have hstep_pos : 0 < 2 * step_M := by
        dsimp [step_M]
        linarith only [abs_nonneg (p.1 * (u_mid - u) + p.2.1 * (y_c - y) + p.2.2.1 * (s_star - s))]
      let θ := min (1 / 2) (δ_pos / (2 * step_M))
      have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hδ_pos hstep_pos)
      have hθ_lt1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hθ_mul : θ * (2 * step_M) ≤ δ_pos :=
        (le_div_iff₀ hstep_pos).mp (min_le_right _ _)
      let u_t := (1 - θ) * u + θ * u_mid
      let y_t := (1 - θ) * y + θ * y_c
      let s_t := (1 - θ) * s + θ * s_star
      have hopen_ineq := hOpen3D_le u_t y_t s_t
        (by dsimp [s_t]; nlinarith only [hθ_pos, hθ_lt1, hs.1, hε_slab_pos])
        (by dsimp [s_t]; nlinarith only [hθ_pos, hθ_lt1, hs.2, hε_slab_pos])
        (by dsimp [u_t]; nlinarith only [hθ_pos, hθ_lt1, hu.1, hu_mid_Ioo.1])
        (by dsimp [u_t]; nlinarith only [hθ_pos, hθ_lt1, hu.2, hu_mid_Ioo.2])
        (by dsimp [u_t, y_t, s_t]; nlinarith only [hθ_pos, hθ_lt1, hylo, hyc_gt])
        (by dsimp [u_t, y_t, s_t]; nlinarith only [hθ_pos, hθ_lt1, hyhi, hyc_lt])
      have hlin_val : p.1 * u_t + p.2.1 * y_t + p.2.2.1 * s_t =
          p.2.2.2 + δ_pos + θ * (p.1 * (u_mid - u) + p.2.1 * (y_c - y) + p.2.2.1 * (s_star - s)) := by
        dsimp [u_t, y_t, s_t, δ_pos]; ring
      have habs_lo :=
        (abs_le.mp (le_refl |p.1 * (u_mid - u) + p.2.1 * (y_c - y) + p.2.2.1 * (s_star - s)|)).1
      have hstep_def :
          |p.1 * (u_mid - u) + p.2.1 * (y_c - y) + p.2.2.1 * (s_star - s)| = step_M - 1 := by
        dsimp [step_M]; ring
      rw [hstep_def] at habs_lo
      nlinarith only [hopen_ineq, hlin_val, habs_lo, hθ_pos, hθ_mul, hδ_pos]

    let α_line : ℕ → ℝ := fun k => if hk : k < N_ch + 1 then (L_act ⟨k, hk⟩).1 else 0
    let γ_line : ℕ → ℝ := fun k => if hk : k < N_ch + 1 then (L_act ⟨k, hk⟩).2.1 else 0
    let δ_line : ℕ → ℝ := fun k => if hk : k < N_ch + 1 then (L_act ⟨k, hk⟩).2.2 else 0

    have hLine_eq : ∀ (k : ℕ) (hk : k < N_ch + 1),
        α_line k = (L_act ⟨k, hk⟩).1 ∧
        γ_line k = (L_act ⟨k, hk⟩).2.1 ∧
        δ_line k = (L_act ⟨k, hk⟩).2.2 :=
      fun k hk => ⟨dif_pos hk, dif_pos hk, dif_pos hk⟩

    refine ⟨s_star, ε_slab, N_ch, α_line, γ_line, δ_line,
      fun k => Classical.choose (hChamber3D_ex k),
      hs_star_pos, hε_slab_pos, hs_star_lt, hε_slab_le_s2, hslab_lt_ε₁, hN_pos,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [(hLine_eq 0 (by omega)).1, hL_act_0]
    · rw [(hLine_eq 0 (by omega)).2.1, hL_act_0]
    · rw [(hLine_eq 0 (by omega)).2.2, hL_act_0]
    · rw [(hLine_eq N_ch (by omega)).1, hL_act_N]
    · rw [(hLine_eq N_ch (by omega)).2.1, hL_act_N]
    · rw [(hLine_eq N_ch (by omega)).2.2, hL_act_N]
    · intro k hk s hs u hu
      obtain ⟨ha0, hg0, hd0⟩ := hLine_eq k (by omega)
      obtain ⟨ha1, hg1, hd1⟩ := hLine_eq (k + 1) (by omega)
      rw [ha0, hg0, hd0, ha1, hg1, hd1]
      exact hOrd3D_step k hk s hs u hu
    · intro k s hs u hu y hylo hyhi
      obtain ⟨ha0, hg0, hd0⟩ := hLine_eq k.val (by omega)
      obtain ⟨ha1, hg1, hd1⟩ := hLine_eq (k.val + 1) (by omega)
      rw [ha0, hg0, hd0] at hylo
      rw [ha1, hg1, hd1] at hyhi
      exact Classical.choose_spec (hChamber3D_ex k) s hs u hu y hylo hyhi

  obtain ⟨s_star, ε_slab, N_ch, α_line, γ_line, δ_line, A_fn,
    hs_star_pos, hε_slab_pos, hs_star_lt_ε12, hε_slab_le_s2, hslab_lt_ε₁, hN_pos,
    hα0, hγ0, hδ0, hαN, hγN, hδN, hOrd3D, hCh3D⟩ := hStage3

  
  
  
  have hκ_abs : |κ| = 1 := by
    rcases hκ_cases with h | h <;> rw [h] <;> norm_num
  have hκ_ne : κ ≠ 0 := by
    rcases hκ_cases with h | h <;> linarith only [h]

  have hslab_symm_ε₁ : ∀ {s : ℝ}, s ∈ Set.Icc (-(s_star + ε_slab)) (s_star + ε_slab) →
      s ∈ Set.Icc (-ε₁) ε₁ :=
    fun hs => ⟨by linarith only [hs.1, hslab_lt_ε₁], by linarith only [hs.2, hslab_lt_ε₁]⟩
  have hslab_sub_symm : ∀ {s : ℝ}, s ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab) →
      s ∈ Set.Icc (-(s_star + ε_slab)) (s_star + ε_slab) :=
    fun hs => ⟨by linarith only [hs.1, hs_star_pos], hs.2⟩
  have hslab_sub_ε₁ : ∀ {s : ℝ}, s ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab) →
      s ∈ Set.Icc (-ε₁) ε₁ :=
    fun hs => hslab_symm_ε₁ (hslab_sub_symm hs)
  have hs_star_slab : s_star ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab) :=
    ⟨by linarith only [hε_slab_pos], by linarith only [hε_slab_pos]⟩

  have hTarget_z_bounds : ∀ {s : ℝ}, s ∈ Set.Icc (-(s_star + ε_slab)) (s_star + ε_slab) →
      δ₀ / 2 ≤ δ₀ + κ * s ∧ δ₀ + κ * s ≤ 3 * δ₀ / 2 := by
    intro s hs
    have habs : |κ * s| ≤ s_star + ε_slab := by
      rw [abs_mul, hκ_abs, one_mul]; exact abs_le.mpr hs
    rcases abs_le.mp habs with ⟨hlo, hhi⟩
    exact ⟨by linarith only [hlo, hslab_lt_ε₁, hε₁_le_δ06, hδ₀_pos],
           by linarith only [hhi, hslab_lt_ε₁, hε₁_le_δ06, hδ₀_pos]⟩

  
  let km : Fin (N_ch + 1) → Fin N_ch := fun m => ⟨min m.val (N_ch - 1), by omega⟩
  have hkm_val : ∀ m : Fin (N_ch + 1), (km m).val = min m.val (N_ch - 1) := fun _ => rfl

  have hCrease_on_km : ∀ (m : Fin (N_ch + 1))
      (s : ℝ), s ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab) →
      ∀ u ∈ Set.Icc u_lo_half u_hi_half,
      let y := α_line m.val * u + γ_line m.val * s + δ_line m.val
      Ψ_coord u y s ∈ X₂ ∧ Φ₂₁ (Ψ_coord u y s) = (A_fn (km m)) (Ψ_coord u y s) := by
    intro m s hs u hu
    by_cases hm_lt : m.val < N_ch
    · have hkm : (km m).val = m.val := by rw [hkm_val]; exact Nat.min_eq_left (by omega)
      apply hCh3D (km m) s hs u hu
      · rw [hkm]
      · rw [hkm]; exact le_of_lt (hOrd3D m.val hm_lt s hs u hu)
    · have hm_eq : m.val = N_ch := by omega
      have hkm : (km m).val = N_ch - 1 := by rw [hkm_val]; exact Nat.min_eq_right (by omega)
      have hkm1 : (km m).val + 1 = m.val := by omega
      apply hCh3D (km m) s hs u hu
      · rw [hkm]
        have hlt := hOrd3D (N_ch - 1) (by omega) s hs u hu
        rw [show N_ch - 1 + 1 = m.val by omega] at hlt
        exact le_of_lt hlt
      · rw [hkm1]

  
  let gu : Fin N_ch → ℝ := fun k => σ_side * ((A_fn k).linear (BraidClosure.mkR3 σ 0 0)) 2
  let gy : Fin N_ch → ℝ := fun k => σ_side * ((A_fn k).linear (BraidClosure.mkR3 0 1 0)) 2
  let gs : Fin N_ch → ℝ := fun k => σ_side * ((A_fn k).linear (BraidClosure.mkR3 0 0 1)) 2
  let g0 : Fin N_ch → ℝ := fun k => σ_side * ((A_fn k) (mkCubePt (-1 / 2, 0) 0)) 2

  have hAk_z : ∀ (k : Fin N_ch) (u y s : ℝ),
      σ_side * ((A_fn k) (Ψ_coord u y s)) 2 =
        gu k * u + gy k * y + gs k * s + g0 k := by
    intro k u y s
    have hv : Ψ_coord u y s =
        ((u • BraidClosure.mkR3 σ 0 0 + y • BraidClosure.mkR3 0 1 0) +
          s • BraidClosure.mkR3 0 0 1) +ᵥ mkCubePt (-1 / 2, 0) 0 := by
      ext i; fin_cases i <;> simp [Ψ_coord, mkCubePt, BraidClosure.mkR3, vadd_eq_add] <;> ring
    have hm := AffineMap.map_vadd (A_fn k) (mkCubePt (-1 / 2, 0) 0)
      ((u • BraidClosure.mkR3 σ 0 0 + y • BraidClosure.mkR3 0 1 0) + s • BraidClosure.mkR3 0 0 1)
    rw [← hv, map_add, map_add, map_smul, map_smul, map_smul] at hm
    have h2 := congrArg (fun v : R3 => σ_side * v 2) hm
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h2
    dsimp [gu, gy, gs, g0]; linear_combination h2

  let Dm : Fin (N_ch + 1) → ℝ := fun m => gu (km m) + gy (km m) * α_line m.val
  let Bm : Fin (N_ch + 1) → ℝ → ℝ := fun m s =>
    (gs (km m) + gy (km m) * γ_line m.val) * s + (g0 (km m) + gy (km m) * δ_line m.val)

  have hCrease_z_bounds : ∀ (m : Fin (N_ch + 1))
      (s : ℝ), s ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab) →
      Dm m * u_lo_half + Bm m s < δ₀ / 4 ∧ 3 * δ₀ < Dm m * u_hi_half + Bm m s := by
    intro m s hs
    let y_lo := α_line m.val * u_lo_half + γ_line m.val * s + δ_line m.val
    let y_hi := α_line m.val * u_hi_half + γ_line m.val * s + δ_line m.val
    obtain ⟨hx_lo, hA_lo⟩ := hCrease_on_km m s hs u_lo_half ⟨le_rfl, le_of_lt hu_lo_lt_hi⟩
    obtain ⟨hx_hi, hA_hi⟩ := hCrease_on_km m s hs u_hi_half ⟨le_of_lt hu_lo_lt_hi, le_rfl⟩
    have hz_lo : σ_side * (Φ₂₁ (Ψ_coord u_lo_half y_lo s)) 2 < δ₀ / 4 :=
      (abs_lt.mp ((hOuter_ε₁ _ hx_lo.2.1 s (hslab_sub_ε₁ hs)).1 (by
        change σ * ((-1 / 2 + σ * u_lo_half) + 1 / 2) ≤ u_lo_half
        have : σ * ((-1 / 2 + σ * u_lo_half) + 1 / 2) = (σ * σ) * u_lo_half := by ring
        rw [this, hσ_sq, one_mul]))).2
    have hz_hi : 3 * δ₀ < σ_side * (Φ₂₁ (Ψ_coord u_hi_half y_hi s)) 2 :=
      (hOuter_ε₁ _ hx_hi.2.1 s (hslab_sub_ε₁ hs)).2 (by
        change u_hi_half ≤ σ * ((-1 / 2 + σ * u_hi_half) + 1 / 2)
        have : σ * ((-1 / 2 + σ * u_hi_half) + 1 / 2) = (σ * σ) * u_hi_half := by ring
        rw [this, hσ_sq, one_mul])
    rw [hA_lo, hAk_z] at hz_lo
    rw [hA_hi, hAk_z] at hz_hi
    have hid_lo : gu (km m) * u_lo_half + gy (km m) * y_lo + gs (km m) * s + g0 (km m) =
        Dm m * u_lo_half + Bm m s := by dsimp [Dm, Bm, y_lo]; ring
    have hid_hi : gu (km m) * u_hi_half + gy (km m) * y_hi + gs (km m) * s + g0 (km m) =
        Dm m * u_hi_half + Bm m s := by dsimp [Dm, Bm, y_hi]; ring
    rw [hid_lo] at hz_lo; rw [hid_hi] at hz_hi
    exact ⟨hz_lo, hz_hi⟩

  have hDm_pos : ∀ m : Fin (N_ch + 1), 0 < Dm m := by
    intro m
    obtain ⟨hz_lo, hz_hi⟩ := hCrease_z_bounds m s_star hs_star_slab
    by_contra hnot
    have hle : Dm m ≤ 0 := not_lt.mp hnot
    nlinarith only [hle, hz_lo, hz_hi, hu_lo_lt_hi, hδ₀_pos]

  let udot : Fin (N_ch + 1) → ℝ :=
    fun m => (κ - gs (km m) - gy (km m) * γ_line m.val) / Dm m
  let um0 : Fin (N_ch + 1) → ℝ :=
    fun m => (δ₀ + κ * s_star - Bm m s_star) / Dm m

  have hum_traj : ∀ (m : Fin (N_ch + 1)) (s : ℝ),
      s ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab) →
      let um := um0 m + (s - s_star) * udot m
      Dm m * um + Bm m s = δ₀ + κ * s ∧ um ∈ Set.Ioo u_lo_half u_hi_half := by
    intro m s hs
    let um := um0 m + (s - s_star) * udot m
    have h1 : Dm m * um0 m = δ₀ + κ * s_star - Bm m s_star :=
      mul_div_cancel₀ _ (ne_of_gt (hDm_pos m))
    have h2 : Dm m * udot m = κ - gs (km m) - gy (km m) * γ_line m.val :=
      mul_div_cancel₀ _ (ne_of_gt (hDm_pos m))
    have heq : Dm m * um + Bm m s = δ₀ + κ * s := by
      dsimp [um, Bm] at h1 ⊢; linear_combination h1 + (s - s_star) * h2
    obtain ⟨hz_lo, hz_hi⟩ := hCrease_z_bounds m s hs
    obtain ⟨ht_lo, ht_hi⟩ := hTarget_z_bounds (hslab_sub_symm hs)
    have hDm := hDm_pos m
    have hum_gt : u_lo_half < um := by
      by_contra hnot
      have hle : um ≤ u_lo_half := not_lt.mp hnot
      nlinarith only [hle, hDm, heq, hz_lo, ht_lo, hδ₀_pos]
    have hum_lt : um < u_hi_half := by
      by_contra hnot
      have hge : u_hi_half ≤ um := not_lt.mp hnot
      nlinarith only [hge, hDm, heq, hz_hi, ht_hi, hδ₀_pos]
    exact ⟨heq, hum_gt, hum_lt⟩

  let q0_fn : Fin (N_ch + 1) → ℝ × ℝ := fun m =>
    (-1 / 2 + σ * um0 m, α_line m.val * um0 m + γ_line m.val * s_star + δ_line m.val)
  let vDom_fn : Fin (N_ch + 1) → ℝ × ℝ := fun m =>
    (σ * udot m, α_line m.val * udot m + γ_line m.val)
  let p0_fn : Fin (N_ch + 1) → ℝ × ℝ := fun m =>
    let y0 := (A_fn (km m)) (mkCubePt (q0_fn m) s_star)
    (y0 0, y0 1)
  let vTgt_fn : Fin (N_ch + 1) → ℝ × ℝ := fun m =>
    let yv := (A_fn (km m)).linear (BraidClosure.mkR3 (vDom_fn m).1 (vDom_fn m).2 1)
    (yv 0, yv 1)

  let q₀ : List (ℝ × ℝ) := List.ofFn q0_fn
  let p₀ : List (ℝ × ℝ) := List.ofFn p0_fn
  let vDom : List (ℝ × ℝ) := List.ofFn vDom_fn
  let vTgt : List (ℝ × ℝ) := List.ofFn vTgt_fn

  have hq₀_len : q₀.length = N_ch + 1 := List.length_ofFn
  have hp₀_len : p₀.length = N_ch + 1 := List.length_ofFn
  have hvDom_len : vDom.length = N_ch + 1 := List.length_ofFn
  have hvTgt_len : vTgt.length = N_ch + 1 := List.length_ofFn

  have hq₀_getD : ∀ (m : ℕ) (hm : m < N_ch + 1), q₀.getD m (0, 0) = q0_fn ⟨m, hm⟩ := by
    intro m hm
    have hm' : m < q₀.length := by rw [hq₀_len]; exact hm
    rw [hGetD_eq_getElem q₀ m hm' (0, 0), List.getElem_ofFn]
  have hp₀_getD : ∀ (m : ℕ) (hm : m < N_ch + 1), p₀.getD m (0, 0) = p0_fn ⟨m, hm⟩ := by
    intro m hm
    have hm' : m < p₀.length := by rw [hp₀_len]; exact hm
    rw [hGetD_eq_getElem p₀ m hm' (0, 0), List.getElem_ofFn]
  have hvDom_getD : ∀ (m : ℕ) (hm : m < N_ch + 1), vDom.getD m (0, 0) = vDom_fn ⟨m, hm⟩ := by
    intro m hm
    have hm' : m < vDom.length := by rw [hvDom_len]; exact hm
    rw [hGetD_eq_getElem vDom m hm' (0, 0), List.getElem_ofFn]
  have hvTgt_getD : ∀ (m : ℕ) (hm : m < N_ch + 1), vTgt.getD m (0, 0) = vTgt_fn ⟨m, hm⟩ := by
    intro m hm
    have hm' : m < vTgt.length := by rw [hvTgt_len]; exact hm
    rw [hGetD_eq_getElem vTgt m hm' (0, 0), List.getElem_ofFn]

  
  have hSeam_Φ : ∀ (m : Fin (N_ch + 1)) (s : ℝ),
      s ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab) →
      let qm := q0_fn m + (s - s_star) • vDom_fn m
      let pm := p0_fn m + (s - s_star) • vTgt_fn m
      let um := um0 m + (s - s_star) * udot m
      σ * (qm.1 + 1 / 2) = um ∧
      qm.2 = α_line m.val * um + γ_line m.val * s + δ_line m.val ∧
      mkCubePt qm s ∈ X₂ ∧
      Φ₂₁ (mkCubePt qm s) = mkCubePt pm (σ_side * (δ₀ + κ * s)) := by
    intro m s hs
    let qm := q0_fn m + (s - s_star) • vDom_fn m
    let pm := p0_fn m + (s - s_star) • vTgt_fn m
    let um := um0 m + (s - s_star) * udot m
    have hum_eq : σ * (qm.1 + 1 / 2) = um := by
      dsimp [qm, q0_fn, vDom_fn, um]
      calc σ * ((-1 / 2 + σ * um0 m + (s - s_star) * (σ * udot m)) + 1 / 2)
          = (σ * σ) * (um0 m + (s - s_star) * udot m) := by ring
        _ = um0 m + (s - s_star) * udot m := by rw [hσ_sq, one_mul]
    have hqm2_eq : qm.2 = α_line m.val * um + γ_line m.val * s + δ_line m.val := by
      dsimp [qm, q0_fn, vDom_fn, um]; ring
    obtain ⟨hz_lin, hum_Ioo⟩ := hum_traj m s hs
    have hmk_eq_Ψ : mkCubePt qm s = Ψ_coord um qm.2 s := by
      rw [← hum_eq, hΨ_of_q]
    obtain ⟨hx_m, hA_m⟩ := hCrease_on_km m s hs um ⟨le_of_lt hum_Ioo.1, le_of_lt hum_Ioo.2⟩
    rw [← hqm2_eq, ← hmk_eq_Ψ] at hx_m hA_m
    have hstep_vadd : mkCubePt qm s =
        ((s - s_star) • BraidClosure.mkR3 (vDom_fn m).1 (vDom_fn m).2 1) +ᵥ
          mkCubePt (q0_fn m) s_star := by
      ext i; fin_cases i <;> simp [qm, mkCubePt, BraidClosure.mkR3, vadd_eq_add] <;> ring
    have hA_vadd := AffineMap.map_vadd (A_fn (km m)) (mkCubePt (q0_fn m) s_star)
      ((s - s_star) • BraidClosure.mkR3 (vDom_fn m).1 (vDom_fn m).2 1)
    rw [← hstep_vadd, map_smul] at hA_vadd
    have hz_coord : ((A_fn (km m)) (mkCubePt qm s)) 2 = σ_side * (δ₀ + κ * s) := by
      have hz_s : σ_side * ((A_fn (km m)) (mkCubePt qm s)) 2 = δ₀ + κ * s := by
        rw [hmk_eq_Ψ, hAk_z, hqm2_eq]
        have hid : gu (km m) * um +
            gy (km m) * (α_line m.val * um + γ_line m.val * s + δ_line m.val) +
            gs (km m) * s + g0 (km m) = Dm m * um + Bm m s := by
          dsimp [Dm, Bm]; ring
        rw [hid]; exact hz_lin
      calc ((A_fn (km m)) (mkCubePt qm s)) 2
          = (σ_side * σ_side) * ((A_fn (km m)) (mkCubePt qm s)) 2 := by rw [hσ_side_sq, one_mul]
        _ = σ_side * (δ₀ + κ * s) := by rw [mul_assoc, hz_s]
    refine ⟨hum_eq, hqm2_eq, hx_m, ?_⟩
    rw [hA_m]
    apply hR3_ext
    · rw [hMk_0]
      have h0 := congrArg (fun v : R3 => v 0) hA_vadd
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
      dsimp [pm, p0_fn, vTgt_fn]
      linarith only [h0]
    · rw [hMk_1]
      have h1 := congrArg (fun v : R3 => v 1) hA_vadd
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
      dsimp [pm, p0_fn, vTgt_fn]
      linarith only [h1]
    · rw [hz_coord, hMk_2]

  
  have hSeg_slab : ∀ (k : Fin N_ch) (s : ℝ),
      s ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab) →
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
      let k0 : Fin (N_ch + 1) := ⟨k.val, by omega⟩
      let k1 : Fin (N_ch + 1) := ⟨k.val + 1, by omega⟩
      let q_a := q0_fn k0 + (s - s_star) • vDom_fn k0
      let q_b := q0_fn k1 + (s - s_star) • vDom_fn k1
      let p_a := p0_fn k0 + (s - s_star) • vTgt_fn k0
      let p_b := p0_fn k1 + (s - s_star) • vTgt_fn k1
      let x_pt := mkCubePt ((1 - α) • q_a + α • q_b) s
      x_pt ∈ X₂ ∧ Φ₂₁ x_pt = (A_fn k) x_pt ∧
      (A_fn k) x_pt = mkCubePt ((1 - α) • p_a + α • p_b) (σ_side * (δ₀ + κ * s)) := by
    intro k s hs α hα
    let k0 : Fin (N_ch + 1) := ⟨k.val, by omega⟩
    let k1 : Fin (N_ch + 1) := ⟨k.val + 1, by omega⟩
    let q_a := q0_fn k0 + (s - s_star) • vDom_fn k0
    let q_b := q0_fn k1 + (s - s_star) • vDom_fn k1
    let p_a := p0_fn k0 + (s - s_star) • vTgt_fn k0
    let p_b := p0_fn k1 + (s - s_star) • vTgt_fn k1
    let u_a := um0 k0 + (s - s_star) * udot k0
    let u_b := um0 k1 + (s - s_star) * udot k1
    obtain ⟨hua_eq, hqa2_eq, _, hΦ_a⟩ := hSeam_Φ k0 s hs
    obtain ⟨hub_eq, hqb2_eq, _, hΦ_b⟩ := hSeam_Φ k1 s hs
    have hua_Icc : u_a ∈ Set.Icc u_lo_half u_hi_half :=
      ⟨le_of_lt (hum_traj k0 s hs).2.1, le_of_lt (hum_traj k0 s hs).2.2⟩
    have hub_Icc : u_b ∈ Set.Icc u_lo_half u_hi_half :=
      ⟨le_of_lt (hum_traj k1 s hs).2.1, le_of_lt (hum_traj k1 s hs).2.2⟩
    have hqa_hi : q_a.2 ≤ α_line (k.val + 1) * u_a + γ_line (k.val + 1) * s + δ_line (k.val + 1) := by
      rw [hqa2_eq]; exact le_of_lt (hOrd3D k.val k.isLt s hs u_a hua_Icc)
    have hqb_lo : α_line k.val * u_b + γ_line k.val * s + δ_line k.val ≤ q_b.2 := by
      rw [hqb2_eq]; exact le_of_lt (hOrd3D k.val k.isLt s hs u_b hub_Icc)
    let u_α := (1 - α) * u_a + α * u_b
    let y_α := (1 - α) * q_a.2 + α * q_b.2
    have hu_α : u_α ∈ Set.Icc u_lo_half u_hi_half :=
      ⟨by dsimp [u_α]; nlinarith only [hα.1, hα.2, hua_Icc.1, hub_Icc.1],
       by dsimp [u_α]; nlinarith only [hα.1, hα.2, hua_Icc.2, hub_Icc.2]⟩
    have hy_α_lo : α_line k.val * u_α + γ_line k.val * s + δ_line k.val ≤ y_α := by
      dsimp [u_α, y_α]; rw [hqa2_eq]; nlinarith only [hα.1, hα.2, hqb_lo]
    have hy_α_hi : y_α ≤ α_line (k.val + 1) * u_α + γ_line (k.val + 1) * s + δ_line (k.val + 1) := by
      dsimp [u_α, y_α]; rw [hqb2_eq]; nlinarith only [hα.1, hα.2, hqa_hi]
    obtain ⟨hx_α, hA_α⟩ := hCh3D k s hs u_α hu_α y_α hy_α_lo hy_α_hi
    have hA_a := (hCh3D k s hs u_a hua_Icc q_a.2 (by rw [hqa2_eq]) hqa_hi).2
    have hA_b := (hCh3D k s hs u_b hub_Icc q_b.2 hqb_lo (by rw [hqb2_eq])).2
    have hΨ_a : Ψ_coord u_a q_a.2 s = mkCubePt q_a s := by
      dsimp only [u_a, q_a]; rw [← hua_eq, hΨ_of_q]
    have hΨ_b : Ψ_coord u_b q_b.2 s = mkCubePt q_b s := by
      dsimp only [u_b, q_b]; rw [← hub_eq, hΨ_of_q]
    have hΨ_α : Ψ_coord u_α y_α s = mkCubePt ((1 - α) • q_a + α • q_b) s := by
      have hlm := hΨ_lineMap α u_a q_a.2 s u_b q_b.2 s
      simp only [show (1 - α) * s + α * s = s by ring] at hlm
      change Ψ_coord ((1 - α) * u_a + α * u_b) ((1 - α) * q_a.2 + α * q_b.2) s = _
      rw [hlm, AffineMap.lineMap_apply_module, hΨ_a, hΨ_b, hMk_smul_add]
      simp only [show (1 - α) * s + α * s = s by ring]
    rw [hΨ_α] at hx_α hA_α
    rw [hΨ_a] at hA_a; rw [hΨ_b] at hA_b
    dsimp only
    refine ⟨hx_α, hA_α, ?_⟩
    have hline_mk : mkCubePt ((1 - α) • q_a + α • q_b) s =
        AffineMap.lineMap (mkCubePt q_a s) (mkCubePt q_b s) α := by
      rw [AffineMap.lineMap_apply_module, hMk_smul_add]
      simp only [show (1 - α) * s + α * s = s by ring]
    rw [hline_mk, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
        ← hA_a, ← hA_b, hΦ_a, hΦ_b, hMk_smul_add]
    dsimp only [k0, k1, p_a, p_b]
    rw [show (1 - α) * (σ_side * (δ₀ + κ * s)) + α * (σ_side * (δ₀ + κ * s)) =
      σ_side * (δ₀ + κ * s) by ring]

  
  refine ⟨s_star, ε_slab, δ₀, κ, u_lo_half, u_hi_half, q₀, p₀, vDom, vTgt,
    α_line, γ_line, δ_line,
    hs_star_pos,
    hε_slab_pos,
    le_trans (le_of_lt hslab_lt_ε₁) hε₁_le_ε₀,
    by linarith only [hs_star_lt_ε12, hε₁_le_ρ03, hρ₀.1],
    hδ₀_pos,
    by linarith only [hslab_lt_ε₁, hε₁_le_δ06, hδ₀_pos],
    by linarith only [hδ₀_le_η3, hslab_lt_ε₁, hε₁_le_δ06, hη_in],
    hκ_cases,
    hu_lo_pos,
    hu_lo_lt_hi,
    hu_hi_le_ρ04,
    by rw [hq₀_len]; omega,
    by rw [hp₀_len, hq₀_len],
    by rw [hvDom_len, hq₀_len],
    by rw [hvTgt_len, hq₀_len],
    ?_, ?_, ?_, ?_, ?_⟩

  · 
    have hN_eq : q₀.length - 1 = N_ch := by rw [hq₀_len]; omega
    dsimp only
    rw [hN_eq]
    refine ⟨hα0, hγ0, hδ0, hαN, hγN, hδN, ?_, ?_, hOrd3D, ?_⟩
    · rw [hvDom_getD 0 (by omega)]; dsimp [vDom_fn]; rw [hα0, hγ0]; ring
    · rw [hvDom_getD N_ch (by omega)]; dsimp [vDom_fn]; rw [hαN, hγN]; ring
    · intro m s hs
      have hm_lt : m.val < N_ch + 1 := Nat.lt_of_lt_of_eq m.isLt hq₀_len
      change σ * ((q₀.getD m.val (0, 0) + (s - s_star) • vDom.getD m.val (0, 0)).1 + 1 / 2) ∈
          Set.Ioo u_lo_half u_hi_half ∧
        (q₀.getD m.val (0, 0) + (s - s_star) • vDom.getD m.val (0, 0)).2 =
          α_line m.val *
            (σ * ((q₀.getD m.val (0, 0) + (s - s_star) • vDom.getD m.val (0, 0)).1 + 1 / 2)) +
            γ_line m.val * s + δ_line m.val
      rw [hq₀_getD m.val hm_lt, hvDom_getD m.val hm_lt]
      obtain ⟨hum_eq, hqm2_eq, _, _⟩ := hSeam_Φ ⟨m.val, hm_lt⟩ s hs
      rw [hum_eq]
      exact ⟨(hum_traj ⟨m.val, hm_lt⟩ s hs).2, hqm2_eq⟩

  · 
    intro k
    let kv : ℕ := k.val
    have hk_lt : kv < N_ch := by
      have h1 : kv < q₀.length - 1 := k.isLt
      rw [hq₀_len] at h1; omega
    let k_fin : Fin N_ch := ⟨kv, hk_lt⟩
    let k0 : Fin (N_ch + 1) := ⟨kv, by omega⟩
    let k1 : Fin (N_ch + 1) := ⟨kv + 1, by omega⟩
    change ∃ ν_d : ℝ,
      vDom.getD (kv + 1) (0, 0) - vDom.getD kv (0, 0) =
        ν_d • (q₀.getD (kv + 1) (0, 0) - q₀.getD kv (0, 0))
    rw [hvDom_getD (kv + 1) (by omega), hvDom_getD kv (by omega),
        hq₀_getD (kv + 1) (by omega), hq₀_getD kv (by omega)]
    let dq : ℝ × ℝ := q0_fn k1 - q0_fn k0
    let dv : ℝ × ℝ := vDom_fn k1 - vDom_fn k0
    have hnorm_dq : 0 < dq.1 ^ 2 + dq.2 ^ 2 := by
      by_cases hdq1 : dq.1 = 0
      · have hum_eq : um0 k1 = um0 k0 := by
          have h1 : σ * (um0 k1 - um0 k0) = 0 := by
            dsimp [dq, q0_fn] at hdq1; linarith only [hdq1]
          exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hσ_ne)
        have hu0_Icc : um0 k0 ∈ Set.Icc u_lo_half u_hi_half := by
          have h := (hum_traj k0 s_star hs_star_slab).2
          simp only [sub_self, zero_mul, add_zero] at h
          exact ⟨le_of_lt h.1, le_of_lt h.2⟩
        have hgap := hOrd3D kv hk_lt s_star hs_star_slab (um0 k0) hu0_Icc
        have hdq2_pos : 0 < dq.2 := by
          dsimp [dq, q0_fn, k0, k1]; rw [hum_eq]; linarith only [hgap]
        nlinarith only [hdq2_pos]
      · have h1 : 0 < dq.1 ^ 2 := sq_pos_of_ne_zero hdq1
        have h2 : 0 ≤ dq.2 ^ 2 := sq_nonneg _
        linarith only [h1, h2]
    let cx : ℝ := gu k_fin * σ
    let cy : ℝ := gy k_fin
    have hgrad_ne : cx ≠ 0 ∨ cy ≠ 0 := by
      by_contra hboth
      rcases not_or.mp hboth with ⟨hcx1, hcy1⟩
      have hcx0 : cx = 0 := not_not.mp hcx1
      have hcy0 : cy = 0 := not_not.mp hcy1
      have hgu0 : gu k_fin = 0 := (mul_eq_zero.mp hcx0).resolve_right hσ_ne
      have hkm_k0 : km k0 = k_fin :=
        Fin.ext (by rw [hkm_val]; dsimp [k0, k_fin]; exact Nat.min_eq_left (by omega))
      have hD_pos := hDm_pos k0
      dsimp [Dm] at hD_pos
      dsimp [cy] at hcy0
      rw [hkm_k0, hgu0, hcy0] at hD_pos
      linarith only [hD_pos]
    have hker_slab : ∀ s ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab),
        cx * (dq.1 + (s - s_star) * dv.1) + cy * (dq.2 + (s - s_star) * dv.2) = 0 := by
      intro s hs
      obtain ⟨_, hA_0, hEq_0⟩ := hSeg_slab k_fin s hs 0 ⟨le_rfl, zero_le_one⟩
      obtain ⟨_, hA_1, hEq_1⟩ := hSeg_slab k_fin s hs 1 ⟨zero_le_one, le_rfl⟩
      simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at hEq_0 hEq_1
      let q_a := q0_fn k0 + (s - s_star) • vDom_fn k0
      let q_b := q0_fn k1 + (s - s_star) • vDom_fn k1
      have hz_a : σ_side * ((A_fn k_fin) (mkCubePt q_a s)) 2 =
          gu k_fin * (σ * (q_a.1 + 1 / 2)) + gy k_fin * q_a.2 + gs k_fin * s + g0 k_fin := by
        rw [← hΨ_of_q q_a s, hAk_z]
      have hz_b : σ_side * ((A_fn k_fin) (mkCubePt q_b s)) 2 =
          gu k_fin * (σ * (q_b.1 + 1 / 2)) + gy k_fin * q_b.2 + gs k_fin * s + g0 k_fin := by
        rw [← hΨ_of_q q_b s, hAk_z]
      have hz_eq : σ_side * ((A_fn k_fin) (mkCubePt q_b s)) 2 =
          σ_side * ((A_fn k_fin) (mkCubePt q_a s)) 2 := by
        change σ_side * ((A_fn k_fin) (mkCubePt (q0_fn k1 + (s - s_star) • vDom_fn k1) s)) 2 =
          σ_side * ((A_fn k_fin) (mkCubePt (q0_fn k0 + (s - s_star) • vDom_fn k0) s)) 2
        rw [hEq_1, hEq_0, hMk_2, hMk_2]
      rw [hz_b, hz_a] at hz_eq
      have hsub : (gu k_fin * σ) * (q_b.1 - q_a.1) + gy k_fin * (q_b.2 - q_a.2) = 0 := by
        linear_combination hz_eq
      have hq_diff1 : q_b.1 - q_a.1 = dq.1 + (s - s_star) * dv.1 := by
        dsimp [q_a, q_b, dq, dv]; ring
      have hq_diff2 : q_b.2 - q_a.2 = dq.2 + (s - s_star) * dv.2 := by
        dsimp [q_a, q_b, dq, dv]; ring
      rw [hq_diff1, hq_diff2] at hsub
      exact hsub
    have hker_q : cx * dq.1 + cy * dq.2 = 0 := by
      have h0 := hker_slab s_star hs_star_slab
      simp only [sub_self, zero_mul, add_zero] at h0; exact h0
    have hker_v : cx * dv.1 + cy * dv.2 = 0 := by
      have hs1_mem : s_star + ε_slab ∈ Set.Icc (s_star - ε_slab) (s_star + ε_slab) :=
        ⟨by linarith only [hε_slab_pos], le_rfl⟩
      have h1 := hker_slab (s_star + ε_slab) hs1_mem
      have hdiff : ε_slab * (cx * dv.1 + cy * dv.2) = 0 := by
        linear_combination h1 - hker_q
      exact (mul_eq_zero.mp hdiff).resolve_left (ne_of_gt hε_slab_pos)
    have hcross : dv.1 * dq.2 - dv.2 * dq.1 = 0 := by
      rcases hgrad_ne with hcx | hcy
      · apply mul_left_cancel₀ hcx
        linear_combination dq.2 * hker_v - dv.2 * hker_q
      · apply mul_left_cancel₀ hcy
        linear_combination -dq.1 * hker_v + dv.1 * hker_q
    let ν_d : ℝ := (dv.1 * dq.1 + dv.2 * dq.2) / (dq.1 ^ 2 + dq.2 ^ 2)
    refine ⟨ν_d, ?_⟩
    change dv = ν_d • dq
    have hmul : ν_d * (dq.1 ^ 2 + dq.2 ^ 2) = dv.1 * dq.1 + dv.2 * dq.2 :=
      div_mul_cancel₀ _ (ne_of_gt hnorm_dq)
    have hv1 : (dv.1 - ν_d * dq.1) * (dq.1 ^ 2 + dq.2 ^ 2) = 0 := by
      linear_combination -dq.1 * hmul + dq.2 * hcross
    have hv2 : (dv.2 - ν_d * dq.2) * (dq.1 ^ 2 + dq.2 ^ 2) = 0 := by
      linear_combination -dq.2 * hmul - dq.1 * hcross
    ext
    · simp only [Prod.smul_fst, smul_eq_mul]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hv1).resolve_right (ne_of_gt hnorm_dq))
    · simp only [Prod.smul_snd, smul_eq_mul]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hv2).resolve_right (ne_of_gt hnorm_dq))

  · 
    intro k
    let kv : ℕ := k.val
    have hk_lt : kv < N_ch := by
      have h1 : kv < q₀.length - 1 := k.isLt
      rw [hq₀_len] at h1; omega
    let k_fin : Fin N_ch := ⟨kv, hk_lt⟩
    refine ⟨A_fn k_fin, ?_, ?_⟩
    · intro s hs p hp hu_lo hu_hi hy_lo hy_hi
      have h := hCh3D k_fin s hs (σ * (p.1 + 1 / 2)) ⟨hu_lo, hu_hi⟩ p.2 hy_lo hy_hi
      rwa [hΨ_of_q p s] at h
    · intro s hs α hα
      change (let q_a := q₀.getD kv (0, 0) + (s - s_star) • vDom.getD kv (0, 0)
        let q_b := q₀.getD (kv + 1) (0, 0) + (s - s_star) • vDom.getD (kv + 1) (0, 0)
        let p_a := p₀.getD kv (0, 0) + (s - s_star) • vTgt.getD kv (0, 0)
        let p_b := p₀.getD (kv + 1) (0, 0) + (s - s_star) • vTgt.getD (kv + 1) (0, 0)
        let x_pt := mkCubePt ((1 - α) • q_a + α • q_b) s
        x_pt ∈ X₂ ∧ Φ₂₁ x_pt = (A_fn k_fin) x_pt ∧
        (A_fn k_fin) x_pt = mkCubePt ((1 - α) • p_a + α • p_b) (σ_side * (δ₀ + κ * s)))
      rw [hq₀_getD kv (by omega), hq₀_getD (kv + 1) (by omega),
          hvDom_getD kv (by omega), hvDom_getD (kv + 1) (by omega),
          hp₀_getD kv (by omega), hp₀_getD (kv + 1) (by omega),
          hvTgt_getD kv (by omega), hvTgt_getD (kv + 1) (by omega)]
      exact hSeg_slab k_fin s hs α hα

  · 
    intro q hq s hs
    exact hOuter_ε₁ q hq s (hslab_symm_ε₁ hs)

  · 
    intro s₁ hs₁ q hq s₂ hs₂ _hu_nonneg _hu_le_half hge_δ₀ hs_ne hz_q
    dsimp only
    let ps₁_fn : Fin (N_ch + 1) → ℝ × ℝ := fun m => p0_fn m + (s₁ - s_star) • vTgt_fn m
    have hps₁_eq : List.zipWith (fun p v => p + (s₁ - s_star) • v) p₀ vTgt =
        List.ofFn ps₁_fn := by
      apply List.ext_getElem
      · rw [List.length_zipWith, hp₀_len, hvTgt_len, List.length_ofFn, Nat.min_self]
      · intro i h1 h2
        rw [List.getElem_zipWith, List.getElem_ofFn]
        dsimp only [p₀, vTgt, ps₁_fn]
        rw [List.getElem_ofFn, List.getElem_ofFn]
    let c : ℝ := δ₀ + κ * s₁
    have hc_Icc : c ∈ Set.Icc (δ₀ / 2) (3 * δ₀ / 2) :=
      hTarget_z_bounds (hslab_sub_symm hs₁)
    have hκ_pos : 0 < κ * (s₁ - s₂) := by
      have hge : 0 ≤ κ * (s₁ - s₂) := by linarith only [hge_δ₀, hz_q]
      have hne : κ * (s₁ - s₂) ≠ 0 := mul_ne_zero hκ_ne (sub_ne_zero.mpr hs_ne)
      exact lt_of_le_of_ne hge (Ne.symm hne)
    have huq_Ioo : σ * (q.1 + 1 / 2) ∈ Set.Ioo u_lo_half u_hi_half := by
      constructor
      · by_contra hnot
        have hle := not_lt.mp hnot
        have hlt := (abs_lt.mp ((hOuter_ε₁ q hq s₂ (hslab_symm_ε₁ hs₂)).1 hle)).2
        linarith only [hlt, hz_q, hc_Icc.1, hδ₀_pos]
      · by_contra hnot
        have hge := not_lt.mp hnot
        have hgt := (hOuter_ε₁ q hq s₂ (hslab_symm_ε₁ hs₂)).2 hge
        linarith only [hgt, hz_q, hc_Icc.2, hδ₀_pos]
    let z0 : Fin (N_ch + 1) := ⟨0, by omega⟩
    let u₁_bot : ℝ := um0 z0 + (s₁ - s_star) * udot z0
    have hu₁_Ioo : u₁_bot ∈ Set.Ioo u_lo_half u_hi_half := (hum_traj z0 s₁ hs₁).2
    obtain ⟨_, hq0_y, _, hΦ_z0⟩ := hSeam_Φ z0 s₁ hs₁
    have hq0_eq : q0_fn z0 + (s₁ - s_star) • vDom_fn z0 = (-1 / 2 + σ * u₁_bot, -1) := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, q0_fn, vDom_fn, u₁_bot]; ring
      · rw [hq0_y]; dsimp [z0]; rw [hα0, hγ0, hδ0]; ring
    rw [hq0_eq] at hΦ_z0
    have hz_u1 : σ_side * (Φ₂₁ (mkCubePt (-1 / 2 + σ * u₁_bot, -1) s₁)) 2 = c := by
      rw [hΦ_z0, hMk_2]
      calc σ_side * (σ_side * c) = (σ_side * σ_side) * c := by ring
        _ = c := by rw [hσ_side_sq, one_mul]
    obtain ⟨ps₂, hps₂_len, hmem_ps₂, hPre_ps₂, hx0_lt, hSeg_bounds⟩ :=
      hCross_gen s₁ (hslab_sub_ε₁ hs₁) s₂ (hslab_symm_ε₁ hs₂) c hc_Icc q hq
        u₁_bot hu₁_Ioo hκ_pos huq_Ioo hz_q hz_u1
    refine ⟨ps₂, hps₂_len, hmem_ps₂, ?_, ?_, hSeg_bounds⟩
    · 
      rw [hps₁_eq]
      refine Set.disjoint_left.mpr ?_
      intro w hw2 hw1
      obtain ⟨q₂, hx₂, hΦ₂⟩ := hPre_ps₂ w hw2
      rcases Set.mem_iUnion.mp hw1 with ⟨idx, hseg⟩
      have hk_lt : idx.val < N_ch :=
        Nat.lt_of_lt_of_eq idx.isLt (by rw [List.length_ofFn]; omega)
      simp only [List.getElem_ofFn, segment_eq_image] at hseg
      rcases hseg with ⟨α, hα, rfl⟩
      obtain ⟨hx₁, hA₁, hEq₁⟩ := hSeg_slab ⟨idx.val, hk_lt⟩ s₁ hs₁ α hα
      dsimp only at hx₁ hA₁ hEq₁
      have hΦ₁ : Φ₂₁ (mkCubePt ((1 - α) • (q0_fn ⟨idx.val, by omega⟩ + (s₁ - s_star) • vDom_fn ⟨idx.val, by omega⟩) +
            α • (q0_fn ⟨idx.val + 1, by omega⟩ + (s₁ - s_star) • vDom_fn ⟨idx.val + 1, by omega⟩)) s₁) =
          mkCubePt ((1 - α) • ps₁_fn ⟨idx.val, by omega⟩ + α • ps₁_fn ⟨idx.val + 1, by omega⟩)
            (σ_side * c) := by
        rw [hA₁]; exact hEq₁
      have hmk_eq := hInj_Φ₂₁ hx₁ hx₂ (hΦ₁.trans hΦ₂.symm)
      exact hs_ne (congrArg (fun v : R3 => v 2) hmk_eq)
    · 
      rw [hps₁_eq]
      have hps₁_0 : (List.ofFn ps₁_fn).getD 0 (0, 0) = ps₁_fn z0 := by
        have hlt : 0 < (List.ofFn ps₁_fn).length := by rw [List.length_ofFn]; omega
        rw [hGetD_eq_getElem _ 0 hlt (0, 0), List.getElem_ofFn]
      rw [hps₁_0]
      have hx1_eq : (Φ₂₁ (mkCubePt (-1 / 2 + σ * u₁_bot, -1) s₁)) 0 = (ps₁_fn z0).1 := by
        rw [hΦ_z0, hMk_0]
      rwa [hx1_eq] at hx0_lt

