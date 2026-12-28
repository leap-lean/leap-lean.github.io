import ChallengeDeps
import Mathlib
import Submission.RasmussenObstruction.Part22

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cyclic_shift_pert_ball_alignment : (∀ (F G H : List (List R3)) (r : ℝ),
      InPertBall F r G → InPertBall F r H → pertDiffCount G H = 0 → G = H) ∧
    (∀ (F G H : List (List R3)) (r : ℝ),
      0 < r →
      (∀ L : List (List R3), InPertBall F r L → IsEmbeddedPolygonalLink L) →
      InPertBall F r G →
      InPertBall F r H →
      0 < pertDiffCount G H →
      ∃ (G' F_rot G_rot G'_rot : List (List R3))
        (hlen : G_rot.length = G'_rot.length)
        (i : Fin G_rot.length) (R : List R3) (U V₁ V₂ W : R3),
        InPertBall F r G' ∧
        pertDiffCount G' H + 1 = pertDiffCount G H ∧
        (∀ L : List (List R3), InPertBall F_rot r L → IsEmbeddedPolygonalLink L) ∧
        InPertBall F_rot r G_rot ∧
        InPertBall F_rot r G'_rot ∧
        PLLinkIsotopic G G_rot ∧
        PLLinkIsotopic G'_rot G' ∧
        (∀ j : Fin G_rot.length, j ≠ i →
          G_rot[j.val]'j.isLt = G'_rot[j.val]'(hlen ▸ j.isLt)) ∧
        G_rot[i.val]'i.isLt = R ++ [U, V₁, W] ∧
        G'_rot[i.val]'(hlen ▸ i.isLt) = R ++ [U, V₂, W]) :=
by
  have getD_set_eq : ∀ {α : Type} (L : List α) (c c' : ℕ) (X d : α),
      c' < L.length →
      (L.set c X).getD c' d = if c = c' then X else L.getD c' d := by
    intro α L c c' X d hc'
    have hc'_set : c' < (L.set c X).length := by simpa using hc'
    rw [List.getD_eq_getElem (L.set c X) d hc'_set, List.getD_eq_getElem L d hc']
    by_cases hcc : c = c'
    · subst hcc; simp
    · simp [hcc]

  have hDiffZero : ∀ (F G H : List (List R3)) (r : ℝ),
      InPertBall F r G → InPertBall F r H → pertDiffCount G H = 0 → G = H := by
    intro F G H r hG hH hZero
    have hGH_len : G.length = H.length := hG.1.trans hH.1.symm
    have hSumZero : ∀ x ∈ (List.range G.length).map
        (fun c => pertPolyDiffCount (G.getD c []) (H.getD c [])), x = 0 :=
      List.sum_eq_zero_iff.mp hZero
    apply List.ext_getElem hGH_len
    intro c hcG hcH
    have hcF : c < F.length := hG.1 ▸ hcG
    have hPolyZero : pertPolyDiffCount (G.getD c []) (H.getD c []) = 0 :=
      hSumZero _ (List.mem_map_of_mem (List.mem_range.mpr hcG))
    have hCompLen : (G[c]'hcG).length = (H[c]'hcH).length := by
      have h1 := hG.2.1 c hcF
      have h2 := hH.2.1 c hcF
      rw [List.getD_eq_getElem G [] hcG] at h1
      rw [List.getD_eq_getElem H [] hcH] at h2
      exact h1.trans h2.symm
    have hNil : (List.range (G.getD c []).length).filter (fun k =>
        @decide ((G.getD c []).getD k 0 ≠ (H.getD c []).getD k 0) (Classical.propDecidable _)) = [] :=
      List.length_eq_zero_iff.mp hPolyZero
    have hAllEq := List.filter_eq_nil_iff.mp hNil
    apply List.ext_getElem hCompLen
    intro k hkG hkH
    have hkG' : k < (G.getD c []).length := by rwa [List.getD_eq_getElem G [] hcG]
    have hNotDec := hAllEq k (List.mem_range.mpr hkG')
    have hEqD : (G.getD c []).getD k 0 = (H.getD c []).getD k 0 := by
      by_contra hne
      exact hNotDec (@decide_eq_true _ (Classical.propDecidable _) hne)
    rwa [List.getD_eq_getElem G [] hcG, List.getD_eq_getElem H [] hcH,
         List.getD_eq_getElem (G[c]'hcG) 0 hkG, List.getD_eq_getElem (H[c]'hcH) 0 hkH] at hEqD

  refine ⟨hDiffZero, ?_⟩

  
  have elem_symm : ∀ {A B : List (List R3)}, ElementaryLinkStep A B → ElementaryLinkStep B A := by
    intro A B h
    rcases h with ⟨hEmbA, hEmbB, hlen, i, hOther, hCase⟩
    refine ⟨hEmbB, hEmbA, hlen.symm, ⟨i.val, hlen ▸ i.isLt⟩, ?_, ?_⟩
    · intro j hj
      have hjA : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) ≠ i := by
        intro heq
        have hval : j.val = i.val := congrArg (fun x : Fin A.length => x.val) heq
        exact hj (Fin.ext hval)
      exact (hOther ⟨j.val, hlen.symm ▸ j.isLt⟩ hjA).symm
    · dsimp only at hCase ⊢
      rcases hCase with h1 | h2 | h3 | h4
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr (Or.inr h3))
      · exact Or.inr (Or.inr (Or.inl h4))

  have iso_symm : ∀ {A B : List (List R3)}, PLLinkIsotopic A B → PLLinkIsotopic B A := by
    intro A B h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
        exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (elem_symm hbc)) ih

  
  have getD_cyclicShift_mod : ∀ (v : R3) (vs : List R3) (m : ℕ),
      (vs ++ [v]).getD (m % (vs.length + 1)) 0 = (v :: vs).getD ((m + 1) % (vs.length + 1)) 0 := by
    intro v vs m
    set n := vs.length + 1
    have hn_pos : 0 < n := by omega
    set r := m % n
    have hr_lt : r < n := Nat.mod_lt m hn_pos
    have h_mod_succ : (m + 1) % n = (r + 1) % n := by
      rw [← Nat.mod_add_mod]
    by_cases hlt : r < vs.length
    · have hr1 : (m + 1) % n = r + 1 := by
        rw [h_mod_succ]
        exact Nat.mod_eq_of_lt (by omega)
      have hr_lhs : r < (vs ++ [v]).length := by simp; omega
      rw [hr1]
      change (vs ++ [v]).getD r 0 = vs.getD r 0
      rw [List.getD_eq_getElem _ 0 hr_lhs, List.getD_eq_getElem vs 0 hlt,
          List.getElem_append_left hlt]
    · have hr_eq : r = vs.length := by omega
      have hr1 : (m + 1) % n = 0 := by
        rw [h_mod_succ, hr_eq]
        exact Nat.mod_self n
      have hlen_lhs : vs.length < (vs ++ [v]).length := by simp
      rw [hr1, hr_eq, List.getD_eq_getElem _ 0 hlen_lhs,
          List.getElem_append_right (le_refl vs.length)]
      simp

  have plCurve_Ico_eq : ∀ (V : List R3) (t : ℝ),
      V.length ≠ 0 →
      t ∈ Set.Ico (0 : ℝ) (V.length : ℝ) →
      plCurve V t =
        (1 - (t - ((Int.floor t).toNat : ℝ))) • V.getD ((Int.floor t).toNat % V.length) 0 +
          (t - ((Int.floor t).toNat : ℝ)) • V.getD (((Int.floor t).toNat + 1) % V.length) 0 := by
    intro V t hV ht
    have hV_pos : 0 < V.length := Nat.pos_of_ne_zero hV
    have hV_real : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr hV_pos
    have hdiv0 : (0 : ℝ) ≤ t / (V.length : ℝ) := div_nonneg ht.1 (le_of_lt hV_real)
    have hdiv1 : t / (V.length : ℝ) < 1 := (div_lt_one hV_real).mpr ht.2
    have hfl0 : Int.floor (t / (V.length : ℝ)) = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨hdiv0, hdiv1⟩
    unfold plCurve
    simp only [hV, ↓reduceDIte]
    rw [← List.getD_eq_getElem V 0, ← List.getD_eq_getElem V 0]
    have hs_eq : t - (V.length : ℝ) * (Int.floor (t / (V.length : ℝ)) : ℝ) = t := by
      rw [hfl0]; simp
    rw [hs_eq]

  let shiftParam : ℕ → ℝ → ℝ := fun n s =>
    if s + 1 < (n : ℝ) then s + 1 else s + 1 - (n : ℝ)
  let unshiftParam : ℕ → ℝ → ℝ := fun n t =>
    if (1 : ℝ) ≤ t then t - 1 else t - 1 + (n : ℝ)

  have shiftParam_mem : ∀ {n : ℕ} {s : ℝ}, 1 ≤ n → s ∈ Set.Ico (0 : ℝ) (n : ℝ) →
      shiftParam n s ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
    intro n s hn hs
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [shiftParam]
    split_ifs with h
    · exact ⟨by linarith [hs.1], h⟩
    · exact ⟨by linarith, by linarith [hs.2]⟩

  have unshiftParam_mem : ∀ {n : ℕ} {t : ℝ}, 1 ≤ n → t ∈ Set.Ico (0 : ℝ) (n : ℝ) →
      unshiftParam n t ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
    intro n t hn ht
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [unshiftParam]
    split_ifs with h
    · exact ⟨by linarith, by linarith [ht.2]⟩
    · exact ⟨by linarith [ht.1], by linarith⟩

  have unshift_shift : ∀ {n : ℕ} {s : ℝ}, 1 ≤ n → s ∈ Set.Ico (0 : ℝ) (n : ℝ) →
      unshiftParam n (shiftParam n s) = s := by
    intro n s _ hs
    dsimp only [shiftParam, unshiftParam]
    split_ifs <;> linarith [hs.1, hs.2]

  have shift_unshift : ∀ {n : ℕ} {t : ℝ}, 1 ≤ n → t ∈ Set.Ico (0 : ℝ) (n : ℝ) →
      shiftParam n (unshiftParam n t) = t := by
    intro n t _ ht
    dsimp only [shiftParam, unshiftParam]
    split_ifs <;> linarith [ht.1, ht.2]

  have plCurve_cyclicShift_Ico : ∀ (v : R3) (vs : List R3) (s : ℝ),
      s ∈ Set.Ico (0 : ℝ) ((vs.length + 1 : ℕ) : ℝ) →
      plCurve (vs ++ [v]) s = plCurve (v :: vs) (shiftParam (vs.length + 1) s) := by
    intro v vs s hs
    set n := vs.length + 1
    have hn1 : 1 ≤ n := by omega
    have hn_ne : n ≠ 0 := by omega
    have hlen_app : (vs ++ [v]).length = n := by simp [n]
    have hlen_cons : (v :: vs).length = n := by simp [n]
    have hs_app : s ∈ Set.Ico (0 : ℝ) ((vs ++ [v]).length : ℝ) := by rwa [hlen_app]
    have hsp_mem : shiftParam n s ∈ Set.Ico (0 : ℝ) (n : ℝ) := shiftParam_mem hn1 hs
    have hsp_cons : shiftParam n s ∈ Set.Ico (0 : ℝ) ((v :: vs).length : ℝ) := by
      rwa [hlen_cons]
    rw [plCurve_Ico_eq (vs ++ [v]) s (by omega) hs_app,
        plCurve_Ico_eq (v :: vs) (shiftParam n s) (by omega) hsp_cons,
        hlen_app, hlen_cons]
    set k := (Int.floor s).toNat
    have hfl_nonneg : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs.1
    have hk_int : (k : ℤ) = Int.floor s := Int.toNat_of_nonneg hfl_nonneg
    have hk_real : (k : ℝ) = (Int.floor s : ℝ) := by exact_mod_cast hk_int
    have hfl_lt : Int.floor s < (n : ℤ) := Int.floor_lt.mpr hs.2
    have hk_lt : k < n := by omega
    by_cases hwrap : s + 1 < (n : ℝ)
    · have hsp : shiftParam n s = s + 1 := by simp [shiftParam, hwrap]
      have hfl1 : Int.floor (s + 1) = ((k + 1 : ℕ) : ℤ) := by
        rw [Int.floor_add_one, ← hk_int]
        push_cast
        ring
      have htoNat1 : (Int.floor (s + 1)).toNat = k + 1 := by
        rw [hfl1]
        omega
      rw [hsp, htoNat1]
      have hfrac : s + 1 - ((k + 1 : ℕ) : ℝ) = s - (k : ℝ) := by
        push_cast
        ring
      rw [hfrac, getD_cyclicShift_mod v vs k, getD_cyclicShift_mod v vs (k + 1)]
    · have hsp : shiftParam n s = s + 1 - (n : ℝ) := by simp [shiftParam, hwrap]
      have hge : (n : ℝ) ≤ s + 1 := le_of_not_gt hwrap
      have hs_lt_fl : s < (k : ℝ) + 1 := by
        rw [hk_real]
        exact Int.lt_floor_add_one s
      have hn_lt_k2_real : ((n : ℕ) : ℝ) < ((k + 2 : ℕ) : ℝ) := by
        push_cast
        linarith
      have hn_lt_k2 : n < k + 2 := Nat.cast_lt.mp hn_lt_k2_real
      have hk1_eq : k + 1 = n := by omega
      have hfl0 : Int.floor (s + 1 - (n : ℝ)) = 0 :=
        Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith [hs.2]⟩
      have htoNat0 : (Int.floor (s + 1 - (n : ℝ))).toNat = 0 := by
        rw [hfl0]
        rfl
      rw [hsp, htoNat0]
      have hfrac : s + 1 - (n : ℝ) - ((0 : ℕ) : ℝ) = s - (k : ℝ) := by
        have hn_eq_k1 : (n : ℝ) = (k : ℝ) + 1 := by
          rw [← hk1_eq]
          push_cast
          ring
        push_cast
        linarith
      have hmod_k1 : (k + 1) % n = 0 % n := by
        rw [hk1_eq, Nat.mod_self, Nat.zero_mod]
      have hv1 : (vs ++ [v]).getD (k % n) 0 = (v :: vs).getD (0 % n) 0 := by
        have h := getD_cyclicShift_mod v vs k
        change (vs ++ [v]).getD (k % n) 0 = (v :: vs).getD ((k + 1) % n) 0 at h
        rwa [hmod_k1] at h
      have hv2 : (vs ++ [v]).getD ((k + 1) % n) 0 = (v :: vs).getD ((0 + 1) % n) 0 := by
        rw [hmod_k1]
        exact getD_cyclicShift_mod v vs 0
      rw [hfrac, hv1, hv2]

  have cyclic_shift_img_and_simple : ∀ (v : R3) (vs : List R3),
      plPolyImage (vs ++ [v]) = plPolyImage (v :: vs) ∧
      (IsSimplePoly (v :: vs) → IsSimplePoly (vs ++ [v])) := by
    intro v vs
    set n := vs.length + 1
    have hn1 : 1 ≤ n := by omega
    have hlen_app : (vs ++ [v]).length = n := by simp [n]
    have hlen_cons : (v :: vs).length = n := by simp [n]
    constructor
    · ext x
      simp only [plPolyImage, hlen_app, hlen_cons, Set.mem_image]
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨shiftParam n s, shiftParam_mem hn1 hs, (plCurve_cyclicShift_Ico v vs s hs).symm⟩
      · rintro ⟨t, ht, rfl⟩
        refine ⟨unshiftParam n t, unshiftParam_mem hn1 ht, ?_⟩
        rw [plCurve_cyclicShift_Ico v vs _ (unshiftParam_mem hn1 ht), shift_unshift hn1 ht]
    · rintro ⟨h3, hinj⟩
      refine ⟨by rw [hlen_app]; rwa [hlen_cons] at h3, ?_⟩
      intro s hs t ht heq
      rw [hlen_app] at hs ht
      have hsp_s : shiftParam n s ∈ Set.Ico (0 : ℝ) ((v :: vs).length : ℝ) := by
        rw [hlen_cons]; exact shiftParam_mem hn1 hs
      have hsp_t : shiftParam n t ∈ Set.Ico (0 : ℝ) ((v :: vs).length : ℝ) := by
        rw [hlen_cons]; exact shiftParam_mem hn1 ht
      rw [plCurve_cyclicShift_Ico v vs s hs, plCurve_cyclicShift_Ico v vs t ht] at heq
      have hsp_eq := hinj _ hsp_s _ hsp_t heq
      have h_un := congrArg (unshiftParam n) hsp_eq
      rwa [unshift_shift hn1 hs, unshift_shift hn1 ht] at h_un

  have cyclic_shift_preserves_emb :
      ∀ (polys₁ polys₂ : List (List R3)) (hlen : polys₁.length = polys₂.length) (i : Fin polys₁.length),
        IsEmbeddedPolygonalLink polys₁ →
        (∀ j : Fin polys₁.length, j ≠ i → polys₁[j.val]'j.isLt = polys₂[j.val]'(hlen ▸ j.isLt)) →
        CyclicShiftStep (polys₁[i.val]'i.isLt) (polys₂[i.val]'(hlen ▸ i.isLt)) →
        IsEmbeddedPolygonalLink polys₂ := by
    intro polys₁ polys₂ hlen i ⟨hLen1, hSimp1, hDisj1⟩ hOther ⟨v, vs, hPi1, hPi2⟩
    have hCompImgAndSimp : ∀ j : Fin polys₂.length,
        let j₁ : Fin polys₁.length := ⟨j.val, hlen.symm ▸ j.isLt⟩
        plPolyImage (polys₂[j.val]'j.isLt) = plPolyImage (polys₁[j₁.val]'j₁.isLt) ∧
        IsSimplePoly (polys₂[j.val]'j.isLt) := by
      intro j
      let j₁ : Fin polys₁.length := ⟨j.val, hlen.symm ▸ j.isLt⟩
      by_cases hij : j₁ = i
      · have hj_val : j.val = i.val := congrArg (fun x : Fin polys₁.length => x.val) hij
        have hP2_eq : polys₂[j.val]'j.isLt = vs ++ [v] := by
          have hcongr : polys₂[j.val]'j.isLt = polys₂[i.val]'(hlen ▸ i.isLt) := by
            congr 1
          exact hcongr.trans hPi2
        have hP1_eq : polys₁[j₁.val]'j₁.isLt = v :: vs := by
          have hcongr : polys₁[j₁.val]'j₁.isLt = polys₁[i.val]'i.isLt := by
            congr 1
          exact hcongr.trans hPi1
        have hSimp_i : IsSimplePoly (v :: vs) := by
          rw [← hP1_eq]
          exact hSimp1 _ (List.getElem_mem j₁.isLt)
        obtain ⟨hImg, hSimpFn⟩ := cyclic_shift_img_and_simple v vs
        exact ⟨by rw [hP2_eq, hP1_eq, hImg], by rw [hP2_eq]; exact hSimpFn hSimp_i⟩
      · have hEq : polys₂[j.val]'j.isLt = polys₁[j₁.val]'j₁.isLt := (hOther j₁ hij).symm
        exact ⟨by rw [hEq], by rw [hEq]; exact hSimp1 _ (List.getElem_mem j₁.isLt)⟩
    refine ⟨hlen ▸ hLen1, ?_, ?_⟩
    · intro P hP
      rw [List.mem_iff_getElem] at hP
      rcases hP with ⟨k, hk, rfl⟩
      exact (hCompImgAndSimp ⟨k, hk⟩).2
    · intro a b hab
      let a₁ : Fin polys₁.length := ⟨a.val, hlen.symm ▸ a.isLt⟩
      let b₁ : Fin polys₁.length := ⟨b.val, hlen.symm ▸ b.isLt⟩
      have hab₁ : a₁ ≠ b₁ := by
        intro heq
        have hv : a.val = b.val := congrArg (fun x : Fin polys₁.length => x.val) heq
        exact hab (Fin.ext hv)
      rw [(hCompImgAndSimp a).1, (hCompImgAndSimp b).1]
      exact hDisj1 a₁ b₁ hab₁

  
  let rotAt : ℕ → ℕ → List (List R3) → List (List R3) :=
    fun c s L => L.set c ((L.getD c []).rotate s)

  have pert_ball_rot1_fwd : ∀ (F G : List (List R3)) (r : ℝ) (c : ℕ),
      InPertBall F r G → InPertBall (rotAt c 1 F) r (rotAt c 1 G) := by
    intro F G r c ⟨hLen, hCompLen, hDist⟩
    have hF1_len : (rotAt c 1 F).length = F.length := List.length_set
    have hG1_len : (rotAt c 1 G).length = G.length := List.length_set
    refine ⟨by omega, ?_, ?_⟩
    · intro c' hc'
      rw [hF1_len] at hc'
      have hc'_G : c' < G.length := by omega
      dsimp only [rotAt]
      rw [getD_set_eq G c c' _ [] hc'_G, getD_set_eq F c c' _ [] hc']
      split_ifs with hcc
      · subst hcc
        rw [List.length_rotate, List.length_rotate, hCompLen c hc']
      · exact hCompLen c' hc'
    · intro c' hc' k hk
      rw [hF1_len] at hc'
      have hc'_G : c' < G.length := by omega
      dsimp only [rotAt] at hk ⊢
      rw [getD_set_eq F c c' _ [] hc'] at hk
      rw [getD_set_eq G c c' _ [] hc'_G, getD_set_eq F c c' _ [] hc']
      split_ifs at hk ⊢ with hcc
      · subst hcc
        rw [List.length_rotate] at hk
        have hPG_len : (G.getD c []).length = (F.getD c []).length := hCompLen c hc'
        have hF_pos : 0 < (F.getD c []).length := Nat.zero_lt_of_lt hk
        have hk_rotF : k < ((F.getD c []).rotate 1).length := by rwa [List.length_rotate]
        have hk_rotG : k < ((G.getD c []).rotate 1).length := by rwa [List.length_rotate, hPG_len]
        set idx := (k + 1) % (F.getD c []).length
        have hidx_F : idx < (F.getD c []).length := Nat.mod_lt _ hF_pos
        have hidx_G : idx < (G.getD c []).length := by rwa [hPG_len]
        have hGF_eq : ((G.getD c []).rotate 1).getD k 0 = (G.getD c []).getD idx 0 := by
          rw [List.getD_eq_getElem _ 0 hk_rotG, List.getElem_rotate, List.getD_eq_getElem _ 0 hidx_G]
          congr 1
          rw [hPG_len]
        have hFF_eq : ((F.getD c []).rotate 1).getD k 0 = (F.getD c []).getD idx 0 := by
          rw [List.getD_eq_getElem _ 0 hk_rotF, List.getElem_rotate, List.getD_eq_getElem _ 0 hidx_F]
        rw [hGF_eq, hFF_eq]
        exact hDist c hc' idx hidx_F
      · exact hDist c' hc' k hk

  have pert_ball_rot1_emb : ∀ (F L : List (List R3)) (r : ℝ) (c : ℕ),
      c < F.length →
      1 ≤ (F.getD c []).length →
      (∀ M : List (List R3), InPertBall F r M → IsEmbeddedPolygonalLink M) →
      InPertBall (rotAt c 1 F) r L →
      IsEmbeddedPolygonalLink L := by
    intro F L r c hc hF_pos hBallF ⟨hLenL, hCompL, hDistL⟩
    have hF1_len : (rotAt c 1 F).length = F.length := List.length_set
    have hc_F1 : c < (rotAt c 1 F).length := by omega
    have hc_L : c < L.length := by omega
    set PF := F.getD c []
    cases hPF : PF with
    | nil =>
        simp [hPF] at hF_pos
    | cons v vs =>
        have hF1_c : (rotAt c 1 F).getD c [] = vs ++ [v] := by
          dsimp only [rotAt]
          rw [getD_set_eq F c c _ [] hc]
          simp only [↓reduceIte]
          change PF.rotate 1 = vs ++ [v]
          rw [hPF, List.rotate_cons_succ, List.rotate_zero]
        have hLc_len : (L[c]'hc_L).length = vs.length + 1 := by
          have h1 := hCompL c hc_F1
          rw [List.getD_eq_getElem L [] hc_L, hF1_c, List.length_append, List.length_singleton] at h1
          exact h1
        have hLc_ne : L[c]'hc_L ≠ [] :=
          List.ne_nil_of_length_pos (by omega)
        set ws := (L[c]'hc_L).dropLast
        set w := (L[c]'hc_L).getLast hLc_ne
        have hLc_eq : L[c]'hc_L = ws ++ [w] := (List.dropLast_append_getLast hLc_ne).symm
        have hws_len : ws.length = vs.length := by
          have h : ws.length = (L[c]'hc_L).length - 1 := List.length_dropLast
          omega
        let L_prev := L.set c (w :: ws)
        have hInPrev : InPertBall F r L_prev := by
          refine ⟨by simp [L_prev, hLenL, hF1_len], ?_, ?_⟩
          · intro c' hc'
            have hc'_L : c' < L.length := by omega
            have hc'_F1 : c' < (rotAt c 1 F).length := by omega
            dsimp only [L_prev]
            rw [getD_set_eq L c c' (w :: ws) [] hc'_L]
            by_cases hcc : c = c'
            · subst hcc
              simp only [↓reduceIte]
              change (w :: ws).length = PF.length
              simp [hPF, hws_len]
            · simp only [hcc, ↓reduceIte]
              have h1 := hCompL c' hc'_F1
              dsimp only [rotAt] at h1
              rw [getD_set_eq F c c' _ [] hc'] at h1
              simpa [hcc] using h1
          · intro c' hc' k hk
            have hc'_L : c' < L.length := by omega
            have hc'_F1 : c' < (rotAt c 1 F).length := by omega
            dsimp only [L_prev]
            rw [getD_set_eq L c c' (w :: ws) [] hc'_L]
            by_cases hcc : c = c'
            · subst hcc
              simp only [↓reduceIte]
              have hk_cons : k < vs.length + 1 := by
                change k < PF.length at hk
                simpa [hPF] using hk
              have hF_getD : F.getD c [] = v :: vs := hPF
              rw [hF_getD]
              cases k with
              | zero =>
                  have hm_F1 : vs.length < ((rotAt c 1 F).getD c []).length := by
                    rw [hF1_c]; simp
                  have hd := hDistL c hc_F1 vs.length hm_F1
                  have hL_m : (L.getD c []).getD vs.length 0 = w := by
                    rw [List.getD_eq_getElem L [] hc_L, hLc_eq]
                    have hm_w : vs.length < (ws ++ [w]).length := by simp [hws_len]
                    rw [List.getD_eq_getElem _ 0 hm_w,
                        List.getElem_append_right (by omega)]
                    simp [hws_len]
                  have hF_m : ((rotAt c 1 F).getD c []).getD vs.length 0 = v := by
                    rw [hF1_c]
                    have hm_v : vs.length < (vs ++ [v]).length := by simp
                    rw [List.getD_eq_getElem _ 0 hm_v,
                        List.getElem_append_right (le_refl vs.length)]
                    simp
                  rw [hL_m, hF_m] at hd
                  simpa using hd
              | succ j =>
                  have hj_vs : j < vs.length := by omega
                  have hj_ws : j < ws.length := by omega
                  have hj_F1 : j < ((rotAt c 1 F).getD c []).length := by
                    rw [hF1_c]; simp; omega
                  have hd := hDistL c hc_F1 j hj_F1
                  have hL_j : (L.getD c []).getD j 0 = ws.getD j 0 := by
                    rw [List.getD_eq_getElem L [] hc_L, hLc_eq]
                    have hj_app : j < (ws ++ [w]).length := by simp; omega
                    rw [List.getD_eq_getElem _ 0 hj_app, List.getD_eq_getElem ws 0 hj_ws,
                        List.getElem_append_left hj_ws]
                  have hF_j : ((rotAt c 1 F).getD c []).getD j 0 = vs.getD j 0 := by
                    rw [hF1_c]
                    have hj_app : j < (vs ++ [v]).length := by simp; omega
                    rw [List.getD_eq_getElem _ 0 hj_app, List.getD_eq_getElem vs 0 hj_vs,
                        List.getElem_append_left hj_vs]
                  rw [hL_j, hF_j] at hd
                  simpa using hd
            · simp only [hcc, ↓reduceIte]
              have hk' : k < ((rotAt c 1 F).getD c' []).length := by
                dsimp only [rotAt]
                rw [getD_set_eq F c c' _ [] hc']
                simpa [hcc] using hk
              have hd := hDistL c' hc'_F1 k hk'
              dsimp only [rotAt] at hd
              rw [getD_set_eq F c c' _ [] hc'] at hd
              simpa [hcc] using hd
        have hEmbPrev : IsEmbeddedPolygonalLink L_prev := hBallF L_prev hInPrev
        have hlen_prev : L_prev.length = L.length := List.length_set
        let i_prev : Fin L_prev.length := ⟨c, by simpa [L_prev] using hc_L⟩
        apply cyclic_shift_preserves_emb L_prev L hlen_prev i_prev hEmbPrev
        · intro j hj
          have hj_ne : c ≠ j.val := fun heq => hj (Fin.ext heq.symm)
          simp [L_prev, hj_ne]
        · refine ⟨w, ws, ?_, ?_⟩
          · simp [L_prev, i_prev]
          · simpa [i_prev] using hLc_eq

  
  let neqDec : R3 → R3 → Bool := fun x y => @decide (x ≠ y) (Classical.propDecidable _)

  have pertPolyDiffCount_cons : ∀ (x y : R3) (A B : List R3),
      pertPolyDiffCount (x :: A) (y :: B) =
        (if neqDec x y then 1 else 0) + pertPolyDiffCount A B := by
    intro x y A B
    unfold pertPolyDiffCount
    simp only [List.length_cons, List.range_succ_eq_map, List.filter_cons]
    have hmap : ((List.range A.length).map Nat.succ).filter
        (fun k => @decide ((x :: A).getD k 0 ≠ (y :: B).getD k 0) (Classical.propDecidable _)) =
        ((List.range A.length).filter
          (fun k => @decide (A.getD k 0 ≠ B.getD k 0) (Classical.propDecidable _))).map Nat.succ := by
      rw [List.filter_map]
      rfl
    have h0 : @decide ((x :: A).getD 0 0 ≠ (y :: B).getD 0 0) (Classical.propDecidable _) = neqDec x y := rfl
    rw [h0]
    cases hxy : neqDec x y
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [hmap, List.length_map]
    · simp only [↓reduceIte, List.length_cons]
      rw [hmap, List.length_map]
      omega

  have pertPolyDiffCount_set_eq : ∀ (P Q : List R3) (k : ℕ)
      (hkP : k < P.length) (hkQ : k < Q.length),
      P.length = Q.length →
      P[k]'hkP ≠ Q[k]'hkQ →
      pertPolyDiffCount (P.set k (Q[k]'hkQ)) Q + 1 = pertPolyDiffCount P Q := by
    intro P
    induction P with
    | nil =>
        intro Q k hkP
        cases hkP
    | cons p ps ih =>
        intro Q k hkP hkQ hPQ hne
        cases Q with
        | nil => cases hPQ
        | cons q qs =>
            cases k with
            | zero =>
                have hpq : p ≠ q := by simpa using hne
                have hdec1 : neqDec q q = false := by simp [neqDec]
                have hdec2 : neqDec p q = true := by simp [neqDec, hpq]
                change pertPolyDiffCount (q :: ps) (q :: qs) + 1 = pertPolyDiffCount (p :: ps) (q :: qs)
                rw [pertPolyDiffCount_cons, pertPolyDiffCount_cons, hdec1, hdec2]
                simp only [Bool.false_eq_true, ↓reduceIte]
                omega
            | succ k' =>
                have hk'P : k' < ps.length := Nat.lt_of_succ_lt_succ hkP
                have hk'Q : k' < qs.length := Nat.lt_of_succ_lt_succ hkQ
                have hPQ' : ps.length = qs.length := Nat.succ.inj hPQ
                have hne' : ps[k']'hk'P ≠ qs[k']'hk'Q := by simpa using hne
                change pertPolyDiffCount (p :: ps.set k' (qs[k']'hk'Q)) (q :: qs) + 1 =
                  pertPolyDiffCount (p :: ps) (q :: qs)
                rw [pertPolyDiffCount_cons, pertPolyDiffCount_cons]
                have hrec := ih qs k' hk'P hk'Q hPQ' hne'
                omega

  have pertDiffCount_self : ∀ L : List (List R3), pertDiffCount L L = 0 := by
    intro L
    unfold pertDiffCount
    apply List.sum_eq_zero
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨c, _, rfl⟩
    unfold pertPolyDiffCount
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro k _
    simp

  have list_range_sum_eq : ∀ (m : ℕ) (f : ℕ → ℕ),
      ((List.range m).map f).sum = ∑ x ∈ Finset.range m, f x := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
        simp

  
  have tail_rotate_split : ∀ (P : List R3) (k : ℕ) (hk : k < P.length) (V₂ : R3),
      3 ≤ P.length →
      ∃ (R : List R3) (U W : R3),
        P.rotate (k + 2) = R ++ [U, P[k]'hk, W] ∧
        (P.set k V₂).rotate (k + 2) = R ++ [U, V₂, W] := by
    intro P k hk V₂ hn3
    set n := P.length
    set Q := P.rotate (k + 2)
    have hQ_len : Q.length = n := List.length_rotate P (k + 2)
    set R := Q.take (n - 3)
    have hR_len : R.length = n - 3 := by simp [R, hQ_len]
    let U := Q[n - 3]'(by omega)
    let W := Q[n - 1]'(by omega)
    have h_penult_mod : ((n - 2) + (k + 2)) % n = k := by
      have hadd : (n - 2) + (k + 2) = n + k := by omega
      rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt hk]
    have h_other_mod : ∀ m < n, m ≠ n - 2 → (m + (k + 2)) % n ≠ k := by
      intro m hm hne
      by_cases h1 : m + (k + 2) < n
      · rw [Nat.mod_eq_of_lt h1]
        omega
      · by_cases h2 : m + (k + 2) < 2 * n
        · have h_decomp : m + (k + 2) = n + (m + (k + 2) - n) := by omega
          have h_lt : m + (k + 2) - n < n := by omega
          rw [h_decomp, Nat.add_mod_left, Nat.mod_eq_of_lt h_lt]
          omega
        · have h_2n : m + (k + 2) = n * 2 := by omega
          have hk_top : k = n - 1 := by omega
          rw [h_2n, Nat.mul_mod_right]
          omega
    have hQ_penult : Q[n - 2]'(by omega) = P[k]'hk := by
      dsimp only [Q]
      rw [List.getElem_rotate]
      congr 1
    have hSet_penult : ((P.set k V₂).rotate (k + 2))[n - 2]'(by simp; omega) = V₂ := by
      rw [List.getElem_rotate]
      have hmod' : ((n - 2) + (k + 2)) % (P.set k V₂).length = k := by
        simpa [n] using h_penult_mod
      have h_idx_eq : (P.set k V₂)[((n - 2) + (k + 2)) % (P.set k V₂).length]'(by
          exact Nat.mod_lt _ (by simp; omega)) = (P.set k V₂)[k]'(by simpa [n] using hk) := by
        congr 1
      rw [h_idx_eq]
      simp
    have hSet_other : ∀ (m : ℕ) (hm1 : m < ((P.set k V₂).rotate (k + 2)).length)
        (hm2 : m < Q.length), m ≠ n - 2 →
        ((P.set k V₂).rotate (k + 2))[m]'hm1 = Q[m]'hm2 := by
      intro m hm1 hm2 hne
      have hm_n : m < n := by simpa [hQ_len] using hm2
      have hne_mod : (m + (k + 2)) % n ≠ k := h_other_mod m hm_n hne
      dsimp only [Q]
      rw [List.getElem_rotate, List.getElem_rotate]
      have hlen_set : (P.set k V₂).length = n := List.length_set
      have h_lhs : (P.set k V₂)[(m + (k + 2)) % (P.set k V₂).length]'(by
          exact Nat.mod_lt _ (by omega)) = P[(m + (k + 2)) % n]'(Nat.mod_lt _ (by omega)) := by
        have h_eq_idx : (m + (k + 2)) % (P.set k V₂).length = (m + (k + 2)) % n := by
          rw [hlen_set]
        have h_congr : (P.set k V₂)[(m + (k + 2)) % (P.set k V₂).length]'(by
            exact Nat.mod_lt _ (by omega)) =
            (P.set k V₂)[(m + (k + 2)) % n]'(by rw [hlen_set]; exact Nat.mod_lt _ (by omega)) := by
          congr 1
        rw [h_congr]
        simp [Ne.symm hne_mod]
      exact h_lhs
    refine ⟨R, U, W, ?_, ?_⟩
    · apply List.ext_getElem (by simp [hQ_len, hR_len]; omega)
      intro m hm1 hm2
      have hm_n : m < n := by simpa [hQ_len] using hm1
      by_cases hmR : m < n - 3
      · have hmR' : m < R.length := by omega
        rw [List.getElem_append_left hmR']
        simp [R]
      · have hmR_ge : R.length ≤ m := by omega
        rw [List.getElem_append_right hmR_ge]
        have h_cases : m = n - 3 ∨ m = n - 2 ∨ m = n - 1 := by omega
        rcases h_cases with rfl | rfl | rfl
        · have h0 : n - 3 - R.length = 0 := by omega
          simp [h0, U]
        · have h1 : n - 2 - R.length = 1 := by omega
          simp [h1, hQ_penult]
        · have h2 : n - 1 - R.length = 2 := by omega
          simp [h2, W]
    · apply List.ext_getElem (by simp [n, hR_len]; omega)
      intro m hm1 hm2
      have hm_n : m < n := by simpa [n] using hm1
      have hmQ : m < Q.length := by omega
      by_cases hmR : m < n - 3
      · have hmR' : m < R.length := by omega
        have hne : m ≠ n - 2 := by omega
        rw [hSet_other m hm1 hmQ hne, List.getElem_append_left hmR']
        simp [R]
      · have hmR_ge : R.length ≤ m := by omega
        rw [List.getElem_append_right hmR_ge]
        have h_cases : m = n - 3 ∨ m = n - 2 ∨ m = n - 1 := by omega
        rcases h_cases with rfl | rfl | rfl
        · have h0 : n - 3 - R.length = 0 := by omega
          have hne : n - 3 ≠ n - 2 := by omega
          rw [hSet_other (n - 3) hm1 hmQ hne]
          simp [h0, U]
        · have h1 : n - 2 - R.length = 1 := by omega
          rw [hSet_penult]
          simp [h1]
        · have h2 : n - 1 - R.length = 2 := by omega
          have hne : n - 1 ≠ n - 2 := by omega
          rw [hSet_other (n - 1) hm1 hmQ hne]
          simp [h2, W]

  
  intro F G H r hr hBall hG hH hPos
  have hGF_len : G.length = F.length := hG.1
  have hGH_ne : G ≠ H := by
    intro heq
    subst heq
    rw [pertDiffCount_self] at hPos
    omega
  have hGH_len : G.length = H.length := hG.1.trans hH.1.symm
  have hComp_len_GH : ∀ c (hcG : c < G.length) (hcH : c < H.length),
      (G[c]'hcG).length = (H[c]'hcH).length := by
    intro c hcG hcH
    have hcF : c < F.length := by omega
    have h1 := hG.2.1 c hcF
    have h2 := hH.2.1 c hcF
    rw [List.getD_eq_getElem G [] hcG] at h1
    rw [List.getD_eq_getElem H [] hcH] at h2
    exact h1.trans h2.symm
  have hExistsDiff : ∃ (c : ℕ) (hcG : c < G.length) (k : ℕ) (hkG : k < (G[c]'hcG).length),
      (G[c]'hcG)[k]'hkG ≠
        (H[c]'(hGH_len ▸ hcG))[k]'((hComp_len_GH c hcG (hGH_len ▸ hcG)) ▸ hkG) := by
    by_contra hAll
    apply hGH_ne
    apply List.ext_getElem hGH_len
    intro c hcG hcH
    apply List.ext_getElem (hComp_len_GH c hcG hcH)
    intro k hkG hkH
    by_contra hne
    exact hAll ⟨c, hcG, k, hkG, hne⟩
  obtain ⟨c, hcG, k, hkG, hV_ne⟩ := hExistsDiff
  have hcF : c < F.length := by omega
  have hcH : c < H.length := hGH_len ▸ hcG
  have hkH : k < (H[c]'hcH).length := (hComp_len_GH c hcG hcH) ▸ hkG
  let V₁ : R3 := (G[c]'hcG)[k]'hkG
  let V₂ : R3 := (H[c]'hcH)[k]'hkH
  let G' : List (List R3) := G.set c ((G[c]'hcG).set k V₂)

  have hBG' : InPertBall F r G' := by
    refine ⟨by simp [G', hG.1], ?_, ?_⟩
    · intro c' hc'
      have hc'_G : c' < G.length := by omega
      dsimp only [G']
      rw [getD_set_eq G c c' _ [] hc'_G]
      split_ifs with hcc
      · subst hcc
        have h1 := hG.2.1 c hc'
        rw [List.getD_eq_getElem G [] hcG] at h1
        simpa using h1
      · exact hG.2.1 c' hc'
    · intro c' hc' j hj
      have hc'_G : c' < G.length := by omega
      dsimp only [G']
      rw [getD_set_eq G c c' _ [] hc'_G]
      split_ifs with hcc
      · subst hcc
        have hj_G : j < (G[c]'hcG).length := by
          have h1 := hG.2.1 c hc'
          rw [List.getD_eq_getElem G [] hcG] at h1
          omega
        rw [getD_set_eq (G[c]'hcG) k j V₂ 0 hj_G]
        split_ifs with hkj
        · subst hkj
          have hV2_eq : V₂ = (H.getD c []).getD k 0 := by
            dsimp only [V₂]
            rw [List.getD_eq_getElem H [] hcH, List.getD_eq_getElem (H[c]'hcH) 0 hkH]
          rw [hV2_eq]
          exact hH.2.2 c hc' k hj
        · have hG_get : (G[c]'hcG).getD j 0 = (G.getD c []).getD j 0 := by
            rw [List.getD_eq_getElem G [] hcG]
          rw [hG_get]
          exact hG.2.2 c hc' j hj
      · exact hG.2.2 c' hc' j hj

  have hDiffDec : pertDiffCount G' H + 1 = pertDiffCount G H := by
    have hG'_len : G'.length = G.length := List.length_set
    unfold pertDiffCount
    rw [hG'_len, list_range_sum_eq, list_range_sum_eq]
    have hc_mem : c ∈ Finset.range G.length := Finset.mem_range.mpr hcG
    rw [← Finset.add_sum_erase _ _ hc_mem,
        ← Finset.add_sum_erase (Finset.range G.length)
          (fun x => pertPolyDiffCount (G.getD x []) (H.getD x [])) hc_mem]
    have h_at_c : pertPolyDiffCount (G'.getD c []) (H.getD c []) + 1 =
        pertPolyDiffCount (G.getD c []) (H.getD c []) := by
      have hG'c : G'.getD c [] = (G[c]'hcG).set k V₂ := by
        dsimp only [G']
        rw [getD_set_eq G c c _ [] hcG]
        simp
      have hGc : G.getD c [] = G[c]'hcG := List.getD_eq_getElem G [] hcG
      have hHc : H.getD c [] = H[c]'hcH := List.getD_eq_getElem H [] hcH
      rw [hG'c, hGc, hHc]
      exact pertPolyDiffCount_set_eq (G[c]'hcG) (H[c]'hcH) k hkG hkH
        (hComp_len_GH c hcG hcH) hV_ne
    have h_rest : ∑ x ∈ (Finset.range G.length).erase c,
          pertPolyDiffCount (G'.getD x []) (H.getD x []) =
        ∑ x ∈ (Finset.range G.length).erase c,
          pertPolyDiffCount (G.getD x []) (H.getD x []) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hx_lt : x < G.length := Finset.mem_range.mp (Finset.mem_of_mem_erase hx)
      have hne_cx : c ≠ x := (Finset.ne_of_mem_erase hx).symm
      have hG'x : G'.getD x [] = G.getD x [] := by
        dsimp only [G']
        rw [getD_set_eq G c x _ [] hx_lt]
        simp [hne_cx]
      rw [hG'x]
    omega

  
  have hEmbG : IsEmbeddedPolygonalLink G := hBall G hG
  have hn3 : 3 ≤ (G[c]'hcG).length := (hEmbG.2.1 _ (List.getElem_mem hcG)).1
  have hFc_len : (F.getD c []).length = (G[c]'hcG).length := by
    have h1 := hG.2.1 c hcF
    rw [List.getD_eq_getElem G [] hcG] at h1
    exact h1.symm

  
  have rotAt_zero : ∀ L : List (List R3), c < L.length → rotAt c 0 L = L := by
    intro L hcL
    dsimp only [rotAt]
    rw [List.rotate_zero, List.getD_eq_getElem L [] hcL, List.set_getElem_self]

  have rotAt_succ : ∀ (L : List (List R3)) (s : ℕ), c < L.length →
      rotAt c 1 (rotAt c s L) = rotAt c (s + 1) L := by
    intro L s hcL
    dsimp only [rotAt]
    rw [getD_set_eq L c c _ [] hcL]
    simp [List.set_set, List.rotate_rotate]

  have elem_rot1 : ∀ M : List (List R3),
      c < M.length →
      IsEmbeddedPolygonalLink M →
      IsEmbeddedPolygonalLink (rotAt c 1 M) →
      ElementaryLinkStep M (rotAt c 1 M) := by
    intro M hcM hEmbM hEmbM1
    have hlenM : M.length = (rotAt c 1 M).length := List.length_set.symm
    let iM : Fin M.length := ⟨c, hcM⟩
    have h3M : 3 ≤ (M[c]'hcM).length := (hEmbM.2.1 _ (List.getElem_mem hcM)).1
    refine ⟨hEmbM, hEmbM1, hlenM, iM, ?_, ?_⟩
    · intro j hj
      have hj_ne : c ≠ j.val := fun heq => hj (Fin.ext heq.symm)
      simp [rotAt, hj_ne]
    · left
      cases hMc : M[c]'hcM with
      | nil => simp [hMc] at h3M
      | cons v vs =>
          refine ⟨v, vs, rfl, ?_⟩
          have h1 : (rotAt c 1 M)[c]'(hlenM ▸ hcM) = (M.getD c []).rotate 1 := by
            simp [rotAt]
          rw [List.getD_eq_getElem M [] hcM, hMc, List.rotate_cons_succ, List.rotate_zero] at h1
          exact h1

  have hRotInd : ∀ s : ℕ,
      (∀ L : List (List R3), InPertBall (rotAt c s F) r L → IsEmbeddedPolygonalLink L) ∧
      InPertBall (rotAt c s F) r (rotAt c s G) ∧
      InPertBall (rotAt c s F) r (rotAt c s G') ∧
      PLLinkIsotopic G (rotAt c s G) ∧
      PLLinkIsotopic G' (rotAt c s G') := by
    intro s
    induction s with
    | zero =>
        have hcG' : c < G'.length := by simp [G', hcG]
        rw [rotAt_zero F hcF, rotAt_zero G hcG, rotAt_zero G' hcG']
        exact ⟨hBall, hG, hBG', Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    | succ s ih =>
        obtain ⟨ihBall, ihBG, ihBG', ihIsoG, ihIsoG'⟩ := ih
        have hcG' : c < G'.length := by simp [G', hcG]
        have hcFs : c < (rotAt c s F).length := by simp [rotAt, hcF]
        have hcGs : c < (rotAt c s G).length := by simp [rotAt, hcG]
        have hcG's : c < (rotAt c s G').length := by simp [rotAt, hcG']
        have hFs_pos : 1 ≤ ((rotAt c s F).getD c []).length := by
          dsimp only [rotAt]
          rw [getD_set_eq F c c _ [] hcF]
          simp only [↓reduceIte]
          rw [List.length_rotate, hFc_len]
          omega
        have hBallNext : ∀ L : List (List R3),
            InPertBall (rotAt c 1 (rotAt c s F)) r L → IsEmbeddedPolygonalLink L :=
          fun L hBL => pert_ball_rot1_emb (rotAt c s F) L r c hcFs hFs_pos ihBall hBL
        have hBG_next : InPertBall (rotAt c 1 (rotAt c s F)) r (rotAt c 1 (rotAt c s G)) :=
          pert_ball_rot1_fwd (rotAt c s F) (rotAt c s G) r c ihBG
        have hBG'_next : InPertBall (rotAt c 1 (rotAt c s F)) r (rotAt c 1 (rotAt c s G')) :=
          pert_ball_rot1_fwd (rotAt c s F) (rotAt c s G') r c ihBG'
        have hStepG : ElementaryLinkStep (rotAt c s G) (rotAt c 1 (rotAt c s G)) :=
          elem_rot1 (rotAt c s G) hcGs (ihBall _ ihBG) (hBallNext _ hBG_next)
        have hStepG' : ElementaryLinkStep (rotAt c s G') (rotAt c 1 (rotAt c s G')) :=
          elem_rot1 (rotAt c s G') hcG's (ihBall _ ihBG') (hBallNext _ hBG'_next)
        have hIsoG_next : PLLinkIsotopic G (rotAt c 1 (rotAt c s G)) :=
          Relation.ReflTransGen.tail ihIsoG hStepG
        have hIsoG'_next : PLLinkIsotopic G' (rotAt c 1 (rotAt c s G')) :=
          Relation.ReflTransGen.tail ihIsoG' hStepG'
        rw [rotAt_succ F s hcF] at hBallNext hBG_next hBG'_next
        rw [rotAt_succ G s hcG] at hBG_next hIsoG_next
        rw [rotAt_succ G' s hcG'] at hBG'_next hIsoG'_next
        exact ⟨hBallNext, hBG_next, hBG'_next, hIsoG_next, hIsoG'_next⟩

  obtain ⟨hBallRot, hBG_rot, hBG'_rot, hIsoG, hIsoG'_fwd⟩ := hRotInd (k + 2)
  let F_rot := rotAt c (k + 2) F
  let G_rot := rotAt c (k + 2) G
  let G'_rot := rotAt c (k + 2) G'
  have hlen_rot : G_rot.length = G'_rot.length := by
    simp [G_rot, G'_rot, rotAt, G']
  let i_rot : Fin G_rot.length := ⟨c, by simp [G_rot, rotAt, hcG]⟩
  obtain ⟨R, U, W, hTailG, hTailG'⟩ := tail_rotate_split (G[c]'hcG) k hkG V₂ hn3

  refine ⟨G', F_rot, G_rot, G'_rot, hlen_rot, i_rot, R, U, V₁, V₂, W,
    hBG', hDiffDec, hBallRot, hBG_rot, hBG'_rot, hIsoG, iso_symm hIsoG'_fwd, ?_, ?_, ?_⟩
  · intro j hj
    have hj_ne : c ≠ j.val := fun heq => hj (Fin.ext heq.symm)
    have hjG : j.val < G.length := by simpa [G_rot, rotAt] using j.isLt
    have h1 : G_rot[j.val]'j.isLt = G[j.val]'hjG := by
      simp [G_rot, rotAt, hj_ne]
    have h2 : G'_rot[j.val]'(hlen_rot ▸ j.isLt) = G[j.val]'hjG := by
      simp [G'_rot, rotAt, G', hj_ne]
    exact h1.trans h2.symm
  · have h1 : G_rot[i_rot.val]'i_rot.isLt = (G[c]'hcG).rotate (k + 2) := by
      dsimp only [G_rot, rotAt, i_rot]
      rw [List.getElem_set_self, List.getD_eq_getElem G [] hcG]
    exact h1.trans hTailG
  · have hG'c : G'.getD c [] = (G[c]'hcG).set k V₂ := by
      dsimp only [G']
      rw [getD_set_eq G c c _ [] hcG]
      simp
    have h1 : G'_rot[i_rot.val]'(hlen_rot ▸ i_rot.isLt) = ((G[c]'hcG).set k V₂).rotate (k + 2) := by
      dsimp only [G'_rot, rotAt, i_rot]
      rw [List.getElem_set_self, hG'c]
    exact h1.trans hTailG'


theorem tail_vertex_pivot_isotopy_in_ball : (∀ V : List R3, 3 ≤ V.length → plPolyImage V = plEdgeUnion V ∧ (IsSimplePoly V ↔ SegmentSimple V)) →
    (∀ (polys : List (List R3)) (i : Fin polys.length) (M : List R3) (A B C N : R3),
      IsEmbeddedPolygonalLink polys →
      1 ≤ M.length →
      polys[i.val]'i.isLt = M ++ [A, C] →
      inner ℝ N (C - A) = 0 →
      inner ℝ N (B - A) ≠ 0 →
      plPolyImage (polys[i.val]'i.isLt) ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C →
      (∀ j : Fin polys.length, j ≠ i →
        Disjoint (plPolyImage (polys[j.val]'j.isLt)) (convexHull ℝ ({A, B, C} : Set R3))) →
      IsEmbeddedPolygonalLink (polys.set i.val (M ++ [A, B, C]))) →
    ∀ (F G H : List (List R3)) (r : ℝ) (hlen : G.length = H.length)
      (i : Fin G.length) (R : List R3) (U V₁ V₂ W : R3),
      0 < r →
      (∀ L : List (List R3), InPertBall F r L → IsEmbeddedPolygonalLink L) →
      InPertBall F r G →
      InPertBall F r H →
      (∀ j : Fin G.length, j ≠ i → G[j.val]'j.isLt = H[j.val]'(hlen ▸ j.isLt)) →
      G[i.val]'i.isLt = R ++ [U, V₁, W] →
      H[i.val]'(hlen ▸ i.isLt) = R ++ [U, V₂, W] →
      PLLinkIsotopic G H :=
by
  intro hSeg hTailEmb F G H r hlen i R U V₁ V₂ W hr hBall hBG hBH hOther hGi hHi

  have mkR3_0 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 0 = x := by
    intro x y z; simp [BraidClosure.mkR3]

  have mkR3_1 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 1 = y := by
    intro x y z; simp [BraidClosure.mkR3]

  have mkR3_2 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 2 = z := by
    intro x y z; simp [BraidClosure.mkR3]

  have r3_eq_zero_iff : ∀ u : R3, u = 0 ↔ u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 := by
    intro u
    constructor
    · rintro rfl
      exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨h0, h1, h2⟩
      apply PiLp.ext
      intro a
      fin_cases a
      · exact h0
      · exact h1
      · exact h2

  have r3_inner : ∀ x y : R3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change inner ℝ (x 0) (y 0) + inner ℝ (x 1) (y 1) + inner ℝ (x 2) (y 2) = _
    simp only [RCLike.inner_apply, conj_trivial]
    ring

  have r3_norm_lt : ∀ (u : R3) (rad : ℝ), 0 < rad →
      (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 < rad ^ 2 → ‖u‖ < rad := by
    intro u rad hrad hsq
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    exact (Real.sqrt_lt' hrad).mpr hsq

  have exists_r3_ball_pt_avoiding_planes :
      ∀ (v₀ : R3) (rad : ℝ), 0 < rad →
        ∀ planes : List (R3 × ℝ),
          (∀ P ∈ planes, P.1 ≠ 0) →
          ∃ v : R3, ‖v - v₀‖ < rad ∧ ∀ P ∈ planes, inner ℝ P.1 v ≠ P.2 := by
    intro v₀ rad hrad planes hPlanes
    let ρ : ℝ := rad / 4
    have hρ : 0 < ρ := by dsimp only [ρ]; linarith
    let S_pl : Set (R3 × ℝ) := {P | P ∈ planes}
    have hS_fin : S_pl.Finite := List.finite_toSet planes
    let Bx : Set ℝ := (fun P : R3 × ℝ => P.2 / (P.1 0)) '' S_pl
    have hBx_fin : Bx.Finite := hS_fin.image _
    obtain ⟨x, hx_mem⟩ :=
      ((Set.Ioo_infinite (by linarith : v₀ 0 - ρ < v₀ 0 + ρ)).sdiff hBx_fin).nonempty
    rcases hx_mem with ⟨⟨hx_lo, hx_hi⟩, hx_not⟩
    let By : Set ℝ := (fun P : R3 × ℝ => (P.2 - P.1 0 * x) / (P.1 1)) '' S_pl
    have hBy_fin : By.Finite := hS_fin.image _
    obtain ⟨y, hy_mem⟩ :=
      ((Set.Ioo_infinite (by linarith : v₀ 1 - ρ < v₀ 1 + ρ)).sdiff hBy_fin).nonempty
    rcases hy_mem with ⟨⟨hy_lo, hy_hi⟩, hy_not⟩
    let Bz : Set ℝ := (fun P : R3 × ℝ => (P.2 - P.1 0 * x - P.1 1 * y) / (P.1 2)) '' S_pl
    have hBz_fin : Bz.Finite := hS_fin.image _
    obtain ⟨z, hz_mem⟩ :=
      ((Set.Ioo_infinite (by linarith : v₀ 2 - ρ < v₀ 2 + ρ)).sdiff hBz_fin).nonempty
    rcases hz_mem with ⟨⟨hz_lo, hz_hi⟩, hz_not⟩
    let v : R3 := BraidClosure.mkR3 x y z
    refine ⟨v, ?_, ?_⟩
    · apply r3_norm_lt (v - v₀) rad hrad
      have hv0 : (v - v₀) 0 = x - v₀ 0 := by simp [v, mkR3_0]
      have hv1 : (v - v₀) 1 = y - v₀ 1 := by simp [v, mkR3_1]
      have hv2 : (v - v₀) 2 = z - v₀ 2 := by simp [v, mkR3_2]
      rw [hv0, hv1, hv2]
      have hsq0 : (x - v₀ 0) ^ 2 < ρ ^ 2 := by nlinarith
      have hsq1 : (y - v₀ 1) ^ 2 < ρ ^ 2 := by nlinarith
      have hsq2 : (z - v₀ 2) ^ 2 < ρ ^ 2 := by nlinarith
      dsimp only [ρ] at hsq0 hsq1 hsq2
      nlinarith
    · intro P hP heq
      rw [r3_inner, mkR3_0, mkR3_1, mkR3_2] at heq
      by_cases h2 : P.1 2 = 0
      · rw [h2, zero_mul, add_zero] at heq
        by_cases h1 : P.1 1 = 0
        · rw [h1, zero_mul, add_zero] at heq
          have h0 : P.1 0 ≠ 0 := by
            intro h0_eq
            exact hPlanes P hP ((r3_eq_zero_iff P.1).mpr ⟨h0_eq, h1, h2⟩)
          apply hx_not
          refine ⟨P, hP, ?_⟩
          rw [div_eq_iff h0]
          linarith
        · apply hy_not
          refine ⟨P, hP, ?_⟩
          rw [div_eq_iff h1]
          linarith
      · apply hz_not
        refine ⟨P, hP, ?_⟩
        rw [div_eq_iff h2]
        linarith

  have ortho_normal :
      ∀ u v : R3, v ≠ 0 → ∃ N : R3, N ≠ 0 ∧ inner ℝ N u = 0 ∧ inner ℝ N v = 0 := by
    intro u v hv
    let c : R3 := crossR3 u v
    by_cases hc : c = 0
    · obtain ⟨hc0, _hc1, hc2⟩ := (r3_eq_zero_iff c).mp hc
      dsimp only [c, crossR3] at hc0 hc2
      rw [mkR3_0] at hc0
      rw [mkR3_2] at hc2
      by_cases hvxy : v 0 ≠ 0 ∨ v 1 ≠ 0
      · let N : R3 := BraidClosure.mkR3 (-v 1) (v 0) 0
        refine ⟨N, ?_, ?_, ?_⟩
        · intro hN0
          obtain ⟨hN_x, hN_y, _⟩ := (r3_eq_zero_iff N).mp hN0
          dsimp only [N] at hN_x hN_y
          rw [mkR3_0] at hN_x
          rw [mkR3_1] at hN_y
          rcases hvxy with hv0 | hv1
          · exact hv0 hN_y
          · exact hv1 (by linarith)
        · dsimp only [N]
          rw [r3_inner, mkR3_0, mkR3_1, mkR3_2]
          linarith
        · dsimp only [N]
          rw [r3_inner, mkR3_0, mkR3_1, mkR3_2]
          ring
      · have hv0 : v 0 = 0 := by tauto
        have hv1 : v 1 = 0 := by tauto
        have hv2 : v 2 ≠ 0 := by
          intro hv2_eq
          exact hv ((r3_eq_zero_iff v).mpr ⟨hv0, hv1, hv2_eq⟩)
        let N : R3 := BraidClosure.mkR3 0 (-v 2) (v 1)
        refine ⟨N, ?_, ?_, ?_⟩
        · intro hN0
          obtain ⟨_, hN_y, _⟩ := (r3_eq_zero_iff N).mp hN0
          dsimp only [N] at hN_y
          rw [mkR3_1] at hN_y
          exact hv2 (by linarith)
        · dsimp only [N]
          rw [r3_inner, mkR3_0, mkR3_1, mkR3_2]
          linarith
        · dsimp only [N]
          rw [r3_inner, mkR3_0, mkR3_1, mkR3_2]
          ring
    · refine ⟨c, hc, ?_, ?_⟩
      · dsimp only [c, crossR3]
        rw [r3_inner, mkR3_0, mkR3_1, mkR3_2]
        ring
      · dsimp only [c, crossR3]
        rw [r3_inner, mkR3_0, mkR3_1, mkR3_2]
        ring

  have tri_foliate :
      ∀ A B C x : R3,
        x ∈ convexHull ℝ ({A, B, C} : Set R3) →
        ∃ y ∈ segment ℝ B C, x ∈ segment ℝ A y := by
    intro A B C x hx
    have hne : ({B, C} : Set R3).Nonempty := ⟨B, by simp⟩
    rw [convexHull_insert hne, convexHull_pair, mem_convexJoin] at hx
    rcases hx with ⟨a, ha, y, hy, hxy⟩
    rw [Set.mem_singleton_iff] at ha
    subst ha
    exact ⟨y, hy, hxy⟩

  have seg_sub_eq : ∀ (A B : R3) (θ : ℝ),
      ((1 - θ) • A + θ • B) - B = (1 - θ) • (A - B) := by
    intro A B θ
    simp only [sub_smul, smul_sub, one_smul]
    abel

  have seg_sub_anchor : ∀ (S Y Q : R3) (α : ℝ),
      ((1 - α) • S + α • Y) - Q = (1 - α) • (S - Q) + α • (Y - Q) := by
    intro S Y Q α
    simp only [sub_smul, smul_sub, one_smul]
    abel

  have inner_seg_sub_zero : ∀ A B y N : R3,
      y ∈ segment ℝ A B → inner ℝ N (A - B) = 0 → inner ℝ N (y - B) = 0 := by
    intro A B y N hy hAB
    rw [segment_eq_image] at hy
    rcases hy with ⟨θ, _, rfl⟩
    rw [seg_sub_eq A B θ, inner_smul_right, hAB, mul_zero]

  have helperA :
      ∀ P Q R₀ S N : R3,
        segment ℝ P Q ∩ segment ℝ Q R₀ ⊆ {Q} →
        inner ℝ N (P - Q) = 0 →
        inner ℝ N (R₀ - Q) = 0 →
        inner ℝ N (S - Q) ≠ 0 →
        segment ℝ P Q ∩ convexHull ℝ ({Q, R₀, S} : Set R3) = {Q} := by
    intro P Q R₀ S N hSub hPQ hRQ hSQ
    apply Set.Subset.antisymm
    · rintro x ⟨hxPQ, hxHull⟩
      have hxN : inner ℝ N (x - Q) = 0 := inner_seg_sub_zero P Q x N hxPQ hPQ
      have hSetEq : ({Q, R₀, S} : Set R3) = {S, R₀, Q} := by ext z; simp; tauto
      rw [hSetEq] at hxHull
      obtain ⟨y, hyRQ, hxSy⟩ := tri_foliate S R₀ Q x hxHull
      have hyN : inner ℝ N (y - Q) = 0 := inner_seg_sub_zero R₀ Q y N hyRQ hRQ
      rw [segment_eq_image] at hxSy
      rcases hxSy with ⟨α, _, hα_eq⟩
      dsimp only at hα_eq
      have hcalc : (1 - α) * inner ℝ N (S - Q) = 0 := by
        have h1 : inner ℝ N (((1 - α) • S + α • y) - Q) = 0 := by
          rw [hα_eq]
          exact hxN
        rw [seg_sub_anchor S y Q α, inner_add_right, inner_smul_right, inner_smul_right,
          hyN, mul_zero, add_zero] at h1
        exact h1
      have h1a : 1 - α = 0 := (mul_eq_zero.mp hcalc).resolve_right hSQ
      have hα1 : α = 1 := by linarith
      have hxy : x = y := by
        rw [← hα_eq, hα1]
        simp
      rw [hxy] at hxPQ ⊢
      rw [segment_symm] at hyRQ
      exact hSub ⟨hxPQ, hyRQ⟩
    · intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact ⟨right_mem_segment ℝ P Q, subset_convexHull ℝ ({Q, R₀, S} : Set R3) (by simp)⟩

  have helperB :
      ∀ P Q R₀ S N : R3,
        R₀ ∉ segment ℝ P Q →
        inner ℝ N (P - Q) = 0 →
        inner ℝ N (R₀ - Q) = 0 →
        inner ℝ N (S - Q) ≠ 0 →
        segment ℝ S R₀ ∩ convexHull ℝ ({P, Q, S} : Set R3) = {S} := by
    intro P Q R₀ S N hNotMem hPQ hRQ hSQ
    apply Set.Subset.antisymm
    · rintro x ⟨hxSR, hxHull⟩
      have hSetEq : ({P, Q, S} : Set R3) = {S, P, Q} := by ext z; simp; tauto
      rw [hSetEq] at hxHull
      obtain ⟨y, hyPQ, hxSy⟩ := tri_foliate S P Q x hxHull
      have hyN : inner ℝ N (y - Q) = 0 := inner_seg_sub_zero P Q y N hyPQ hPQ
      rw [segment_eq_image] at hxSR hxSy
      rcases hxSR with ⟨t, _, ht_eq⟩
      rcases hxSy with ⟨α, _, hα_eq⟩
      dsimp only at ht_eq hα_eq
      have hNt : inner ℝ N (x - Q) = (1 - t) * inner ℝ N (S - Q) := by
        rw [← ht_eq, seg_sub_anchor S R₀ Q t, inner_add_right, inner_smul_right,
          inner_smul_right, hRQ, mul_zero, add_zero]
      have hNα : inner ℝ N (x - Q) = (1 - α) * inner ℝ N (S - Q) := by
        rw [← hα_eq, seg_sub_anchor S y Q α, inner_add_right, inner_smul_right,
          inner_smul_right, hyN, mul_zero, add_zero]
      have hdiff : ((1 - t) - (1 - α)) * inner ℝ N (S - Q) = 0 := by
        rw [sub_mul, ← hNt, ← hNα, sub_self]
      have hsub0 : (1 - t) - (1 - α) = 0 := (mul_eq_zero.mp hdiff).resolve_right hSQ
      have htα : α = t := by linarith
      have hvec : t • (R₀ - y) = 0 := by
        have heq : (1 - t) • S + t • R₀ = (1 - t) • S + t • y := by
          calc (1 - t) • S + t • R₀ = x := ht_eq
            _ = (1 - α) • S + α • y := hα_eq.symm
            _ = (1 - t) • S + t • y := by rw [htα]
        have heq2 : t • R₀ = t • y := add_left_cancel heq
        rw [smul_sub, heq2, sub_self]
      have hRy_ne : R₀ - y ≠ 0 := by
        intro hzero
        have hRy : R₀ = y := sub_eq_zero.mp hzero
        rw [← hRy] at hyPQ
        exact hNotMem hyPQ
      have ht0 : t = 0 := (smul_eq_zero.mp hvec).resolve_right hRy_ne
      rw [Set.mem_singleton_iff, ← ht_eq, ht0]
      simp
    · intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact ⟨left_mem_segment ℝ S R₀, subset_convexHull ℝ ({P, Q, S} : Set R3) (by simp)⟩

  have getElem_idx_eq :
      ∀ (V : List R3) {a b : ℕ} (hab : a = b) (ha : a < V.length) (hb : b < V.length),
        V[a]'ha = V[b]'hb := by
    intro V a b hab ha hb
    subst hab
    rfl

  have elem_symm : ∀ {A B : List (List R3)}, ElementaryLinkStep A B → ElementaryLinkStep B A := by
    intro A B h
    rcases h with ⟨hEmbA, hEmbB, hlenAB, c, hOtherAB, hCase⟩
    refine ⟨hEmbB, hEmbA, hlenAB.symm, ⟨c.val, hlenAB ▸ c.isLt⟩, ?_, ?_⟩
    · intro j hj
      have hjA : (⟨j.val, hlenAB.symm ▸ j.isLt⟩ : Fin A.length) ≠ c := by
        intro heq
        have hval : j.val = c.val := congrArg (fun x : Fin A.length => x.val) heq
        exact hj (Fin.ext hval)
      exact (hOtherAB ⟨j.val, hlenAB.symm ▸ j.isLt⟩ hjA).symm
    · dsimp only at hCase ⊢
      rcases hCase with h1 | h2 | h3 | h4
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr (Or.inr h3))
      · exact Or.inr (Or.inr (Or.inl h4))

  have iso_symm : ∀ {A B : List (List R3)}, PLLinkIsotopic A B → PLLinkIsotopic B A := by
    intro A B h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
        exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (elem_symm hbc)) ih

  have hop_side :
      ∀ (L_cur : List (List R3)) (i_cur : Fin L_cur.length) (V_cur : R3),
        InPertBall F r L_cur →
        L_cur[i_cur.val]'i_cur.isLt = R ++ [U, V_cur, W] →
        ∃ planes : List (R3 × ℝ),
          (∀ P ∈ planes, P.1 ≠ 0) ∧
          ∀ V_star : R3,
            ‖V_star - (F.getD i_cur.val []).getD (R.length + 1) 0‖ < r →
            (∀ P ∈ planes, inner ℝ P.1 V_star ≠ P.2) →
            PLLinkIsotopic L_cur (L_cur.set i_cur.val (R ++ [U, V_star, W])) := by
    intro L_cur i_cur V_cur hBL hLi
    let m : ℕ := R.length
    let n : ℕ := m + 3
    let P : R3 → List R3 := fun y => R ++ [U, y, W]
    let Z : R3 := (R ++ [U]).getD 0 0
    let k_prev : ℕ := if m = 0 then 2 else m - 1
    let Y : R3 := if m = 0 then W else R.getD (m - 1) 0
    let F₀ : R3 := (F.getD i_cur.val []).getD (m + 1) 0

    have hP_len : ∀ y : R3, (P y).length = n := by
      intro y; simp [P, n, m]

    have hP_ge3 : ∀ y : R3, 3 ≤ (P y).length := by
      intro y; rw [hP_len y]; dsimp only [n]; omega

    have hP_lt_m : ∀ (y : R3) (k : ℕ) (hk : k < m) (hkn : k < (P y).length),
        (P y)[k]'hkn = R[k]'hk := by
      intro y k hk hkn
      exact List.getElem_append_left hk

    have hP_m : ∀ (y : R3) (hmn : m < (P y).length), (P y)[m]'hmn = U := by
      intro y hmn
      dsimp only [P]
      rw [List.getElem_append_right (le_rfl : R.length ≤ m)]
      simp [m]

    have hP_m1 : ∀ (y : R3) (hm1 : m + 1 < (P y).length), (P y)[m + 1]'hm1 = y := by
      intro y hm1
      dsimp only [P]
      rw [List.getElem_append_right (by omega : R.length ≤ m + 1)]
      have hsub : m + 1 - R.length = 1 := by omega
      simp [hsub]

    have hP_m2 : ∀ (y : R3) (hm2 : m + 2 < (P y).length), (P y)[m + 2]'hm2 = W := by
      intro y hm2
      dsimp only [P]
      rw [List.getElem_append_right (by omega : R.length ≤ m + 2)]
      have hsub : m + 2 - R.length = 2 := by omega
      simp [hsub]

    have hP_0 : ∀ (y : R3) (h0 : 0 < (P y).length), (P y)[0]'h0 = Z := by
      intro y h0
      dsimp only [P, Z]
      cases R with
      | nil => rfl
      | cons r₀ rs => rfl

    have hk_prev_lt : k_prev < n := by
      dsimp only [k_prev, n]; split_ifs <;> omega

    have hP_kprev : ∀ (y : R3) (hkp : k_prev < (P y).length), (P y)[k_prev]'hkp = Y := by
      intro y hkp
      by_cases hm0 : m = 0
      · have hkp_eq : k_prev = m + 2 := by simp [k_prev, hm0]
        have hm2 : m + 2 < (P y).length := hkp_eq ▸ hkp
        rw [getElem_idx_eq (P y) hkp_eq hkp hm2, hP_m2 y hm2]
        simp [Y, hm0]
      · have hkp_eq : k_prev = m - 1 := by simp only [k_prev, hm0, ↓reduceIte]
        have hm1_lt : m - 1 < m := by omega
        have hm1_P : m - 1 < (P y).length := hkp_eq ▸ hkp
        rw [getElem_idx_eq (P y) hkp_eq hkp hm1_P, hP_lt_m y (m - 1) hm1_lt hm1_P]
        simp only [Y, hm0, ↓reduceIte]
        exact (List.getD_eq_getElem R 0 hm1_lt).symm

    have hEmb_L : IsEmbeddedPolygonalLink L_cur := hBall L_cur hBL
    have hSimp_cur : SegmentSimple (P V_cur) := by
      have hIsp : IsSimplePoly (P V_cur) := by
        dsimp only [P]
        rw [← hLi]
        exact hEmb_L.2.1 _ (List.getElem_mem i_cur.isLt)
      exact (hSeg (P V_cur) (hP_ge3 V_cur)).2.mp hIsp

    have hm_lt_P : ∀ y : R3, m < (P y).length := fun y => by rw [hP_len y]; dsimp only [n]; omega
    have hm1_lt_P : ∀ y : R3, m + 1 < (P y).length := fun y => by rw [hP_len y]; dsimp only [n]; omega
    have hm2_lt_P : ∀ y : R3, m + 2 < (P y).length := fun y => by rw [hP_len y]; dsimp only [n]; omega
    have h0_lt_P : ∀ y : R3, 0 < (P y).length := fun y => by rw [hP_len y]; dsimp only [n]; omega
    have hkp_lt_P : ∀ y : R3, k_prev < (P y).length := fun y => by rw [hP_len y]; exact hk_prev_lt

    have hmod_m1 : ∀ y : R3, (m + 1) % (P y).length = m + 1 :=
      fun y => Nat.mod_eq_of_lt (hm1_lt_P y)
    have hmod_m2 : ∀ y : R3, (m + 2) % (P y).length = m + 2 :=
      fun y => Nat.mod_eq_of_lt (hm2_lt_P y)
    have hmod_m11 : ∀ y : R3, (m + 1 + 1) % (P y).length = m + 2 :=
      fun y => Nat.mod_eq_of_lt (hm2_lt_P y)
    have hmod_m3 : ∀ y : R3, (m + 2 + 1) % (P y).length = 0 := by
      intro y
      rw [hP_len y]
      dsimp only [n]
      exact Nat.mod_self (m + 3)
    have hmod_kp1 : ∀ y : R3, (k_prev + 1) % (P y).length = m := by
      intro y
      rw [hP_len y]
      dsimp only [k_prev, n]
      split_ifs with hm0
      · rw [hm0]
      · have hsub : m - 1 + 1 = m := by omega
        rw [hsub]
        exact Nat.mod_eq_of_lt (by omega)
    have hmod_kp2 : ∀ y : R3, (k_prev + 2) % (P y).length = m + 1 := by
      intro y
      rw [hP_len y]
      dsimp only [k_prev, n]
      split_ifs with hm0
      · rw [hm0]
      · have hsub : m - 1 + 2 = m + 1 := by omega
        rw [hsub]
        exact Nat.mod_eq_of_lt (by omega)

    have hV_ne_W : V_cur ≠ W := by
      have hne := hSimp_cur.2.1 ⟨m + 1, hm1_lt_P V_cur⟩
      dsimp only at hne
      rw [hP_m1 V_cur, getElem_idx_eq (P V_cur) (hmod_m11 V_cur) _ (hm2_lt_P V_cur), hP_m2 V_cur] at hne
      exact hne

    have hU_ne_V : U ≠ V_cur := by
      have hne := hSimp_cur.2.1 ⟨m, hm_lt_P V_cur⟩
      dsimp only at hne
      rw [hP_m V_cur, getElem_idx_eq (P V_cur) (hmod_m1 V_cur) _ (hm1_lt_P V_cur), hP_m1 V_cur] at hne
      exact hne

    have hCorner_V : segment ℝ U V_cur ∩ segment ℝ V_cur W ⊆ {V_cur} := by
      have hsub := hSimp_cur.2.2.1 ⟨m, hm_lt_P V_cur⟩
      dsimp only at hsub
      rw [hP_m V_cur,
          getElem_idx_eq (P V_cur) (hmod_m1 V_cur) _ (hm1_lt_P V_cur), hP_m1 V_cur,
          getElem_idx_eq (P V_cur) (hmod_m2 V_cur) _ (hm2_lt_P V_cur), hP_m2 V_cur] at hsub
      exact hsub

    have hW_not_UV : W ∉ segment ℝ U V_cur := by
      intro hW_mem
      have hWV : W = V_cur := hCorner_V ⟨hW_mem, right_mem_segment ℝ V_cur W⟩
      exact hV_ne_W hWV.symm

    have hCorner_W : segment ℝ Z W ∩ segment ℝ W V_cur ⊆ {W} := by
      have hsub := hSimp_cur.2.2.1 ⟨m + 1, hm1_lt_P V_cur⟩
      dsimp only at hsub
      have hm12 : m + 1 + 2 = m + 2 + 1 := by omega
      have hmod2 : (m + 1 + 2) % (P V_cur).length = 0 := by rw [hm12]; exact hmod_m3 V_cur
      rw [hP_m1 V_cur,
          getElem_idx_eq (P V_cur) (hmod_m11 V_cur) _ (hm2_lt_P V_cur), hP_m2 V_cur,
          getElem_idx_eq (P V_cur) hmod2 _ (h0_lt_P V_cur), hP_0 V_cur] at hsub
      intro x hx
      rw [segment_symm ℝ Z W, segment_symm ℝ W V_cur] at hx
      exact hsub ⟨hx.2, hx.1⟩

    have hCorner_U : segment ℝ Y U ∩ segment ℝ U V_cur ⊆ {U} := by
      have hsub := hSimp_cur.2.2.1 ⟨k_prev, hkp_lt_P V_cur⟩
      dsimp only at hsub
      rw [hP_kprev V_cur,
          getElem_idx_eq (P V_cur) (hmod_kp1 V_cur) _ (hm_lt_P V_cur), hP_m V_cur,
          getElem_idx_eq (P V_cur) (hmod_kp2 V_cur) _ (hm1_lt_P V_cur), hP_m1 V_cur] at hsub
      exact hsub

    have hWV_ne0 : W - V_cur ≠ 0 := sub_ne_zero.mpr hV_ne_W.symm
    have hVW_ne0 : V_cur - W ≠ 0 := sub_ne_zero.mpr hV_ne_W
    have hVU_ne0 : V_cur - U ≠ 0 := sub_ne_zero.mpr hU_ne_V.symm

    obtain ⟨N_UW, hNUW_ne, hNUW_U, hNUW_W⟩ := ortho_normal (U - V_cur) (W - V_cur) hWV_ne0
    obtain ⟨N_ZW, hNZW_ne, hNZW_Z, hNZW_V⟩ := ortho_normal (Z - W) (V_cur - W) hVW_ne0
    obtain ⟨N_YU, hNYU_ne, hNYU_Y, hNYU_V⟩ := ortho_normal (Y - U) (V_cur - U) hVU_ne0

    let planes : List (R3 × ℝ) :=
      [(N_UW, inner ℝ N_UW V_cur), (N_ZW, inner ℝ N_ZW W), (N_YU, inner ℝ N_YU U)]
    have hPlanes_ne : ∀ Pl ∈ planes, Pl.1 ≠ 0 := by
      intro Pl hPl
      simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hPl
      rcases hPl with rfl | rfl | rfl
      · exact hNUW_ne
      · exact hNZW_ne
      · exact hNYU_ne

    refine ⟨planes, hPlanes_ne, ?_⟩
    intro V_star hVstar_ball hAvoid

    have hNUW_star : inner ℝ N_UW (V_star - V_cur) ≠ 0 := by
      have hne := hAvoid (N_UW, inner ℝ N_UW V_cur) (by simp [planes])
      intro h0
      rw [inner_sub_right, sub_eq_zero] at h0
      exact hne h0

    have hNZW_star : inner ℝ N_ZW (V_star - W) ≠ 0 := by
      have hne := hAvoid (N_ZW, inner ℝ N_ZW W) (by simp [planes])
      intro h0
      rw [inner_sub_right, sub_eq_zero] at h0
      exact hne h0

    have hNYU_star : inner ℝ N_YU (V_star - U) ≠ 0 := by
      have hne := hAvoid (N_YU, inner ℝ N_YU U) (by simp [planes])
      intro h0
      rw [inner_sub_right, sub_eq_zero] at h0
      exact hne h0

    rcases hBL with ⟨hBL_len, hBL_clen, hBL_dist⟩
    have hi_F : i_cur.val < F.length := hBL_len ▸ i_cur.isLt
    have hFi_len : (F.getD i_cur.val []).length = n := by
      rw [← hBL_clen i_cur.val hi_F, List.getD_eq_getElem L_cur [] i_cur.isLt, hLi]
      exact hP_len V_cur

    have hVcur_ball : ‖V_cur - F₀‖ < r := by
      have h := hBL_dist i_cur.val hi_F (m + 1) (by rw [hFi_len]; dsimp only [n]; omega)
      rw [List.getD_eq_getElem L_cur [] i_cur.isLt, hLi,
          List.getD_eq_getElem (P V_cur) 0 (hm1_lt_P V_cur), hP_m1 V_cur] at h
      exact h

    have pertBall_set : ∀ z : R3, ‖z - F₀‖ < r →
        InPertBall F r (L_cur.set i_cur.val (P z)) := by
      intro z hz
      refine ⟨(List.length_set ..).trans hBL_len, ?_, ?_⟩
      · intro c hcF
        have hcL : c < L_cur.length := hBL_len.symm ▸ hcF
        have hcS : c < (L_cur.set i_cur.val (P z)).length := by rw [List.length_set]; exact hcL
        rw [List.getD_eq_getElem _ [] hcS]
        by_cases hci : i_cur.val = c
        · subst hci
          rw [List.getElem_set_self, hP_len z, hFi_len]
        · rw [List.getElem_set_ne hci, ← List.getD_eq_getElem L_cur [] hcL]
          exact hBL_clen c hcF
      · intro c hcF k hkF
        have hcL : c < L_cur.length := hBL_len.symm ▸ hcF
        have hcS : c < (L_cur.set i_cur.val (P z)).length := by rw [List.length_set]; exact hcL
        rw [List.getD_eq_getElem _ [] hcS]
        by_cases hci : i_cur.val = c
        · subst hci
          rw [List.getElem_set_self]
          have hk_n : k < n := hFi_len ▸ hkF
          have hk_Pz : k < (P z).length := (hP_len z).symm ▸ hk_n
          have hk_Pv : k < (P V_cur).length := (hP_len V_cur).symm ▸ hk_n
          rw [List.getD_eq_getElem (P z) 0 hk_Pz]
          by_cases hkm1 : k = m + 1
          · subst hkm1
            rw [hP_m1 z hk_Pz]
            exact hz
          · have hsame : (P z)[k]'hk_Pz = (P V_cur)[k]'hk_Pv := by
              have hcases : k < m ∨ k = m ∨ k = m + 2 := by dsimp only [n] at hk_n; omega
              rcases hcases with hlt | rfl | rfl
              · rw [hP_lt_m z k hlt hk_Pz, hP_lt_m V_cur k hlt hk_Pv]
              · rw [hP_m z hk_Pz, hP_m V_cur hk_Pv]
              · rw [hP_m2 z hk_Pz, hP_m2 V_cur hk_Pv]
            rw [hsame, ← List.getD_eq_getElem (P V_cur) 0 hk_Pv]
            dsimp only [P]
            rw [← hLi, ← List.getD_eq_getElem L_cur [] i_cur.isLt]
            exact hBL_dist i_cur.val hcF k hkF
        · rw [List.getElem_set_ne hci, ← List.getD_eq_getElem L_cur [] hcL]
          exact hBL_dist c hcF k hkF

    have seg_ball : ∀ y ∈ segment ℝ V_cur V_star, ‖y - F₀‖ < r := by
      intro y hy
      have h1 : V_cur ∈ Metric.ball F₀ r := by rwa [Metric.mem_ball, dist_eq_norm]
      have h2 : V_star ∈ Metric.ball F₀ r := by rwa [Metric.mem_ball, dist_eq_norm]
      have hy_mem : y ∈ Metric.ball F₀ r := (convex_ball F₀ r).segment_subset h1 h2 hy
      rwa [Metric.mem_ball, dist_eq_norm] at hy_mem

    have edge_mem_img : ∀ (y : R3) (k : Fin (P y).length),
        segment ℝ ((P y)[k.val]'k.isLt)
          ((P y)[(k.val + 1) % (P y).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ⊆
          plPolyImage (P y) := by
      intro y k
      rw [(hSeg (P y) (hP_ge3 y)).1]
      unfold plEdgeUnion
      intro x hx
      exact Set.mem_iUnion.mpr ⟨k, hx⟩

    have hSegVW_sub : segment ℝ V_cur W ⊆ plPolyImage (P V_cur) := by
      have h := edge_mem_img V_cur ⟨m + 1, hm1_lt_P V_cur⟩
      dsimp only at h
      rw [hP_m1 V_cur, getElem_idx_eq (P V_cur) (hmod_m11 V_cur) _ (hm2_lt_P V_cur), hP_m2 V_cur] at h
      exact h

    have hSegUVstar_sub : segment ℝ U V_star ⊆ plPolyImage (P V_star) := by
      have h := edge_mem_img V_star ⟨m, hm_lt_P V_star⟩
      dsimp only at h
      rw [hP_m V_star, getElem_idx_eq (P V_star) (hmod_m1 V_star) _ (hm1_lt_P V_star), hP_m1 V_star] at h
      exact h

    have hTri1_self :
        plPolyImage (L_cur[i_cur.val]'i_cur.isLt) ∩
          convexHull ℝ ({V_cur, V_star, W} : Set R3) = segment ℝ V_cur W := by
      rw [hLi]
      change plPolyImage (P V_cur) ∩ convexHull ℝ ({V_cur, V_star, W} : Set R3) = segment ℝ V_cur W
      apply Set.Subset.antisymm
      · rintro x ⟨hxImg, hxHull⟩
        rw [(hSeg (P V_cur) (hP_ge3 V_cur)).1] at hxImg
        unfold plEdgeUnion at hxImg
        rw [Set.mem_iUnion] at hxImg
        rcases hxImg with ⟨k, hkSeg⟩
        have hk_n : k.val < n := (hP_len V_cur) ▸ k.isLt
        by_cases hkm1 : k.val = m + 1
        · have hmod : (k.val + 1) % (P V_cur).length = m + 2 := by
            rw [hkm1]; exact hmod_m11 V_cur
          rw [getElem_idx_eq (P V_cur) hkm1 k.isLt (hm1_lt_P V_cur), hP_m1 V_cur,
              getElem_idx_eq (P V_cur) hmod _ (hm2_lt_P V_cur), hP_m2 V_cur] at hkSeg
          exact hkSeg
        · by_cases hkm : k.val = m
          · have hmod : (k.val + 1) % (P V_cur).length = m + 1 := by
              rw [hkm]; exact hmod_m1 V_cur
            rw [getElem_idx_eq (P V_cur) hkm k.isLt (hm_lt_P V_cur), hP_m V_cur,
                getElem_idx_eq (P V_cur) hmod _ (hm1_lt_P V_cur), hP_m1 V_cur] at hkSeg
            have hSet : ({V_cur, V_star, W} : Set R3) = {V_cur, W, V_star} := by
              ext z; simp; tauto
            rw [hSet] at hxHull
            have hxEq : x = V_cur :=
              (helperA U V_cur W V_star N_UW hCorner_V hNUW_U hNUW_W hNUW_star).subset
                ⟨hkSeg, hxHull⟩
            rw [hxEq]
            exact left_mem_segment ℝ V_cur W
          · by_cases hkm2 : k.val = m + 2
            · have hmod : (k.val + 1) % (P V_cur).length = 0 := by
                rw [hkm2]; exact hmod_m3 V_cur
              rw [getElem_idx_eq (P V_cur) hkm2 k.isLt (hm2_lt_P V_cur), hP_m2 V_cur,
                  getElem_idx_eq (P V_cur) hmod _ (h0_lt_P V_cur), hP_0 V_cur,
                  segment_symm ℝ W Z] at hkSeg
              have hSet : ({V_cur, V_star, W} : Set R3) = {W, V_cur, V_star} := by
                ext z; simp; tauto
              rw [hSet] at hxHull
              have hxEq : x = W :=
                (helperA Z W V_cur V_star N_ZW hCorner_W hNZW_Z hNZW_V hNZW_star).subset
                  ⟨hkSeg, hxHull⟩
              rw [hxEq]
              exact right_mem_segment ℝ V_cur W
            · have hk_lt_m : k.val < m := by dsimp only [n] at hk_n; omega
              have hSet : ({V_cur, V_star, W} : Set R3) = {W, V_cur, V_star} := by
                ext z; simp; tauto
              rw [hSet] at hxHull
              obtain ⟨y, hySeg, hxWy⟩ := tri_foliate W V_cur V_star x hxHull
              have hEmb_y : IsEmbeddedPolygonalLink (L_cur.set i_cur.val (P y)) :=
                hBall _ (pertBall_set y (seg_ball y hySeg))
              have hSimp_y : SegmentSimple (P y) := by
                have hMem_y : P y ∈ L_cur.set i_cur.val (P y) := by
                  have hi_S : i_cur.val < (L_cur.set i_cur.val (P y)).length := by
                    rw [List.length_set]; exact i_cur.isLt
                  have hget : (L_cur.set i_cur.val (P y))[i_cur.val]'hi_S = P y :=
                    List.getElem_set_self hi_S
                  have hmem := List.getElem_mem hi_S
                  rwa [hget] at hmem
                exact (hSeg (P y) (hP_ge3 y)).2.mp (hEmb_y.2.1 (P y) hMem_y)
              have hk_lt_n : k.val < n := by dsimp only [n]; omega
              have hk1_lt_n : k.val + 1 < n := by dsimp only [n]; omega
              have hk1_y : k.val + 1 < (P y).length :=
                Nat.lt_of_lt_of_eq hk1_lt_n (hP_len y).symm
              have hk1_v : k.val + 1 < (P V_cur).length :=
                Nat.lt_of_lt_of_eq hk1_lt_n (hP_len V_cur).symm
              let ky : Fin (P y).length := ⟨k.val, Nat.lt_of_lt_of_eq hk_lt_n (hP_len y).symm⟩
              let m1y : Fin (P y).length := ⟨m + 1, hm1_lt_P y⟩
              have hmod_ky : (ky.val + 1) % (P y).length = k.val + 1 :=
                Nat.mod_eq_of_lt hk1_y
              have hmod_kv : (k.val + 1) % (P V_cur).length = k.val + 1 :=
                Nat.mod_eq_of_lt hk1_v
              have hDisj := hSimp_y.2.2.2 ky m1y
                (by dsimp [ky, m1y]; omega)
                (by rw [hmod_ky]; dsimp [m1y]; omega)
                (by dsimp [ky, m1y]; rw [hmod_m11 y]; omega)
              have hk_same :
                  segment ℝ ((P y)[ky.val]'ky.isLt)
                    ((P y)[(ky.val + 1) % (P y).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ky.isLt))) =
                  segment ℝ ((P V_cur)[k.val]'k.isLt)
                    ((P V_cur)[(k.val + 1) % (P V_cur).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
                have h1 : (P y)[ky.val]'ky.isLt = (P V_cur)[k.val]'k.isLt := by
                  rw [hP_lt_m y k.val hk_lt_m ky.isLt, hP_lt_m V_cur k.val hk_lt_m k.isLt]
                have h2 :
                    (P y)[(ky.val + 1) % (P y).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ky.isLt)) =
                    (P V_cur)[(k.val + 1) % (P V_cur).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) := by
                  rw [getElem_idx_eq (P y) hmod_ky _ hk1_y,
                      getElem_idx_eq (P V_cur) hmod_kv _ hk1_v]
                  by_cases hk1_eq : k.val + 1 = m
                  · rw [getElem_idx_eq (P y) hk1_eq hk1_y (hm_lt_P y), hP_m y,
                        getElem_idx_eq (P V_cur) hk1_eq hk1_v (hm_lt_P V_cur), hP_m V_cur]
                  · have hk1_lt : k.val + 1 < m := by omega
                    rw [hP_lt_m y (k.val + 1) hk1_lt hk1_y,
                        hP_lt_m V_cur (k.val + 1) hk1_lt hk1_v]
                rw [h1, h2]
              have hm1_seg :
                  segment ℝ ((P y)[m1y.val]'m1y.isLt)
                    ((P y)[(m1y.val + 1) % (P y).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m1y.isLt))) =
                  segment ℝ W y := by
                rw [hP_m1 y m1y.isLt,
                    getElem_idx_eq (P y) (hmod_m11 y) _ (hm2_lt_P y), hP_m2 y,
                    segment_symm ℝ y W]
              rw [hk_same, hm1_seg] at hDisj
              exact False.elim (Set.disjoint_left.mp hDisj hkSeg hxWy)
      · intro x hx
        refine ⟨hSegVW_sub hx, ?_⟩
        exact (convex_convexHull ℝ ({V_cur, V_star, W} : Set R3)).segment_subset
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hx

    have hTri1_other :
        ∀ j : Fin L_cur.length, j ≠ i_cur →
          Disjoint (plPolyImage (L_cur[j.val]'j.isLt))
            (convexHull ℝ ({V_cur, V_star, W} : Set R3)) := by
      intro j hj
      rw [Set.disjoint_left]
      intro x hxJ hxHull
      have hSet : ({V_cur, V_star, W} : Set R3) = {W, V_cur, V_star} := by ext z; simp; tauto
      rw [hSet] at hxHull
      obtain ⟨y, hySeg, hxWy⟩ := tri_foliate W V_cur V_star x hxHull
      let L_y := L_cur.set i_cur.val (P y)
      have hEmb_y : IsEmbeddedPolygonalLink L_y := hBall L_y (pertBall_set y (seg_ball y hySeg))
      have hij_val : i_cur.val ≠ j.val := fun heq => hj (Fin.ext heq.symm)
      let j_y : Fin L_y.length := ⟨j.val, by dsimp [L_y]; rw [List.length_set]; exact j.isLt⟩
      let i_y : Fin L_y.length := ⟨i_cur.val, by dsimp [L_y]; rw [List.length_set]; exact i_cur.isLt⟩
      have hne_y : j_y ≠ i_y := fun heq => hij_val (congrArg Fin.val heq).symm
      have hDisj := hEmb_y.2.2 j_y i_y hne_y
      have hj_eq : L_y[j_y.val]'j_y.isLt = L_cur[j.val]'j.isLt :=
        List.getElem_set_ne hij_val j_y.isLt
      have hi_eq : L_y[i_y.val]'i_y.isLt = P y :=
        List.getElem_set_self i_y.isLt
      rw [hj_eq, hi_eq] at hDisj
      have hxPy : x ∈ plPolyImage (P y) := by
        have hsub := edge_mem_img y ⟨m + 1, hm1_lt_P y⟩
        dsimp only at hsub
        rw [hP_m1 y, getElem_idx_eq (P y) (hmod_m11 y) _ (hm2_lt_P y), hP_m2 y,
            segment_symm ℝ y W] at hsub
        exact hsub hxWy
      exact Set.disjoint_left.mp hDisj hxJ hxPy

    have hTri2_self :
        plPolyImage (P V_star) ∩ convexHull ℝ ({U, V_cur, V_star} : Set R3) =
          segment ℝ U V_star := by
      apply Set.Subset.antisymm
      · rintro x ⟨hxImg, hxHull⟩
        rw [(hSeg (P V_star) (hP_ge3 V_star)).1] at hxImg
        unfold plEdgeUnion at hxImg
        rw [Set.mem_iUnion] at hxImg
        rcases hxImg with ⟨k, hkSeg⟩
        have hk_n : k.val < n := (hP_len V_star) ▸ k.isLt
        by_cases hkm : k.val = m
        · have hmod : (k.val + 1) % (P V_star).length = m + 1 := by
            rw [hkm]; exact hmod_m1 V_star
          rw [getElem_idx_eq (P V_star) hkm k.isLt (hm_lt_P V_star), hP_m V_star,
              getElem_idx_eq (P V_star) hmod _ (hm1_lt_P V_star), hP_m1 V_star] at hkSeg
          exact hkSeg
        · by_cases hkm1 : k.val = m + 1
          · have hmod : (k.val + 1) % (P V_star).length = m + 2 := by
              rw [hkm1]; exact hmod_m11 V_star
            rw [getElem_idx_eq (P V_star) hkm1 k.isLt (hm1_lt_P V_star), hP_m1 V_star,
                getElem_idx_eq (P V_star) hmod _ (hm2_lt_P V_star), hP_m2 V_star] at hkSeg
            have hxEq : x = V_star :=
              (helperB U V_cur W V_star N_UW hW_not_UV hNUW_U hNUW_W hNUW_star).subset
                ⟨hkSeg, hxHull⟩
            rw [hxEq]
            exact right_mem_segment ℝ U V_star
          · by_cases hkkp : k.val = k_prev
            · have hmod : (k.val + 1) % (P V_star).length = m := by
                rw [hkkp]; exact hmod_kp1 V_star
              rw [getElem_idx_eq (P V_star) hkkp k.isLt (hkp_lt_P V_star), hP_kprev V_star,
                  getElem_idx_eq (P V_star) hmod _ (hm_lt_P V_star), hP_m V_star] at hkSeg
              have hxEq : x = U :=
                (helperA Y U V_cur V_star N_YU hCorner_U hNYU_Y hNYU_V hNYU_star).subset
                  ⟨hkSeg, hxHull⟩
              rw [hxEq]
              exact left_mem_segment ℝ U V_star
            · have hm_pos : 1 ≤ m := by
                by_contra hm_le0
                have hm0 : m = 0 := by omega
                have hk_kp : k_prev = 2 := by simp [k_prev, hm0]
                dsimp only [n] at hk_n
                omega
              have hk_prev_eq : k_prev = m - 1 := by simp [k_prev, Nat.ne_of_gt hm_pos]
              have hk_cases : k.val < m - 1 ∨ k.val = m + 2 := by
                dsimp only [n] at hk_n; omega
              obtain ⟨y, hySeg, hxUy⟩ := tri_foliate U V_cur V_star x hxHull
              have hEmb_y : IsEmbeddedPolygonalLink (L_cur.set i_cur.val (P y)) :=
                hBall _ (pertBall_set y (seg_ball y hySeg))
              have hSimp_y : SegmentSimple (P y) := by
                have hMem_y : P y ∈ L_cur.set i_cur.val (P y) := by
                  have hi_S : i_cur.val < (L_cur.set i_cur.val (P y)).length := by
                    rw [List.length_set]; exact i_cur.isLt
                  have hget : (L_cur.set i_cur.val (P y))[i_cur.val]'hi_S = P y :=
                    List.getElem_set_self hi_S
                  have hmem := List.getElem_mem hi_S
                  rwa [hget] at hmem
                exact (hSeg (P y) (hP_ge3 y)).2.mp (hEmb_y.2.1 (P y) hMem_y)
              let ky : Fin (P y).length := ⟨k.val, Nat.lt_of_lt_of_eq hk_n (hP_len y).symm⟩
              let my : Fin (P y).length := ⟨m, hm_lt_P y⟩
              have hDisj := hSimp_y.2.2.2 ky my
                (by dsimp [ky, my]; exact hkm)
                (by
                  dsimp [ky, my]
                  rcases hk_cases with hlt | heq
                  · have hk1_lt_n : k.val + 1 < n := by dsimp only [n]; omega
                    have hmod : (k.val + 1) % (P y).length = k.val + 1 :=
                      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq hk1_lt_n (hP_len y).symm)
                    rw [hmod]; omega
                  · rw [heq, hmod_m3 y]; omega)
                (by dsimp [ky, my]; rw [hmod_m1 y]; omega)
              have hk_same :
                  segment ℝ ((P y)[ky.val]'ky.isLt)
                    ((P y)[(ky.val + 1) % (P y).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ky.isLt))) =
                  segment ℝ ((P V_star)[k.val]'k.isLt)
                    ((P V_star)[(k.val + 1) % (P V_star).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
                rcases hk_cases with hlt | heq
                · have hlt_m : k.val < m := by omega
                  have hlt1_m : k.val + 1 < m := by omega
                  have h1 : (P y)[ky.val]'ky.isLt = (P V_star)[k.val]'k.isLt := by
                    rw [hP_lt_m y k.val hlt_m ky.isLt, hP_lt_m V_star k.val hlt_m k.isLt]
                  have h2 :
                      (P y)[(ky.val + 1) % (P y).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ky.isLt)) =
                      (P V_star)[(k.val + 1) % (P V_star).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) := by
                    have hk1_lt_n : k.val + 1 < n := by dsimp only [n]; omega
                    have hk1_y : k.val + 1 < (P y).length :=
                      Nat.lt_of_lt_of_eq hk1_lt_n (hP_len y).symm
                    have hk1_s : k.val + 1 < (P V_star).length :=
                      Nat.lt_of_lt_of_eq hk1_lt_n (hP_len V_star).symm
                    have hmod_y : (ky.val + 1) % (P y).length = k.val + 1 := Nat.mod_eq_of_lt hk1_y
                    have hmod_s : (k.val + 1) % (P V_star).length = k.val + 1 := Nat.mod_eq_of_lt hk1_s
                    rw [getElem_idx_eq (P y) hmod_y _ hk1_y,
                        hP_lt_m y (k.val + 1) hlt1_m hk1_y,
                        getElem_idx_eq (P V_star) hmod_s _ hk1_s,
                        hP_lt_m V_star (k.val + 1) hlt1_m hk1_s]
                  rw [h1, h2]
                · have h1 : (P y)[ky.val]'ky.isLt = (P V_star)[k.val]'k.isLt := by
                    rw [getElem_idx_eq (P y) heq ky.isLt (hm2_lt_P y), hP_m2 y,
                        getElem_idx_eq (P V_star) heq k.isLt (hm2_lt_P V_star), hP_m2 V_star]
                  have h2 :
                      (P y)[(ky.val + 1) % (P y).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ky.isLt)) =
                      (P V_star)[(k.val + 1) % (P V_star).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) := by
                    have hmod_y : (ky.val + 1) % (P y).length = 0 := by
                      dsimp [ky]; rw [heq]; exact hmod_m3 y
                    have hmod_s : (k.val + 1) % (P V_star).length = 0 := by
                      rw [heq]; exact hmod_m3 V_star
                    rw [getElem_idx_eq (P y) hmod_y _ (h0_lt_P y), hP_0 y,
                        getElem_idx_eq (P V_star) hmod_s _ (h0_lt_P V_star), hP_0 V_star]
                  rw [h1, h2]
              have hm_seg :
                  segment ℝ ((P y)[my.val]'my.isLt)
                    ((P y)[(my.val + 1) % (P y).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt my.isLt))) =
                  segment ℝ U y := by
                rw [hP_m y my.isLt, getElem_idx_eq (P y) (hmod_m1 y) _ (hm1_lt_P y), hP_m1 y]
              rw [hk_same, hm_seg] at hDisj
              exact False.elim (Set.disjoint_left.mp hDisj hkSeg hxUy)
      · intro x hx
        refine ⟨hSegUVstar_sub hx, ?_⟩
        exact (convex_convexHull ℝ ({U, V_cur, V_star} : Set R3)).segment_subset
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hx

    have hTri2_other :
        ∀ j : Fin L_cur.length, j ≠ i_cur →
          Disjoint (plPolyImage (L_cur[j.val]'j.isLt))
            (convexHull ℝ ({U, V_cur, V_star} : Set R3)) := by
      intro j hj
      rw [Set.disjoint_left]
      intro x hxJ hxHull
      obtain ⟨y, hySeg, hxUy⟩ := tri_foliate U V_cur V_star x hxHull
      let L_y := L_cur.set i_cur.val (P y)
      have hEmb_y : IsEmbeddedPolygonalLink L_y := hBall L_y (pertBall_set y (seg_ball y hySeg))
      have hij_val : i_cur.val ≠ j.val := fun heq => hj (Fin.ext heq.symm)
      let j_y : Fin L_y.length := ⟨j.val, by dsimp [L_y]; rw [List.length_set]; exact j.isLt⟩
      let i_y : Fin L_y.length := ⟨i_cur.val, by dsimp [L_y]; rw [List.length_set]; exact i_cur.isLt⟩
      have hne_y : j_y ≠ i_y := fun heq => hij_val (congrArg Fin.val heq).symm
      have hDisj := hEmb_y.2.2 j_y i_y hne_y
      have hj_eq : L_y[j_y.val]'j_y.isLt = L_cur[j.val]'j.isLt :=
        List.getElem_set_ne hij_val j_y.isLt
      have hi_eq : L_y[i_y.val]'i_y.isLt = P y :=
        List.getElem_set_self i_y.isLt
      rw [hj_eq, hi_eq] at hDisj
      have hxPy : x ∈ plPolyImage (P y) := by
        have hsub := edge_mem_img y ⟨m, hm_lt_P y⟩
        dsimp only at hsub
        rw [hP_m y, getElem_idx_eq (P y) (hmod_m1 y) _ (hm1_lt_P y), hP_m1 y] at hsub
        exact hsub hxUy
      exact Set.disjoint_left.mp hDisj hxJ hxPy

    let M₁ : List (List R3) := L_cur.set i_cur.val (R ++ [U, V_cur, V_star, W])
    let M₂ : List (List R3) := L_cur.set i_cur.val (P V_star)

    have hEmb_M₁ : IsEmbeddedPolygonalLink M₁ := by
      have hApp1 : L_cur[i_cur.val]'i_cur.isLt = (R ++ [U]) ++ [V_cur, W] := by
        rw [hLi]; simp [List.append_assoc]
      have hApp2 : (R ++ [U]) ++ [V_cur, V_star, W] = R ++ [U, V_cur, V_star, W] := by
        simp [List.append_assoc]
      have h := hTailEmb L_cur i_cur (R ++ [U]) V_cur V_star W N_UW
        hEmb_L (by simp) hApp1 hNUW_W hNUW_star hTri1_self hTri1_other
      rwa [hApp2] at h

    have hEmb_M₂ : IsEmbeddedPolygonalLink M₂ :=
      hBall M₂ (pertBall_set V_star hVstar_ball)

    have hStep1 : ElementaryLinkStep L_cur M₁ := by
      have hlen1 : L_cur.length = M₁.length := (List.length_set ..).symm
      refine ⟨hEmb_L, hEmb_M₁, hlen1, i_cur, ?_, ?_⟩
      · intro j hj
        have hij_val : i_cur.val ≠ j.val := fun heq => hj (Fin.ext heq.symm)
        exact (List.getElem_set_ne hij_val (hlen1 ▸ j.isLt)).symm
      · right; right; left
        have hM₁_i : M₁[i_cur.val]'(hlen1 ▸ i_cur.isLt) = R ++ [U, V_cur, V_star, W] :=
          List.getElem_set_self (hlen1 ▸ i_cur.isLt)
        refine ⟨R ++ [U], V_cur, V_star, W, [], ?_, ?_, hTri1_self, hTri1_other⟩
        · rw [hLi]; simp [List.append_assoc]
        · rw [hM₁_i]; simp [List.append_assoc]

    have hStep2 : ElementaryLinkStep M₁ M₂ := by
      have hM₁_len : M₁.length = L_cur.length := List.length_set ..
      have hM₂_len : M₂.length = L_cur.length := List.length_set ..
      have hlen2 : M₁.length = M₂.length := hM₁_len.trans hM₂_len.symm
      let i₁ : Fin M₁.length := ⟨i_cur.val, hM₁_len.symm ▸ i_cur.isLt⟩
      refine ⟨hEmb_M₁, hEmb_M₂, hlen2, i₁, ?_, ?_⟩
      · intro j hj
        have hij_val : i_cur.val ≠ j.val := fun heq => hj (Fin.ext heq.symm)
        have hj_L : j.val < L_cur.length := Nat.lt_of_lt_of_eq j.isLt hM₁_len
        have h1 : M₁[j.val]'j.isLt = L_cur[j.val]'hj_L :=
          List.getElem_set_ne hij_val j.isLt
        have h2 : M₂[j.val]'(hlen2 ▸ j.isLt) = L_cur[j.val]'hj_L :=
          List.getElem_set_ne hij_val (hlen2 ▸ j.isLt)
        exact h1.trans h2.symm
      · right; right; right
        have hM₁_i : M₁[i₁.val]'i₁.isLt = R ++ [U, V_cur, V_star, W] :=
          List.getElem_set_self i₁.isLt
        have hM₂_i : M₂[i₁.val]'(hlen2 ▸ i₁.isLt) = P V_star :=
          List.getElem_set_self (hlen2 ▸ i₁.isLt)
        refine ⟨R, U, V_cur, V_star, [W], ?_, ?_, ?_, ?_⟩
        · rw [hM₂_i]; dsimp only [P]; simp [List.append_assoc]
        · rw [hM₁_i]; simp [List.append_assoc]
        · rw [hM₂_i]; exact hTri2_self
        · intro j hj
          have hij_val : i_cur.val ≠ j.val := fun heq => hj (Fin.ext heq.symm)
          have hj_L : j.val < L_cur.length := Nat.lt_of_lt_of_eq j.isLt hM₂_len
          have hM₂_j : M₂[j.val]'j.isLt = L_cur[j.val]'hj_L :=
            List.getElem_set_ne hij_val j.isLt
          rw [hM₂_j]
          exact hTri2_other ⟨j.val, hj_L⟩ (fun heq => hij_val (congrArg Fin.val heq).symm)

    exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single hStep1)
      (Relation.ReflTransGen.single hStep2)

  obtain ⟨planes_G, hPG_ne, hHopG⟩ := hop_side G i V₁ hBG hGi
  let i_H : Fin H.length := ⟨i.val, hlen ▸ i.isLt⟩
  obtain ⟨planes_H, hPH_ne, hHopH⟩ := hop_side H i_H V₂ hBH hHi

  have hAllPlanes : ∀ Pl ∈ planes_G ++ planes_H, Pl.1 ≠ 0 := by
    intro Pl hPl
    rw [List.mem_append] at hPl
    rcases hPl with hG | hH
    · exact hPG_ne Pl hG
    · exact hPH_ne Pl hH

  obtain ⟨V_star, hVstar_ball, hVstar_avoid⟩ :=
    exists_r3_ball_pt_avoiding_planes
      ((F.getD i.val []).getD (R.length + 1) 0) r hr (planes_G ++ planes_H) hAllPlanes

  have hIsoG : PLLinkIsotopic G (G.set i.val (R ++ [U, V_star, W])) :=
    hHopG V_star hVstar_ball (fun Pl hPl => hVstar_avoid Pl (List.mem_append_left _ hPl))

  have hIsoH : PLLinkIsotopic H (H.set i.val (R ++ [U, V_star, W])) :=
    hHopH V_star hVstar_ball (fun Pl hPl => hVstar_avoid Pl (List.mem_append_right _ hPl))

  have hMidEq : G.set i.val (R ++ [U, V_star, W]) = H.set i.val (R ++ [U, V_star, W]) := by
    apply List.ext_getElem
    · rw [List.length_set, List.length_set]
      exact hlen
    · intro k hkG hkH
      by_cases hki : i.val = k
      · subst hki
        rw [List.getElem_set_self, List.getElem_set_self]
      · rw [List.getElem_set_ne hki, List.getElem_set_ne hki]
        have hk_G : k < G.length := by rwa [List.length_set] at hkG
        exact hOther ⟨k, hk_G⟩ (fun heq => hki (congrArg Fin.val heq).symm)

  rw [hMidEq] at hIsoG
  exact Relation.ReflTransGen.trans hIsoG (iso_symm hIsoH)


theorem relative_keep_regularization_in_ball : ∀ (polys : List (List R3)) (r : ℝ) (keep : ℕ → ℕ → Bool),
      0 < r →
      (∀ L : List (List R3), InPertBall polys r L → IsEmbeddedPolygonalLink L) →
      RelRegularMask polys keep →
      ∃ polys_reg : List (List R3),
        InPertBall polys r polys_reg ∧
        (∀ c < polys.length, ∀ k < (polys.getD c []).length,
          keep c k = true → (polys_reg.getD c []).getD k 0 = (polys.getD c []).getD k 0) ∧
        IsRegularPolygonalLink polys_reg :=
by
  have getD_eq_get : ∀ {α : Type} (xs : List α) (i : ℕ) (d : α) (hi : i < xs.length),
      xs.getD i d = xs[i]'hi := by
    intro α xs i d hi
    simp [List.getD, List.getElem?_eq_getElem hi]

  have succ_mod_ne_self : ∀ {n : ℕ}, 2 ≤ n → ∀ k < n, (k + 1) % n ≠ k := by
    intro n hn k hk
    by_cases hlt : k + 1 < n
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have heq : k + 1 = n := by omega
      rw [heq, Nat.mod_self]; omega

  have projXY_affine : ∀ (a b : ℝ) (u v : R3),
      projXY (a • u + b • v) = a • projXY u + b • projXY v := by
    intro a b u v
    ext <;> simp [projXY]

  have plCurve_seg : ∀ (V : List R3) (k : ℕ),
      1 ≤ V.length → k < V.length →
      ∀ s ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1),
        plCurve V s =
          (1 - (s - (k : ℝ))) • (V.getD k 0) +
            (s - (k : ℝ)) • (V.getD ((k + 1) % V.length) 0) := by
    intro V k hV1 hk s hs
    have hV_ne : V.length ≠ 0 := by omega
    have hV_pos : (0 : ℝ) < (V.length : ℝ) := by exact_mod_cast (by omega : 0 < V.length)
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hs_nonneg : 0 ≤ s := le_trans hk_nonneg hs.1
    have hk1_le : ((k : ℝ) + 1) ≤ (V.length : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ V.length)
    have hs_lt_n : s < (V.length : ℝ) := lt_of_lt_of_le hs.2 hk1_le
    have hdiv0 : Int.floor (s / (V.length : ℝ)) = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg hs_nonneg (le_of_lt hV_pos), (div_lt_one hV_pos).mpr hs_lt_n⟩
    have hs_red : s - (V.length : ℝ) * (Int.floor (s / (V.length : ℝ)) : ℝ) = s := by
      rw [hdiv0]; simp
    have hα0 : 0 ≤ s - (k : ℝ) := by linarith [hs.1]
    have hα1 : s - (k : ℝ) < 1 := by linarith [hs.2]
    have hfl_s : Int.floor s = (k : ℤ) := by
      have hsplit : s = (k : ℝ) + (s - (k : ℝ)) := by ring
      rw [hsplit, Int.floor_natCast_add]
      have hfl_α : Int.floor (s - (k : ℝ)) = 0 := Int.floor_eq_zero_iff.mpr ⟨hα0, hα1⟩
      rw [hfl_α, add_zero]
    have htoNat : (Int.floor s).toNat = k := by
      rw [hfl_s, Int.toNat_natCast]
    unfold plCurve
    split_ifs with h0
    · exact False.elim (hV_ne h0)
    · dsimp only
      let idx := (Int.floor (s - (V.length : ℝ) * (Int.floor (s / (V.length : ℝ)) : ℝ))).toNat
      have hidx : idx = k := by dsimp only [idx]; rw [hs_red, htoNat]
      have hv1 : V[idx % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero h0)) = V.getD k 0 := by
        rw [← getD_eq_get V (idx % V.length) 0 (Nat.mod_lt _ (Nat.pos_of_ne_zero h0)),
            hidx, Nat.mod_eq_of_lt hk]
      have hv2 : V[(idx + 1) % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero h0)) =
          V.getD ((k + 1) % V.length) 0 := by
        rw [← getD_eq_get V ((idx + 1) % V.length) 0 (Nat.mod_lt _ (Nat.pos_of_ne_zero h0)),
            hidx]
      change (1 - ((s - (V.length : ℝ) * (Int.floor (s / (V.length : ℝ)) : ℝ)) - (idx : ℝ))) •
          V[idx % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero h0)) +
        ((s - (V.length : ℝ) * (Int.floor (s / (V.length : ℝ)) : ℝ)) - (idx : ℝ)) •
          V[(idx + 1) % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero h0)) = _
      rw [hv1, hv2, hs_red, hidx]

  have plCurve_at_nat : ∀ (V : List R3) (k : ℕ),
      1 ≤ V.length → k < V.length → plCurve V (k : ℝ) = V.getD k 0 := by
    intro V k hV1 hk
    have h := plCurve_seg V k hV1 hk (k : ℝ) ⟨le_rfl, by linarith⟩
    simpa using h

  have seg_inj : ∀ {p q : ℝ × ℝ} {α₁ α₂ : ℝ},
      q ≠ p → (1 - α₁) • p + α₁ • q = (1 - α₂) • p + α₂ • q → α₁ = α₂ := by
    intro p q α₁ α₂ hne heq
    rcases Prod.ext_iff.mp heq with ⟨h1, h2⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    by_contra hα
    have hqp1 : q.1 = p.1 := by
      have : (α₁ - α₂) * (q.1 - p.1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exfalso; exact hα (by linarith)
      · linarith
    have hqp2 : q.2 = p.2 := by
      have : (α₁ - α₂) * (q.2 - p.2) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exfalso; exact hα (by linarith)
      · linarith
    exact hne (Prod.ext hqp1 hqp2)

  
  have rel_gp_2d_nudge :
      ∀ (v₀ : R3) (r : ℝ)
        (verts : List (ℝ × ℝ))
        (edges : List ((ℝ × ℝ) × (ℝ × ℝ)))
        (anchors : List (ℝ × ℝ)),
        0 < r →
        (∀ e ∈ edges, e.2 ≠ e.1) →
        ∃ v_star : R3,
          ‖v_star - v₀‖ < r ∧
          (∀ u ∈ verts, projXY v_star ≠ u) ∧
          (∀ e ∈ edges, det2D (e.2 - e.1) (projXY v_star - e.1) ≠ 0) ∧
          (∀ a ∈ anchors, ∀ u ∈ verts, u ≠ a → det2D (u - a) (projXY v_star - a) ≠ 0) ∧
          (∀ a ∈ anchors, ∀ e ∈ edges, det2D (e.2 - e.1) (projXY v_star - a) ≠ 0) ∧
          (∀ a ∈ anchors, ∀ e₁ ∈ edges, ∀ e₂ ∈ edges,
            det2D (e₁.2 - e₁.1) (e₂.2 - e₂.1) ≠ 0 →
            ∀ x : ℝ × ℝ,
              (∃ α₁ α₂ : ℝ,
                x = (1 - α₁) • e₁.1 + α₁ • e₁.2 ∧
                x = (1 - α₂) • e₂.1 + α₂ • e₂.2) →
              x ≠ a →
              det2D (x - a) (projXY v_star - a) ≠ 0) := by
    intro v₀ r verts edges anchors hr hEdges
    let mkLineDir2D : (ℝ × ℝ) → (ℝ × ℝ) → ((ℝ × ℝ) × ℝ) :=
      fun p₀ d => ((-d.2, d.1), -d.2 * p₀.1 + d.1 * p₀.2)
    let guardLineDir2D : (ℝ × ℝ) → (ℝ × ℝ) → List ((ℝ × ℝ) × ℝ) :=
      fun p₀ d =>
        @dite _ (d ≠ (0, 0)) (Classical.propDecidable _)
          (fun _ => [mkLineDir2D p₀ d])
          (fun _ => [])
    have guard_normal : ∀ (p₀ d : ℝ × ℝ) (l : (ℝ × ℝ) × ℝ),
        l ∈ guardLineDir2D p₀ d → l.1 ≠ (0, 0) := by
      intro p₀ d l hl
      dsimp only [guardLineDir2D] at hl
      split_ifs at hl with hd
      · simp only [List.mem_singleton] at hl
        subst hl
        intro hzero
        rcases Prod.ext_iff.mp hzero with ⟨h1, h2⟩
        dsimp only [mkLineDir2D] at h1 h2
        exact hd (Prod.ext (by linarith) (by linarith))
      · simp at hl
    have guard_det : ∀ (p₀ d q : ℝ × ℝ),
        d ≠ (0, 0) →
        (∀ l ∈ guardLineDir2D p₀ d, l.1.1 * q.1 + l.1.2 * q.2 ≠ l.2) →
        det2D d (q - p₀) ≠ 0 := by
      intro p₀ d q hd havoid hdet
      have hmem : mkLineDir2D p₀ d ∈ guardLineDir2D p₀ d := by
        dsimp only [guardLineDir2D]
        split_ifs
        exact List.mem_singleton_self _
      have hne := havoid (mkLineDir2D p₀ d) hmem
      dsimp only [mkLineDir2D, det2D] at hne hdet
      simp only [Prod.fst_sub, Prod.snd_sub] at hdet
      exact hne (by linarith)
    let cramerPt2D : ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) :=
      fun e₁ e₂ =>
        e₁.1 + (det2D (e₂.1 - e₁.1) (e₂.2 - e₂.1) / det2D (e₁.2 - e₁.1) (e₂.2 - e₂.1)) • (e₁.2 - e₁.1)
    have cramer_eq : ∀ (e₁ e₂ : (ℝ × ℝ) × (ℝ × ℝ)) (x : ℝ × ℝ) (α₁ α₂ : ℝ),
        det2D (e₁.2 - e₁.1) (e₂.2 - e₂.1) ≠ 0 →
        x = (1 - α₁) • e₁.1 + α₁ • e₁.2 →
        x = (1 - α₂) • e₂.1 + α₂ • e₂.2 →
        x = cramerPt2D e₁ e₂ := by
      intro e₁ e₂ x α₁ α₂ hΔ hx₁ hx₂
      have heq : (1 - α₁) • e₁.1 + α₁ • e₁.2 = (1 - α₂) • e₂.1 + α₂ • e₂.2 := hx₁.symm.trans hx₂
      rcases Prod.ext_iff.mp heq with ⟨hc1, hc2⟩
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hc1 hc2
      have hnum : det2D (e₂.1 - e₁.1) (e₂.2 - e₂.1) = α₁ * det2D (e₁.2 - e₁.1) (e₂.2 - e₂.1) := by
        have hd1 : e₂.1.1 - e₁.1.1 = α₁ * (e₁.2.1 - e₁.1.1) - α₂ * (e₂.2.1 - e₂.1.1) := by linarith
        have hd2 : e₂.1.2 - e₁.1.2 = α₁ * (e₁.2.2 - e₁.1.2) - α₂ * (e₂.2.2 - e₂.1.2) := by linarith
        dsimp only [det2D]
        simp only [Prod.fst_sub, Prod.snd_sub]
        rw [hd1, hd2]
        ring
      have hdiv : det2D (e₂.1 - e₁.1) (e₂.2 - e₂.1) / det2D (e₁.2 - e₁.1) (e₂.2 - e₂.1) = α₁ := by
        rw [hnum, mul_div_cancel_right₀ α₁ hΔ]
      dsimp only [cramerPt2D]
      rw [hdiv, hx₁]
      ext <;> simp [smul_eq_mul] <;> ring
    let crossings : List (ℝ × ℝ) :=
      edges.flatMap (fun e₁ => edges.map (fun e₂ => cramerPt2D e₁ e₂))
    let f0 : List ((ℝ × ℝ) × ℝ) := verts.map (fun u => (((1 : ℝ), (0 : ℝ)), u.1))
    let f1 : List ((ℝ × ℝ) × ℝ) := edges.flatMap (fun e => guardLineDir2D e.1 (e.2 - e.1))
    let f2 : List ((ℝ × ℝ) × ℝ) :=
      anchors.flatMap (fun a => verts.flatMap (fun u => guardLineDir2D a (u - a)))
    let f3 : List ((ℝ × ℝ) × ℝ) :=
      anchors.flatMap (fun a => edges.flatMap (fun e => guardLineDir2D a (e.2 - e.1)))
    let f4 : List ((ℝ × ℝ) × ℝ) :=
      anchors.flatMap (fun a => crossings.flatMap (fun x => guardLineDir2D a (x - a)))
    let lines : List ((ℝ × ℝ) × ℝ) := f0 ++ f1 ++ f2 ++ f3 ++ f4
    have hlines_norm : ∀ l ∈ lines, l.1 ≠ (0, 0) := by
      intro l hl
      simp only [lines, List.mem_append] at hl
      rcases hl with (((hl0 | hl1) | hl2) | hl3) | hl4
      · simp only [f0, List.mem_map] at hl0
        rcases hl0 with ⟨u, _, rfl⟩
        intro h0
        have := congrArg Prod.fst h0
        norm_num at this
      · simp only [f1, List.mem_flatMap] at hl1
        rcases hl1 with ⟨e, _, hlg⟩
        exact guard_normal _ _ l hlg
      · simp only [f2, List.mem_flatMap] at hl2
        rcases hl2 with ⟨a, _, u, _, hlg⟩
        exact guard_normal _ _ l hlg
      · simp only [f3, List.mem_flatMap] at hl3
        rcases hl3 with ⟨a, _, e, _, hlg⟩
        exact guard_normal _ _ l hlg
      · simp only [f4, List.mem_flatMap] at hl4
        rcases hl4 with ⟨a, _, x, _, hlg⟩
        exact guard_normal _ _ l hlg
    let S_lines : Set ((ℝ × ℝ) × ℝ) := {l | l ∈ lines}
    have hS_fin : S_lines.Finite := List.finite_toSet lines
    let Bx : Set ℝ := (fun l : (ℝ × ℝ) × ℝ => l.2 / l.1.1) '' S_lines
    have hBx_fin : Bx.Finite := hS_fin.image _
    have hIx_inf : (Set.Ioo (v₀ 0 - r / 2) (v₀ 0 + r / 2)).Infinite :=
      Set.Ioo_infinite (by linarith)
    obtain ⟨qx, hqx_mem⟩ := (hIx_inf.sdiff hBx_fin).nonempty
    rcases hqx_mem with ⟨hqx_Ioo, hqx_not_Bx⟩
    let By : Set ℝ := (fun l : (ℝ × ℝ) × ℝ => (l.2 - l.1.1 * qx) / l.1.2) '' S_lines
    have hBy_fin : By.Finite := hS_fin.image _
    have hIy_inf : (Set.Ioo (v₀ 1 - r / 2) (v₀ 1 + r / 2)).Infinite :=
      Set.Ioo_infinite (by linarith)
    obtain ⟨qy, hqy_mem⟩ := (hIy_inf.sdiff hBy_fin).nonempty
    rcases hqy_mem with ⟨hqy_Ioo, hqy_not_By⟩
    have havoid_all : ∀ l ∈ lines, l.1.1 * qx + l.1.2 * qy ≠ l.2 := by
      intro l hl heq
      by_cases h12 : l.1.2 = 0
      · have h11 : l.1.1 ≠ 0 := by
          intro h0
          exact hlines_norm l hl (Prod.ext h0 h12)
        have hqx_eq : l.2 / l.1.1 = qx := by
          have : l.2 = l.1.1 * qx := by rw [← heq, h12]; ring
          rw [this, mul_div_cancel_left₀ qx h11]
        exact hqx_not_Bx ⟨l, hl, hqx_eq⟩
      · have hqy_eq : (l.2 - l.1.1 * qx) / l.1.2 = qy := by
          have : l.2 - l.1.1 * qx = l.1.2 * qy := by linarith
          rw [this, mul_div_cancel_left₀ qy h12]
        exact hqy_not_By ⟨l, hl, hqy_eq⟩
    let v_star : R3 := BraidClosure.mkR3 qx qy (v₀ 2)
    have hv_proj : projXY v_star = (qx, qy) := by
      ext <;> simp [projXY, v_star, BraidClosure.mkR3]
    have hv_norm : ‖v_star - v₀‖ < r := by
      rw [EuclideanSpace.norm_eq]
      rw [Real.sqrt_lt' hr]
      rw [Fin.sum_univ_three]
      have hc0 : (v_star - v₀) 0 = qx - v₀ 0 := by simp [v_star, BraidClosure.mkR3]
      have hc1 : (v_star - v₀) 1 = qy - v₀ 1 := by simp [v_star, BraidClosure.mkR3]
      have hc2 : (v_star - v₀) 2 = 0 := by simp [v_star, BraidClosure.mkR3]
      rw [hc0, hc1, hc2]
      simp only [Real.norm_eq_abs, sq_abs]
      rcases hqx_Ioo with ⟨hqx_lo, hqx_hi⟩
      rcases hqy_Ioo with ⟨hqy_lo, hqy_hi⟩
      have hsqx : (qx - v₀ 0) ^ 2 < (r / 2) ^ 2 := by nlinarith
      have hsqy : (qy - v₀ 1) ^ 2 < (r / 2) ^ 2 := by nlinarith
      nlinarith
    refine ⟨v_star, hv_norm, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu hpeq
      rw [hv_proj] at hpeq
      have hmem : (((1 : ℝ), (0 : ℝ)), u.1) ∈ lines := by
        simp only [lines, List.mem_append]
        left; left; left; left
        exact List.mem_map.mpr ⟨u, hu, rfl⟩
      have hne := havoid_all _ hmem
      have hqx_u : qx = u.1 := congrArg Prod.fst hpeq
      exact hne (by simp [hqx_u])
    · intro e he
      rw [hv_proj]
      apply guard_det e.1 (e.2 - e.1) (qx, qy) (sub_ne_zero.mpr (hEdges e he))
      intro l hl
      apply havoid_all l
      simp only [lines, List.mem_append]
      left; left; left; right
      exact List.mem_flatMap.mpr ⟨e, he, hl⟩
    · intro a ha u hu hua
      rw [hv_proj]
      apply guard_det a (u - a) (qx, qy) (sub_ne_zero.mpr hua)
      intro l hl
      apply havoid_all l
      simp only [lines, List.mem_append]
      left; left; right
      exact List.mem_flatMap.mpr ⟨a, ha, List.mem_flatMap.mpr ⟨u, hu, hl⟩⟩
    · intro a ha e he
      rw [hv_proj]
      apply guard_det a (e.2 - e.1) (qx, qy) (sub_ne_zero.mpr (hEdges e he))
      intro l hl
      apply havoid_all l
      simp only [lines, List.mem_append]
      left; right
      exact List.mem_flatMap.mpr ⟨a, ha, List.mem_flatMap.mpr ⟨e, he, hl⟩⟩
    · intro a ha e₁ he₁ e₂ he₂ hΔ x ⟨α₁, α₂, hx₁, hx₂⟩ hxa
      rw [hv_proj]
      have hx_cramer : x = cramerPt2D e₁ e₂ := cramer_eq e₁ e₂ x α₁ α₂ hΔ hx₁ hx₂
      have hx_mem : x ∈ crossings := by
        rw [hx_cramer]
        exact List.mem_flatMap.mpr ⟨e₁, he₁, List.mem_map.mpr ⟨e₂, he₂, rfl⟩⟩
      apply guard_det a (x - a) (qx, qy) (sub_ne_zero.mpr hxa)
      intro l hl
      apply havoid_all l
      simp only [lines, List.mem_append]
      right
      exact List.mem_flatMap.mpr ⟨a, ha, List.mem_flatMap.mpr ⟨x, hx_mem, hl⟩⟩

  
  have rel_regular_mask_step :
      ∀ (L : List (List R3)) (mask : ℕ → ℕ → Bool) (c₀ k₀ : ℕ) (v_star : R3),
        (∀ P ∈ L, 3 ≤ P.length) →
        RelRegularMask L mask →
        c₀ < L.length →
        k₀ < (L.getD c₀ []).length →
        mask c₀ k₀ = false →
        (let P₀ := L.getD c₀ []
         let n₀ := P₀.length
         let k_prev := (k₀ + n₀ - 1) % n₀
         let k_next := (k₀ + 1) % n₀
         let a_prev := projXY (P₀.getD k_prev 0)
         let a_next := projXY (P₀.getD k_next 0)
         let q_star := projXY v_star
         (∀ c < L.length, ∀ k < (L.getD c []).length,
           mask c k = true → q_star ≠ projXY ((L.getD c []).getD k 0)) ∧
         (∀ c < L.length, ∀ k < (L.getD c []).length,
           let P := L.getD c []
           mask c k = true → mask c ((k + 1) % P.length) = true →
           det2D (projXY (P.getD ((k + 1) % P.length) 0) - projXY (P.getD k 0))
                 (q_star - projXY (P.getD k 0)) ≠ 0) ∧
         (∀ c < L.length, ∀ k < (L.getD c []).length,
           mask c k = true →
           let u := projXY ((L.getD c []).getD k 0)
           (mask c₀ k_prev = true → u ≠ a_prev → det2D (u - a_prev) (q_star - a_prev) ≠ 0) ∧
           (mask c₀ k_next = true → u ≠ a_next → det2D (u - a_next) (q_star - a_next) ≠ 0)) ∧
         (∀ c < L.length, ∀ k < (L.getD c []).length,
           let P := L.getD c []
           mask c k = true → mask c ((k + 1) % P.length) = true →
           let d_e := projXY (P.getD ((k + 1) % P.length) 0) - projXY (P.getD k 0)
           (mask c₀ k_prev = true → det2D d_e (q_star - a_prev) ≠ 0) ∧
           (mask c₀ k_next = true → det2D d_e (q_star - a_next) ≠ 0)) ∧
         (∀ c₁ < L.length, ∀ k₁ < (L.getD c₁ []).length,
          ∀ c₂ < L.length, ∀ k₂ < (L.getD c₂ []).length,
           let P₁ := L.getD c₁ []
           let P₂ := L.getD c₂ []
           mask c₁ k₁ = true → mask c₁ ((k₁ + 1) % P₁.length) = true →
           mask c₂ k₂ = true → mask c₂ ((k₂ + 1) % P₂.length) = true →
           let p₁ := projXY (P₁.getD k₁ 0)
           let q₁ := projXY (P₁.getD ((k₁ + 1) % P₁.length) 0)
           let p₂ := projXY (P₂.getD k₂ 0)
           let q₂ := projXY (P₂.getD ((k₂ + 1) % P₂.length) 0)
           det2D (q₁ - p₁) (q₂ - p₂) ≠ 0 →
           ∀ x : ℝ × ℝ,
             (∃ α₁ α₂ : ℝ,
               x = (1 - α₁) • p₁ + α₁ • q₁ ∧
               x = (1 - α₂) • p₂ + α₂ • q₂) →
             (mask c₀ k_prev = true → x ≠ a_prev → det2D (x - a_prev) (q_star - a_prev) ≠ 0) ∧
             (mask c₀ k_next = true → x ≠ a_next → det2D (x - a_next) (q_star - a_next) ≠ 0))) →
        RelRegularMask
          (L.set c₀ ((L.getD c₀ []).set k₀ v_star))
          (fun c k => mask c k || decide (c = c₀ ∧ k = k₀)) := by
    intro L mask c₀ k₀ v_star hLen3 ⟨hK1, hK2, hK3⟩ hc₀ hk₀_raw hUnkept hAvoid
    let P₀ := L.getD c₀ []
    let n₀ := P₀.length
    have hk₀ : k₀ < n₀ := hk₀_raw
    let k_prev := (k₀ + n₀ - 1) % n₀
    let k_next := (k₀ + 1) % n₀
    let a_prev := projXY (P₀.getD k_prev 0)
    let a_next := projXY (P₀.getD k_next 0)
    let q_star := projXY v_star
    rcases hAvoid with ⟨hA1, hA2, hA3, hA4, hA5⟩
    let L' := L.set c₀ (P₀.set k₀ v_star)
    let mask' : ℕ → ℕ → Bool := fun c k => mask c k || decide (c = c₀ ∧ k = k₀)
    change RelRegularMask L' mask'

    have hP₀_mem : P₀ ∈ L := by
      dsimp only [P₀]
      rw [getD_eq_get L c₀ [] hc₀]
      exact List.getElem_mem hc₀
    have hn₀_3 : 3 ≤ n₀ := hLen3 P₀ hP₀_mem
    have hk_prev_lt : k_prev < n₀ := Nat.mod_lt _ (by omega)
    have hk_next_lt : k_next < n₀ := Nat.mod_lt _ (by omega)
    have hk_prev_val : k_prev = if k₀ = 0 then n₀ - 1 else k₀ - 1 := by
      dsimp only [k_prev]
      split_ifs with h0
      · subst h0; simp
      · have heq : k₀ + n₀ - 1 = n₀ + (k₀ - 1) := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hk_prev_succ : (k_prev + 1) % n₀ = k₀ := by
      rw [hk_prev_val]
      split_ifs with h0
      · subst h0
        have : n₀ - 1 + 1 = n₀ := by omega
        rw [this, Nat.mod_self]
      · have : k₀ - 1 + 1 = k₀ := by omega
        rw [this, Nat.mod_eq_of_lt hk₀]
    have succ_eq_k0_iff : ∀ k < n₀, (k + 1) % n₀ = k₀ ↔ k = k_prev := by
      intro k hk
      constructor
      · intro hmod
        rw [hk_prev_val]
        by_cases hlt : k + 1 < n₀
        · rw [Nat.mod_eq_of_lt hlt] at hmod
          have hne0 : k₀ ≠ 0 := by omega
          simp only [hne0, ↓reduceIte]
          omega
        · have heq : k + 1 = n₀ := by omega
          rw [heq, Nat.mod_self] at hmod
          subst hmod
          simp only [↓reduceIte]
          omega
      · rintro rfl
        exact hk_prev_succ
    have hk_prev_ne_k0 : k_prev ≠ k₀ := by
      intro heq
      have h := hk_prev_succ
      rw [heq] at h
      exact succ_mod_ne_self (by omega) k₀ hk₀ h
    have hk_next_ne_k0 : k_next ≠ k₀ := succ_mod_ne_self (by omega) k₀ hk₀
    have hk_prev_ne_next : k_prev ≠ k_next := by
      rw [hk_prev_val]
      dsimp only [k_next]
      by_cases h0 : k₀ = 0
      · subst h0
        simp only [↓reduceIte, zero_add]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · simp only [h0, ↓reduceIte]
        by_cases hlast : k₀ + 1 < n₀
        · rw [Nat.mod_eq_of_lt hlast]; omega
        · have heq : k₀ + 1 = n₀ := by omega
          rw [heq, Nat.mod_self]; omega

    have hL'_len : L'.length = L.length := List.length_set
    have hL'_comp_getD : ∀ c < L.length,
        L'.getD c [] = if c = c₀ then P₀.set k₀ v_star else L.getD c [] := by
      intro c hc
      have hc' : c < L'.length := hL'_len ▸ hc
      rw [getD_eq_get L' c [] hc']
      dsimp only [L']
      by_cases hcc : c = c₀
      · subst hcc
        simp only [↓reduceIte]
        exact List.getElem_set_self hc'
      · simp only [hcc, ↓reduceIte]
        rw [List.getElem_set_ne (Ne.symm hcc), ← getD_eq_get L c [] hc]

    have hL'_comp_len : ∀ c < L.length, (L'.getD c []).length = (L.getD c []).length := by
      intro c hc
      rw [hL'_comp_getD c hc]
      split_ifs with hcc
      · subst hcc; exact List.length_set
      · rfl

    have hL'_len3 : ∀ c < L.length, 3 ≤ (L.getD c []).length := by
      intro c hc
      rw [getD_eq_get L c [] hc]
      exact hLen3 _ (List.getElem_mem hc)

    have hL'_vert_new : (L'.getD c₀ []).getD k₀ 0 = v_star := by
      rw [hL'_comp_getD c₀ hc₀]
      simp only [↓reduceIte]
      have hk₀' : k₀ < (P₀.set k₀ v_star).length := by rw [List.length_set]; exact hk₀
      rw [getD_eq_get _ k₀ 0 hk₀']
      exact List.getElem_set_self hk₀'

    have hL'_vert_old : ∀ c < L.length, ∀ k < (L.getD c []).length,
        ¬ (c = c₀ ∧ k = k₀) → (L'.getD c []).getD k 0 = (L.getD c []).getD k 0 := by
      intro c hc k hk hnot
      rw [hL'_comp_getD c hc]
      by_cases hcc : c = c₀
      · subst hcc
        simp only [↓reduceIte]
        have hkk : k ≠ k₀ := fun h => hnot ⟨rfl, h⟩
        have hk' : k < (P₀.set k₀ v_star).length := by rw [List.length_set]; exact hk
        rw [getD_eq_get _ k 0 hk', List.getElem_set_ne (Ne.symm hkk), ← getD_eq_get P₀ k 0 hk]
      · simp only [hcc, ↓reduceIte]

    have hmask'_old : ∀ c k, ¬ (c = c₀ ∧ k = k₀) → (mask' c k = true ↔ mask c k = true) := by
      intro c k hnot
      dsimp only [mask']
      simp [hnot]

    
    have L'_elem_eq : ∀ (c : ℕ) (hc' : c < L'.length) (k : ℕ) (hk' : k < (L'[c]'hc').length),
        (L'[c]'hc')[k]'hk' = (L'.getD c []).getD k 0 := by
      intro c hc' k hk'
      rw [getD_eq_get L' c [] hc', getD_eq_get _ k 0 hk']

    have L'_comp_len_eq : ∀ (c : ℕ) (hc' : c < L'.length),
        (L'[c]'hc').length = (L.getD c []).length := by
      intro c hc'
      rw [← getD_eq_get L' c [] hc', hL'_comp_len c (hL'_len ▸ hc')]

    have L'_curve_seg : ∀ (c : ℕ) (hc' : c < L'.length) (k : ℕ) (hk : k < (L.getD c []).length)
        (s : ℝ), s ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1) →
        projXY (plCurve (L'[c]'hc') s) =
          (1 - (s - (k : ℝ))) • projXY ((L'.getD c []).getD k 0) +
            (s - (k : ℝ)) • projXY ((L'.getD c []).getD ((k + 1) % (L.getD c []).length) 0) := by
      intro c hc' k hk s hs
      have hcL : c < L.length := hL'_len ▸ hc'
      have hn3 : 3 ≤ (L'.getD c []).length := by
        rw [hL'_comp_len c hcL]; exact hL'_len3 c hcL
      have hk_L' : k < (L'.getD c []).length := by
        rwa [hL'_comp_len c hcL]
      rw [← getD_eq_get L' c [] hc',
          plCurve_seg (L'.getD c []) k (by omega) hk_L' s hs,
          hL'_comp_len c hcL, projXY_affine]

    have L'_curve_nat : ∀ (c : ℕ) (hc' : c < L'.length) (k : ℕ) (hk' : k < (L'[c]'hc').length),
        plCurve (L'[c]'hc') (k : ℝ) = (L'[c]'hc')[k]'hk' := by
      intro c hc' k hk'
      have hcL : c < L.length := hL'_len ▸ hc'
      have hn3 : 3 ≤ (L'.getD c []).length := by
        rw [hL'_comp_len c hcL]; exact hL'_len3 c hcL
      have hk_L' : k < (L'.getD c []).length := by
        rwa [getD_eq_get L' c [] hc']
      rw [L'_elem_eq c hc' k hk', ← getD_eq_get L' c [] hc',
          plCurve_at_nat (L'.getD c []) k (by omega) hk_L']

    have L'_edge_vec : ∀ (c : ℕ) (hc' : c < L'.length) (k : ℕ) (hk' : k < (L'[c]'hc').length),
        projXY ((L'[c]'hc')[(k + 1) % (L'[c]'hc').length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk'))) -
          projXY ((L'[c]'hc')[k]'hk') =
        projXY ((L'.getD c []).getD ((k + 1) % (L.getD c []).length) 0) -
          projXY ((L'.getD c []).getD k 0) := by
      intro c hc' k hk'
      rw [L'_elem_eq c hc' _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hk')),
          L'_elem_eq c hc' k hk', L'_comp_len_eq c hc']

    
    have hK1' : ∀ i₁ : Fin L'.length, ∀ k₁ : Fin (L'[i₁.val]'i₁.isLt).length,
        mask' i₁.val k₁.val = true →
        ∀ i₂ : Fin L'.length, ∀ k₂ : Fin (L'[i₂.val]'i₂.isLt).length,
          mask' i₂.val k₂.val = true →
          projXY ((L'[i₁.val]'i₁.isLt)[k₁.val]'k₁.isLt) =
            projXY ((L'[i₂.val]'i₂.isLt)[k₂.val]'k₂.isLt) →
          i₁ = i₂ ∧ k₁.val = k₂.val := by
      rintro ⟨c₁, hc₁'⟩ ⟨k₁, hk₁'⟩ hm₁ ⟨c₂, hc₂'⟩ ⟨k₂, hk₂'⟩ hm₂ hxy
      dsimp only at hm₁ hm₂ hxy ⊢
      have hc₁L : c₁ < L.length := hL'_len ▸ hc₁'
      have hc₂L : c₂ < L.length := hL'_len ▸ hc₂'
      have hk₁L : k₁ < (L.getD c₁ []).length := (L'_comp_len_eq c₁ hc₁') ▸ hk₁'
      have hk₂L : k₂ < (L.getD c₂ []).length := (L'_comp_len_eq c₂ hc₂') ▸ hk₂'
      rw [L'_elem_eq c₁ hc₁' k₁ hk₁', L'_elem_eq c₂ hc₂' k₂ hk₂'] at hxy
      by_cases h1 : c₁ = c₀ ∧ k₁ = k₀
      · rcases h1 with ⟨hc1, hk1⟩
        by_cases h2 : c₂ = c₀ ∧ k₂ = k₀
        · rcases h2 with ⟨hc2, hk2⟩
          exact ⟨Fin.ext (hc1.trans hc2.symm), hk1.trans hk2.symm⟩
        · exfalso
          have hm₂_old : mask c₂ k₂ = true := (hmask'_old _ _ h2).mp hm₂
          rw [hc1, hk1, hL'_vert_new, hL'_vert_old c₂ hc₂L k₂ hk₂L h2] at hxy
          exact hA1 c₂ hc₂L k₂ hk₂L hm₂_old hxy
      · by_cases h2 : c₂ = c₀ ∧ k₂ = k₀
        · exfalso
          rcases h2 with ⟨hc2, hk2⟩
          have hm₁_old : mask c₁ k₁ = true := (hmask'_old _ _ h1).mp hm₁
          rw [hc2, hk2, hL'_vert_new, hL'_vert_old c₁ hc₁L k₁ hk₁L h1] at hxy
          exact hA1 c₁ hc₁L k₁ hk₁L hm₁_old hxy.symm
        · have hm₁_old : mask c₁ k₁ = true := (hmask'_old _ _ h1).mp hm₁
          have hm₂_old : mask c₂ k₂ = true := (hmask'_old _ _ h2).mp hm₂
          rw [hL'_vert_old c₁ hc₁L k₁ hk₁L h1,
              hL'_vert_old c₂ hc₂L k₂ hk₂L h2] at hxy
          have hk₁_fin : k₁ < (L[c₁]'hc₁L).length := by rwa [← getD_eq_get L c₁ [] hc₁L]
          have hk₂_fin : k₂ < (L[c₂]'hc₂L).length := by rwa [← getD_eq_get L c₂ [] hc₂L]
          have hxy_fin : projXY ((L[c₁]'hc₁L)[k₁]'hk₁_fin) =
              projXY ((L[c₂]'hc₂L)[k₂]'hk₂_fin) := by
            rwa [← getD_eq_get _ k₁ 0 hk₁_fin, ← getD_eq_get L c₁ [] hc₁L,
                 ← getD_eq_get _ k₂ 0 hk₂_fin, ← getD_eq_get L c₂ [] hc₂L]
          obtain ⟨hj_eq, hk_eq⟩ :=
            hK1 ⟨c₁, hc₁L⟩ ⟨k₁, hk₁_fin⟩ hm₁_old ⟨c₂, hc₂L⟩ ⟨k₂, hk₂_fin⟩ hm₂_old hxy_fin
          have hc_eq : c₁ = c₂ := congrArg (fun x : Fin L.length => x.val) hj_eq
          exact ⟨Fin.ext hc_eq, hk_eq⟩

    have edge_endpts_ne : ∀ (c : ℕ) (hc' : c < L'.length) (k : ℕ) (hk' : k < (L'[c]'hc').length),
        mask' c k = true →
        mask' c ((k + 1) % (L'[c]'hc').length) = true →
        projXY ((L'.getD c []).getD ((k + 1) % (L.getD c []).length) 0) ≠
          projXY ((L'.getD c []).getD k 0) := by
      intro c hc' k hk' hm1 hm2 heq
      have hcL : c < L.length := hL'_len ▸ hc'
      have hlen_eq : (L'[c]'hc').length = (L.getD c []).length := L'_comp_len_eq c hc'
      have hn3 : 3 ≤ (L'[c]'hc').length := by rw [hlen_eq]; exact hL'_len3 c hcL
      have hk_nxt' : (k + 1) % (L'[c]'hc').length < (L'[c]'hc').length := Nat.mod_lt _ (by omega)
      have heq_fin : projXY ((L'[c]'hc')[(k + 1) % (L'[c]'hc').length]'hk_nxt') =
          projXY ((L'[c]'hc')[k]'hk') := by
        rw [L'_elem_eq c hc' _ hk_nxt', L'_elem_eq c hc' k hk', hlen_eq]
        exact heq
      have hk_eq := (hK1' ⟨c, hc'⟩ ⟨(k + 1) % (L'[c]'hc').length, hk_nxt'⟩ hm2 ⟨c, hc'⟩ ⟨k, hk'⟩ hm1 heq_fin).2
      exact succ_mod_ne_self (by omega) k hk' hk_eq

    have old_edge_props : ∀ (c : ℕ) (hc : c < L.length) (k : ℕ) (hk : k < (L.getD c []).length),
        let n_c := (L.getD c []).length
        mask' c k = true →
        mask' c ((k + 1) % n_c) = true →
        ¬ (c = c₀ ∧ k = k_prev) →
        ¬ (c = c₀ ∧ k = k₀) →
        mask c k = true ∧
        mask c ((k + 1) % n_c) = true ∧
        (L'.getD c []).getD k 0 = (L.getD c []).getD k 0 ∧
        (L'.getD c []).getD ((k + 1) % n_c) 0 = (L.getD c []).getD ((k + 1) % n_c) 0 ∧
        (∀ s ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1),
          plCurve (L'.getD c []) s = plCurve (L.getD c []) s) := by
      intro c hc k hk n_c hm1 hm2 hnot_prev hnot_k0
      have hnot_nxt : ¬ (c = c₀ ∧ (k + 1) % n_c = k₀) := by
        rintro ⟨rfl, hmod⟩
        exact hnot_prev ⟨rfl, (succ_eq_k0_iff k hk).mp hmod⟩
      have hmk1 : mask c k = true := (hmask'_old c k hnot_k0).mp hm1
      have hmk2 : mask c ((k + 1) % n_c) = true := (hmask'_old c ((k + 1) % n_c) hnot_nxt).mp hm2
      have hk_nxt_lt : (k + 1) % n_c < n_c := Nat.mod_lt _ (by have := hL'_len3 c hc; omega)
      have hv1 := hL'_vert_old c hc k hk hnot_k0
      have hv2 := hL'_vert_old c hc ((k + 1) % n_c) hk_nxt_lt hnot_nxt
      refine ⟨hmk1, hmk2, hv1, hv2, ?_⟩
      intro s hs
      have hn3 : 3 ≤ n_c := hL'_len3 c hc
      have hlen_c := hL'_comp_len c hc
      rw [plCurve_seg (L'.getD c []) k (by omega) (by omega) s hs,
          plCurve_seg (L.getD c []) k (by omega) hk s hs,
          hlen_c, hv1, hv2]

    
    have hK2' : ∀ i₁ : Fin L'.length, ∀ k₁ : Fin (L'[i₁.val]'i₁.isLt).length,
        mask' i₁.val k₁.val = true →
        ∀ i₂ : Fin L'.length, ∀ k₂ : Fin (L'[i₂.val]'i₂.isLt).length,
          mask' i₂.val k₂.val = true →
          mask' i₂.val ((k₂.val + 1) % (L'[i₂.val]'i₂.isLt).length) = true →
          ∀ s₂ ∈ Set.Ico (k₂.val : ℝ) ((k₂.val : ℝ) + 1),
            projXY ((L'[i₁.val]'i₁.isLt)[k₁.val]'k₁.isLt) =
              projXY (plCurve (L'[i₂.val]'i₂.isLt) s₂) →
            i₁ = i₂ ∧ s₂ = (k₁.val : ℝ) := by
      rintro ⟨c₁, hc₁'⟩ ⟨k₁, hk₁'⟩ hm₁ ⟨c₂, hc₂'⟩ ⟨k₂, hk₂'⟩ hm₂_a hm₂_b s₂ hs₂ hxy
      dsimp only at hm₁ hm₂_a hm₂_b hs₂ hxy ⊢
      have hc₁L : c₁ < L.length := hL'_len ▸ hc₁'
      have hc₂L : c₂ < L.length := hL'_len ▸ hc₂'
      have hlen₂ : (L'[c₂]'hc₂').length = (L.getD c₂ []).length := L'_comp_len_eq c₂ hc₂'
      have hk₁L : k₁ < (L.getD c₁ []).length := (L'_comp_len_eq c₁ hc₁') ▸ hk₁'
      have hk₂L : k₂ < (L.getD c₂ []).length := hlen₂ ▸ hk₂'
      by_cases hs_k2 : s₂ = (k₂ : ℝ)
      · subst hs_k2
        rw [L'_curve_nat c₂ hc₂' k₂ hk₂'] at hxy
        obtain ⟨hi_eq, hk_eq⟩ := hK1' ⟨c₁, hc₁'⟩ ⟨k₁, hk₁'⟩ hm₁ ⟨c₂, hc₂'⟩ ⟨k₂, hk₂'⟩ hm₂_a hxy
        exact ⟨hi_eq, by dsimp only at hk_eq; rw [hk_eq]⟩
      · exfalso
        let α := s₂ - (k₂ : ℝ)
        have hα_pos : 0 < α := by
          have : (k₂ : ℝ) < s₂ := lt_of_le_of_ne hs₂.1 (Ne.symm hs_k2)
          dsimp only [α]; linarith
        have hα_lt1 : α < 1 := by dsimp only [α]; linarith [hs₂.2]
        rw [L'_elem_eq c₁ hc₁' k₁ hk₁', L'_curve_seg c₂ hc₂' k₂ hk₂L s₂ hs₂] at hxy
        change projXY ((L'.getD c₁ []).getD k₁ 0) =
            (1 - α) • projXY ((L'.getD c₂ []).getD k₂ 0) +
              α • projXY ((L'.getD c₂ []).getD ((k₂ + 1) % (L.getD c₂ []).length) 0) at hxy
        have hm₂_b' : mask' c₂ ((k₂ + 1) % (L.getD c₂ []).length) = true := hlen₂ ▸ hm₂_b
        by_cases h1 : c₁ = c₀ ∧ k₁ = k₀
        · 
          rcases h1 with ⟨hc1, hk1⟩
          rw [hc1, hk1, hL'_vert_new] at hxy
          change q_star = _ at hxy
          by_cases h_in : c₂ = c₀ ∧ k₂ = k_prev
          · rcases h_in with ⟨hc2, hk2⟩
            rw [hc2, hk2] at hxy hm₂_a
            have hm_prev : mask c₀ k_prev = true :=
              (hmask'_old c₀ k_prev (fun h => hk_prev_ne_k0 h.2)).mp hm₂_a
            have hp_prev : (L'.getD c₀ []).getD k_prev 0 = P₀.getD k_prev 0 :=
              hL'_vert_old c₀ hc₀ k_prev hk_prev_lt (fun h => hk_prev_ne_k0 h.2)
            have hsucc_eq : (k_prev + 1) % (L.getD c₀ []).length = k₀ := hk_prev_succ
            rw [hp_prev, hsucc_eq, hL'_vert_new] at hxy
            change q_star = (1 - α) • a_prev + α • q_star at hxy
            rcases Prod.ext_iff.mp hxy with ⟨hx1, hx2⟩
            simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx1 hx2
            exact hA1 c₀ hc₀ k_prev hk_prev_lt hm_prev (Prod.ext (by nlinarith) (by nlinarith))
          · by_cases h_out : c₂ = c₀ ∧ k₂ = k₀
            · rcases h_out with ⟨hc2, hk2⟩
              rw [hc2, hk2] at hxy hm₂_b'
              have hm_next : mask c₀ k_next = true :=
                (hmask'_old c₀ k_next (fun h => hk_next_ne_k0 h.2)).mp hm₂_b'
              have hp_next : (L'.getD c₀ []).getD ((k₀ + 1) % (L.getD c₀ []).length) 0 = P₀.getD k_next 0 :=
                hL'_vert_old c₀ hc₀ k_next hk_next_lt (fun h => hk_next_ne_k0 h.2)
              rw [hL'_vert_new, hp_next] at hxy
              change q_star = (1 - α) • q_star + α • a_next at hxy
              rcases Prod.ext_iff.mp hxy with ⟨hx1, hx2⟩
              simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx1 hx2
              exact hA1 c₀ hc₀ k_next hk_next_lt hm_next (Prod.ext (by nlinarith) (by nlinarith))
            · obtain ⟨hmk1, hmk2, hv_a, hv_b, _⟩ :=
                old_edge_props c₂ hc₂L k₂ hk₂L hm₂_a hm₂_b' h_in h_out
              rw [hv_a, hv_b] at hxy
              let p := projXY ((L.getD c₂ []).getD k₂ 0)
              let q := projXY ((L.getD c₂ []).getD ((k₂ + 1) % (L.getD c₂ []).length) 0)
              change q_star = (1 - α) • p + α • q at hxy
              have hdet0 : det2D (q - p) (q_star - p) = 0 := by
                rw [hxy]
                dsimp only [det2D]
                simp [smul_eq_mul]
                ring
              exact hA2 c₂ hc₂L k₂ hk₂L hmk1 hmk2 hdet0
        · 
          have hm₁_old : mask c₁ k₁ = true := (hmask'_old _ _ h1).mp hm₁
          rw [hL'_vert_old c₁ hc₁L k₁ hk₁L h1] at hxy
          let u := projXY ((L.getD c₁ []).getD k₁ 0)
          change u = _ at hxy
          by_cases h_in : c₂ = c₀ ∧ k₂ = k_prev
          · rcases h_in with ⟨hc2, hk2⟩
            rw [hc2, hk2] at hxy hm₂_a
            have hm_prev : mask c₀ k_prev = true :=
              (hmask'_old c₀ k_prev (fun h => hk_prev_ne_k0 h.2)).mp hm₂_a
            have hp_prev : (L'.getD c₀ []).getD k_prev 0 = P₀.getD k_prev 0 :=
              hL'_vert_old c₀ hc₀ k_prev hk_prev_lt (fun h => hk_prev_ne_k0 h.2)
            have hsucc_eq : (k_prev + 1) % (L.getD c₀ []).length = k₀ := hk_prev_succ
            rw [hp_prev, hsucc_eq, hL'_vert_new] at hxy
            change u = (1 - α) • a_prev + α • q_star at hxy
            have hu_ne : u ≠ a_prev := by
              intro hueq
              rw [hueq] at hxy
              rcases Prod.ext_iff.mp hxy with ⟨hx1, hx2⟩
              simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx1 hx2
              exact hA1 c₀ hc₀ k_prev hk_prev_lt hm_prev (Prod.ext (by nlinarith) (by nlinarith))
            have hdet0 : det2D (u - a_prev) (q_star - a_prev) = 0 := by
              rw [hxy]
              dsimp only [det2D]
              simp [smul_eq_mul]
              ring
            exact (hA3 c₁ hc₁L k₁ hk₁L hm₁_old).1 hm_prev hu_ne hdet0
          · by_cases h_out : c₂ = c₀ ∧ k₂ = k₀
            · rcases h_out with ⟨hc2, hk2⟩
              rw [hc2, hk2] at hxy hm₂_b'
              have hm_next : mask c₀ k_next = true :=
                (hmask'_old c₀ k_next (fun h => hk_next_ne_k0 h.2)).mp hm₂_b'
              have hp_next : (L'.getD c₀ []).getD ((k₀ + 1) % (L.getD c₀ []).length) 0 = P₀.getD k_next 0 :=
                hL'_vert_old c₀ hc₀ k_next hk_next_lt (fun h => hk_next_ne_k0 h.2)
              rw [hL'_vert_new, hp_next] at hxy
              change u = (1 - α) • q_star + α • a_next at hxy
              have hu_ne : u ≠ a_next := by
                intro hueq
                rw [hueq] at hxy
                rcases Prod.ext_iff.mp hxy with ⟨hx1, hx2⟩
                simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx1 hx2
                exact hA1 c₀ hc₀ k_next hk_next_lt hm_next (Prod.ext (by nlinarith) (by nlinarith))
              have hdet0 : det2D (u - a_next) (q_star - a_next) = 0 := by
                rw [hxy]
                dsimp only [det2D]
                simp [smul_eq_mul]
                ring
              exact (hA3 c₁ hc₁L k₁ hk₁L hm₁_old).2 hm_next hu_ne hdet0
            · obtain ⟨hmk1, hmk2, hv_a, hv_b, _⟩ :=
                old_edge_props c₂ hc₂L k₂ hk₂L hm₂_a hm₂_b' h_in h_out
              rw [hv_a, hv_b] at hxy
              have hk₁_fin : k₁ < (L[c₁]'hc₁L).length := by rwa [← getD_eq_get L c₁ [] hc₁L]
              have hk₂_fin : k₂ < (L[c₂]'hc₂L).length := by rwa [← getD_eq_get L c₂ [] hc₂L]
              have hxy_old : projXY ((L[c₁]'hc₁L)[k₁]'hk₁_fin) =
                  projXY (plCurve (L[c₂]'hc₂L) s₂) := by
                rw [← getD_eq_get _ k₁ 0 hk₁_fin, ← getD_eq_get L c₁ [] hc₁L,
                    ← getD_eq_get L c₂ [] hc₂L,
                    plCurve_seg (L.getD c₂ []) k₂ (by have := hL'_len3 c₂ hc₂L; omega) hk₂L s₂ hs₂,
                    projXY_affine]
                exact hxy
              have hmk2_fin : mask c₂ ((k₂ + 1) % (L[c₂]'hc₂L).length) = true := by
                rwa [← getD_eq_get L c₂ [] hc₂L]
              have hs_eq :=
                (hK2 ⟨c₁, hc₁L⟩ ⟨k₁, hk₁_fin⟩ hm₁_old ⟨c₂, hc₂L⟩ ⟨k₂, hk₂_fin⟩ hmk1 hmk2_fin s₂ hs₂ hxy_old).2
              dsimp only at hs_eq
              have hgt : (k₂ : ℝ) < (k₁ : ℝ) := by
                have : (k₂ : ℝ) < s₂ := lt_of_le_of_ne hs₂.1 (Ne.symm hs_k2)
                linarith
              have hlt : (k₁ : ℝ) < (k₂ : ℝ) + 1 := by linarith [hs₂.2]
              have hgt_nat : k₂ < k₁ := by exact_mod_cast hgt
              have hlt_nat : k₁ < k₂ + 1 := by exact_mod_cast hlt
              omega

    
    have open_wedge_disjoint : ∀ (α_in α_out : ℝ),
        mask c₀ k_prev = true →
        mask c₀ k_next = true →
        α_in ∈ Set.Ioo (0 : ℝ) 1 →
        α_out ∈ Set.Ioo (0 : ℝ) 1 →
        (1 - α_in) • a_prev + α_in • q_star = (1 - α_out) • q_star + α_out • a_next →
        False := by
      intro α_in α_out hm_prev hm_next hα_in hα_out heq
      have ha_ne : a_next ≠ a_prev := by
        intro haeq
        have hk_n_fin : k_next < (L[c₀]'hc₀).length := by rwa [← getD_eq_get L c₀ [] hc₀]
        have hk_p_fin : k_prev < (L[c₀]'hc₀).length := by rwa [← getD_eq_get L c₀ [] hc₀]
        have haeq_fin : projXY ((L[c₀]'hc₀)[k_next]'hk_n_fin) =
            projXY ((L[c₀]'hc₀)[k_prev]'hk_p_fin) := by
          rwa [← getD_eq_get _ k_next 0 hk_n_fin, ← getD_eq_get _ k_prev 0 hk_p_fin,
               ← getD_eq_get L c₀ [] hc₀]
        have hkn_eq := (hK1 ⟨c₀, hc₀⟩ ⟨k_next, hk_n_fin⟩ hm_next ⟨c₀, hc₀⟩ ⟨k_prev, hk_p_fin⟩ hm_prev haeq_fin).2
        exact hk_prev_ne_next hkn_eq.symm
      have hdet_ne : det2D (a_next - a_prev) (q_star - a_prev) ≠ 0 :=
        (hA3 c₀ hc₀ k_next hk_next_lt hm_next).1 hm_prev ha_ne
      rcases Prod.ext_iff.mp heq with ⟨hx1, hx2⟩
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx1 hx2
      have hmul0 : α_out * det2D (a_next - a_prev) (q_star - a_prev) = 0 := by
        have hr1 : α_out * (a_next.1 - a_prev.1) = (α_in + α_out - 1) * (q_star.1 - a_prev.1) := by linarith
        have hr2 : α_out * (a_next.2 - a_prev.2) = (α_in + α_out - 1) * (q_star.2 - a_prev.2) := by linarith
        dsimp only [det2D]
        simp only [Prod.fst_sub, Prod.snd_sub]
        linear_combination (q_star.2 - a_prev.2) * hr1 - (q_star.1 - a_prev.1) * hr2
      rcases mul_eq_zero.mp hmul0 with h0 | h0
      · linarith [hα_out.1]
      · exact hdet_ne h0

    
    have two_old_forbid_third :
        ∀ (ca : ℕ) (hca' : ca < L'.length) (ka : ℕ) (hka' : ka < (L'[ca]'hca').length)
          (cb : ℕ) (hcb' : cb < L'.length) (kb : ℕ) (hkb' : kb < (L'[cb]'hcb').length)
          (cc : ℕ) (hcc' : cc < L'.length) (kc : ℕ) (hkc' : kc < (L'[cc]'hcc').length)
          (sa sb sc : ℝ) (x : ℝ × ℝ),
          mask' ca ka = true →
          mask' ca ((ka + 1) % (L'[ca]'hca').length) = true →
          ¬ (ca = c₀ ∧ ka = k_prev) →
          ¬ (ca = c₀ ∧ ka = k₀) →
          mask' cb kb = true →
          mask' cb ((kb + 1) % (L'[cb]'hcb').length) = true →
          ¬ (cb = c₀ ∧ kb = k_prev) →
          ¬ (cb = c₀ ∧ kb = k₀) →
          mask' cc kc = true →
          mask' cc ((kc + 1) % (L'[cc]'hcc').length) = true →
          (ca, ka) ≠ (cb, kb) →
          (cc, kc) ≠ (ca, ka) →
          (cc, kc) ≠ (cb, kb) →
          sa ∈ Set.Ioo (ka : ℝ) ((ka : ℝ) + 1) →
          sb ∈ Set.Ioo (kb : ℝ) ((kb : ℝ) + 1) →
          sc ∈ Set.Ioo (kc : ℝ) ((kc : ℝ) + 1) →
          projXY (plCurve (L'[ca]'hca') sa) = x →
          projXY (plCurve (L'[cb]'hcb') sb) = x →
          projXY (plCurve (L'[cc]'hcc') sc) = x →
          False := by
      intro ca hca' ka hka' cb hcb' kb hkb' cc hcc' kc hkc' sa sb sc x
        hma1 hma2 hna_prev hna_k0
        hmb1 hmb2 hnb_prev hnb_k0
        hmc1 hmc2
        hne_ab hne_ca hne_cb
        hsa hsb hsc hxa hxb hxc
      have hcaL : ca < L.length := hL'_len ▸ hca'
      have hcbL : cb < L.length := hL'_len ▸ hcb'
      have hccL : cc < L.length := hL'_len ▸ hcc'
      have hlena : (L'[ca]'hca').length = (L.getD ca []).length := L'_comp_len_eq ca hca'
      have hlenb : (L'[cb]'hcb').length = (L.getD cb []).length := L'_comp_len_eq cb hcb'
      have hlenc : (L'[cc]'hcc').length = (L.getD cc []).length := L'_comp_len_eq cc hcc'
      have hkaL : ka < (L.getD ca []).length := hlena ▸ hka'
      have hkbL : kb < (L.getD cb []).length := hlenb ▸ hkb'
      have hkcL : kc < (L.getD cc []).length := hlenc ▸ hkc'
      obtain ⟨hmka1, hmka2, _, _, hcurv_a⟩ :=
        old_edge_props ca hcaL ka hkaL hma1 (hlena ▸ hma2) hna_prev hna_k0
      obtain ⟨hmkb1, hmkb2, _, _, hcurv_b⟩ :=
        old_edge_props cb hcbL kb hkbL hmb1 (hlenb ▸ hmb2) hnb_prev hnb_k0
      have hsa_Ico : sa ∈ Set.Ico (ka : ℝ) ((ka : ℝ) + 1) := ⟨le_of_lt hsa.1, hsa.2⟩
      have hsb_Ico : sb ∈ Set.Ico (kb : ℝ) ((kb : ℝ) + 1) := ⟨le_of_lt hsb.1, hsb.2⟩
      have hsc_Ico : sc ∈ Set.Ico (kc : ℝ) ((kc : ℝ) + 1) := ⟨le_of_lt hsc.1, hsc.2⟩
      have hxa_old : projXY (plCurve (L.getD ca []) sa) = x := by
        rw [← hcurv_a sa hsa_Ico, getD_eq_get L' ca [] hca']; exact hxa
      have hxb_old : projXY (plCurve (L.getD cb []) sb) = x := by
        rw [← hcurv_b sb hsb_Ico, getD_eq_get L' cb [] hcb']; exact hxb
      have hne_param_ab : (ca, sa) ≠ (cb, sb) := by
        intro heq
        rcases Prod.mk.inj heq with ⟨hi_eq, hs_eq⟩
        rw [hs_eq] at hsa
        have h1 : (ka : ℝ) < (kb : ℝ) + 1 := lt_trans hsa.1 hsb.2
        have h2 : (kb : ℝ) < (ka : ℝ) + 1 := lt_trans hsb.1 hsa.2
        have h1n : ka < kb + 1 := by exact_mod_cast h1
        have h2n : kb < ka + 1 := by exact_mod_cast h2
        exact hne_ab (Prod.ext hi_eq (by omega))
      have hka_fin : ka < (L[ca]'hcaL).length := by rwa [← getD_eq_get L ca [] hcaL]
      have hkb_fin : kb < (L[cb]'hcbL).length := by rwa [← getD_eq_get L cb [] hcbL]
      have hmka2_fin : mask ca ((ka + 1) % (L[ca]'hcaL).length) = true := by
        rwa [← getD_eq_get L ca [] hcaL]
      have hmkb2_fin : mask cb ((kb + 1) % (L[cb]'hcbL).length) = true := by
        rwa [← getD_eq_get L cb [] hcbL]
      have hproj_ab_fin : projXY (plCurve (L[ca]'hcaL) sa) =
          projXY (plCurve (L[cb]'hcbL) sb) := by
        rw [← getD_eq_get L ca [] hcaL, ← getD_eq_get L cb [] hcbL, hxa_old, hxb_old]
      obtain ⟨hdet_ab, h3rd_ab⟩ :=
        hK3 ⟨ca, hcaL⟩ ⟨cb, hcbL⟩ ⟨ka, hka_fin⟩ ⟨kb, hkb_fin⟩
          hmka1 hmka2_fin hmkb1 hmkb2_fin sa hsa sb hsb hne_param_ab hproj_ab_fin
      dsimp only at hdet_ab h3rd_ab
      have hdet_ab_getD :
          det2D (projXY ((L.getD ca []).getD ((ka + 1) % (L.getD ca []).length) 0) -
                   projXY ((L.getD ca []).getD ka 0))
                (projXY ((L.getD cb []).getD ((kb + 1) % (L.getD cb []).length) 0) -
                   projXY ((L.getD cb []).getD kb 0)) ≠ 0 := by
        dsimp only [det2D]
        rw [getD_eq_get L ca [] hcaL, getD_eq_get L cb [] hcbL,
            getD_eq_get (L[ca]'hcaL) _ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt hka_fin)),
            getD_eq_get (L[ca]'hcaL) ka 0 hka_fin,
            getD_eq_get (L[cb]'hcbL) _ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt hkb_fin)),
            getD_eq_get (L[cb]'hcbL) kb 0 hkb_fin]
        exact hdet_ab
      have hx_combo_a : x =
          (1 - (sa - (ka : ℝ))) • projXY ((L.getD ca []).getD ka 0) +
            (sa - (ka : ℝ)) • projXY ((L.getD ca []).getD ((ka + 1) % (L.getD ca []).length) 0) := by
        rw [← hxa_old, plCurve_seg (L.getD ca []) ka (by have := hL'_len3 ca hcaL; omega) hkaL sa hsa_Ico,
            projXY_affine]
      have hx_combo_b : x =
          (1 - (sb - (kb : ℝ))) • projXY ((L.getD cb []).getD kb 0) +
            (sb - (kb : ℝ)) • projXY ((L.getD cb []).getD ((kb + 1) % (L.getD cb []).length) 0) := by
        rw [← hxb_old, plCurve_seg (L.getD cb []) kb (by have := hL'_len3 cb hcbL; omega) hkbL sb hsb_Ico,
            projXY_affine]
      have hmc2' : mask' cc ((kc + 1) % (L.getD cc []).length) = true := hlenc ▸ hmc2
      have hseg_c : x =
          (1 - (sc - (kc : ℝ))) • projXY ((L'.getD cc []).getD kc 0) +
            (sc - (kc : ℝ)) • projXY ((L'.getD cc []).getD ((kc + 1) % (L.getD cc []).length) 0) := by
        rw [← hxc, L'_curve_seg cc hcc' kc hkcL sc hsc_Ico]
      by_cases hc_in : cc = c₀ ∧ kc = k_prev
      · rcases hc_in with ⟨hcc, hkc⟩
        rw [hcc, hkc] at hseg_c hmc1
        have hm_prev : mask c₀ k_prev = true :=
          (hmask'_old c₀ k_prev (fun h => hk_prev_ne_k0 h.2)).mp hmc1
        have hp_prev : (L'.getD c₀ []).getD k_prev 0 = P₀.getD k_prev 0 :=
          hL'_vert_old c₀ hc₀ k_prev hk_prev_lt (fun h => hk_prev_ne_k0 h.2)
        have hsucc_eq : (k_prev + 1) % (L.getD c₀ []).length = k₀ := hk_prev_succ
        rw [hp_prev, hsucc_eq, hL'_vert_new] at hseg_c
        change x = (1 - (sc - (k_prev : ℝ))) • a_prev + (sc - (k_prev : ℝ)) • q_star at hseg_c
        have hx_ne_prev : x ≠ a_prev := by
          intro hxeq
          have hk_p_fin : k_prev < (L[c₀]'hc₀).length := by rwa [← getD_eq_get L c₀ [] hc₀]
          have hproj_v : projXY ((L[c₀]'hc₀)[k_prev]'hk_p_fin) =
              projXY (plCurve (L[ca]'hcaL) sa) := by
            rw [← getD_eq_get L ca [] hcaL, hxa_old, hxeq,
                ← getD_eq_get _ k_prev 0 hk_p_fin, ← getD_eq_get L c₀ [] hc₀]
          have hsa_eq :=
            (hK2 ⟨c₀, hc₀⟩ ⟨k_prev, hk_p_fin⟩ hm_prev ⟨ca, hcaL⟩ ⟨ka, hka_fin⟩ hmka1 hmka2_fin sa hsa_Ico hproj_v).2
          dsimp only at hsa_eq
          rw [hsa_eq] at hsa
          have h1 : ka < k_prev := by exact_mod_cast hsa.1
          have h2 : k_prev < ka + 1 := by exact_mod_cast hsa.2
          omega
        have hdet_ne :=
          (hA5 ca hcaL ka hkaL cb hcbL kb hkbL
            hmka1 hmka2 hmkb1 hmkb2 hdet_ab_getD x
            ⟨sa - (ka : ℝ), sb - (kb : ℝ), hx_combo_a, hx_combo_b⟩).1 hm_prev hx_ne_prev
        have hdet0 : det2D (x - a_prev) (q_star - a_prev) = 0 := by
          rw [hseg_c]
          dsimp only [det2D]
          simp [smul_eq_mul]
          ring
        exact hdet_ne hdet0
      · by_cases hc_out : cc = c₀ ∧ kc = k₀
        · rcases hc_out with ⟨hcc, hkc⟩
          rw [hcc, hkc] at hseg_c hmc2'
          have hm_next : mask c₀ k_next = true :=
            (hmask'_old c₀ k_next (fun h => hk_next_ne_k0 h.2)).mp hmc2'
          have hp_next : (L'.getD c₀ []).getD ((k₀ + 1) % (L.getD c₀ []).length) 0 = P₀.getD k_next 0 :=
            hL'_vert_old c₀ hc₀ k_next hk_next_lt (fun h => hk_next_ne_k0 h.2)
          rw [hL'_vert_new, hp_next] at hseg_c
          change x = (1 - (sc - (k₀ : ℝ))) • q_star + (sc - (k₀ : ℝ)) • a_next at hseg_c
          have hx_ne_next : x ≠ a_next := by
            intro hxeq
            have hk_n_fin : k_next < (L[c₀]'hc₀).length := by rwa [← getD_eq_get L c₀ [] hc₀]
            have hproj_v : projXY ((L[c₀]'hc₀)[k_next]'hk_n_fin) =
                projXY (plCurve (L[ca]'hcaL) sa) := by
              rw [← getD_eq_get L ca [] hcaL, hxa_old, hxeq,
                  ← getD_eq_get _ k_next 0 hk_n_fin, ← getD_eq_get L c₀ [] hc₀]
            have hsa_eq :=
              (hK2 ⟨c₀, hc₀⟩ ⟨k_next, hk_n_fin⟩ hm_next ⟨ca, hcaL⟩ ⟨ka, hka_fin⟩ hmka1 hmka2_fin sa hsa_Ico hproj_v).2
            dsimp only at hsa_eq
            rw [hsa_eq] at hsa
            have h1 : ka < k_next := by exact_mod_cast hsa.1
            have h2 : k_next < ka + 1 := by exact_mod_cast hsa.2
            omega
          have hdet_ne :=
            (hA5 ca hcaL ka hkaL cb hcbL kb hkbL
              hmka1 hmka2 hmkb1 hmkb2 hdet_ab_getD x
              ⟨sa - (ka : ℝ), sb - (kb : ℝ), hx_combo_a, hx_combo_b⟩).2 hm_next hx_ne_next
          have hdet0 : det2D (x - a_next) (q_star - a_next) = 0 := by
            rw [hseg_c]
            dsimp only [det2D]
            simp [smul_eq_mul]
            ring
          exact hdet_ne hdet0
        · obtain ⟨hmkc1, hmkc2, _, _, hcurv_c⟩ :=
            old_edge_props cc hccL kc hkcL hmc1 hmc2' hc_in hc_out
          have hkc_fin : kc < (L[cc]'hccL).length := by rwa [← getD_eq_get L cc [] hccL]
          have hmkc2_fin : mask cc ((kc + 1) % (L[cc]'hccL).length) = true := by
            rwa [← getD_eq_get L cc [] hccL]
          have hproj_ca_fin : projXY (plCurve (L[cc]'hccL) sc) =
              projXY (plCurve (L[ca]'hcaL) sa) := by
            rw [← getD_eq_get L cc [] hccL, ← hcurv_c sc hsc_Ico,
                getD_eq_get L' cc [] hcc', hxc,
                ← getD_eq_get L ca [] hcaL, hxa_old]
          rcases h3rd_ab ⟨cc, hccL⟩ ⟨kc, hkc_fin⟩ hmkc1 hmkc2_fin sc hsc_Ico hproj_ca_fin with
            ⟨hjc_eq, hsc_eq⟩ | ⟨hjc_eq, hsc_eq⟩
          · have hcc_eq : cc = ca := congrArg (fun u : Fin L.length => u.val) hjc_eq
            rw [hsc_eq] at hsc
            have h1 : (ka : ℝ) < (kc : ℝ) + 1 := lt_trans hsa.1 hsc.2
            have h2 : (kc : ℝ) < (ka : ℝ) + 1 := lt_trans hsc.1 hsa.2
            have h1n : ka < kc + 1 := by exact_mod_cast h1
            have h2n : kc < ka + 1 := by exact_mod_cast h2
            exact hne_ca (Prod.ext hcc_eq (by omega))
          · have hcc_eq : cc = cb := congrArg (fun u : Fin L.length => u.val) hjc_eq
            rw [hsc_eq] at hsc
            have h1 : (kb : ℝ) < (kc : ℝ) + 1 := lt_trans hsb.1 hsc.2
            have h2 : (kc : ℝ) < (kb : ℝ) + 1 := lt_trans hsc.1 hsb.2
            have h1n : kb < kc + 1 := by exact_mod_cast h1
            have h2n : kc < kb + 1 := by exact_mod_cast h2
            exact hne_cb (Prod.ext hcc_eq (by omega))

    
    have two_new_impossible :
        ∀ (ca : ℕ) (hca' : ca < L'.length) (ka : ℕ) (hka' : ka < (L'[ca]'hca').length)
          (cb : ℕ) (hcb' : cb < L'.length) (kb : ℕ) (hkb' : kb < (L'[cb]'hcb').length)
          (sa sb : ℝ),
          mask' ca ka = true →
          mask' ca ((ka + 1) % (L'[ca]'hca').length) = true →
          ((ca = c₀ ∧ ka = k_prev) ∨ (ca = c₀ ∧ ka = k₀)) →
          mask' cb kb = true →
          mask' cb ((kb + 1) % (L'[cb]'hcb').length) = true →
          ((cb = c₀ ∧ kb = k_prev) ∨ (cb = c₀ ∧ kb = k₀)) →
          (ca, ka) ≠ (cb, kb) →
          sa ∈ Set.Ioo (ka : ℝ) ((ka : ℝ) + 1) →
          sb ∈ Set.Ioo (kb : ℝ) ((kb : ℝ) + 1) →
          projXY (plCurve (L'[ca]'hca') sa) =
            projXY (plCurve (L'[cb]'hcb') sb) →
          False := by
      intro ca hca' ka hka' cb hcb' kb hkb' sa sb hma1 hma2 hnew_a hmb1 hmb2 hnew_b hne_ab hsa hsb hxy
      have hlena : (L'[ca]'hca').length = (L.getD ca []).length := L'_comp_len_eq ca hca'
      have hlenb : (L'[cb]'hcb').length = (L.getD cb []).length := L'_comp_len_eq cb hcb'
      have hkaL : ka < (L.getD ca []).length := hlena ▸ hka'
      have hkbL : kb < (L.getD cb []).length := hlenb ▸ hkb'
      rw [L'_curve_seg ca hca' ka hkaL sa ⟨le_of_lt hsa.1, hsa.2⟩,
          L'_curve_seg cb hcb' kb hkbL sb ⟨le_of_lt hsb.1, hsb.2⟩] at hxy
      have hma2' : mask' ca ((ka + 1) % (L.getD ca []).length) = true := hlena ▸ hma2
      have hmb2' : mask' cb ((kb + 1) % (L.getD cb []).length) = true := hlenb ▸ hmb2
      rcases hnew_a with ⟨hca, hka⟩ | ⟨hca, hka⟩ <;>
        rcases hnew_b with ⟨hcb, hkb⟩ | ⟨hcb, hkb⟩
      · exact hne_ab (Prod.ext (hca.trans hcb.symm) (hka.trans hkb.symm))
      · rw [hca, hka] at hma1
        rw [hka] at hsa
        rw [hcb, hkb] at hmb2'
        rw [hkb] at hsb
        rw [hca, hka, hcb, hkb] at hxy
        have hm_prev : mask c₀ k_prev = true :=
          (hmask'_old c₀ k_prev (fun h => hk_prev_ne_k0 h.2)).mp hma1
        have hm_next : mask c₀ k_next = true :=
          (hmask'_old c₀ k_next (fun h => hk_next_ne_k0 h.2)).mp hmb2'
        have hp_prev : (L'.getD c₀ []).getD k_prev 0 = P₀.getD k_prev 0 :=
          hL'_vert_old c₀ hc₀ k_prev hk_prev_lt (fun h => hk_prev_ne_k0 h.2)
        have hp_next : (L'.getD c₀ []).getD ((k₀ + 1) % (L.getD c₀ []).length) 0 = P₀.getD k_next 0 :=
          hL'_vert_old c₀ hc₀ k_next hk_next_lt (fun h => hk_next_ne_k0 h.2)
        have hsucc_eq : (k_prev + 1) % (L.getD c₀ []).length = k₀ := hk_prev_succ
        rw [hp_prev, hsucc_eq, hL'_vert_new, hp_next] at hxy
        exact open_wedge_disjoint (sa - (k_prev : ℝ)) (sb - (k₀ : ℝ)) hm_prev hm_next
          ⟨by linarith [hsa.1], by linarith [hsa.2]⟩
          ⟨by linarith [hsb.1], by linarith [hsb.2]⟩ hxy
      · rw [hca, hka] at hma2'
        rw [hka] at hsa
        rw [hcb, hkb] at hmb1
        rw [hkb] at hsb
        rw [hca, hka, hcb, hkb] at hxy
        have hm_next : mask c₀ k_next = true :=
          (hmask'_old c₀ k_next (fun h => hk_next_ne_k0 h.2)).mp hma2'
        have hm_prev : mask c₀ k_prev = true :=
          (hmask'_old c₀ k_prev (fun h => hk_prev_ne_k0 h.2)).mp hmb1
        have hp_prev : (L'.getD c₀ []).getD k_prev 0 = P₀.getD k_prev 0 :=
          hL'_vert_old c₀ hc₀ k_prev hk_prev_lt (fun h => hk_prev_ne_k0 h.2)
        have hp_next : (L'.getD c₀ []).getD ((k₀ + 1) % (L.getD c₀ []).length) 0 = P₀.getD k_next 0 :=
          hL'_vert_old c₀ hc₀ k_next hk_next_lt (fun h => hk_next_ne_k0 h.2)
        have hsucc_eq : (k_prev + 1) % (L.getD c₀ []).length = k₀ := hk_prev_succ
        rw [hp_prev, hsucc_eq, hL'_vert_new, hp_next] at hxy
        exact open_wedge_disjoint (sb - (k_prev : ℝ)) (sa - (k₀ : ℝ)) hm_prev hm_next
          ⟨by linarith [hsb.1], by linarith [hsb.2]⟩
          ⟨by linarith [hsa.1], by linarith [hsa.2]⟩ hxy.symm
      · exact hne_ab (Prod.ext (hca.trans hcb.symm) (hka.trans hkb.symm))

    
    have new_old_det :
        ∀ (cN : ℕ) (hcN' : cN < L'.length) (kN : ℕ) (hkN' : kN < (L'[cN]'hcN').length)
          (cO : ℕ) (hcO' : cO < L'.length) (kO : ℕ) (hkO' : kO < (L'[cO]'hcO').length),
          mask' cN kN = true →
          mask' cN ((kN + 1) % (L'[cN]'hcN').length) = true →
          ((cN = c₀ ∧ kN = k_prev) ∨ (cN = c₀ ∧ kN = k₀)) →
          mask' cO kO = true →
          mask' cO ((kO + 1) % (L'[cO]'hcO').length) = true →
          ¬ (cO = c₀ ∧ kO = k_prev) →
          ¬ (cO = c₀ ∧ kO = k₀) →
          let PN := L'[cN]'hcN'
          let PO := L'[cO]'hcO'
          let dN := projXY (PN[(kN + 1) % PN.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hkN'))) -
                    projXY (PN[kN]'hkN')
          let dO := projXY (PO[(kO + 1) % PO.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hkO'))) -
                    projXY (PO[kO]'hkO')
          det2D dN dO ≠ 0 := by
      intro cN hcN' kN hkN' cO hcO' kO hkO' hmN1 hmN2 hnewN hmO1 hmO2 hno_prev hno_k0
      dsimp only
      have hcOL : cO < L.length := hL'_len ▸ hcO'
      have hlenN : (L'[cN]'hcN').length = (L.getD cN []).length := L'_comp_len_eq cN hcN'
      have hlenO : (L'[cO]'hcO').length = (L.getD cO []).length := L'_comp_len_eq cO hcO'
      have hkOL : kO < (L.getD cO []).length := hlenO ▸ hkO'
      obtain ⟨hmkO1, hmkO2, hvO1, hvO2, _⟩ :=
        old_edge_props cO hcOL kO hkOL hmO1 (hlenO ▸ hmO2) hno_prev hno_k0
      rw [L'_edge_vec cN hcN' kN hkN', L'_edge_vec cO hcO' kO hkO', hvO1, hvO2]
      have hmN2' : mask' cN ((kN + 1) % (L.getD cN []).length) = true := hlenN ▸ hmN2
      rcases hnewN with ⟨hcN, hkN⟩ | ⟨hcN, hkN⟩
      · rw [hcN, hkN] at hmN1 ⊢
        have hm_prev : mask c₀ k_prev = true :=
          (hmask'_old c₀ k_prev (fun h => hk_prev_ne_k0 h.2)).mp hmN1
        have hp_prev : (L'.getD c₀ []).getD k_prev 0 = P₀.getD k_prev 0 :=
          hL'_vert_old c₀ hc₀ k_prev hk_prev_lt (fun h => hk_prev_ne_k0 h.2)
        have hsucc_eq : (k_prev + 1) % (L.getD c₀ []).length = k₀ := hk_prev_succ
        rw [hp_prev, hsucc_eq, hL'_vert_new]
        have hne := (hA4 cO hcOL kO hkOL hmkO1 hmkO2).1 hm_prev
        intro h0
        apply hne
        dsimp only [det2D] at h0 ⊢
        linarith
      · rw [hcN, hkN] at hmN2' ⊢
        have hm_next : mask c₀ k_next = true :=
          (hmask'_old c₀ k_next (fun h => hk_next_ne_k0 h.2)).mp hmN2'
        have hp_next : (L'.getD c₀ []).getD ((k₀ + 1) % (L.getD c₀ []).length) 0 = P₀.getD k_next 0 :=
          hL'_vert_old c₀ hc₀ k_next hk_next_lt (fun h => hk_next_ne_k0 h.2)
        rw [hL'_vert_new, hp_next]
        have hne := (hA4 cO hcOL kO hkOL hmkO1 hmkO2).2 hm_next
        intro h0
        apply hne
        dsimp only [det2D] at h0 ⊢
        simp only [Prod.fst_sub, Prod.snd_sub] at h0 ⊢
        linarith

    
    refine ⟨hK1', hK2', ?_⟩
    rintro ⟨c₁, hc₁'⟩ ⟨c₂, hc₂'⟩ ⟨k₁, hk₁'⟩ ⟨k₂, hk₂'⟩ hm₁_a hm₁_b hm₂_a hm₂_b s₁ hs₁ s₂ hs₂ hne_12 hproj_12
    dsimp only at hm₁_a hm₁_b hm₂_a hm₂_b hs₁ hs₂ hne_12 hproj_12 ⊢
    have hc₁L : c₁ < L.length := hL'_len ▸ hc₁'
    have hc₂L : c₂ < L.length := hL'_len ▸ hc₂'
    have hlen₁ : (L'[c₁]'hc₁').length = (L.getD c₁ []).length := L'_comp_len_eq c₁ hc₁'
    have hlen₂ : (L'[c₂]'hc₂').length = (L.getD c₂ []).length := L'_comp_len_eq c₂ hc₂'
    have hk₁L : k₁ < (L.getD c₁ []).length := hlen₁ ▸ hk₁'
    have hk₂L : k₂ < (L.getD c₂ []).length := hlen₂ ▸ hk₂'
    have hne_edge_12 : (c₁, k₁) ≠ (c₂, k₂) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have hproj_seg := hproj_12
      rw [L'_curve_seg c₁ hc₁' k₁ hk₁L s₁ ⟨le_of_lt hs₁.1, hs₁.2⟩,
          L'_curve_seg c₁ hc₁' k₁ hk₁L s₂ ⟨le_of_lt hs₂.1, hs₂.2⟩] at hproj_seg
      have hα_eq := seg_inj (edge_endpts_ne c₁ hc₁' k₁ hk₁' hm₁_a hm₁_b) hproj_seg
      exact hne_12 (Prod.ext rfl (by linarith))

    refine ⟨?_, ?_⟩
    · 
      change det2D _ _ ≠ 0
      by_cases hnew1 : (c₁ = c₀ ∧ k₁ = k_prev) ∨ (c₁ = c₀ ∧ k₁ = k₀)
      · by_cases hnew2 : (c₂ = c₀ ∧ k₂ = k_prev) ∨ (c₂ = c₀ ∧ k₂ = k₀)
        · exfalso
          exact two_new_impossible c₁ hc₁' k₁ hk₁' c₂ hc₂' k₂ hk₂' s₁ s₂
            hm₁_a hm₁_b hnew1 hm₂_a hm₂_b hnew2 hne_edge_12 hs₁ hs₂ hproj_12
        · exact new_old_det c₁ hc₁' k₁ hk₁' c₂ hc₂' k₂ hk₂' hm₁_a hm₁_b hnew1 hm₂_a hm₂_b
            (fun h => hnew2 (Or.inl h)) (fun h => hnew2 (Or.inr h))
      · by_cases hnew2 : (c₂ = c₀ ∧ k₂ = k_prev) ∨ (c₂ = c₀ ∧ k₂ = k₀)
        · have hsym := new_old_det c₂ hc₂' k₂ hk₂' c₁ hc₁' k₁ hk₁' hm₂_a hm₂_b hnew2 hm₁_a hm₁_b
            (fun h => hnew1 (Or.inl h)) (fun h => hnew1 (Or.inr h))
          intro h0
          apply hsym
          dsimp only [det2D] at h0 ⊢
          linarith
        · obtain ⟨hmk1_a, hmk1_b, hv1_a, hv1_b, hcurv1⟩ :=
            old_edge_props c₁ hc₁L k₁ hk₁L hm₁_a (hlen₁ ▸ hm₁_b)
              (fun h => hnew1 (Or.inl h)) (fun h => hnew1 (Or.inr h))
          obtain ⟨hmk2_a, hmk2_b, hv2_a, hv2_b, hcurv2⟩ :=
            old_edge_props c₂ hc₂L k₂ hk₂L hm₂_a (hlen₂ ▸ hm₂_b)
              (fun h => hnew2 (Or.inl h)) (fun h => hnew2 (Or.inr h))
          have hk₁_fin : k₁ < (L[c₁]'hc₁L).length := by rwa [← getD_eq_get L c₁ [] hc₁L]
          have hk₂_fin : k₂ < (L[c₂]'hc₂L).length := by rwa [← getD_eq_get L c₂ [] hc₂L]
          have hmk1_b_fin : mask c₁ ((k₁ + 1) % (L[c₁]'hc₁L).length) = true := by
            rwa [← getD_eq_get L c₁ [] hc₁L]
          have hmk2_b_fin : mask c₂ ((k₂ + 1) % (L[c₂]'hc₂L).length) = true := by
            rwa [← getD_eq_get L c₂ [] hc₂L]
          have hproj_old : projXY (plCurve (L[c₁]'hc₁L) s₁) =
              projXY (plCurve (L[c₂]'hc₂L) s₂) := by
            rw [← getD_eq_get L c₁ [] hc₁L, ← hcurv1 s₁ ⟨le_of_lt hs₁.1, hs₁.2⟩,
                getD_eq_get L' c₁ [] hc₁', hproj_12,
                ← getD_eq_get L' c₂ [] hc₂', hcurv2 s₂ ⟨le_of_lt hs₂.1, hs₂.2⟩,
                getD_eq_get L c₂ [] hc₂L]
          have hdet_old := (hK3 ⟨c₁, hc₁L⟩ ⟨c₂, hc₂L⟩ ⟨k₁, hk₁_fin⟩ ⟨k₂, hk₂_fin⟩
            hmk1_a hmk1_b_fin hmk2_a hmk2_b_fin s₁ hs₁ s₂ hs₂ hne_12 hproj_old).1
          dsimp only at hdet_old
          rw [L'_edge_vec c₁ hc₁' k₁ hk₁', L'_edge_vec c₂ hc₂' k₂ hk₂',
              hv1_a, hv1_b, hv2_a, hv2_b,
              getD_eq_get L c₁ [] hc₁L, getD_eq_get L c₂ [] hc₂L,
              getD_eq_get (L[c₁]'hc₁L) _ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt hk₁_fin)),
              getD_eq_get (L[c₁]'hc₁L) k₁ 0 hk₁_fin,
              getD_eq_get (L[c₂]'hc₂L) _ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt hk₂_fin)),
              getD_eq_get (L[c₂]'hc₂L) k₂ 0 hk₂_fin]
          exact hdet_old

    · 
      rintro ⟨c₃, hc₃'⟩ ⟨k₃, hk₃'⟩ hm₃_a hm₃_b s₃ hs₃ hproj_31
      dsimp only at hm₃_a hm₃_b hs₃ hproj_31 ⊢
      have hs₃_gt : (k₃ : ℝ) < s₃ := by
        by_contra hle
        have hs₃_eq : s₃ = (k₃ : ℝ) := le_antisymm (not_lt.mp hle) hs₃.1
        subst hs₃_eq
        rw [L'_curve_nat c₃ hc₃' k₃ hk₃'] at hproj_31
        have hs₁_eq :=
          (hK2' ⟨c₃, hc₃'⟩ ⟨k₃, hk₃'⟩ hm₃_a ⟨c₁, hc₁'⟩ ⟨k₁, hk₁'⟩ hm₁_a hm₁_b s₁ ⟨le_of_lt hs₁.1, hs₁.2⟩ hproj_31).2
        dsimp only at hs₁_eq
        rw [hs₁_eq] at hs₁
        have h1 : k₁ < k₃ := by exact_mod_cast hs₁.1
        have h2 : k₃ < k₁ + 1 := by exact_mod_cast hs₁.2
        omega
      have hs₃_Ioo : s₃ ∈ Set.Ioo (k₃ : ℝ) ((k₃ : ℝ) + 1) := ⟨hs₃_gt, hs₃.2⟩
      by_cases heq_31 : (c₃, k₃) = (c₁, k₁)
      · left
        rcases Prod.mk.inj heq_31 with ⟨rfl, rfl⟩
        have hproj_seg := hproj_31
        rw [L'_curve_seg c₃ hc₃' k₃ hk₁L s₃ hs₃,
            L'_curve_seg c₃ hc₃' k₃ hk₁L s₁ ⟨le_of_lt hs₁.1, hs₁.2⟩] at hproj_seg
        have hα_eq := seg_inj (edge_endpts_ne c₃ hc₃' k₃ hk₁' hm₁_a hm₁_b) hproj_seg
        exact ⟨rfl, by linarith⟩
      · by_cases heq_32 : (c₃, k₃) = (c₂, k₂)
        · right
          rcases Prod.mk.inj heq_32 with ⟨rfl, rfl⟩
          have hproj_seg : projXY (plCurve (L'[c₃]'hc₃') s₃) =
              projXY (plCurve (L'[c₃]'hc₂') s₂) := hproj_31.trans hproj_12
          rw [L'_curve_seg c₃ hc₃' k₃ hk₂L s₃ hs₃,
              L'_curve_seg c₃ hc₂' k₃ hk₂L s₂ ⟨le_of_lt hs₂.1, hs₂.2⟩] at hproj_seg
          have hα_eq := seg_inj (edge_endpts_ne c₃ hc₂' k₃ hk₂' hm₂_a hm₂_b) hproj_seg
          exact ⟨rfl, by linarith⟩
        · exfalso
          let x := projXY (plCurve (L'[c₁]'hc₁') s₁)
          have hx1 : projXY (plCurve (L'[c₁]'hc₁') s₁) = x := rfl
          have hx2 : projXY (plCurve (L'[c₂]'hc₂') s₂) = x := hproj_12.symm
          have hx3 : projXY (plCurve (L'[c₃]'hc₃') s₃) = x := hproj_31
          by_cases hnew1 : (c₁ = c₀ ∧ k₁ = k_prev) ∨ (c₁ = c₀ ∧ k₁ = k₀)
          · by_cases hnew2 : (c₂ = c₀ ∧ k₂ = k_prev) ∨ (c₂ = c₀ ∧ k₂ = k₀)
            · exact two_new_impossible c₁ hc₁' k₁ hk₁' c₂ hc₂' k₂ hk₂' s₁ s₂
                hm₁_a hm₁_b hnew1 hm₂_a hm₂_b hnew2 hne_edge_12 hs₁ hs₂ hproj_12
            · by_cases hnew3 : (c₃ = c₀ ∧ k₃ = k_prev) ∨ (c₃ = c₀ ∧ k₃ = k₀)
              · exact two_new_impossible c₃ hc₃' k₃ hk₃' c₁ hc₁' k₁ hk₁' s₃ s₁
                  hm₃_a hm₃_b hnew3 hm₁_a hm₁_b hnew1 heq_31 hs₃_Ioo hs₁ hproj_31
              · exact two_old_forbid_third
                  c₂ hc₂' k₂ hk₂' c₃ hc₃' k₃ hk₃' c₁ hc₁' k₁ hk₁' s₂ s₃ s₁ x
                  hm₂_a hm₂_b (fun h => hnew2 (Or.inl h)) (fun h => hnew2 (Or.inr h))
                  hm₃_a hm₃_b (fun h => hnew3 (Or.inl h)) (fun h => hnew3 (Or.inr h))
                  hm₁_a hm₁_b (Ne.symm heq_32) hne_edge_12 (Ne.symm heq_31)
                  hs₂ hs₃_Ioo hs₁ hx2 hx3 hx1
          · by_cases hnew2 : (c₂ = c₀ ∧ k₂ = k_prev) ∨ (c₂ = c₀ ∧ k₂ = k₀)
            · by_cases hnew3 : (c₃ = c₀ ∧ k₃ = k_prev) ∨ (c₃ = c₀ ∧ k₃ = k₀)
              · exact two_new_impossible c₃ hc₃' k₃ hk₃' c₂ hc₂' k₂ hk₂' s₃ s₂
                  hm₃_a hm₃_b hnew3 hm₂_a hm₂_b hnew2 heq_32 hs₃_Ioo hs₂ (hproj_31.trans hproj_12)
              · exact two_old_forbid_third
                  c₁ hc₁' k₁ hk₁' c₃ hc₃' k₃ hk₃' c₂ hc₂' k₂ hk₂' s₁ s₃ s₂ x
                  hm₁_a hm₁_b (fun h => hnew1 (Or.inl h)) (fun h => hnew1 (Or.inr h))
                  hm₃_a hm₃_b (fun h => hnew3 (Or.inl h)) (fun h => hnew3 (Or.inr h))
                  hm₂_a hm₂_b (Ne.symm heq_31) (Ne.symm hne_edge_12) (Ne.symm heq_32)
                  hs₁ hs₃_Ioo hs₂ hx1 hx3 hx2
            · exact two_old_forbid_third
                c₁ hc₁' k₁ hk₁' c₂ hc₂' k₂ hk₂' c₃ hc₃' k₃ hk₃' s₁ s₂ s₃ x
                hm₁_a hm₁_b (fun h => hnew1 (Or.inl h)) (fun h => hnew1 (Or.inr h))
                hm₂_a hm₂_b (fun h => hnew2 (Or.inl h)) (fun h => hnew2 (Or.inr h))
                hm₃_a hm₃_b hne_edge_12 heq_31 heq_32
                hs₁ hs₂ hs₃_Ioo hx1 hx2 hx3

  
  let unkeptCompCount : List R3 → (ℕ → Bool) → ℕ :=
    fun P mc => ((List.range P.length).filter (fun k => !mc k)).length
  let unkeptMaskCount : List (List R3) → (ℕ → ℕ → Bool) → ℕ :=
    fun L mask => ((List.range L.length).map (fun c => unkeptCompCount (L.getD c []) (mask c))).sum

  have nodup_range : ∀ n : ℕ, (List.range n).Nodup := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [List.range_succ, List.nodup_append]
        refine ⟨ih, by simp, ?_⟩
        intro a ha b hb hab
        simp at ha hb
        omega

  have filter_dec_nodup : ∀ (xs : List ℕ) (x₀ : ℕ) (p p' : ℕ → Bool),
      xs.Nodup →
      x₀ ∈ xs →
      p x₀ = true →
      p' x₀ = false →
      (∀ x ∈ xs, x ≠ x₀ → p' x = p x) →
      (xs.filter p').length + 1 = (xs.filter p).length := by
    intro xs x₀ p p' hnd hx₀ hp₀ hp'₀ hother
    induction xs with
    | nil => cases hx₀
    | cons hd tl ih =>
        obtain ⟨hnot_mem, hnd_tl⟩ := List.nodup_cons.mp hnd
        rcases List.mem_cons.mp hx₀ with rfl | hmem_tl
        · have hcongr : tl.filter p' = tl.filter p := by
            apply List.filter_congr
            intro x hx
            exact hother x (List.mem_cons_of_mem _ hx) (fun heq => hnot_mem (heq ▸ hx))
          simp [hp₀, hp'₀, hcongr]
        · have hne : hd ≠ x₀ := fun heq => hnot_mem (heq ▸ hmem_tl)
          have hhd_eq : p' hd = p hd := hother hd List.mem_cons_self hne
          have htl_dec := ih hnd_tl hmem_tl (fun x hx => hother x (List.mem_cons_of_mem _ hx))
          cases hphd : p hd <;> simp [hhd_eq, hphd, ← htl_dec]

  have sum_dec_nodup : ∀ (cs : List ℕ) (c₀ : ℕ) (f f' : ℕ → ℕ),
      cs.Nodup →
      c₀ ∈ cs →
      f' c₀ + 1 = f c₀ →
      (∀ c ∈ cs, c ≠ c₀ → f' c = f c) →
      (cs.map f').sum + 1 = (cs.map f).sum := by
    intro cs c₀ f f' hnd hc₀ hf₀ hother
    induction cs with
    | nil => cases hc₀
    | cons hd tl ih =>
        obtain ⟨hnot_mem, hnd_tl⟩ := List.nodup_cons.mp hnd
        rcases List.mem_cons.mp hc₀ with rfl | hmem_tl
        · have hcongr : tl.map f' = tl.map f := by
            apply List.map_congr_left
            intro c hc
            exact hother c (List.mem_cons_of_mem _ hc) (fun heq => hnot_mem (heq ▸ hc))
          simp only [List.map_cons, List.sum_cons, hcongr]
          omega
        · have hne : hd ≠ c₀ := fun heq => hnot_mem (heq ▸ hmem_tl)
          have hhd_eq : f' hd = f hd := hother hd List.mem_cons_self hne
          have htl_dec := ih hnd_tl hmem_tl (fun c hc => hother c (List.mem_cons_of_mem _ hc))
          simp only [List.map_cons, List.sum_cons, hhd_eq]
          omega

  have ico_nat_bin : ∀ {n : ℕ}, 1 ≤ n → ∀ s ∈ Set.Ico (0 : ℝ) (n : ℝ),
      ∃ k < n, s ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1) := by
    intro n _ s hs
    let m : ℤ := Int.floor s
    have hm0 : 0 ≤ m := Int.floor_nonneg.mpr hs.1
    have hmn : m < (n : ℤ) := Int.floor_lt.mpr hs.2
    let k : ℕ := m.toNat
    have hkm : (k : ℤ) = m := Int.toNat_of_nonneg hm0
    have hkn : k < n := by omega
    have hkr : (k : ℝ) = (m : ℝ) := by exact_mod_cast hkm
    refine ⟨k, hkn, ?_, ?_⟩
    · rw [hkr]; exact Int.floor_le s
    · rw [hkr]; exact Int.lt_floor_add_one s

  have all_kept_regular : ∀ (L : List (List R3)) (mask : ℕ → ℕ → Bool),
      unkeptMaskCount L mask = 0 →
      IsEmbeddedPolygonalLink L →
      RelRegularMask L mask →
      IsRegularPolygonalLink L := by
    intro L mask hzero hEmb ⟨hK1, hK2, hK3⟩
    have hAllTrue : ∀ i : Fin L.length, ∀ k : Fin (L[i.val]'i.isLt).length,
        mask i.val k.val = true := by
      intro i k
      have hsum := List.sum_eq_zero_iff.mp hzero
      have hcomp0 : unkeptCompCount (L.getD i.val []) (mask i.val) = 0 :=
        hsum _ (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)
      have hnil : (List.range (L.getD i.val []).length).filter (fun idx => !mask i.val idx) = [] :=
        List.length_eq_zero_iff.mp hcomp0
      have hk_range : k.val ∈ List.range (L.getD i.val []).length := by
        rw [getD_eq_get L i.val [] i.isLt, List.mem_range]
        exact k.isLt
      have hnot := List.filter_eq_nil_iff.mp hnil k.val hk_range
      cases hmk : mask i.val k.val
      · simp [hmk] at hnot
      · rfl
    refine ⟨hEmb, ?_, ?_, ?_⟩
    · intro P hP k
      obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hP
      have hn3 : 3 ≤ (L[c]'hc).length := (hEmb.2.1 _ hP).1
      let i : Fin L.length := ⟨c, hc⟩
      let k_nxt : Fin (L[i.val]'i.isLt).length :=
        ⟨(k.val + 1) % (L[c]'hc).length, Nat.mod_lt _ (by omega)⟩
      intro heq
      have hk_eq := (hK1 i k_nxt (hAllTrue i k_nxt) i k (hAllTrue i k) heq).2
      exact succ_mod_ne_self (by omega) k.val k.isLt hk_eq
    · intro i k j s hs hproj
      have hn3 : 3 ≤ (L[j.val]'j.isLt).length := (hEmb.2.1 _ (List.getElem_mem j.isLt)).1
      obtain ⟨k₂, hk₂, hs_k₂⟩ := ico_nat_bin (by omega) s hs
      let k₂_fin : Fin (L[j.val]'j.isLt).length := ⟨k₂, hk₂⟩
      let k₂_nxt : Fin (L[j.val]'j.isLt).length :=
        ⟨(k₂ + 1) % (L[j.val]'j.isLt).length, Nat.mod_lt _ (by omega)⟩
      exact hK2 i k (hAllTrue i k) j k₂_fin (hAllTrue j k₂_fin) (hAllTrue j k₂_nxt) s hs_k₂ hproj
    · intro i₁ i₂ k₁ k₂ s₁ hs₁ s₂ hs₂ hne hproj
      let k₁_nxt : Fin (L[i₁.val]'i₁.isLt).length :=
        ⟨(k₁.val + 1) % (L[i₁.val]'i₁.isLt).length, Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt)⟩
      let k₂_nxt : Fin (L[i₂.val]'i₂.isLt).length :=
        ⟨(k₂.val + 1) % (L[i₂.val]'i₂.isLt).length, Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt)⟩
      obtain ⟨hdet, hloc⟩ :=
        hK3 i₁ i₂ k₁ k₂
          (hAllTrue i₁ k₁) (hAllTrue i₁ k₁_nxt)
          (hAllTrue i₂ k₂) (hAllTrue i₂ k₂_nxt)
          s₁ hs₁ s₂ hs₂ hne hproj
      refine ⟨hdet, ?_⟩
      intro i₃ s₃ hs₃ hproj₃
      have hn3 : 3 ≤ (L[i₃.val]'i₃.isLt).length := (hEmb.2.1 _ (List.getElem_mem i₃.isLt)).1
      obtain ⟨k₃, hk₃, hs_k₃⟩ := ico_nat_bin (by omega) s₃ hs₃
      let k₃_fin : Fin (L[i₃.val]'i₃.isLt).length := ⟨k₃, hk₃⟩
      let k₃_nxt : Fin (L[i₃.val]'i₃.isLt).length :=
        ⟨(k₃ + 1) % (L[i₃.val]'i₃.isLt).length, Nat.mod_lt _ (by omega)⟩
      exact hloc i₃ k₃_fin (hAllTrue i₃ k₃_fin) (hAllTrue i₃ k₃_nxt) s₃ hs_k₃ hproj₃

  
  intro polys r keep hr hBall hKeep
  have hInd : ∀ (d : ℕ) (L : List (List R3)) (mask : ℕ → ℕ → Bool),
      InPertBall polys r L →
      RelRegularMask L mask →
      (∀ c < polys.length, ∀ k < (polys.getD c []).length, keep c k = true → mask c k = true) →
      (∀ c < polys.length, ∀ k < (polys.getD c []).length,
        keep c k = true → (L.getD c []).getD k 0 = (polys.getD c []).getD k 0) →
      unkeptMaskCount L mask = d →
      ∃ polys_reg : List (List R3),
        InPertBall polys r polys_reg ∧
        (∀ c < polys.length, ∀ k < (polys.getD c []).length,
          keep c k = true → (polys_reg.getD c []).getD k 0 = (polys.getD c []).getD k 0) ∧
        IsRegularPolygonalLink polys_reg := by
    intro d
    induction d with
    | zero =>
        intro L mask hBL hMask _ hKeepEq hd
        exact ⟨L, hBL, hKeepEq, all_kept_regular L mask hd (hBall L hBL) hMask⟩
    | succ d ih =>
        intro L mask hBL hMask hKeepMask hKeepEq hd
        have hEmbL : IsEmbeddedPolygonalLink L := hBall L hBL
        have hLen3 : ∀ P ∈ L, 3 ≤ P.length := fun P hP => (hEmbL.2.1 P hP).1
        have hex_unkept : ∃ c₀ < L.length, ∃ k₀ < (L.getD c₀ []).length, mask c₀ k₀ = false := by
          by_contra hall
          have hall_true : ∀ c < L.length, ∀ k < (L.getD c []).length, mask c k = true := by
            intro c hc k hk
            cases hmc : mask c k
            · exfalso; exact hall ⟨c, hc, k, hk, hmc⟩
            · rfl
          have hzero : unkeptMaskCount L mask = 0 := by
            apply List.sum_eq_zero_iff.mpr
            intro x hx
            rcases List.mem_map.mp hx with ⟨c, hc_mem, rfl⟩
            have hc : c < L.length := List.mem_range.mp hc_mem
            apply List.length_eq_zero_iff.mpr
            apply List.filter_eq_nil_iff.mpr
            intro k hk_mem
            have hk : k < (L.getD c []).length := List.mem_range.mp hk_mem
            rw [hall_true c hc k hk]
            simp
          omega
        obtain ⟨c₀, hc₀, k₀, hk₀, hUnkept⟩ := hex_unkept
        let P₀ := L.getD c₀ []
        let n₀ := P₀.length
        let k_prev := (k₀ + n₀ - 1) % n₀
        let k_next := (k₀ + 1) % n₀
        let a_prev := projXY (P₀.getD k_prev 0)
        let a_next := projXY (P₀.getD k_next 0)
        let vertsOld : List (ℝ × ℝ) :=
          (List.range L.length).flatMap (fun c =>
            ((List.range (L.getD c []).length).filter (fun k => mask c k)).map
              (fun k => projXY ((L.getD c []).getD k 0)))
        let edgesOld : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
          (List.range L.length).flatMap (fun c =>
            let P := L.getD c []
            ((List.range P.length).filter (fun k => mask c k && mask c ((k + 1) % P.length))).map
              (fun k => (projXY (P.getD k 0), projXY (P.getD ((k + 1) % P.length) 0))))
        let anchors : List (ℝ × ℝ) := [a_prev, a_next]
        have hEdges_ne : ∀ e ∈ edgesOld, e.2 ≠ e.1 := by
          intro e he
          simp only [edgesOld, List.mem_flatMap, List.mem_map, List.mem_filter,
            List.mem_range, Bool.and_eq_true] at he
          rcases he with ⟨c, hc, k, ⟨hk, hmk1, hmk2⟩, rfl⟩
          intro heq
          have hP_mem : L[c]'hc ∈ L := List.getElem_mem hc
          have hn3 : 3 ≤ (L[c]'hc).length := hLen3 _ hP_mem
          have hk_fin : k < (L[c]'hc).length := by rwa [← getD_eq_get L c [] hc]
          have hk_nxt_fin : (k + 1) % (L[c]'hc).length < (L[c]'hc).length :=
            Nat.mod_lt _ (by omega)
          have hmk2_fin : mask c ((k + 1) % (L[c]'hc).length) = true := by
            rwa [← getD_eq_get L c [] hc]
          have heq_fin : projXY ((L[c]'hc)[(k + 1) % (L[c]'hc).length]'hk_nxt_fin) =
              projXY ((L[c]'hc)[k]'hk_fin) := by
            rw [← getD_eq_get _ _ 0 hk_nxt_fin, ← getD_eq_get _ k 0 hk_fin,
                ← getD_eq_get L c [] hc]
            exact heq
          have hk_eq := (hMask.1 ⟨c, hc⟩ ⟨(k + 1) % (L[c]'hc).length, hk_nxt_fin⟩ hmk2_fin
            ⟨c, hc⟩ ⟨k, hk_fin⟩ hmk1 heq_fin).2
          dsimp only at hk_eq
          exact succ_mod_ne_self (by omega) k hk_fin hk_eq
        let v₀ : R3 := (polys.getD c₀ []).getD k₀ 0
        obtain ⟨v_star, hv_norm, hN1, hN2, hN3, hN4, hN5⟩ :=
          rel_gp_2d_nudge v₀ r vertsOld edgesOld anchors hr hEdges_ne
        have mem_vertsOld : ∀ c < L.length, ∀ k < (L.getD c []).length,
            mask c k = true → projXY ((L.getD c []).getD k 0) ∈ vertsOld := by
          intro c hc k hk hmk
          exact List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc,
            List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_range.mpr hk, hmk⟩, rfl⟩⟩
        have mem_edgesOld : ∀ c < L.length, ∀ k < (L.getD c []).length,
            let P := L.getD c []
            mask c k = true → mask c ((k + 1) % P.length) = true →
            (projXY (P.getD k 0), projXY (P.getD ((k + 1) % P.length) 0)) ∈ edgesOld := by
          intro c hc k hk P hmk1 hmk2
          dsimp only [P] at hmk2
          exact List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc,
            List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_range.mpr hk,
              by rw [hmk1, hmk2]; rfl⟩, rfl⟩⟩
        have ha_prev_mem : a_prev ∈ anchors := by simp [anchors]
        have ha_next_mem : a_next ∈ anchors := by simp [anchors]
        let L' := L.set c₀ (P₀.set k₀ v_star)
        let mask' : ℕ → ℕ → Bool := fun c k => mask c k || decide (c = c₀ ∧ k = k₀)
        have hMask' : RelRegularMask L' mask' := by
          apply rel_regular_mask_step L mask c₀ k₀ v_star hLen3 hMask hc₀ hk₀ hUnkept
          dsimp only
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro c hc k hk hmk
            exact hN1 _ (mem_vertsOld c hc k hk hmk)
          · intro c hc k hk hmk1 hmk2
            exact hN2 _ (mem_edgesOld c hc k hk hmk1 hmk2)
          · intro c hc k hk hmk
            exact ⟨fun _ hu => hN3 a_prev ha_prev_mem _ (mem_vertsOld c hc k hk hmk) hu,
                   fun _ hu => hN3 a_next ha_next_mem _ (mem_vertsOld c hc k hk hmk) hu⟩
          · intro c hc k hk hmk1 hmk2
            exact ⟨fun _ => hN4 a_prev ha_prev_mem _ (mem_edgesOld c hc k hk hmk1 hmk2),
                   fun _ => hN4 a_next ha_next_mem _ (mem_edgesOld c hc k hk hmk1 hmk2)⟩
          · intro c₁ hc₁ k₁ hk₁ c₂ hc₂ k₂ hk₂ hm1a hm1b hm2a hm2b hΔ x hx
            exact ⟨fun _ hxa => hN5 a_prev ha_prev_mem _ (mem_edgesOld c₁ hc₁ k₁ hk₁ hm1a hm1b)
                     _ (mem_edgesOld c₂ hc₂ k₂ hk₂ hm2a hm2b) hΔ x hx hxa,
                   fun _ hxa => hN5 a_next ha_next_mem _ (mem_edgesOld c₁ hc₁ k₁ hk₁ hm1a hm1b)
                     _ (mem_edgesOld c₂ hc₂ k₂ hk₂ hm2a hm2b) hΔ x hx hxa⟩
        rcases hBL with ⟨hLenL, hCompLenL, hDistL⟩
        have hL'_len : L'.length = L.length := List.length_set
        have hL'_comp_getD : ∀ c < L.length,
            L'.getD c [] = if c = c₀ then P₀.set k₀ v_star else L.getD c [] := by
          intro c hc
          have hc' : c < L'.length := hL'_len ▸ hc
          rw [getD_eq_get L' c [] hc']
          dsimp only [L']
          by_cases hcc : c = c₀
          · subst hcc
            simp only [↓reduceIte]
            exact List.getElem_set_self hc'
          · simp only [hcc, ↓reduceIte]
            rw [List.getElem_set_ne (Ne.symm hcc), ← getD_eq_get L c [] hc]
        have hL'_comp_len : ∀ c < L.length, (L'.getD c []).length = (L.getD c []).length := by
          intro c hc
          rw [hL'_comp_getD c hc]
          split_ifs with hcc
          · subst hcc; exact List.length_set
          · rfl
        have hL'_vert : ∀ c < L.length, ∀ k < (L.getD c []).length,
            (L'.getD c []).getD k 0 =
              if c = c₀ ∧ k = k₀ then v_star else (L.getD c []).getD k 0 := by
          intro c hc k hk
          rw [hL'_comp_getD c hc]
          by_cases hcc : c = c₀
          · subst hcc
            simp only [↓reduceIte, true_and]
            have hk' : k < (P₀.set k₀ v_star).length := by rw [List.length_set]; exact hk
            rw [getD_eq_get _ k 0 hk']
            by_cases hkk : k = k₀
            · subst hkk
              simp only [↓reduceIte]
              exact List.getElem_set_self hk'
            · simp only [hkk, ↓reduceIte]
              rw [List.getElem_set_ne (Ne.symm hkk), ← getD_eq_get P₀ k 0 hk]
          · simp only [hcc, ↓reduceIte, false_and]
        have hBL' : InPertBall polys r L' := by
          refine ⟨hL'_len.trans hLenL, ?_, ?_⟩
          · intro c hc_p
            have hc : c < L.length := hLenL.symm ▸ hc_p
            exact (hL'_comp_len c hc).trans (hCompLenL c hc_p)
          · intro c hc_p k hk_p
            have hc : c < L.length := hLenL.symm ▸ hc_p
            have hk : k < (L.getD c []).length := (hCompLenL c hc_p).symm ▸ hk_p
            rw [hL'_vert c hc k hk]
            split_ifs with hck
            · rcases hck with ⟨hc_eq, hk_eq⟩
              rw [hc_eq, hk_eq]
              exact hv_norm
            · exact hDistL c hc_p k hk_p
        have hKeepMask' : ∀ c < polys.length, ∀ k < (polys.getD c []).length,
            keep c k = true → mask' c k = true := by
          intro c hc_p k hk_p hkp
          dsimp only [mask']
          rw [hKeepMask c hc_p k hk_p hkp]
          rfl
        have hKeepEq' : ∀ c < polys.length, ∀ k < (polys.getD c []).length,
            keep c k = true → (L'.getD c []).getD k 0 = (polys.getD c []).getD k 0 := by
          intro c hc_p k hk_p hkp
          have hc : c < L.length := hLenL.symm ▸ hc_p
          have hk : k < (L.getD c []).length := (hCompLenL c hc_p).symm ▸ hk_p
          have hmk : mask c k = true := hKeepMask c hc_p k hk_p hkp
          have hnot_ck : ¬ (c = c₀ ∧ k = k₀) := by
            rintro ⟨hc_eq, hk_eq⟩
            rw [hc_eq, hk_eq, hUnkept] at hmk
            cases hmk
          rw [hL'_vert c hc k hk]
          simp only [hnot_ck, ↓reduceIte]
          exact hKeepEq c hc_p k hk_p hkp
        have hCount_dec : unkeptMaskCount L' mask' + 1 = unkeptMaskCount L mask := by
          dsimp only [unkeptMaskCount]
          rw [hL'_len]
          apply sum_dec_nodup (List.range L.length) c₀
            (fun c => unkeptCompCount (L.getD c []) (mask c))
            (fun c => unkeptCompCount (L'.getD c []) (mask' c))
            (nodup_range L.length)
            (List.mem_range.mpr hc₀)
          · dsimp only [unkeptCompCount]
            rw [hL'_comp_len c₀ hc₀]
            apply filter_dec_nodup (List.range (L.getD c₀ []).length) k₀
              (fun k => !mask c₀ k) (fun k => !mask' c₀ k)
              (nodup_range _)
              (List.mem_range.mpr hk₀)
            · simp [hUnkept]
            · simp [mask']
            · intro k _ hkne
              simp [mask', hkne]
          · intro c hc_mem hcne
            have hc : c < L.length := List.mem_range.mp hc_mem
            dsimp only [unkeptCompCount]
            rw [hL'_comp_len c hc]
            congr 1
            apply List.filter_congr
            intro k _
            simp [mask', hcne]
        exact ih L' mask' hBL' hMask' hKeepMask' hKeepEq' (by omega)

  have hBall_self : InPertBall polys r polys := by
    refine ⟨rfl, fun _ _ => rfl, ?_⟩
    intro c _ k _
    simp [hr]
  exact hInd (unkeptMaskCount polys keep) polys keep
    hBall_self hKeep
    (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ => rfl)
    rfl


theorem embedded_link_perturbation_and_regularization : (∀ polys : List (List R3),
      IsEmbeddedPolygonalLink polys →
      ∃ δ_pert : ℝ, 0 < δ_pert ∧
        ∀ polys' : List (List R3),
          polys'.length = polys.length →
          (∀ c < polys.length, (polys'.getD c []).length = (polys.getD c []).length) →
          (∀ c < polys.length, ∀ k < (polys.getD c []).length,
            ‖(polys'.getD c []).getD k 0 - (polys.getD c []).getD k 0‖ < δ_pert) →
          IsEmbeddedPolygonalLink polys' ∧ PLLinkIsotopic polys polys') ∧
    (∀ (polys : List (List R3)) (ε : ℝ) (keep : ℕ → ℕ → Bool),
      IsEmbeddedPolygonalLink polys →
      0 < ε →
      (∀ i₁ : Fin polys.length, ∀ k₁ : Fin (polys[i₁.val]'i₁.isLt).length,
        keep i₁.val k₁.val = true →
        ∀ i₂ : Fin polys.length, ∀ k₂ : Fin (polys[i₂.val]'i₂.isLt).length,
          keep i₂.val k₂.val = true →
          projXY ((polys[i₁.val]'i₁.isLt)[k₁.val]'k₁.isLt) =
            projXY ((polys[i₂.val]'i₂.isLt)[k₂.val]'k₂.isLt) →
          i₁ = i₂ ∧ k₁.val = k₂.val) →
      (∀ i₁ : Fin polys.length, ∀ k₁ : Fin (polys[i₁.val]'i₁.isLt).length,
        keep i₁.val k₁.val = true →
        ∀ i₂ : Fin polys.length, ∀ k₂ : Fin (polys[i₂.val]'i₂.isLt).length,
          keep i₂.val k₂.val = true →
          keep i₂.val ((k₂.val + 1) % (polys[i₂.val]'i₂.isLt).length) = true →
          ∀ s₂ ∈ Set.Ico (k₂.val : ℝ) ((k₂.val : ℝ) + 1),
            projXY ((polys[i₁.val]'i₁.isLt)[k₁.val]'k₁.isLt) =
              projXY (plCurve (polys[i₂.val]'i₂.isLt) s₂) →
            i₁ = i₂ ∧ s₂ = (k₁.val : ℝ)) →
      (∀ i₁ i₂ : Fin polys.length,
        ∀ k₁ : Fin (polys[i₁.val]'i₁.isLt).length,
        ∀ k₂ : Fin (polys[i₂.val]'i₂.isLt).length,
        keep i₁.val k₁.val = true →
        keep i₁.val ((k₁.val + 1) % (polys[i₁.val]'i₁.isLt).length) = true →
        keep i₂.val k₂.val = true →
        keep i₂.val ((k₂.val + 1) % (polys[i₂.val]'i₂.isLt).length) = true →
        ∀ s₁ ∈ Set.Ioo (k₁.val : ℝ) ((k₁.val : ℝ) + 1),
        ∀ s₂ ∈ Set.Ioo (k₂.val : ℝ) ((k₂.val : ℝ) + 1),
          (i₁.val, s₁) ≠ (i₂.val, s₂) →
          projXY (plCurve (polys[i₁.val]'i₁.isLt) s₁) =
            projXY (plCurve (polys[i₂.val]'i₂.isLt) s₂) →
          let P₁ := polys[i₁.val]'i₁.isLt
          let P₂ := polys[i₂.val]'i₂.isLt
          let d₁ := projXY (P₁[(k₁.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))) -
                    projXY (P₁[k₁.val]'k₁.isLt)
          let d₂ := projXY (P₂[(k₂.val + 1) % P₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))) -
                    projXY (P₂[k₂.val]'k₂.isLt)
          d₁.1 * d₂.2 - d₁.2 * d₂.1 ≠ 0 ∧
          ∀ i₃ : Fin polys.length, ∀ k₃ : Fin (polys[i₃.val]'i₃.isLt).length,
            keep i₃.val k₃.val = true →
            keep i₃.val ((k₃.val + 1) % (polys[i₃.val]'i₃.isLt).length) = true →
            ∀ s₃ ∈ Set.Ico (k₃.val : ℝ) ((k₃.val : ℝ) + 1),
              projXY (plCurve (polys[i₃.val]'i₃.isLt) s₃) = projXY (plCurve P₁ s₁) →
              (i₃ = i₁ ∧ s₃ = s₁) ∨ (i₃ = i₂ ∧ s₃ = s₂)) →
      ∃ polys_reg : List (List R3),
        polys_reg.length = polys.length ∧
        (∀ c < polys.length, (polys_reg.getD c []).length = (polys.getD c []).length) ∧
        (∀ c < polys.length, ∀ k < (polys.getD c []).length,
          ‖(polys_reg.getD c []).getD k 0 - (polys.getD c []).getD k 0‖ < ε) ∧
        (∀ c < polys.length, ∀ k < (polys.getD c []).length,
          keep c k = true → (polys_reg.getD c []).getD k 0 = (polys.getD c []).getD k 0) ∧
        IsRegularPolygonalLink polys_reg ∧
        PLLinkIsotopic polys polys_reg) :=
by
  obtain ⟨hImgEq, hSimpIff, hTailEmb⟩ := pl_simple_and_tail_tri_embedded
  obtain ⟨hDiffZero, hRotStep⟩ := cyclic_shift_pert_ball_alignment
  have emb_iff_seg : ∀ L : List (List R3), 1 ≤ L.length →
      (IsEmbeddedPolygonalLink L ↔
        (∀ P ∈ L, SegmentSimple P) ∧
        (∀ a b : Fin L.length, a ≠ b →
          Disjoint (plEdgeUnion (L[a.val]'a.isLt)) (plEdgeUnion (L[b.val]'b.isLt)))) := by
    intro L hLen1
    constructor
    · rintro ⟨_, hSimp, hDisj⟩
      refine ⟨fun P hP => (hSimpIff P).mp (hSimp P hP), ?_⟩
      intro a b hab
      have ha3 : 3 ≤ (L[a.val]'a.isLt).length := (hSimp _ (List.getElem_mem a.isLt)).1
      have hb3 : 3 ≤ (L[b.val]'b.isLt).length := (hSimp _ (List.getElem_mem b.isLt)).1
      rw [← hImgEq _ ha3, ← hImgEq _ hb3]
      exact hDisj a b hab
    · rintro ⟨hSeg, hDisj⟩
      refine ⟨hLen1, fun P hP => (hSimpIff P).mpr (hSeg P hP), ?_⟩
      intro a b hab
      have ha3 : 3 ≤ (L[a.val]'a.isLt).length := (hSeg _ (List.getElem_mem a.isLt)).1
      have hb3 : 3 ≤ (L[b.val]'b.isLt).length := (hSeg _ (List.getElem_mem b.isLt)).1
      rw [hImgEq _ ha3, hImgEq _ hb3]
      exact hDisj a b hab
  have pertBall_self : ∀ (L : List (List R3)) (r : ℝ), 0 < r → InPertBall L r L := by
    intro L r hr
    refine ⟨rfl, fun _ _ => rfl, ?_⟩
    intro c _ k _
    simp [hr]
  have pertBall_mono : ∀ {L L' : List (List R3)} {r₁ r₂ : ℝ},
      r₁ ≤ r₂ → InPertBall L r₁ L' → InPertBall L r₂ L' := by
    rintro L L' r₁ r₂ hr ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun c hc k hk => lt_of_lt_of_le (h3 c hc k hk) hr⟩
  have hConj1 : ∀ polys : List (List R3),
      IsEmbeddedPolygonalLink polys →
      ∃ δ_pert : ℝ, 0 < δ_pert ∧
        ∀ polys' : List (List R3),
          polys'.length = polys.length →
          (∀ c < polys.length, (polys'.getD c []).length = (polys.getD c []).length) →
          (∀ c < polys.length, ∀ k < (polys.getD c []).length,
            ‖(polys'.getD c []).getD k 0 - (polys.getD c []).getD k 0‖ < δ_pert) →
          IsEmbeddedPolygonalLink polys' ∧ PLLinkIsotopic polys polys' := by
    intro polys hEmb
    obtain ⟨hSeg, hDisj⟩ := (emb_iff_seg polys hEmb.1).mp hEmb
    obtain ⟨δ_pert, hδ_pos, hBallSeg⟩ := embedded_perturbation_ball_stability polys hSeg hDisj
    have hBallEmb : ∀ L : List (List R3), InPertBall polys δ_pert L → IsEmbeddedPolygonalLink L := by
      intro L hB
      have hL1 : 1 ≤ L.length := by
        have h1 := hB.1
        have h2 := hEmb.1
        omega
      exact (emb_iff_seg L hL1).mpr (hBallSeg L hB)
    have hIso_ind : ∀ (d : ℕ) (G H : List (List R3)),
        InPertBall polys δ_pert G →
        InPertBall polys δ_pert H →
        pertDiffCount G H = d →
        PLLinkIsotopic G H := by
      intro d
      induction d with
      | zero =>
          intro G H hBG hBH hd
          have hGH : G = H := hDiffZero polys G H δ_pert hBG hBH hd
          subst hGH
          exact Relation.ReflTransGen.refl
      | succ d ih =>
          intro G H hBG hBH hd
          have hPos : 0 < pertDiffCount G H := by omega
          obtain ⟨G', F_rot, G_rot, G'_rot, hlen, i, R, U, V₁, V₂, W,
            hBG', hCount, hBallRot, hBG_rot, hBG'_rot, hIso1, hIso3, hOther, hGi, hG'i⟩ :=
            hRotStep polys G H δ_pert hδ_pos hBallEmb hBG hBH hPos
          have hIso2 : PLLinkIsotopic G_rot G'_rot :=
            tail_vertex_pivot_isotopy_in_ball
              (fun V hV => ⟨hImgEq V hV, hSimpIff V⟩)
              hTailEmb F_rot G_rot G'_rot δ_pert hlen i R U V₁ V₂ W
              hδ_pos hBallRot hBG_rot hBG'_rot hOther hGi hG'i
          have hIso4 : PLLinkIsotopic G' H := ih G' H hBG' hBH (by omega)
          exact Relation.ReflTransGen.trans hIso1
            (Relation.ReflTransGen.trans hIso2
              (Relation.ReflTransGen.trans hIso3 hIso4))
    refine ⟨δ_pert, hδ_pos, ?_⟩
    intro polys' hLen hCompLen hDist
    have hBP : InPertBall polys δ_pert polys' := ⟨hLen, hCompLen, hDist⟩
    exact ⟨hBallEmb polys' hBP,
      hIso_ind (pertDiffCount polys polys') polys polys'
        (pertBall_self polys δ_pert hδ_pos) hBP rfl⟩
  refine ⟨hConj1, ?_⟩
  intro polys ε keep hEmb hε hK1 hK2 hK3
  obtain ⟨δ_pert, hδ_pos, hPert⟩ := hConj1 polys hEmb
  let ε₀ : ℝ := min ε δ_pert
  have hε₀_pos : 0 < ε₀ := lt_min hε hδ_pos
  have hε₀_le_ε : ε₀ ≤ ε := min_le_left _ _
  have hε₀_le_δ : ε₀ ≤ δ_pert := min_le_right _ _
  have hBall_ε₀ : ∀ L : List (List R3), InPertBall polys ε₀ L → IsEmbeddedPolygonalLink L := by
    intro L hB
    have hB' : InPertBall polys δ_pert L := pertBall_mono hε₀_le_δ hB
    exact (hPert L hB'.1 hB'.2.1 hB'.2.2).1
  obtain ⟨polys_reg, hB_reg, hKeepEq, hReg⟩ :=
    relative_keep_regularization_in_ball polys ε₀ keep hε₀_pos hBall_ε₀ ⟨hK1, hK2, hK3⟩
  have hB_ε : InPertBall polys ε polys_reg := pertBall_mono hε₀_le_ε hB_reg
  have hB_δ : InPertBall polys δ_pert polys_reg := pertBall_mono hε₀_le_δ hB_reg
  exact ⟨polys_reg, hB_ε.1, hB_ε.2.1, hB_ε.2.2, hKeepEq, hReg,
    (hPert polys_reg hB_δ.1 hB_δ.2.1 hB_δ.2.2).2⟩


theorem raw_slice_embedded_and_slab_cycles (R : ℕ) (X : ℕ → R3 × ℝ)
    (hR : 2 ≤ R)
    (hBdy : ∀ w, hexPolarNumIntVerts R ≤ w → w < hexPolarNumVerts R → (X w).2 = 0)
    (hInj4 : ∀ t₁ ∈ hexPolarTriangles R, ∀ w₁ : ℝ × ℝ × ℝ, IsBarycentric3 w₁ →
      ∀ t₂ ∈ hexPolarTriangles R, ∀ w₂ : ℝ × ℝ × ℝ, IsBarycentric3 w₂ →
        plEvalTri X t₁ w₁ = plEvalTri X t₂ w₂ →
        ∀ u : ℕ, plTriWeight t₁ w₁ u = plTriWeight t₂ w₂ u)
    (hDirNd : (hexPolarDirEdges R).Nodup)
    (hDirRev : ∀ e ∈ hexPolarDirEdges R,
      (hexPolarNumIntVerts R ≤ e.1 ∧ hexPolarNumIntVerts R ≤ e.2) ∨
      (e.2, e.1) ∈ hexPolarDirEdges R)
    (hDesc : ∀ u : ℕ, 0 < u → u < hexPolarNumVerts R →
      ∃ u' < u, ∃ T ∈ hexPolarTriangles R,
        u ∈ [T.1, T.2.1, T.2.2] ∧ u' ∈ [T.1, T.2.1, T.2.2]) :
    (∀ t : ℝ, 0 < t →
      (∀ v < hexPolarNumIntVerts R, t ≠ (X v).2) →
      (∃ v < hexPolarNumIntVerts R, t < (X v).2) →
      IsEmbeddedPolygonalLink (rawSlicePolys R X t)) ∧
    (∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < t₂ →
      (∀ v < hexPolarNumIntVerts R, (X v).2 < t₁ ∨ t₂ < (X v).2) →
      ∀ s ∈ Set.Icc t₁ t₂,
        rawSliceEdgeCycles R X s = rawSliceEdgeCycles R X t₁ ∧
        rawSliceSurfComps R X s = rawSliceSurfComps R X t₁ ∧
        rawSliceNumSecond R X s = rawSliceNumSecond R X t₁) :=
by
  have hRingStep : ∀ j : ℕ, 1 ≤ j →
      hexPolarRingStart (j + 1) = hexPolarRingStart j + 6 * j := by
    intro j hj
    unfold hexPolarRingStart
    have hj0 : j ≠ 0 := by omega
    have hj1 : j + 1 ≠ 0 := by omega
    simp only [hj0, hj1, ↓reduceIte, Nat.add_sub_cancel]
    obtain ⟨d, rfl⟩ : ∃ d, j = d + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring

  have hRingMono : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ →
      hexPolarRingStart j₁ ≤ hexPolarRingStart j₂ := by
    intro j₁ j₂ hle
    induction hle with
    | refl => exact le_rfl
    | @step m hjm ih =>
      by_cases hm0 : m = 0
      · subst hm0
        have hj₁0 : j₁ = 0 := Nat.eq_zero_of_le_zero hjm
        subst hj₁0
        simp [hexPolarRingStart]
      · rw [hRingStep m (by omega)]; omega

  have hRingEnd : hexPolarRingStart (R + 1) = hexPolarNumVerts R := by
    unfold hexPolarRingStart hexPolarNumVerts
    simp

  have hNoTwoCycleMod : ∀ (N m₁ m₂ : ℕ), 3 ≤ N → m₁ < N → m₂ < N →
      (m₁ + 1) % N = m₂ → (m₂ + 1) % N = m₁ → False := by
    intro N m₁ m₂ hN hm₁ hm₂ h1 h2
    by_cases hc2 : m₂ + 1 < N
    · rw [Nat.mod_eq_of_lt hc2] at h2
      subst h2
      by_cases hc1 : m₂ + 1 + 1 < N
      · rw [Nat.mod_eq_of_lt hc1] at h1; omega
      · have hm1_mod : (m₂ + 1 + 1) % N = 0 := by
          rw [show m₂ + 1 + 1 = N by omega, Nat.mod_self]
        rw [hm1_mod] at h1; omega
    · rw [show m₂ + 1 = N by omega, Nat.mod_self] at h2
      subst h2
      rw [zero_add, Nat.mod_eq_of_lt (by omega)] at h1
      omega

  let TriShape : ℕ × ℕ × ℕ → Prop := fun T =>
    (∃ s < 6, T = (0, 1 + s, 1 + (s + 1) % 6)) ∨
    (∃ j : ℕ, 2 ≤ j ∧ j ≤ R ∧ ∃ m < 6 * j,
      hexPolarRingStart (j - 1) ≤ T.1 ∧ T.1 < hexPolarRingStart j ∧
      T.2.1 = hexPolarRingStart j + m ∧
      T.2.2 = hexPolarRingStart j + (m + 1) % (6 * j)) ∨
    (∃ j : ℕ, 2 ≤ j ∧ j ≤ R ∧ ∃ m < 6 * (j - 1),
      hexPolarRingStart j ≤ T.2.1 ∧ T.2.1 < hexPolarRingStart (j + 1) ∧
      T.1 = hexPolarRingStart (j - 1) + m ∧
      T.2.2 = hexPolarRingStart (j - 1) + (m + 1) % (6 * (j - 1)))

  have hShape : ∀ T ∈ hexPolarTriangles R, TriShape T := by
    intro T hT
    unfold hexPolarTriangles at hT
    have hR0 : R ≠ 0 := by omega
    simp only [hR0, ↓reduceIte, List.mem_append] at hT
    rcases hT with hFan | hStrips
    · rcases List.mem_map.mp hFan with ⟨s, hs, rfl⟩
      exact Or.inl ⟨s, List.mem_range.mp hs, rfl⟩
    · rcases List.mem_flatMap.mp hStrips with ⟨j, hj_map, hj_in⟩
      rcases List.mem_map.mp hj_map with ⟨d, hd_range, rfl⟩
      rw [List.mem_range] at hd_range
      set j := d + 2
      have hj2 : 2 ≤ j := by omega
      have hjR : j ≤ R := by omega
      rcases List.mem_flatMap.mp hj_in with ⟨s, hs_range, hs_in⟩
      rw [List.mem_range] at hs_range
      have hs5 : s ≤ 5 := by omega
      rw [List.mem_append] at hs_in
      rcases hs_in with hUp | hDn
      · rcases List.mem_map.mp hUp with ⟨k, hk_range, rfl⟩
        rw [List.mem_range] at hk_range
        let m := j * s + k
        have hm_lt : m < 6 * j := by dsimp [m]; nlinarith
        have hstep_jm1 : hexPolarRingStart j = hexPolarRingStart (j - 1) + 6 * (j - 1) := by
          have h := hRingStep (j - 1) (by omega)
          rwa [show j - 1 + 1 = j by omega] at h
        have hin_mod : ((j - 1) * s + k) % (6 * (j - 1)) < 6 * (j - 1) :=
          Nat.mod_lt _ (by omega)
        refine Or.inr (Or.inl ⟨j, hj2, hjR, m, hm_lt, ?_, ?_, ?_, ?_⟩)
        · dsimp only; omega
        · dsimp only; omega
        · dsimp only [m]
          rw [Nat.mod_eq_of_lt hm_lt]
        · dsimp only [m]
          rw [show j * s + (k + 1) = j * s + k + 1 by omega]
      · rcases List.mem_map.mp hDn with ⟨k, hk_range, rfl⟩
        rw [List.mem_range] at hk_range
        let m := (j - 1) * s + k
        have hm_lt : m < 6 * (j - 1) := by dsimp [m]; nlinarith
        have hstep_j : hexPolarRingStart (j + 1) = hexPolarRingStart j + 6 * j :=
          hRingStep j (by omega)
        have hout_mod : (j * s + (k + 1)) % (6 * j) < 6 * j :=
          Nat.mod_lt _ (by omega)
        refine Or.inr (Or.inr ⟨j, hj2, hjR, m, hm_lt, ?_, ?_, ?_, ?_⟩)
        · dsimp only; omega
        · dsimp only; omega
        · dsimp only [m]
          rw [Nat.mod_eq_of_lt hm_lt]
        · dsimp only [m]
          rw [show (j - 1) * s + (k + 1) = (j - 1) * s + k + 1 by omega]

  have hTriV : ∀ T ∈ hexPolarTriangles R,
      T.1 < hexPolarNumVerts R ∧ T.2.1 < hexPolarNumVerts R ∧
      T.2.2 < hexPolarNumVerts R ∧ List.Nodup [T.1, T.2.1, T.2.2] := by
    have nodup3 : ∀ {x y z : ℕ}, x ≠ y → x ≠ z → y ≠ z → List.Nodup [x, y, z] :=
      fun h1 h2 h3 => by simp [h1, h2, h3]
    intro T hT
    rcases hShape T hT with ⟨s, hs, rfl⟩ |
      ⟨j, hj2, hjR, m, hm_lt, hT1_lo, hT1_hi, hT21, hT22⟩ |
      ⟨j, hj2, hjR, m, hm_lt, hT21_lo, hT21_hi, hT1, hT22⟩
    · have h7 : 7 ≤ hexPolarNumVerts R := by
        rw [← hRingEnd]
        have h2 : hexPolarRingStart 2 = 7 := by decide
        rw [← h2]
        exact hRingMono (by omega)
      have hmod6 : (s + 1) % 6 < 6 := Nat.mod_lt _ (by omega)
      have hne_s : s ≠ (s + 1) % 6 := by omega
      exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega,
        nodup3 (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)⟩
    · have hEnd_le : hexPolarRingStart (j + 1) ≤ hexPolarNumVerts R := by
        rw [← hRingEnd]; exact hRingMono (by omega)
      have hStep_j : hexPolarRingStart (j + 1) = hexPolarRingStart j + 6 * j :=
        hRingStep j (by omega)
      have hmod_lt : (m + 1) % (6 * j) < 6 * j := Nat.mod_lt _ (by omega)
      have hmod_ne : (m + 1) % (6 * j) ≠ m := by
        by_cases hc : m + 1 < 6 * j
        · rw [Nat.mod_eq_of_lt hc]; omega
        · rw [show m + 1 = 6 * j by omega, Nat.mod_self]; omega
      exact ⟨by omega, by omega, by omega,
        nodup3 (by omega) (by omega) (by omega)⟩
    · have hEnd_le : hexPolarRingStart (j + 1) ≤ hexPolarNumVerts R := by
        rw [← hRingEnd]; exact hRingMono (by omega)
      have hStep_jm1 : hexPolarRingStart j = hexPolarRingStart (j - 1) + 6 * (j - 1) := by
        have h := hRingStep (j - 1) (by omega)
        rwa [show j - 1 + 1 = j by omega] at h
      have hmod_lt : (m + 1) % (6 * (j - 1)) < 6 * (j - 1) := Nat.mod_lt _ (by omega)
      have hmod_ne : (m + 1) % (6 * (j - 1)) ≠ m := by
        by_cases hc : m + 1 < 6 * (j - 1)
        · rw [Nat.mod_eq_of_lt hc]; omega
        · rw [show m + 1 = 6 * (j - 1) by omega, Nat.mod_self]; omega
      exact ⟨by omega, by omega, by omega,
        nodup3 (by omega) (by omega) (by omega)⟩

  have hNoAntiCyclic : ∀ (a b c : ℕ) (T₂ : ℕ × ℕ × ℕ),
      (a, b, c) ∈ hexPolarTriangles R →
      T₂ ∈ hexPolarTriangles R →
      (T₂ = (a, c, b) ∨ T₂ = (c, b, a) ∨ T₂ = (b, a, c)) →
      False := by
    intro a b c T₂ hT₁ hT₂ hOdd
    have hStripPos : ∀ (T : ℕ × ℕ × ℕ),
        ((∃ j : ℕ, 2 ≤ j ∧ j ≤ R ∧ ∃ m < 6 * j,
            hexPolarRingStart (j - 1) ≤ T.1 ∧ T.1 < hexPolarRingStart j ∧
            T.2.1 = hexPolarRingStart j + m ∧
            T.2.2 = hexPolarRingStart j + (m + 1) % (6 * j)) ∨
         (∃ j : ℕ, 2 ≤ j ∧ j ≤ R ∧ ∃ m < 6 * (j - 1),
            hexPolarRingStart j ≤ T.2.1 ∧ T.2.1 < hexPolarRingStart (j + 1) ∧
            T.1 = hexPolarRingStart (j - 1) + m ∧
            T.2.2 = hexPolarRingStart (j - 1) + (m + 1) % (6 * (j - 1)))) →
        1 ≤ T.1 ∧ 1 ≤ T.2.1 ∧ 1 ≤ T.2.2 := by
      intro T hS
      have h1 : hexPolarRingStart 1 = 1 := by decide
      rcases hS with ⟨j, hj2, _, m, _, hlo, _, h21, h22⟩ | ⟨j, hj2, _, m, _, hlo, _, h1_eq, h22⟩
      · have hge1 : 1 ≤ hexPolarRingStart (j - 1) := by rw [← h1]; exact hRingMono (by omega)
        have hge2 : 1 ≤ hexPolarRingStart j := by rw [← h1]; exact hRingMono (by omega)
        omega
      · have hge1 : 1 ≤ hexPolarRingStart (j - 1) := by rw [← h1]; exact hRingMono (by omega)
        have hge2 : 1 ≤ hexPolarRingStart j := by rw [← h1]; exact hRingMono (by omega)
        omega
    rcases hShape (a, b, c) hT₁ with ⟨s₁, hs₁, hFan₁⟩ | hStrip₁
    · simp only [Prod.mk.injEq] at hFan₁
      rcases hFan₁ with ⟨ha, hb, hc⟩
      rcases hShape T₂ hT₂ with ⟨s₂, hs₂, hFan₂⟩ | hStrip₂
      · rcases hOdd with rfl | rfl | rfl <;> simp only [Prod.mk.injEq] at hFan₂
        · rcases hFan₂ with ⟨_, hc_eq, hb_eq⟩
          exact hNoTwoCycleMod 6 s₁ s₂ (by omega) hs₁ hs₂ (by omega) (by omega)
        · omega
        · omega
      · have hpos := hStripPos T₂ hStrip₂
        rcases hOdd with rfl | rfl | rfl <;> dsimp only at hpos <;> omega
    · rcases hShape T₂ hT₂ with ⟨s₂, hs₂, hFan₂⟩ | hStrip₂
      · have hpos := hStripPos (a, b, c) hStrip₁
        dsimp only at hpos
        rcases hOdd with rfl | rfl | rfl <;> simp only [Prod.mk.injEq] at hFan₂ <;> omega
      · rcases hStrip₁ with
          ⟨j₁, hj₁_2, _, m₁, hm₁_lt, ha_lo, ha_hi, hb_eq, hc_eq⟩ |
          ⟨j₁, hj₁_2, _, m₁, hm₁_lt, hb_lo, hb_hi, ha_eq, hc_eq⟩ <;>
        rcases hStrip₂ with
          ⟨j₂, hj₂_2, _, m₂, hm₂_lt, h2_1_lo, h2_1_hi, h2_21_eq, h2_22_eq⟩ |
          ⟨j₂, hj₂_2, _, m₂, hm₂_lt, h2_21_lo, h2_21_hi, h2_1_eq, h2_22_eq⟩
        · 
          dsimp only at ha_lo ha_hi hb_eq hc_eq
          have hStep₁ : hexPolarRingStart (j₁ + 1) = hexPolarRingStart j₁ + 6 * j₁ :=
            hRingStep j₁ (by omega)
          have hStep₂ : hexPolarRingStart (j₂ + 1) = hexPolarRingStart j₂ + 6 * j₂ :=
            hRingStep j₂ (by omega)
          have hm₁_mod : (m₁ + 1) % (6 * j₁) < 6 * j₁ := Nat.mod_lt _ (by omega)
          have hm₂_mod : (m₂ + 1) % (6 * j₂) < 6 * j₂ := Nat.mod_lt _ (by omega)
          rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
          · have hle : hexPolarRingStart (j₁ + 1) ≤ hexPolarRingStart j₂ := hRingMono (by omega)
            rcases hOdd with rfl | rfl | rfl <;>
              dsimp only at h2_1_lo h2_1_hi h2_21_eq h2_22_eq <;> omega
          · rcases hOdd with rfl | rfl | rfl <;>
              dsimp only at h2_1_lo h2_1_hi h2_21_eq h2_22_eq
            · exact hNoTwoCycleMod (6 * j₁) m₁ m₂ (by omega) hm₁_lt hm₂_lt (by omega) (by omega)
            · omega
            · omega
          · have hle : hexPolarRingStart (j₂ + 1) ≤ hexPolarRingStart j₁ := hRingMono (by omega)
            rcases hOdd with rfl | rfl | rfl <;>
              dsimp only at h2_1_lo h2_1_hi h2_21_eq h2_22_eq <;> omega
        · 
          dsimp only at ha_lo ha_hi hb_eq hc_eq
          have hStep₁ : hexPolarRingStart (j₁ + 1) = hexPolarRingStart j₁ + 6 * j₁ :=
            hRingStep j₁ (by omega)
          have hStep₂_m1 : hexPolarRingStart j₂ = hexPolarRingStart (j₂ - 1) + 6 * (j₂ - 1) := by
            have h := hRingStep (j₂ - 1) (by omega)
            rwa [show j₂ - 1 + 1 = j₂ by omega] at h
          have hm₁_mod : (m₁ + 1) % (6 * j₁) < 6 * j₁ := Nat.mod_lt _ (by omega)
          have hm₂_mod : (m₂ + 1) % (6 * (j₂ - 1)) < 6 * (j₂ - 1) := Nat.mod_lt _ (by omega)
          rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
          · have hle : hexPolarRingStart (j₁ + 1) ≤ hexPolarRingStart j₂ := hRingMono (by omega)
            rcases hOdd with rfl | rfl | rfl <;>
              dsimp only at h2_21_lo h2_21_hi h2_1_eq h2_22_eq <;> omega
          · rcases hOdd with rfl | rfl | rfl <;>
              dsimp only at h2_21_lo h2_21_hi h2_1_eq h2_22_eq <;> omega
          · have hle : hexPolarRingStart (j₂ + 1) ≤ hexPolarRingStart j₁ := hRingMono (by omega)
            rcases hOdd with rfl | rfl | rfl <;>
              dsimp only at h2_21_lo h2_21_hi h2_1_eq h2_22_eq <;> omega
        · 
          dsimp only at hb_lo hb_hi ha_eq hc_eq
          have hStep₁_m1 : hexPolarRingStart j₁ = hexPolarRingStart (j₁ - 1) + 6 * (j₁ - 1) := by
            have h := hRingStep (j₁ - 1) (by omega)
            rwa [show j₁ - 1 + 1 = j₁ by omega] at h
          have hStep₂ : hexPolarRingStart (j₂ + 1) = hexPolarRingStart j₂ + 6 * j₂ :=
            hRingStep j₂ (by omega)
          have hm₁_mod : (m₁ + 1) % (6 * (j₁ - 1)) < 6 * (j₁ - 1) := Nat.mod_lt _ (by omega)
          have hm₂_mod : (m₂ + 1) % (6 * j₂) < 6 * j₂ := Nat.mod_lt _ (by omega)
          rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
          · have hle : hexPolarRingStart (j₁ + 1) ≤ hexPolarRingStart j₂ := hRingMono (by omega)
            rcases hOdd with rfl | rfl | rfl <;>
              dsimp only at h2_1_lo h2_1_hi h2_21_eq h2_22_eq <;> omega
          · rcases hOdd with rfl | rfl | rfl <;>
              dsimp only at h2_1_lo h2_1_hi h2_21_eq h2_22_eq <;> omega
          · have hle : hexPolarRingStart (j₂ + 1) ≤ hexPolarRingStart j₁ := hRingMono (by omega)
            rcases hOdd with rfl | rfl | rfl <;>
              dsimp only at h2_1_lo h2_1_hi h2_21_eq h2_22_eq <;> omega
        · 
          dsimp only at hb_lo hb_hi ha_eq hc_eq
          have hStep₁_m1 : hexPolarRingStart j₁ = hexPolarRingStart (j₁ - 1) + 6 * (j₁ - 1) := by
            have h := hRingStep (j₁ - 1) (by omega)
            rwa [show j₁ - 1 + 1 = j₁ by omega] at h
          have hStep₂_m1 : hexPolarRingStart j₂ = hexPolarRingStart (j₂ - 1) + 6 * (j₂ - 1) := by
            have h := hRingStep (j₂ - 1) (by omega)
            rwa [show j₂ - 1 + 1 = j₂ by omega] at h
          have hm₁_mod : (m₁ + 1) % (6 * (j₁ - 1)) < 6 * (j₁ - 1) := Nat.mod_lt _ (by omega)
          have hm₂_mod : (m₂ + 1) % (6 * (j₂ - 1)) < 6 * (j₂ - 1) := Nat.mod_lt _ (by omega)
          rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
          · have hle : hexPolarRingStart (j₁ + 1) ≤ hexPolarRingStart j₂ := hRingMono (by omega)
            rcases hOdd with rfl | rfl | rfl <;>
              dsimp only at h2_21_lo h2_21_hi h2_1_eq h2_22_eq <;> omega
          · rcases hOdd with rfl | rfl | rfl <;>
              dsimp only at h2_21_lo h2_21_hi h2_1_eq h2_22_eq
            · omega
            · exact hNoTwoCycleMod (6 * (j₁ - 1)) m₁ m₂ (by omega) hm₁_lt hm₂_lt
                (by omega) (by omega)
            · omega
          · have hle : hexPolarRingStart (j₂ + 1) ≤ hexPolarRingStart j₁ := hRingMono (by omega)
            rcases hOdd with rfl | rfl | rfl <;>
              dsimp only at h2_21_lo h2_21_hi h2_1_eq h2_22_eq <;> omega

  let triEdges : ℕ × ℕ × ℕ → List (ℕ × ℕ) :=
    fun T => [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)]

  have hShareDirEdge : ∀ T₁ ∈ hexPolarTriangles R, ∀ T₂ ∈ hexPolarTriangles R,
      ∀ d : ℕ × ℕ, d ∈ triEdges T₁ → d ∈ triEdges T₂ → T₁ = T₂ := by
    intro T₁ hT₁ T₂ hT₂ d hd₁ hd₂
    have hPairDisj : List.Pairwise (Function.onFun List.Disjoint triEdges) (hexPolarTriangles R) :=
      (List.nodup_flatMap.mp hDirNd).2
    rw [List.mem_iff_getElem] at hT₁ hT₂
    rcases hT₁ with ⟨i₁, hi₁, rfl⟩
    rcases hT₂ with ⟨i₂, hi₂, rfl⟩
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact False.elim (List.pairwise_iff_getElem.mp hPairDisj i₁ i₂ hi₁ hi₂ hlt hd₁ hd₂)
    · rfl
    · exact False.elim (List.pairwise_iff_getElem.mp hPairDisj i₂ i₁ hi₂ hi₁ hgt hd₂ hd₁)

  have hTriEq : ∀ T₁ ∈ hexPolarTriangles R, ∀ T₂ ∈ hexPolarTriangles R,
      (∀ u : ℕ, u ∈ [T₁.1, T₁.2.1, T₁.2.2] ↔ u ∈ [T₂.1, T₂.2.1, T₂.2.2]) → T₁ = T₂ := by
    intro ⟨a, b, c⟩ hT₁ ⟨x, y, z⟩ hT₂ hSame
    have hNd₁ : List.Nodup [a, b, c] := (hTriV (a, b, c) hT₁).2.2.2
    have hNd₂ : List.Nodup [x, y, z] := (hTriV (x, y, z) hT₂).2.2.2
    have hab : a ≠ b := by rintro rfl; simp at hNd₁
    have hac : a ≠ c := by rintro rfl; simp at hNd₁
    have hbc : b ≠ c := by rintro rfl; simp at hNd₁
    have hxy : x ≠ y := by rintro rfl; simp at hNd₂
    have hxz : x ≠ z := by rintro rfl; simp at hNd₂
    have hyz : y ≠ z := by rintro rfl; simp at hNd₂
    have hx : x = a ∨ x = b ∨ x = c := by
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using (hSame x).mpr (by simp)
    have hy : y = a ∨ y = b ∨ y = c := by
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using (hSame y).mpr (by simp)
    have hz : z = a ∨ z = b ∨ z = c := by
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using (hSame z).mpr (by simp)
    rcases hx with hx | hx | hx <;> subst x <;>
      rcases hy with hy | hy | hy <;> subst y <;>
      rcases hz with hz | hz | hz <;> subst z
    · exact False.elim (hxy rfl)
    · exact False.elim (hxy rfl)
    · exact False.elim (hxy rfl)
    · exact False.elim (hxz rfl)
    · exact False.elim (hyz rfl)
    · rfl
    · exact False.elim (hxz rfl)
    · exact False.elim (hNoAntiCyclic a b c (a, c, b) hT₁ hT₂ (Or.inl rfl))
    · exact False.elim (hyz rfl)
    · exact False.elim (hyz rfl)
    · exact False.elim (hxz rfl)
    · exact False.elim (hNoAntiCyclic a b c (b, a, c) hT₁ hT₂ (Or.inr (Or.inr rfl)))
    · exact False.elim (hxy rfl)
    · exact False.elim (hxy rfl)
    · exact False.elim (hxy rfl)
    · have heq := hShareDirEdge (a, b, c) hT₁ (b, c, a) hT₂ (a, b)
        (by simp [triEdges]) (by simp [triEdges])
      injection heq with h1 _
      exact False.elim (hab h1)
    · exact False.elim (hxz rfl)
    · exact False.elim (hyz rfl)
    · exact False.elim (hyz rfl)
    · have heq := hShareDirEdge (a, b, c) hT₁ (c, a, b) hT₂ (a, b)
        (by simp [triEdges]) (by simp [triEdges])
      injection heq with h1 _
      exact False.elim (hac h1)
    · exact False.elim (hxz rfl)
    · exact False.elim (hNoAntiCyclic a b c (c, b, a) hT₁ hT₂ (Or.inr (Or.inl rfl)))
    · exact False.elim (hyz rfl)
    · exact False.elim (hxz rfl)
    · exact False.elim (hxy rfl)
    · exact False.elim (hxy rfl)
    · exact False.elim (hxy rfl)

  refine ⟨?_, ?_⟩

  · 
    intro t ht hReg hHi

    have hVertSplit : ∀ u < hexPolarNumVerts R, (X u).2 < t ∨ t < (X u).2 := by
      intro u hu
      by_cases hu_int : u < hexPolarNumIntVerts R
      · exact lt_or_gt_of_ne (Ne.symm (hReg u hu_int))
      · left
        rw [hBdy u (Nat.le_of_not_lt hu_int) hu]
        exact ht

    have hIntOfGt : ∀ u < hexPolarNumVerts R, t < (X u).2 → u < hexPolarNumIntVerts R := by
      intro u hu hgt
      by_contra hge
      have h0 := hBdy u (Nat.le_of_not_lt hge) hu
      linarith

    let pIn : ℕ × ℕ → Bool :=
      fun e => @decide ((X e.1).2 > t ∧ t > (X e.2).2) (Classical.propDecidable _)
    let pOut : ℕ × ℕ → Bool :=
      fun e => @decide ((X e.1).2 < t ∧ t < (X e.2).2) (Classical.propDecidable _)
    let triOpt : ℕ × ℕ × ℕ → Option ((ℕ × ℕ) × (ℕ × ℕ)) := fun T =>
      let eds : List (ℕ × ℕ) := [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)]
      let eIn := eds.find? pIn
      let eOut := eds.find? pOut
      match eIn, eOut with
      | some (x, y), some (z, w) => some ((x, y), (w, z))
      | _, _ => none

    have hpIn_t : ∀ x y, t < (X x).2 → (X y).2 < t → pIn (x, y) = true :=
      fun x y h1 h2 => @decide_eq_true _ (Classical.propDecidable _) ⟨h1, h2⟩
    have hpIn_f1 : ∀ x y, (X x).2 < t → pIn (x, y) = false :=
      fun x y h1 => @decide_eq_false _ (Classical.propDecidable _) (fun h => by linarith [h.1])
    have hpIn_f2 : ∀ x y, t < (X y).2 → pIn (x, y) = false :=
      fun x y h2 => @decide_eq_false _ (Classical.propDecidable _) (fun h => by linarith [h.2])
    have hpOut_t : ∀ x y, (X x).2 < t → t < (X y).2 → pOut (x, y) = true :=
      fun x y h1 h2 => @decide_eq_true _ (Classical.propDecidable _) ⟨h1, h2⟩
    have hpOut_f1 : ∀ x y, t < (X x).2 → pOut (x, y) = false :=
      fun x y h1 => @decide_eq_false _ (Classical.propDecidable _) (fun h => by linarith [h.1])
    have hpOut_f2 : ∀ x y, (X y).2 < t → pOut (x, y) = false :=
      fun x y h2 => @decide_eq_false _ (Classical.propDecidable _) (fun h => by linarith [h.2])

    have hTri8 : ∀ a b c : ℕ,
        ((X a).2 < t ∨ t < (X a).2) →
        ((X b).2 < t ∨ t < (X b).2) →
        ((X c).2 < t ∨ t < (X c).2) →
        ((triOpt (a, b, c)).toList).map Prod.fst = (triEdges (a, b, c)).filter pIn ∧
        ((triOpt (a, b, c)).toList).map Prod.snd =
          ((triEdges (a, b, c)).filter pOut).map Prod.swap := by
      intro a b c ha hb hc
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
        simp only [triOpt, triEdges, List.find?, List.filter, List.map, Option.toList,
          Prod.swap, hpIn_t, hpIn_f1, hpIn_f2, hpOut_t, hpOut_f1, hpOut_f2, ha, hb, hc, and_self]

    have hFilterMapEq : ∀ L : List (ℕ × ℕ × ℕ),
        (∀ T ∈ L, T.1 < hexPolarNumVerts R ∧ T.2.1 < hexPolarNumVerts R ∧ T.2.2 < hexPolarNumVerts R) →
        (L.filterMap triOpt).map Prod.fst = (L.flatMap triEdges).filter pIn ∧
        (L.filterMap triOpt).map Prod.snd = ((L.flatMap triEdges).filter pOut).map Prod.swap := by
      intro L hL
      induction L with
      | nil => exact ⟨rfl, rfl⟩
      | cons T Ts ih =>
        obtain ⟨hT1, hT2, hT3⟩ := hL T (by simp)
        obtain ⟨ih1, ih2⟩ := ih (fun T' hT' => hL T' (by simp [hT']))
        obtain ⟨hs1, hs2⟩ := hTri8 T.1 T.2.1 T.2.2
          (hVertSplit T.1 hT1) (hVertSplit T.2.1 hT2) (hVertSplit T.2.2 hT3)
        have hT_eta : (T.1, T.2.1, T.2.2) = T := by cases T with | mk a bc => cases bc; rfl
        rw [hT_eta] at hs1 hs2
        cases hOpt : triOpt T with
        | none =>
          rw [hOpt] at hs1 hs2
          simp only [Option.toList, List.map_nil] at hs1 hs2
          simp only [List.filterMap_cons_none hOpt, List.flatMap_cons, List.filter_append,
            List.map_append, ← hs1, ← hs2, List.nil_append, ih1, ih2, and_self]
        | some p =>
          rw [hOpt] at hs1 hs2
          simp only [Option.toList, List.map_cons, List.map_nil] at hs1 hs2
          simp only [List.filterMap_cons_some hOpt, List.map_cons, List.flatMap_cons,
            List.filter_append, List.map_append, ← hs1, ← hs2, List.cons_append, List.nil_append,
            ih1, ih2, and_self]

    obtain ⟨hMapFst, hMapSnd⟩ := hFilterMapEq (hexPolarTriangles R)
      (fun T hT => ⟨(hTriV T hT).1, (hTriV T hT).2.1, (hTriV T hT).2.2.1⟩)
    change (activeTransitionPairs R X t).map Prod.fst = (hexPolarDirEdges R).filter pIn at hMapFst
    change (activeTransitionPairs R X t).map Prod.snd =
      ((hexPolarDirEdges R).filter pOut).map Prod.swap at hMapSnd

    have hFstNd : ((activeTransitionPairs R X t).map Prod.fst).Nodup := by
      rw [hMapFst]
      exact hDirNd.filter pIn

    have hSndNd : ((activeTransitionPairs R X t).map Prod.snd).Nodup := by
      rw [hMapSnd]
      refine List.Nodup.map ?_ (hDirNd.filter pOut)
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      simp only [Prod.swap, Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1

    have hDedupNd : ∀ L : List (ℕ × ℕ), L.Nodup → dedupNatPairs L = L := by
      intro L hL
      induction L with
      | nil => rfl
      | cons x xs ih =>
        rcases List.nodup_cons.mp hL with ⟨hx, hxs⟩
        have hrest : dedupNatPairs xs = xs := ih hxs
        have hcont : xs.contains x = false :=
          Bool.eq_false_iff.mpr (fun hc => hx (List.contains_iff_mem.mp hc))
        dsimp only [dedupNatPairs]
        rw [hrest, hcont]
        rfl

    let eds := activeMeshEdges R X t
    let nxt := nextActiveEdge R X t

    have hEdsPerm : List.Perm eds ((activeTransitionPairs R X t).map Prod.fst) := by
      dsimp only [eds, activeMeshEdges]
      rw [hDedupNd _ hFstNd]
      exact List.mergeSort_perm _ _

    have hEdsNd : eds.Nodup := hEdsPerm.nodup_iff.mpr hFstNd

    have hMemEdsIff : ∀ e : ℕ × ℕ,
        e ∈ eds ↔ e ∈ hexPolarDirEdges R ∧ (X e.1).2 > t ∧ t > (X e.2).2 := by
      intro e
      rw [hEdsPerm.mem_iff, hMapFst, List.mem_filter]
      dsimp only [pIn]
      rw [@decide_eq_true_eq _ (Classical.propDecidable _)]

    have hDirVerts : ∀ e ∈ hexPolarDirEdges R,
        e.1 < hexPolarNumVerts R ∧ e.2 < hexPolarNumVerts R := by
      intro e he
      rcases List.mem_flatMap.mp he with ⟨T, hT, heT⟩
      rcases hTriV T hT with ⟨h1, h2, h3, _⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heT
      rcases heT with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩

    have hMemSndIff : ∀ e : ℕ × ℕ, e ∈ (activeTransitionPairs R X t).map Prod.snd ↔ e ∈ eds := by
      intro ⟨x, y⟩
      rw [hMapSnd, hMemEdsIff]
      simp only [List.mem_map, List.mem_filter, Prod.swap, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨hab_dir, hab_out⟩, rfl, rfl⟩
        dsimp only [pOut] at hab_out
        rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at hab_out
        have hb_lt : b < hexPolarNumVerts R := (hDirVerts (a, b) hab_dir).2
        have hb_int : b < hexPolarNumIntVerts R := hIntOfGt b hb_lt hab_out.2
        rcases hDirRev (a, b) hab_dir with ⟨_, hb_ge⟩ | hrev
        · omega
        · exact ⟨hrev, hab_out.2, hab_out.1⟩
      · rintro ⟨hxy_dir, hx_gt, hy_lt⟩
        have hx_lt : x < hexPolarNumVerts R := (hDirVerts (x, y) hxy_dir).1
        have hx_int : x < hexPolarNumIntVerts R := hIntOfGt x hx_lt hx_gt
        rcases hDirRev (x, y) hxy_dir with ⟨hx_ge, _⟩ | hrev
        · omega
        · refine ⟨(y, x), ⟨hrev, ?_⟩, rfl, rfl⟩
          dsimp only [pOut]
          exact @decide_eq_true _ (Classical.propDecidable _) ⟨hy_lt, hx_gt⟩

    have hPairMem : ∀ e ∈ eds, (e, nxt e) ∈ activeTransitionPairs R X t := by
      intro e he
      have he_fst : e ∈ (activeTransitionPairs R X t).map Prod.fst := hEdsPerm.mem_iff.mp he
      rcases List.mem_map.mp he_fst with ⟨p₀, hp₀_mem, hp₀_fst⟩
      have hIsSome : ((activeTransitionPairs R X t).find? (fun p => p.1 == e)).isSome = true :=
        List.find?_isSome.mpr ⟨p₀, hp₀_mem, beq_iff_eq.mpr hp₀_fst⟩
      rcases Option.isSome_iff_exists.mp hIsSome with ⟨p, hp_find⟩
      have hp_mem : p ∈ activeTransitionPairs R X t := List.mem_of_find?_eq_some hp_find
      have hp_true := List.find?_some hp_find
      have hp_eq : p.1 = e := beq_iff_eq.mp hp_true
      have hnxt_eq : nxt e = p.2 := by
        dsimp only [nxt, nextActiveEdge]
        rw [hp_find]
        rfl
      rw [hnxt_eq, ← hp_eq]
      exact hp_mem

    have hMaps : ∀ e ∈ eds, nxt e ∈ eds := by
      intro e he
      exact (hMemSndIff (nxt e)).mp (List.mem_map.mpr ⟨(e, nxt e), hPairMem e he, rfl⟩)

    have hInj : ∀ e₁ ∈ eds, ∀ e₂ ∈ eds, nxt e₁ = nxt e₂ → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ heq
      have hp := List.inj_on_of_nodup_map hSndNd (hPairMem e₁ he₁) (hPairMem e₂ he₂) heq
      exact congrArg Prod.fst hp

    have hPairWitness : ∀ (e e' : ℕ × ℕ), (e, e') ∈ activeTransitionPairs R X t →
        ∃ T ∈ hexPolarTriangles R,
          triOpt T = some (e, e') ∧
          e ∈ triEdges T ∧
          (e'.2, e'.1) ∈ triEdges T ∧
          (X e.1).2 > t ∧ t > (X e.2).2 ∧
          (X e'.1).2 > t ∧ t > (X e'.2).2 := by
      intro e e' hmem
      rcases List.mem_filterMap.mp hmem with ⟨T, hT, hOpt⟩
      refine ⟨T, hT, hOpt, ?_⟩
      dsimp only [triOpt] at hOpt
      cases hIn : (triEdges T).find? pIn with
      | none =>
        change (match (triEdges T).find? pIn, (triEdges T).find? pOut with
          | some (x, y), some (z, w) => some ((x, y), (w, z))
          | _, _ => none) = some (e, e') at hOpt
        rw [hIn] at hOpt
        cases hOpt
      | some xy =>
        cases hOut : (triEdges T).find? pOut with
        | none =>
          change (match (triEdges T).find? pIn, (triEdges T).find? pOut with
            | some (x, y), some (z, w) => some ((x, y), (w, z))
            | _, _ => none) = some (e, e') at hOpt
          rw [hIn, hOut] at hOpt
          cases hOpt
        | some zw =>
          change (match (triEdges T).find? pIn, (triEdges T).find? pOut with
            | some (x, y), some (z, w) => some ((x, y), (w, z))
            | _, _ => none) = some (e, e') at hOpt
          rw [hIn, hOut] at hOpt
          rcases xy with ⟨x, y⟩
          rcases zw with ⟨z, w⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hOpt
          rcases hOpt with ⟨rfl, rfl⟩
          have hxy_mem : (x, y) ∈ triEdges T := List.mem_of_find?_eq_some hIn
          have hzw_mem : (z, w) ∈ triEdges T := List.mem_of_find?_eq_some hOut
          have hIn_true := List.find?_some hIn
          have hOut_true := List.find?_some hOut
          have hxy_p : (X x).2 > t ∧ t > (X y).2 :=
            (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hIn_true
          have hzw_p : (X z).2 < t ∧ t < (X w).2 :=
            (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hOut_true
          exact ⟨hxy_mem, hzw_mem, hxy_p.1, hxy_p.2, hzw_p.2, hzw_p.1⟩

    have hTriPairVerts : ∀ (T : ℕ × ℕ × ℕ) (e e' : ℕ × ℕ),
        List.Nodup [T.1, T.2.1, T.2.2] →
        e ∈ triEdges T →
        (e'.2, e'.1) ∈ triEdges T →
        (X e.1).2 > t → t > (X e'.2).2 →
        e' ≠ e ∧ ∀ u : ℕ, u ∈ [T.1, T.2.1, T.2.2] ↔ u ∈ [e.1, e.2, e'.1, e'.2] := by
      rintro ⟨a, b, c⟩ ⟨e1, e2⟩ ⟨d1, d2⟩ hNd he hd hgt hlt
      have hab : a ≠ b := by rintro rfl; simp at hNd
      have hac : a ≠ c := by rintro rfl; simp at hNd
      have hbc : b ≠ c := by rintro rfl; simp at hNd
      simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he hd
      rcases he with ⟨he1, he2⟩ | ⟨he1, he2⟩ | ⟨he1, he2⟩ <;> subst e1 e2 <;>
        rcases hd with ⟨hd2, hd1⟩ | ⟨hd2, hd1⟩ | ⟨hd2, hd1⟩ <;> subst d1 d2
      · linarith
      · refine ⟨fun h => hac (Prod.mk.inj h).1.symm, ?_⟩; intro u; simp; tauto
      · refine ⟨fun h => hbc (Prod.mk.inj h).2.symm, ?_⟩; intro u; simp; tauto
      · refine ⟨fun h => hac (Prod.mk.inj h).2, ?_⟩; intro u; simp; tauto
      · linarith
      · refine ⟨fun h => hab (Prod.mk.inj h).1, ?_⟩; intro u; simp; tauto
      · refine ⟨fun h => hbc (Prod.mk.inj h).1, ?_⟩; intro u; simp; tauto
      · refine ⟨fun h => hab (Prod.mk.inj h).2.symm, ?_⟩; intro u; simp; tauto
      · linarith

    have hNoShort : ∀ e ∈ eds, nxt e ≠ e ∧ nxt (nxt e) ≠ e := by
      intro e he
      obtain ⟨T₁, hT₁, hOpt₁, he_T₁, hn_T₁, he1_gt, _, _, hn2_lt⟩ :=
        hPairWitness e (nxt e) (hPairMem e he)
      obtain ⟨hne1, hVerts₁⟩ := hTriPairVerts T₁ e (nxt e)
        (hTriV T₁ hT₁).2.2.2 he_T₁ hn_T₁ he1_gt hn2_lt
      refine ⟨hne1, ?_⟩
      intro h2
      have he' : nxt e ∈ eds := hMaps e he
      have hPair2 : (nxt e, e) ∈ activeTransitionPairs R X t := by
        have hp' := hPairMem (nxt e) he'
        rwa [h2] at hp'
      obtain ⟨T₂, hT₂, hOpt₂, he'_T₂, he_rev_T₂, he'1_gt, _, _, he2_lt⟩ :=
        hPairWitness (nxt e) e hPair2
      obtain ⟨_, hVerts₂⟩ := hTriPairVerts T₂ (nxt e) e
        (hTriV T₂ hT₂).2.2.2 he'_T₂ he_rev_T₂ he'1_gt he2_lt
      have hT_eq : T₁ = T₂ := by
        apply hTriEq T₁ hT₁ T₂ hT₂
        intro u
        rw [hVerts₁ u, hVerts₂ u]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        tauto
      rw [hT_eq, hOpt₂] at hOpt₁
      injection hOpt₁ with hp_eq
      exact hne1 (Prod.mk.inj hp_eq).1

    
    have hEdsNe : 1 ≤ eds.length := by
      let V_int := hexPolarNumIntVerts R
      let V := hexPolarNumVerts R
      have hVint_lt_V : V_int < V := by
        dsimp only [V_int, V, hexPolarNumIntVerts, hexPolarNumVerts]
        have hsub : R = (R - 1) + 1 := by omega
        nlinarith
      have hw₀_low : (X V_int).2 < t := by
        rw [hBdy V_int le_rfl hVint_lt_V]
        exact ht
      rcases hHi with ⟨v_hi, hv_hi_int, hv_hi_gt⟩
      have hv_hi_lt : v_hi < V := lt_trans hv_hi_int hVint_lt_V
      let MeshStep : ℕ → ℕ → Prop := fun u₁ u₂ =>
        u₁ < V ∧ u₂ < V ∧ ∃ T ∈ hexPolarTriangles R,
          u₁ ∈ [T.1, T.2.1, T.2.2] ∧ u₂ ∈ [T.1, T.2.1, T.2.2]
      have hStepSymm : ∀ {u₁ u₂}, MeshStep u₁ u₂ → MeshStep u₂ u₁ := by
        rintro u₁ u₂ ⟨hu₁, hu₂, T, hT, hm₁, hm₂⟩
        exact ⟨hu₂, hu₁, T, hT, hm₂, hm₁⟩
      have hRTGSymm : ∀ {x y}, Relation.ReflTransGen MeshStep x y →
          Relation.ReflTransGen MeshStep y x := by
        intro x y h
        induction h using Relation.ReflTransGen.head_induction_on with
        | refl => exact Relation.ReflTransGen.refl
        | head hxy _ ih =>
          exact Relation.ReflTransGen.trans ih (Relation.ReflTransGen.single (hStepSymm hxy))
      have hToZero : ∀ u : ℕ, u < V → Relation.ReflTransGen MeshStep u 0 := by
        intro u
        induction u using Nat.strong_induction_on with
        | h u ih =>
          intro hu
          by_cases hu0 : u = 0
          · subst hu0; exact Relation.ReflTransGen.refl
          · obtain ⟨u', hu'_lt, T, hT, hu_mem, hu'_mem⟩ :=
              hDesc u (Nat.pos_of_ne_zero hu0) hu
            have hu'_V : u' < V := lt_trans hu'_lt hu
            exact Relation.ReflTransGen.head ⟨hu, hu'_V, T, hT, hu_mem, hu'_mem⟩ (ih u' hu'_lt hu'_V)
      have hPath : Relation.ReflTransGen MeshStep V_int v_hi :=
        Relation.ReflTransGen.trans (hToZero V_int hVint_lt_V) (hRTGSymm (hToZero v_hi hv_hi_lt))
      have hCross : ∀ a : ℕ, Relation.ReflTransGen MeshStep a v_hi → (X a).2 < t →
          ∃ e : ℕ × ℕ, e ∈ eds := by
        intro a hRel
        induction hRel using Relation.ReflTransGen.head_induction_on with
        | refl =>
          intro hlow
          linarith
        | @head a c hac _ ih =>
          intro ha_low
          rcases hac with ⟨_, hc_V, ⟨x₁, x₂, x₃⟩, hT, ha_mem, hc_mem⟩
          rcases hVertSplit c hc_V with hc_low | hc_high
          · exact ih hc_low
          · rcases hTriV (x₁, x₂, x₃) hT with ⟨hx₁, hx₂, hx₃, _⟩
            have he_dir : ∀ e ∈ triEdges (x₁, x₂, x₃), e ∈ hexPolarDirEdges R :=
              fun e he => List.mem_flatMap.mpr ⟨(x₁, x₂, x₃), hT, he⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_mem hc_mem
            rcases hVertSplit x₁ hx₁ with h1 | h1 <;>
              rcases hVertSplit x₂ hx₂ with h2 | h2 <;>
              rcases hVertSplit x₃ hx₃ with h3 | h3
            · rcases hc_mem with rfl | rfl | rfl <;> linarith
            · exact ⟨(x₃, x₁), (hMemEdsIff _).mpr ⟨he_dir _ (by simp [triEdges]), h3, h1⟩⟩
            · exact ⟨(x₂, x₃), (hMemEdsIff _).mpr ⟨he_dir _ (by simp [triEdges]), h2, h3⟩⟩
            · exact ⟨(x₃, x₁), (hMemEdsIff _).mpr ⟨he_dir _ (by simp [triEdges]), h3, h1⟩⟩
            · exact ⟨(x₁, x₂), (hMemEdsIff _).mpr ⟨he_dir _ (by simp [triEdges]), h1, h2⟩⟩
            · exact ⟨(x₁, x₂), (hMemEdsIff _).mpr ⟨he_dir _ (by simp [triEdges]), h1, h2⟩⟩
            · exact ⟨(x₂, x₃), (hMemEdsIff _).mpr ⟨he_dir _ (by simp [triEdges]), h2, h3⟩⟩
            · rcases ha_mem with rfl | rfl | rfl <;> linarith
      obtain ⟨e₀, he₀⟩ := hCross V_int hPath hw₀_low
      exact List.length_pos_of_mem he₀

    
    let M := eds.length
    have hIterMem : ∀ (m : ℕ) {e : ℕ × ℕ}, e ∈ eds → (nxt^[m]) e ∈ eds := by
      intro m
      induction m with
      | zero => intro e he; exact he
      | succ m ih => intro e he; rw [Function.iterate_succ_apply']; exact hMaps _ (ih he)

    have hIterInj : ∀ (m : ℕ) {x y : ℕ × ℕ},
        x ∈ eds → y ∈ eds → (nxt^[m]) x = (nxt^[m]) y → x = y := by
      intro m
      induction m with
      | zero => intro x y _ _ h; exact h
      | succ m ih =>
        intro x y hx hy h
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
        exact ih hx hy (hInj _ (hIterMem m hx) _ (hIterMem m hy) h)

    have hTraceSpec : ∀ e ∈ eds,
        let cyc := traceEdgeCycle nxt e M e
        3 ≤ cyc.length ∧
        e ∈ cyc ∧
        cyc.Nodup ∧
        (∀ k : Fin cyc.length,
          cyc[k.val]'k.isLt ∈ eds ∧
          cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            nxt (cyc[k.val]'k.isLt)) ∧
        (∀ rem : List (ℕ × ℕ),
          (∀ z ∈ rem, z ∈ eds) →
          (∀ z ∈ rem, nxt z ∈ rem) →
          e ∈ rem →
          (∀ x ∈ cyc, x ∈ rem) ∧
          (∀ z ∈ rem, z ∈ cyc ↔ nxt z ∈ cyc)) := by
      intro e he
      have hCardLt : eds.toFinset.card < (Finset.range (M + 1)).card := by
        rw [List.toFinset_card_of_nodup hEdsNd, Finset.card_range]
        exact Nat.lt_succ_self M
      have hMapsFin : Set.MapsTo (fun k => (nxt^[k]) e) (Finset.range (M + 1)) eds.toFinset := by
        intro k _
        exact List.mem_toFinset.mpr (hIterMem k he)
      obtain ⟨a, ha_mem, b, hb_mem, hab_ne, hab_eq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hCardLt hMapsFin
      rw [Finset.mem_range] at ha_mem hb_mem
      have hExBdd : ∃ d : ℕ, 1 ≤ d ∧ d ≤ M ∧ (nxt^[d]) e = e := by
        rcases lt_or_gt_of_ne hab_ne with hlt | hgt
        · refine ⟨b - a, by omega, by omega, ?_⟩
          have hb_eq : b = a + (b - a) := by omega
          rw [hb_eq, Function.iterate_add_apply] at hab_eq
          exact (hIterInj a he (hIterMem (b - a) he) hab_eq).symm
        · refine ⟨a - b, by omega, by omega, ?_⟩
          have ha_eq : a = b + (a - b) := by omega
          rw [ha_eq, Function.iterate_add_apply] at hab_eq
          exact hIterInj b (hIterMem (a - b) he) he hab_eq
      rcases hExBdd with ⟨d₀, hd₀_ge1, hd₀_leM, hd₀_per⟩
      obtain ⟨p, hp_ge1, hp_leM, hp_per, hp_min⟩ :
          ∃ p : ℕ, 1 ≤ p ∧ p ≤ M ∧ (nxt^[p]) e = e ∧
            (∀ m : ℕ, 1 ≤ m → m < p → (nxt^[m]) e ≠ e) := by
        have hExPer : ∃ m : ℕ, 1 ≤ m ∧ (nxt^[m]) e = e := ⟨d₀, hd₀_ge1, hd₀_per⟩
        let instDec : DecidablePred (fun m : ℕ => 1 ≤ m ∧ (nxt^[m]) e = e) := Classical.decPred _
        refine ⟨@Nat.find _ instDec hExPer, (@Nat.find_spec _ instDec hExPer).1,
          le_trans (@Nat.find_min' _ instDec hExPer _ ⟨hd₀_ge1, hd₀_per⟩) hd₀_leM,
          (@Nat.find_spec _ instDec hExPer).2, ?_⟩
        intro m hm1 hmlt hper
        exact @Nat.find_min _ instDec hExPer _ hmlt ⟨hm1, hper⟩
      have hp_ge3 : 3 ≤ p := by
        obtain ⟨hn1, hn2⟩ := hNoShort e he
        by_contra hlt3
        have hp_cases : p = 1 ∨ p = 2 := by omega
        rcases hp_cases with hp1 | hp2
        · rw [hp1] at hp_per; exact hn1 hp_per
        · rw [hp2] at hp_per; exact hn2 hp_per
      have hTraceInd : ∀ d : ℕ, d < p → ∀ fuel : ℕ, d + 1 ≤ fuel →
          traceEdgeCycle nxt e fuel ((nxt^[p - 1 - d]) e) =
            (List.range (d + 1)).map (fun m => (nxt^[p - 1 - d + m]) e) := by
        intro d
        induction d with
        | zero =>
          intro _ fuel hfuel
          cases fuel with
          | zero => omega
          | succ f =>
            have hnext : nxt ((nxt^[p - 1]) e) = e := by
              calc nxt ((nxt^[p - 1]) e)
                  = (nxt^[p - 1 + 1]) e := (Function.iterate_succ_apply' nxt (p - 1) e).symm
                _ = (nxt^[p]) e := by rw [show p - 1 + 1 = p by omega]
                _ = e := hp_per
            simp [traceEdgeCycle, hnext, List.range_one]
        | succ d ih =>
          intro hd_lt fuel hfuel
          cases fuel with
          | zero => omega
          | succ f =>
            have hk_succ : p - 1 - (d + 1) + 1 = p - 1 - d := by omega
            have hcur' : nxt ((nxt^[p - 1 - (d + 1)]) e) = (nxt^[p - 1 - d]) e := by
              calc nxt ((nxt^[p - 1 - (d + 1)]) e)
                  = (nxt^[p - 1 - (d + 1) + 1]) e :=
                    (Function.iterate_succ_apply' nxt (p - 1 - (d + 1)) e).symm
                _ = (nxt^[p - 1 - d]) e := by rw [hk_succ]
            have hne : (nxt^[p - 1 - d]) e ≠ e := hp_min (p - 1 - d) (by omega) (by omega)
            have hbeq : ((nxt^[p - 1 - d]) e == e) = false := beq_eq_false_iff_ne.mpr hne
            have hrec := ih (by omega) f (by omega)
            have hlhs : traceEdgeCycle nxt e (f + 1) ((nxt^[p - 1 - (d + 1)]) e) =
                (nxt^[p - 1 - (d + 1)]) e ::
                  (List.range (d + 1)).map (fun m => (nxt^[p - 1 - d + m]) e) := by
              dsimp only [traceEdgeCycle]
              rw [hcur', hbeq]
              simp only [Bool.false_eq_true, ↓reduceIte, hrec]
            have hrhs : (List.range (d + 1 + 1)).map (fun m => (nxt^[p - 1 - (d + 1) + m]) e) =
                (nxt^[p - 1 - (d + 1)]) e ::
                  (List.range (d + 1)).map (fun m => (nxt^[p - 1 - d + m]) e) := by
              rw [List.range_succ_eq_map, List.map_cons, List.map_map]
              simp only [Nat.add_zero]
              congr 1
              apply List.map_congr_left
              intro m _
              dsimp only [Function.comp]
              have hidx : p - 1 - (d + 1) + (m + 1) = p - 1 - d + m := by omega
              rw [hidx]
            exact hlhs.trans hrhs.symm
      have hCycEq : traceEdgeCycle nxt e M e = (List.range p).map (fun m => (nxt^[m]) e) := by
        have h := hTraceInd (p - 1) (by omega) M (by omega)
        have hsub0 : p - 1 - (p - 1) = 0 := by omega
        have hsub1 : p - 1 + 1 = p := by omega
        rw [hsub0, hsub1] at h
        simpa only [Function.iterate_zero_apply, zero_add] using h
      dsimp only
      rw [hCycEq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [List.length_map, List.length_range]; exact hp_ge3
      · rw [List.mem_map]
        exact ⟨0, List.mem_range.mpr (by omega), rfl⟩
      · rw [List.nodup_map_iff_inj_on List.nodup_range]
        intro m₁ hm₁ m₂ hm₂ heq_m
        rw [List.mem_range] at hm₁ hm₂
        rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
        · have hm₂_eq : m₂ = m₁ + (m₂ - m₁) := by omega
          rw [hm₂_eq, Function.iterate_add_apply] at heq_m
          have hper := (hIterInj m₁ he (hIterMem (m₂ - m₁) he) heq_m).symm
          exact False.elim (hp_min (m₂ - m₁) (by omega) (by omega) hper)
        · rfl
        · have hm₁_eq : m₁ = m₂ + (m₁ - m₂) := by omega
          rw [hm₁_eq, Function.iterate_add_apply] at heq_m
          have hper := hIterInj m₂ (hIterMem (m₁ - m₂) he) he heq_m
          exact False.elim (hp_min (m₁ - m₂) (by omega) (by omega) hper)
      · intro k
        have hk_p : k.val < p := by simpa only [List.length_map, List.length_range] using k.isLt
        simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
        refine ⟨hIterMem k.val he, ?_⟩
        by_cases hk1 : k.val + 1 < p
        · rw [Nat.mod_eq_of_lt hk1, Function.iterate_succ_apply']
        · have hk_eq : k.val + 1 = p := by omega
          simp only [hk_eq, Nat.mod_self, Function.iterate_zero_apply]
          calc e = (nxt^[p]) e := hp_per.symm
            _ = (nxt^[k.val + 1]) e := by rw [hk_eq]
            _ = nxt ((nxt^[k.val]) e) := Function.iterate_succ_apply' nxt k.val e
      · intro rem hRemEds hRemMaps he_rem
        have hIterRem : ∀ m : ℕ, (nxt^[m]) e ∈ rem := by
          intro m
          induction m with
          | zero => exact he_rem
          | succ m ih => rw [Function.iterate_succ_apply']; exact hRemMaps _ ih
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases List.mem_map.mp hx with ⟨m, _, rfl⟩
          exact hIterRem m
        · intro z hz
          constructor
          · intro hz_cyc
            rcases List.mem_map.mp hz_cyc with ⟨m, hm, rfl⟩
            rw [List.mem_range] at hm
            rw [List.mem_map]
            by_cases hm1 : m + 1 < p
            · exact ⟨m + 1, List.mem_range.mpr hm1, Function.iterate_succ_apply' nxt m e⟩
            · have hm_eq : m + 1 = p := by omega
              refine ⟨0, List.mem_range.mpr (by omega), ?_⟩
              calc (nxt^[0]) e = e := rfl
                _ = (nxt^[p]) e := hp_per.symm
                _ = (nxt^[m + 1]) e := by rw [hm_eq]
                _ = nxt ((nxt^[m]) e) := Function.iterate_succ_apply' nxt m e
          · intro hnz_cyc
            rcases List.mem_map.mp hnz_cyc with ⟨m, hm, hnz_eq⟩
            rw [List.mem_range] at hm
            rw [List.mem_map]
            by_cases hm0 : m = 0
            · refine ⟨p - 1, List.mem_range.mpr (by omega), ?_⟩
              apply hInj _ (hIterMem (p - 1) he) _ (hRemEds z hz)
              calc nxt ((nxt^[p - 1]) e)
                  = (nxt^[p - 1 + 1]) e := (Function.iterate_succ_apply' nxt (p - 1) e).symm
                _ = (nxt^[p]) e := by rw [show p - 1 + 1 = p by omega]
                _ = e := hp_per
                _ = (nxt^[m]) e := by simp [hm0]
                _ = nxt z := hnz_eq
            · refine ⟨m - 1, List.mem_range.mpr (by omega), ?_⟩
              apply hInj _ (hIterMem (m - 1) he) _ (hRemEds z hz)
              calc nxt ((nxt^[m - 1]) e)
                  = (nxt^[m - 1 + 1]) e := (Function.iterate_succ_apply' nxt (m - 1) e).symm
                _ = (nxt^[m]) e := by rw [show m - 1 + 1 = m by omega]
                _ = nxt z := hnz_eq

    have hAuxSpec : ∀ (fuel : ℕ) (rem : List (ℕ × ℕ)),
        rem.Nodup →
        rem.length ≤ fuel →
        (∀ z ∈ rem, z ∈ eds) →
        (∀ z ∈ rem, nxt z ∈ rem) →
        let cycs := collectEdgeCyclesAux nxt M fuel rem
        (∀ cyc ∈ cycs,
          (∀ x ∈ cyc, x ∈ rem) ∧
          3 ≤ cyc.length ∧
          cyc.Nodup ∧
          (∀ k : Fin cyc.length,
            cyc[k.val]'k.isLt ∈ eds ∧
            cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
              nxt (cyc[k.val]'k.isLt))) ∧
        List.Pairwise List.Disjoint cycs := by
      intro fuel
      induction fuel with
      | zero =>
        intro rem _ _ _ _
        simp [collectEdgeCyclesAux]
      | succ fuel ih =>
        intro rem hRemNd hRemLen hRemEds hRemMaps
        cases rem with
        | nil => simp [collectEdgeCyclesAux]
        | cons e rest =>
          have he_eds : e ∈ eds := hRemEds e (by simp)
          obtain ⟨hLen3, he_cyc, hCycNd, hCycStep, hCycInv⟩ := hTraceSpec e he_eds
          obtain ⟨hCycSub, hCycBi⟩ := hCycInv (e :: rest) hRemEds hRemMaps (by simp)
          let cyc := traceEdgeCycle nxt e M e
          let rem' := (e :: rest).filter (fun x => !cyc.contains x)
          have hRem'Nd : rem'.Nodup := hRemNd.filter _
          have hRem'Len : rem'.length ≤ fuel := by
            have he_cont : cyc.contains e = true := List.contains_iff_mem.mpr he_cyc
            have hRem'Eq : rem' = rest.filter (fun x => !cyc.contains x) := by
              dsimp only [rem', List.filter]
              rw [he_cont]
              rfl
            rw [hRem'Eq]
            have h1 : (rest.filter (fun x => !cyc.contains x)).length ≤ rest.length :=
              List.length_filter_le _ _
            simp only [List.length_cons] at hRemLen
            omega
          have hRem'Sub : ∀ z ∈ rem', z ∈ e :: rest := fun z hz => (List.mem_filter.mp hz).1
          have hRem'Eds : ∀ z ∈ rem', z ∈ eds := fun z hz => hRemEds z (hRem'Sub z hz)
          have hRem'Maps : ∀ z ∈ rem', nxt z ∈ rem' := by
            intro z hz
            rcases List.mem_filter.mp hz with ⟨hz_in, hz_ncont⟩
            rw [List.mem_filter]
            refine ⟨hRemMaps z hz_in, ?_⟩
            rw [Bool.not_eq_true'] at hz_ncont ⊢
            apply Bool.eq_false_iff.mpr
            intro hcont
            have hnz_cyc : nxt z ∈ cyc := List.contains_iff_mem.mp hcont
            have hz_cyc : z ∈ cyc := (hCycBi z hz_in).mpr hnz_cyc
            have hc_true : cyc.contains z = true := List.contains_iff_mem.mpr hz_cyc
            rw [hc_true] at hz_ncont
            cases hz_ncont
          obtain ⟨ihAll, ihDisj⟩ := ih rem' hRem'Nd hRem'Len hRem'Eds hRem'Maps
          dsimp only [collectEdgeCyclesAux]
          refine ⟨?_, ?_⟩
          · intro c hc
            rw [List.mem_cons] at hc
            rcases hc with rfl | hc_tl
            · exact ⟨hCycSub, hLen3, hCycNd, hCycStep⟩
            · obtain ⟨hc_sub', hc_len, hc_nd, hc_step⟩ := ihAll c hc_tl
              exact ⟨fun x hx => hRem'Sub x (hc_sub' x hx), hc_len, hc_nd, hc_step⟩
          · rw [List.pairwise_cons]
            refine ⟨?_, ihDisj⟩
            intro c' hc' x hx_cyc hx_c'
            have hx_rem' : x ∈ rem' := (ihAll c' hc').1 x hx_c'
            rcases List.mem_filter.mp hx_rem' with ⟨_, hx_ncont⟩
            have hx_cont : cyc.contains x = true := List.contains_iff_mem.mpr hx_cyc
            rw [hx_cont] at hx_ncont
            cases hx_ncont

    let cycs := rawSliceEdgeCycles R X t
    obtain ⟨hCycsProps, hCycsDisj⟩ :=
      hAuxSpec M eds hEdsNd le_rfl (fun _ h => h) hMaps
    change (∀ cyc ∈ cycs, _) at hCycsProps
    change List.Pairwise List.Disjoint cycs at hCycsDisj

    have hCycsNe : 1 ≤ cycs.length := by
      dsimp only [cycs, rawSliceEdgeCycles]
      cases hEds : activeMeshEdges R X t with
      | nil =>
        have : (activeMeshEdges R X t).length = 0 := by rw [hEds]; rfl
        dsimp only [eds] at hEdsNe
        omega
      | cons e₀ rest =>
        simp [collectEdgeCyclesAux]

    have hCycUnique : ∀ (i j : Fin cycs.length)
        (k₁ : Fin (cycs[i.val]'i.isLt).length)
        (k₂ : Fin (cycs[j.val]'j.isLt).length),
        (cycs[i.val]'i.isLt)[k₁.val]'k₁.isLt = (cycs[j.val]'j.isLt)[k₂.val]'k₂.isLt →
        i = j ∧ k₁.val = k₂.val := by
      intro i j k₁ k₂ heq
      have hmem_i : (cycs[i.val]'i.isLt)[k₁.val]'k₁.isLt ∈ cycs[i.val]'i.isLt :=
        List.getElem_mem k₁.isLt
      have hmem_j : (cycs[i.val]'i.isLt)[k₁.val]'k₁.isLt ∈ cycs[j.val]'j.isLt := by
        rw [heq]; exact List.getElem_mem k₂.isLt
      have hij : i = j := by
        rcases lt_trichotomy i.val j.val with hlt | hval_eq | hgt
        · exact False.elim
            (List.pairwise_iff_getElem.mp hCycsDisj i.val j.val i.isLt j.isLt hlt hmem_i hmem_j)
        · exact Fin.ext hval_eq
        · exact False.elim
            (List.pairwise_iff_getElem.mp hCycsDisj j.val i.val j.isLt i.isLt hgt hmem_j hmem_i)
      subst hij
      have hNd_i : (cycs[i.val]'i.isLt).Nodup :=
        (hCycsProps (cycs[i.val]'i.isLt) (List.getElem_mem i.isLt)).2.2.1
      exact ⟨rfl, (List.Nodup.getElem_inj_iff hNd_i).mp heq⟩

    
    have hCurveDecomp : ∀ (P : List R3) (s : ℝ),
        3 ≤ P.length →
        s ∈ Set.Ico (0 : ℝ) (P.length : ℝ) →
        ∃ (k : Fin P.length) (β : ℝ),
          β ∈ Set.Ico (0 : ℝ) 1 ∧
          s = (k.val : ℝ) + β ∧
          plCurve P s =
            (1 - β) • P[k.val]'k.isLt +
              β • P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) := by
      intro P s hPlen hs
      have hne0 : P.length ≠ 0 := by omega
      have hn_pos : (0 : ℝ) < (P.length : ℝ) := by exact_mod_cast (show 0 < P.length by omega)
      have hdiv_mem : s / (P.length : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨div_nonneg hs.1 (le_of_lt hn_pos), (div_lt_one hn_pos).mpr hs.2⟩
      have hfl_div : Int.floor (s / (P.length : ℝ)) = 0 := Int.floor_eq_zero_iff.mpr hdiv_mem
      have hfl_nonneg : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs.1
      have hfl_lt : Int.floor s < (P.length : ℤ) := Int.floor_lt.mpr hs.2
      let k_nat : ℕ := (Int.floor s).toNat
      have hk_int : (k_nat : ℤ) = Int.floor s := Int.toNat_of_nonneg hfl_nonneg
      have hk_lt : k_nat < P.length := by
        have : (k_nat : ℤ) < (P.length : ℤ) := by rwa [hk_int]
        exact Int.ofNat_lt.mp this
      have hk_real : (k_nat : ℝ) = (Int.floor s : ℝ) := by exact_mod_cast hk_int
      let β : ℝ := s - (k_nat : ℝ)
      have hβ_nonneg : 0 ≤ β := by
        dsimp only [β]
        rw [hk_real]
        linarith [Int.floor_le s]
      have hβ_lt1 : β < 1 := by
        dsimp only [β]
        rw [hk_real]
        linarith [Int.lt_floor_add_one s]
      refine ⟨⟨k_nat, hk_lt⟩, β, ⟨hβ_nonneg, hβ_lt1⟩, by dsimp [β]; ring, ?_⟩
      unfold plCurve
      simp only [hne0, ↓reduceDIte]
      have hs_sub : s - (P.length : ℝ) * (Int.floor (s / (P.length : ℝ)) : ℝ) = s := by
        rw [hfl_div]; simp
      simp only [hs_sub]
      have hk_mod : k_nat % P.length = k_nat := Nat.mod_eq_of_lt hk_lt
      simp only [k_nat, β, hk_mod]

    
    let e_T : (ℕ × ℕ × ℕ) → ℕ → ℝ × ℝ × ℝ := fun T u =>
      (if u = T.1 then 1 else 0,
       if u = T.2.1 then 1 else 0,
       if u = T.2.2 then 1 else 0)

    have he_T_props : ∀ (T : ℕ × ℕ × ℕ) (u : ℕ),
        List.Nodup [T.1, T.2.1, T.2.2] →
        u ∈ [T.1, T.2.1, T.2.2] →
        IsBarycentric3 (e_T T u) ∧
        plEvalTri X T (e_T T u) = X u ∧
        ∀ v : ℕ, plTriWeight T (e_T T u) v = if v = u then 1 else 0 := by
      rintro ⟨a, b, c⟩ u hNd hu
      have hab : a ≠ b := by rintro rfl; simp at hNd
      have hac : a ≠ c := by rintro rfl; simp at hNd
      have hbc : b ≠ c := by rintro rfl; simp at hNd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with hu | hu | hu <;> subst u
      · refine ⟨?_, ?_, ?_⟩
        · simp [e_T, IsBarycentric3, hab, hac]
        · simp [e_T, plEvalTri, hab, hac]
        · intro v; simp [e_T, plTriWeight, hab, hac]
      · refine ⟨?_, ?_, ?_⟩
        · simp [e_T, IsBarycentric3, Ne.symm hab, hbc]
        · simp [e_T, plEvalTri, Ne.symm hab, hbc]
        · intro v; simp [e_T, plTriWeight, Ne.symm hab, hbc]
      · refine ⟨?_, ?_, ?_⟩
        · simp [e_T, IsBarycentric3, Ne.symm hac, Ne.symm hbc]
        · simp [e_T, plEvalTri, Ne.symm hac, Ne.symm hbc]
        · intro v; simp [e_T, plTriWeight, Ne.symm hac, Ne.symm hbc]

    have hBaryConv : ∀ (w₁ w₂ : ℝ × ℝ × ℝ) (a b : ℝ),
        0 ≤ a → 0 ≤ b → a + b = 1 →
        IsBarycentric3 w₁ → IsBarycentric3 w₂ →
        IsBarycentric3 (a • w₁ + b • w₂) := by
      rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ a b ha hb hab ⟨hx₁, hy₁, hz₁, hs₁⟩ ⟨hx₂, hy₂, hz₂, hs₂⟩
      change 0 ≤ a * x₁ + b * x₂ ∧ 0 ≤ a * y₁ + b * y₂ ∧ 0 ≤ a * z₁ + b * z₂ ∧
        (a * x₁ + b * x₂) + (a * y₁ + b * y₂) + (a * z₁ + b * z₂) = 1
      refine ⟨by positivity, by positivity, by positivity, ?_⟩
      calc (a * x₁ + b * x₂) + (a * y₁ + b * y₂) + (a * z₁ + b * z₂)
          = a * (x₁ + y₁ + z₁) + b * (x₂ + y₂ + z₂) := by ring
        _ = a * 1 + b * 1 := by rw [hs₁, hs₂]
        _ = 1 := by linarith

    have hEvalLin : ∀ (T : ℕ × ℕ × ℕ) (w₁ w₂ : ℝ × ℝ × ℝ) (a b : ℝ),
        plEvalTri X T (a • w₁ + b • w₂) = a • plEvalTri X T w₁ + b • plEvalTri X T w₂ := by
      rintro T ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ a b
      unfold plEvalTri
      change (a * x₁ + b * x₂) • X T.1 + (a * y₁ + b * y₂) • X T.2.1 +
          (a * z₁ + b * z₂) • X T.2.2 =
        a • (x₁ • X T.1 + y₁ • X T.2.1 + z₁ • X T.2.2) +
          b • (x₂ • X T.1 + y₂ • X T.2.1 + z₂ • X T.2.2)
      simp only [add_smul, mul_smul, smul_add]
      abel

    have hWeightLin : ∀ (T : ℕ × ℕ × ℕ) (w₁ w₂ : ℝ × ℝ × ℝ) (a b : ℝ) (v : ℕ),
        plTriWeight T (a • w₁ + b • w₂) v =
          a * plTriWeight T w₁ v + b * plTriWeight T w₂ v := by
      rintro T ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ a b v
      unfold plTriWeight
      change (if v = T.1 then a * x₁ + b * x₂ else 0) +
          (if v = T.2.1 then a * y₁ + b * y₂ else 0) +
          (if v = T.2.2 then a * z₁ + b * z₂ else 0) = _
      split_ifs <;> ring

    let edgeAlpha : ℕ × ℕ → ℝ :=
      fun e => (t - (X e.2).2) / ((X e.1).2 - (X e.2).2)
    let w_edge : (ℕ × ℕ × ℕ) → (ℕ × ℕ) → ℝ × ℝ × ℝ :=
      fun T e => edgeAlpha e • e_T T e.1 + (1 - edgeAlpha e) • e_T T e.2

    have hw_edge_props : ∀ (T : ℕ × ℕ × ℕ) (e : ℕ × ℕ),
        List.Nodup [T.1, T.2.1, T.2.2] →
        e.1 ∈ [T.1, T.2.1, T.2.2] →
        e.2 ∈ [T.1, T.2.1, T.2.2] →
        (X e.1).2 > t → t > (X e.2).2 →
        0 < edgeAlpha e ∧ edgeAlpha e < 1 ∧
        IsBarycentric3 (w_edge T e) ∧
        plEvalTri X T (w_edge T e) = (plLevelPt X t e, t) ∧
        ∀ v : ℕ, plTriWeight T (w_edge T e) v =
          edgeAlpha e * (if v = e.1 then 1 else 0) +
            (1 - edgeAlpha e) * (if v = e.2 then 1 else 0) := by
      intro T e hNd he1 he2 hgt hlt
      have hden : 0 < (X e.1).2 - (X e.2).2 := by linarith
      have hnum : 0 < t - (X e.2).2 := by linarith
      have hα_pos : 0 < edgeAlpha e := div_pos hnum hden
      have hα_lt1 : edgeAlpha e < 1 := (div_lt_one hden).mpr (by linarith)
      obtain ⟨hb1, hev1, hwt1⟩ := he_T_props T e.1 hNd he1
      obtain ⟨hb2, hev2, hwt2⟩ := he_T_props T e.2 hNd he2
      refine ⟨hα_pos, hα_lt1, ?_, ?_, ?_⟩
      · exact hBaryConv _ _ _ _ (le_of_lt hα_pos) (by linarith) (by ring) hb1 hb2
      · rw [hEvalLin, hev1, hev2]
        apply Prod.ext
        · rfl
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          have hmul : edgeAlpha e * ((X e.1).2 - (X e.2).2) = t - (X e.2).2 :=
            div_mul_cancel₀ _ (ne_of_gt hden)
          calc edgeAlpha e * (X e.1).2 + (1 - edgeAlpha e) * (X e.2).2
              = (X e.2).2 + edgeAlpha e * ((X e.1).2 - (X e.2).2) := by ring
            _ = (X e.2).2 + (t - (X e.2).2) := by rw [hmul]
            _ = t := by ring
      · intro v
        rw [hWeightLin, hwt1, hwt2]

    let w_seg : (ℕ × ℕ × ℕ) → (ℕ × ℕ) → (ℕ × ℕ) → ℝ → ℝ × ℝ × ℝ :=
      fun T e e' β => (1 - β) • w_edge T e + β • w_edge T e'

    have hw_seg_anatomy : ∀ (T : ℕ × ℕ × ℕ) (e e' : ℕ × ℕ),
        List.Nodup [T.1, T.2.1, T.2.2] →
        e ∈ triEdges T →
        (e'.2, e'.1) ∈ triEdges T →
        (X e.1).2 > t → t > (X e.2).2 →
        (X e'.1).2 > t → t > (X e'.2).2 →
        ∃ (z : ℕ) (γ : ℝ),
          e.1 ≠ e.2 ∧ e.1 ≠ z ∧ e.2 ≠ z ∧
          0 < γ ∧
          (∀ v : ℕ, v ∈ [T.1, T.2.1, T.2.2] ↔ (v = e.1 ∨ v = e.2 ∨ v = z)) ∧
          (∀ β ∈ Set.Ico (0 : ℝ) 1,
            IsBarycentric3 (w_seg T e e' β) ∧
            plEvalTri X T (w_seg T e e' β) =
              ((1 - β) • plLevelPt X t e + β • plLevelPt X t e', t) ∧
            plTriWeight T (w_seg T e e' β) z = β * γ ∧
            (β = 0 → ∀ v : ℕ, 0 < plTriWeight T (w_seg T e e' β) v ↔ (v = e.1 ∨ v = e.2)) ∧
            (0 < β → ∀ v : ℕ, 0 < plTriWeight T (w_seg T e e' β) v ↔
              (v = e.1 ∨ v = e.2 ∨ v = z))) := by
      rintro ⟨a, b, c⟩ ⟨e1, e2⟩ ⟨d1, d2⟩ hNd he hd he1_gt he2_lt hd1_gt hd2_lt
      have he_mem : e1 ∈ [a, b, c] ∧ e2 ∈ [a, b, c] := by
        simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
        rcases he with ⟨he1, he2⟩ | ⟨he1, he2⟩ | ⟨he1, he2⟩ <;> subst e1 e2 <;> simp
      have hd_mem : d1 ∈ [a, b, c] ∧ d2 ∈ [a, b, c] := by
        simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hd
        rcases hd with ⟨hd2, hd1⟩ | ⟨hd2, hd1⟩ | ⟨hd2, hd1⟩ <;> subst d1 d2 <;> simp
      obtain ⟨hαe_pos, hαe_lt1, hBe, hEve, hWte⟩ :=
        hw_edge_props (a, b, c) (e1, e2) hNd he_mem.1 he_mem.2 he1_gt he2_lt
      obtain ⟨hαd_pos, hαd_lt1, hBd, hEvd, hWtd⟩ :=
        hw_edge_props (a, b, c) (d1, d2) hNd hd_mem.1 hd_mem.2 hd1_gt hd2_lt
      have hSegBase : ∀ β ∈ Set.Ico (0 : ℝ) 1,
          IsBarycentric3 (w_seg (a, b, c) (e1, e2) (d1, d2) β) ∧
          plEvalTri X (a, b, c) (w_seg (a, b, c) (e1, e2) (d1, d2) β) =
            ((1 - β) • plLevelPt X t (e1, e2) + β • plLevelPt X t (d1, d2), t) ∧
          ∀ v : ℕ, plTriWeight (a, b, c) (w_seg (a, b, c) (e1, e2) (d1, d2) β) v =
            (1 - β) * (edgeAlpha (e1, e2) * (if v = e1 then 1 else 0) +
              (1 - edgeAlpha (e1, e2)) * (if v = e2 then 1 else 0)) +
            β * (edgeAlpha (d1, d2) * (if v = d1 then 1 else 0) +
              (1 - edgeAlpha (d1, d2)) * (if v = d2 then 1 else 0)) := by
        intro β ⟨hβ0, hβ1⟩
        refine ⟨hBaryConv _ _ _ _ (by linarith) hβ0 (by ring) hBe hBd, ?_, ?_⟩
        · dsimp only [w_seg]
          rw [hEvalLin, hEve, hEvd]
          apply Prod.ext
          · rfl
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
        · intro v
          dsimp only [w_seg]
          rw [hWeightLin, hWte, hWtd]
      have hSupportShared1 : ∀ (x y z : ℕ) (α₁ α₂ β : ℝ),
          x ≠ y → x ≠ z → y ≠ z →
          0 < α₁ → α₁ < 1 → 0 < α₂ → α₂ < 1 → β ∈ Set.Ico (0 : ℝ) 1 →
          let W := fun v : ℕ =>
            (1 - β) * (α₁ * (if v = x then 1 else 0) + (1 - α₁) * (if v = y then 1 else 0)) +
            β * (α₂ * (if v = x then 1 else 0) + (1 - α₂) * (if v = z then 1 else 0))
          W z = β * (1 - α₂) ∧
          (β = 0 → ∀ v : ℕ, 0 < W v ↔ (v = x ∨ v = y)) ∧
          (0 < β → ∀ v : ℕ, 0 < W v ↔ (v = x ∨ v = y ∨ v = z)) := by
        intro x y z α₁ α₂ β hxy hxz hyz hα₁0 hα₁1 hα₂0 hα₂1 ⟨hβ0, hβ1⟩ W
        have h1β : 0 < 1 - β := by linarith
        have h1α₁ : 0 < 1 - α₁ := by linarith
        have h1α₂ : 0 < 1 - α₂ := by linarith
        refine ⟨by simp [W, Ne.symm hxz, Ne.symm hyz], ?_, ?_⟩
        · rintro rfl v
          by_cases hvx : v = x
          · subst hvx; simp [W, hxy, hα₁0]
          · by_cases hvy : v = y
            · subst hvy; simp [W, hvx, h1α₁]
            · simp [W, hvx, hvy]
        · intro hβ_pos v
          by_cases hvx : v = x
          · subst hvx
            have hpos : 0 < W v := by
              dsimp only [W]
              simp only [↓reduceIte, hxy, hxz, mul_one, mul_zero, add_zero]
              positivity
            exact ⟨fun _ => Or.inl rfl, fun _ => hpos⟩
          · by_cases hvy : v = y
            · subst hvy
              have hpos : 0 < W v := by
                dsimp only [W]
                simp only [hvx, ↓reduceIte, hyz, mul_zero, zero_add, mul_one, add_zero]
                positivity
              exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => hpos⟩
            · by_cases hvz : v = z
              · subst hvz
                have hpos : 0 < W v := by
                  dsimp only [W]
                  simp only [hvx, hvy, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one]
                  exact mul_pos hβ_pos h1α₂
                exact ⟨fun _ => Or.inr (Or.inr rfl), fun _ => hpos⟩
              · simp [W, hvx, hvy, hvz]
      have hSupportShared2 : ∀ (x y z : ℕ) (α₁ α₂ β : ℝ),
          x ≠ y → x ≠ z → y ≠ z →
          0 < α₁ → α₁ < 1 → 0 < α₂ → α₂ < 1 → β ∈ Set.Ico (0 : ℝ) 1 →
          let W := fun v : ℕ =>
            (1 - β) * (α₁ * (if v = x then 1 else 0) + (1 - α₁) * (if v = y then 1 else 0)) +
            β * (α₂ * (if v = z then 1 else 0) + (1 - α₂) * (if v = y then 1 else 0))
          W z = β * α₂ ∧
          (β = 0 → ∀ v : ℕ, 0 < W v ↔ (v = x ∨ v = y)) ∧
          (0 < β → ∀ v : ℕ, 0 < W v ↔ (v = x ∨ v = y ∨ v = z)) := by
        intro x y z α₁ α₂ β hxy hxz hyz hα₁0 hα₁1 hα₂0 hα₂1 ⟨hβ0, hβ1⟩ W
        have h1β : 0 < 1 - β := by linarith
        have h1α₁ : 0 < 1 - α₁ := by linarith
        have h1α₂ : 0 < 1 - α₂ := by linarith
        refine ⟨by simp [W, Ne.symm hxz, Ne.symm hyz], ?_, ?_⟩
        · rintro rfl v
          by_cases hvx : v = x
          · subst hvx; simp [W, hxy, hα₁0]
          · by_cases hvy : v = y
            · subst hvy; simp [W, hvx, h1α₁]
            · simp [W, hvx, hvy]
        · intro hβ_pos v
          by_cases hvx : v = x
          · subst hvx
            have hpos : 0 < W v := by
              dsimp only [W]
              simp only [↓reduceIte, hxy, hxz, mul_one, mul_zero, add_zero]
              positivity
            exact ⟨fun _ => Or.inl rfl, fun _ => hpos⟩
          · by_cases hvy : v = y
            · subst hvy
              have hpos : 0 < W v := by
                dsimp only [W]
                simp only [hvx, ↓reduceIte, hyz, mul_zero, zero_add, mul_one]
                positivity
              exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => hpos⟩
            · by_cases hvz : v = z
              · subst hvz
                have hpos : 0 < W v := by
                  dsimp only [W]
                  simp only [hvx, hvy, ↓reduceIte, mul_zero, add_zero, mul_one, zero_add]
                  exact mul_pos hβ_pos hα₂0
                exact ⟨fun _ => Or.inr (Or.inr rfl), fun _ => hpos⟩
              · simp [W, hvx, hvy, hvz]
      have hab : a ≠ b := by rintro rfl; simp at hNd
      have hac : a ≠ c := by rintro rfl; simp at hNd
      have hbc : b ≠ c := by rintro rfl; simp at hNd
      simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he hd
      rcases he with ⟨he1, he2⟩ | ⟨he1, he2⟩ | ⟨he1, he2⟩ <;> subst e1 e2 <;>
        rcases hd with ⟨hd2, hd1⟩ | ⟨hd2, hd1⟩ | ⟨hd2, hd1⟩ <;> subst d1 d2
      · linarith
      · refine ⟨c, edgeAlpha (c, b), hab, hac, hbc, hαd_pos,
          by intro v; simp only [List.mem_cons, List.not_mem_nil, or_false], ?_⟩
        intro β hβ
        obtain ⟨hB, hE, hW⟩ := hSegBase β hβ
        obtain ⟨hz, h0, hp⟩ := hSupportShared2 a b c _ _ β hab hac hbc
          hαe_pos hαe_lt1 hαd_pos hαd_lt1 hβ
        exact ⟨hB, hE, by rw [hW]; exact hz,
          fun hb0 v => by rw [hW]; exact h0 hb0 v,
          fun hbp v => by rw [hW]; exact hp hbp v⟩
      · refine ⟨c, 1 - edgeAlpha (a, c), hab, hac, hbc, by linarith,
          by intro v; simp only [List.mem_cons, List.not_mem_nil, or_false], ?_⟩
        intro β hβ
        obtain ⟨hB, hE, hW⟩ := hSegBase β hβ
        obtain ⟨hz, h0, hp⟩ := hSupportShared1 a b c _ _ β hab hac hbc
          hαe_pos hαe_lt1 hαd_pos hαd_lt1 hβ
        exact ⟨hB, hE, by rw [hW]; exact hz,
          fun hb0 v => by rw [hW]; exact h0 hb0 v,
          fun hbp v => by rw [hW]; exact hp hbp v⟩
      · refine ⟨a, 1 - edgeAlpha (b, a), hbc, Ne.symm hab, Ne.symm hac, by linarith,
          by intro v; simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto, ?_⟩
        intro β hβ
        obtain ⟨hB, hE, hW⟩ := hSegBase β hβ
        obtain ⟨hz, h0, hp⟩ := hSupportShared1 b c a _ _ β hbc (Ne.symm hab) (Ne.symm hac)
          hαe_pos hαe_lt1 hαd_pos hαd_lt1 hβ
        exact ⟨hB, hE, by rw [hW]; exact hz,
          fun hb0 v => by rw [hW]; exact h0 hb0 v,
          fun hbp v => by rw [hW]; exact hp hbp v⟩
      · linarith
      · refine ⟨a, edgeAlpha (a, c), hbc, Ne.symm hab, Ne.symm hac, hαd_pos,
          by intro v; simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto, ?_⟩
        intro β hβ
        obtain ⟨hB, hE, hW⟩ := hSegBase β hβ
        obtain ⟨hz, h0, hp⟩ := hSupportShared2 b c a _ _ β hbc (Ne.symm hab) (Ne.symm hac)
          hαe_pos hαe_lt1 hαd_pos hαd_lt1 hβ
        exact ⟨hB, hE, by rw [hW]; exact hz,
          fun hb0 v => by rw [hW]; exact h0 hb0 v,
          fun hbp v => by rw [hW]; exact hp hbp v⟩
      · refine ⟨b, edgeAlpha (b, a), Ne.symm hac, Ne.symm hbc, hab, hαd_pos,
          by intro v; simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto, ?_⟩
        intro β hβ
        obtain ⟨hB, hE, hW⟩ := hSegBase β hβ
        obtain ⟨hz, h0, hp⟩ := hSupportShared2 c a b _ _ β (Ne.symm hac) (Ne.symm hbc) hab
          hαe_pos hαe_lt1 hαd_pos hαd_lt1 hβ
        exact ⟨hB, hE, by rw [hW]; exact hz,
          fun hb0 v => by rw [hW]; exact h0 hb0 v,
          fun hbp v => by rw [hW]; exact hp hbp v⟩
      · refine ⟨b, 1 - edgeAlpha (c, b), Ne.symm hac, Ne.symm hbc, hab, by linarith,
          by intro v; simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto, ?_⟩
        intro β hβ
        obtain ⟨hB, hE, hW⟩ := hSegBase β hβ
        obtain ⟨hz, h0, hp⟩ := hSupportShared1 c a b _ _ β (Ne.symm hac) (Ne.symm hbc) hab
          hαe_pos hαe_lt1 hαd_pos hαd_lt1 hβ
        exact ⟨hB, hE, by rw [hW]; exact hz,
          fun hb0 v => by rw [hW]; exact h0 hb0 v,
          fun hbp v => by rw [hW]; exact hp hbp v⟩
      · linarith

    have hSegInj : ∀ (e₁ e₂ : ℕ × ℕ) (β₁ β₂ : ℝ),
        e₁ ∈ eds → e₂ ∈ eds →
        β₁ ∈ Set.Ico (0 : ℝ) 1 → β₂ ∈ Set.Ico (0 : ℝ) 1 →
        (1 - β₁) • plLevelPt X t e₁ + β₁ • plLevelPt X t (nxt e₁) =
          (1 - β₂) • plLevelPt X t e₂ + β₂ • plLevelPt X t (nxt e₂) →
        e₁ = e₂ ∧ β₁ = β₂ := by
      intro e₁ e₂ β₁ β₂ he₁ he₂ hβ₁ hβ₂ hPtEq
      obtain ⟨T₁, hT₁, hOpt₁, he₁_T₁, hn₁_T₁, he₁_gt, he₁_lt, hn₁_gt, hn₁_lt⟩ :=
        hPairWitness e₁ (nxt e₁) (hPairMem e₁ he₁)
      obtain ⟨T₂, hT₂, hOpt₂, he₂_T₂, hn₂_T₂, he₂_gt, he₂_lt, hn₂_gt, hn₂_lt⟩ :=
        hPairWitness e₂ (nxt e₂) (hPairMem e₂ he₂)
      obtain ⟨z₁, γ₁, hne12_1, hne1z_1, hne2z_1, hγ₁_pos, hV₁, hSeg₁⟩ :=
        hw_seg_anatomy T₁ e₁ (nxt e₁) (hTriV T₁ hT₁).2.2.2 he₁_T₁ hn₁_T₁ he₁_gt he₁_lt hn₁_gt hn₁_lt
      obtain ⟨z₂, γ₂, hne12_2, hne1z_2, hne2z_2, hγ₂_pos, hV₂, hSeg₂⟩ :=
        hw_seg_anatomy T₂ e₂ (nxt e₂) (hTriV T₂ hT₂).2.2.2 he₂_T₂ hn₂_T₂ he₂_gt he₂_lt hn₂_gt hn₂_lt
      obtain ⟨hB₁, hEv₁, hWz₁, hSup0_1, hSupP_1⟩ := hSeg₁ β₁ hβ₁
      obtain ⟨hB₂, hEv₂, _, hSup0_2, hSupP_2⟩ := hSeg₂ β₂ hβ₂
      have hEvalEq : plEvalTri X T₁ (w_seg T₁ e₁ (nxt e₁) β₁) =
          plEvalTri X T₂ (w_seg T₂ e₂ (nxt e₂) β₂) := by
        rw [hEv₁, hEv₂, hPtEq]
      have hWtEq : ∀ u : ℕ, plTriWeight T₁ (w_seg T₁ e₁ (nxt e₁) β₁) u =
          plTriWeight T₂ (w_seg T₂ e₂ (nxt e₂) β₂) u :=
        hInj4 T₁ hT₁ _ hB₁ T₂ hT₂ _ hB₂ hEvalEq
      rcases eq_or_lt_of_le hβ₁.1 with hβ₁0 | hβ₁_pos <;>
        rcases eq_or_lt_of_le hβ₂.1 with hβ₂0 | hβ₂_pos
      · 
        have hS1 := hSup0_1 hβ₁0.symm
        have hS2 := hSup0_2 hβ₂0.symm
        have h1_in : e₁.1 = e₂.1 ∨ e₁.1 = e₂.2 := by
          rw [← hS2 e₁.1, ← hWtEq e₁.1, hS1 e₁.1]
          exact Or.inl rfl
        have h2_in : e₁.2 = e₂.1 ∨ e₁.2 = e₂.2 := by
          rw [← hS2 e₁.2, ← hWtEq e₁.2, hS1 e₁.2]
          exact Or.inr rfl
        have hfst : e₁.1 = e₂.1 := by
          rcases h1_in with h | h
          · exact h
          · rw [h] at he₁_gt; linarith
        have hsnd : e₁.2 = e₂.2 := by
          rcases h2_in with h | h
          · rw [h] at he₁_lt; linarith
          · exact h
        exact ⟨Prod.ext hfst hsnd, by linarith⟩
      · 
        have hS1 := hSup0_1 hβ₁0.symm
        have hS2 := hSupP_2 hβ₂_pos
        have hm1 : e₂.1 = e₁.1 ∨ e₂.1 = e₁.2 := by
          rw [← hS1 e₂.1, hWtEq e₂.1, hS2 e₂.1]; exact Or.inl rfl
        have hm2 : e₂.2 = e₁.1 ∨ e₂.2 = e₁.2 := by
          rw [← hS1 e₂.2, hWtEq e₂.2, hS2 e₂.2]; exact Or.inr (Or.inl rfl)
        have hmz : z₂ = e₁.1 ∨ z₂ = e₁.2 := by
          rw [← hS1 z₂, hWtEq z₂, hS2 z₂]; exact Or.inr (Or.inr rfl)
        omega
      · 
        have hS1 := hSupP_1 hβ₁_pos
        have hS2 := hSup0_2 hβ₂0.symm
        have hm1 : e₁.1 = e₂.1 ∨ e₁.1 = e₂.2 := by
          rw [← hS2 e₁.1, ← hWtEq e₁.1, hS1 e₁.1]; exact Or.inl rfl
        have hm2 : e₁.2 = e₂.1 ∨ e₁.2 = e₂.2 := by
          rw [← hS2 e₁.2, ← hWtEq e₁.2, hS1 e₁.2]; exact Or.inr (Or.inl rfl)
        have hmz : z₁ = e₂.1 ∨ z₁ = e₂.2 := by
          rw [← hS2 z₁, ← hWtEq z₁, hS1 z₁]; exact Or.inr (Or.inr rfl)
        omega
      · 
        have hS1 := hSupP_1 hβ₁_pos
        have hS2 := hSupP_2 hβ₂_pos
        have hT_eq : T₁ = T₂ := by
          apply hTriEq T₁ hT₁ T₂ hT₂
          intro u
          rw [hV₁ u, ← hS1 u, hWtEq u, hS2 u, ← hV₂ u]
        subst hT_eq
        have hp_eq : (e₁, nxt e₁) = (e₂, nxt e₂) := by
          rw [hOpt₂] at hOpt₁
          injection hOpt₁ with hv
          exact hv.symm
        have he_eq : e₁ = e₂ := (Prod.mk.inj hp_eq).1
        subst he_eq
        have hWz₁_2 : plTriWeight T₁ (w_seg T₁ e₁ (nxt e₁) β₂) z₁ = β₂ * γ₁ :=
          (hSeg₁ β₂ hβ₂).2.2.1
        have hmul_eq : β₁ * γ₁ = β₂ * γ₁ := by
          rw [← hWz₁, ← hWz₁_2]
          exact hWtEq z₁
        exact ⟨rfl, mul_right_cancel₀ (ne_of_gt hγ₁_pos) hmul_eq⟩

    
    let polys := rawSlicePolys R X t
    have hPolysLen : polys.length = cycs.length := by
      simp [polys, rawSlicePolys, cycs]

    have hJointInj : ∀ (i j : Fin polys.length),
        ∀ s₁ ∈ Set.Ico (0 : ℝ) ((polys[i.val]'i.isLt).length : ℝ),
        ∀ s₂ ∈ Set.Ico (0 : ℝ) ((polys[j.val]'j.isLt).length : ℝ),
        plCurve (polys[i.val]'i.isLt) s₁ = plCurve (polys[j.val]'j.isLt) s₂ →
        i = j ∧ s₁ = s₂ := by
      intro i j s₁ hs₁ s₂ hs₂ hCurveEq
      have hi_c : i.val < cycs.length := hPolysLen ▸ i.isLt
      have hj_c : j.val < cycs.length := hPolysLen ▸ j.isLt
      let cyc₁ := cycs[i.val]'hi_c
      let cyc₂ := cycs[j.val]'hj_c
      have hPi : polys[i.val]'i.isLt = cyc₁.map (plLevelPt X t) := by
        simp [polys, rawSlicePolys, cyc₁, cycs]
      have hPj : polys[j.val]'j.isLt = cyc₂.map (plLevelPt X t) := by
        simp [polys, rawSlicePolys, cyc₂, cycs]
      have hPi_len : (polys[i.val]'i.isLt).length = cyc₁.length := by
        rw [hPi, List.length_map]
      have hPj_len : (polys[j.val]'j.isLt).length = cyc₂.length := by
        rw [hPj, List.length_map]
      have hLen₁ : 3 ≤ (polys[i.val]'i.isLt).length := by
        rw [hPi_len]
        exact (hCycsProps cyc₁ (List.getElem_mem hi_c)).2.1
      have hLen₂ : 3 ≤ (polys[j.val]'j.isLt).length := by
        rw [hPj_len]
        exact (hCycsProps cyc₂ (List.getElem_mem hj_c)).2.1
      obtain ⟨k₁, β₁, hβ₁, hs₁_eq, hC₁⟩ := hCurveDecomp _ s₁ hLen₁ hs₁
      obtain ⟨k₂, β₂, hβ₂, hs₂_eq, hC₂⟩ := hCurveDecomp _ s₂ hLen₂ hs₂
      have hk₁_c : k₁.val < cyc₁.length := Nat.lt_of_lt_of_eq k₁.isLt hPi_len
      have hk₂_c : k₂.val < cyc₂.length := Nat.lt_of_lt_of_eq k₂.isLt hPj_len
      obtain ⟨he₁_eds, hStep₁⟩ :=
        (hCycsProps cyc₁ (List.getElem_mem hi_c)).2.2.2 ⟨k₁.val, hk₁_c⟩
      obtain ⟨he₂_eds, hStep₂⟩ :=
        (hCycsProps cyc₂ (List.getElem_mem hj_c)).2.2.2 ⟨k₂.val, hk₂_c⟩
      have hV₁_a : (polys[i.val]'i.isLt)[k₁.val]'k₁.isLt =
          plLevelPt X t (cyc₁[k₁.val]'hk₁_c) := by
        simp [hPi]
      have hV₁_b : (polys[i.val]'i.isLt)[(k₁.val + 1) % (polys[i.val]'i.isLt).length]'(
          Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt)) =
          plLevelPt X t (nxt (cyc₁[k₁.val]'hk₁_c)) := by
        simp [hPi, hStep₁]
      have hV₂_a : (polys[j.val]'j.isLt)[k₂.val]'k₂.isLt =
          plLevelPt X t (cyc₂[k₂.val]'hk₂_c) := by
        simp [hPj]
      have hV₂_b : (polys[j.val]'j.isLt)[(k₂.val + 1) % (polys[j.val]'j.isLt).length]'(
          Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt)) =
          plLevelPt X t (nxt (cyc₂[k₂.val]'hk₂_c)) := by
        simp [hPj, hStep₂]
      rw [hV₁_a, hV₁_b] at hC₁
      rw [hV₂_a, hV₂_b] at hC₂
      rw [hC₁, hC₂] at hCurveEq
      obtain ⟨he_eq, hβ_eq⟩ := hSegInj _ _ β₁ β₂ he₁_eds he₂_eds hβ₁ hβ₂ hCurveEq
      obtain ⟨hc_eq, hk_eq⟩ :=
        hCycUnique ⟨i.val, hi_c⟩ ⟨j.val, hj_c⟩ ⟨k₁.val, hk₁_c⟩ ⟨k₂.val, hk₂_c⟩ he_eq
      have hi_eq : i = j := Fin.ext (congrArg (fun x : Fin cycs.length => x.val) hc_eq)
      refine ⟨hi_eq, ?_⟩
      rw [hs₁_eq, hs₂_eq, hk_eq, hβ_eq]

    
    refine ⟨by rw [hPolysLen]; exact hCycsNe, ?_, ?_⟩
    · intro P hP
      rw [List.mem_iff_getElem] at hP
      rcases hP with ⟨idx, hidx, rfl⟩
      have hidx_c : idx < cycs.length := hPolysLen ▸ hidx
      have hP_eq : polys[idx]'hidx = (cycs[idx]'hidx_c).map (plLevelPt X t) := by
        simp [polys, rawSlicePolys, cycs]
      have hLen3 : 3 ≤ (polys[idx]'hidx).length := by
        rw [hP_eq, List.length_map]
        exact (hCycsProps (cycs[idx]'hidx_c) (List.getElem_mem hidx_c)).2.1
      refine ⟨hLen3, ?_⟩
      intro s₁ hs₁ s₂ hs₂ heq
      exact (hJointInj ⟨idx, hidx⟩ ⟨idx, hidx⟩ s₁ hs₁ s₂ hs₂ heq).2
    · intro i j hij
      rw [Set.disjoint_left]
      rintro p ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, heq⟩
      exact hij (hJointInj i j s₁ hs₁ s₂ hs₂ heq.symm).1

  · 
    intro t₁ t₂ ht₁ ht₁₂ hAvoid s ⟨hs₁, hs₂⟩
    have hLtEq : ∀ u < hexPolarNumVerts R, ((X u).2 < s) = ((X u).2 < t₁) := by
      intro u hu
      by_cases hu_int : u < hexPolarNumIntVerts R
      · rcases hAvoid u hu_int with hlo | hhi
        · exact propext ⟨fun _ => hlo, fun _ => lt_of_lt_of_le hlo hs₁⟩
        · exact propext ⟨fun h => by linarith, fun h => by linarith⟩
      · have h0 := hBdy u (Nat.le_of_not_lt hu_int) hu
        exact propext ⟨fun _ => by linarith, fun _ => by linarith⟩
    have hGtEq : ∀ u < hexPolarNumVerts R, (s < (X u).2) = (t₁ < (X u).2) := by
      intro u hu
      by_cases hu_int : u < hexPolarNumIntVerts R
      · rcases hAvoid u hu_int with hlo | hhi
        · exact propext ⟨fun h => by linarith, fun h => by linarith⟩
        · exact propext ⟨fun _ => lt_trans ht₁₂ hhi, fun _ => lt_of_le_of_lt hs₂ hhi⟩
      · have h0 := hBdy u (Nat.le_of_not_lt hu_int) hu
        exact propext ⟨fun h => by linarith, fun h => by linarith⟩
    have dec_congr : ∀ {P Q : Prop}, P = Q →
        @decide P (Classical.propDecidable P) = @decide Q (Classical.propDecidable Q) :=
      fun h => congrArg (fun R => @decide R (Classical.propDecidable R)) h
    have hStep : SublevelStep R X s = SublevelStep R X t₁ := by
      funext u₁ u₂
      apply propext
      unfold SublevelStep
      constructor <;> rintro ⟨hu₁, hu₂, hl₁, hl₂, hT⟩
      · rw [hLtEq u₁ hu₁] at hl₁
        rw [hLtEq u₂ hu₂] at hl₂
        exact ⟨hu₁, hu₂, hl₁, hl₂, hT⟩
      · rw [← hLtEq u₁ hu₁] at hl₁
        rw [← hLtEq u₂ hu₂] at hl₂
        exact ⟨hu₁, hu₂, hl₁, hl₂, hT⟩
    have hLow : sublevelLowVerts R X s = sublevelLowVerts R X t₁ := by
      unfold sublevelLowVerts
      apply List.filter_congr
      intro u hu
      rw [List.mem_range] at hu
      exact dec_congr (hLtEq u hu)
    have hReps : sublevelNonRootReps R X s = sublevelNonRootReps R X t₁ := by
      unfold sublevelNonRootReps
      rw [hLow, hStep]
    have hNum : rawSliceNumSecond R X s = rawSliceNumSecond R X t₁ := by
      unfold rawSliceNumSecond
      rw [hReps]
    have hComp : sublevelCompIdx R X s = sublevelCompIdx R X t₁ := by
      funext u
      unfold sublevelCompIdx
      rw [hStep, hReps]
    have hPairs : activeTransitionPairs R X s = activeTransitionPairs R X t₁ := by
      unfold activeTransitionPairs
      apply List.filterMap_congr
      intro T hT
      rcases hTriV T hT with ⟨h1, h2, h3, _⟩
      have heVerts : ∀ e ∈ ([(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] : List (ℕ × ℕ)),
          e.1 < hexPolarNumVerts R ∧ e.2 < hexPolarNumVerts R := by
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩
      have hFindIn :
          ([(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] : List (ℕ × ℕ)).find?
            (fun e => @decide ((X e.1).2 > s ∧ s > (X e.2).2) (Classical.propDecidable _)) =
          ([(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] : List (ℕ × ℕ)).find?
            (fun e => @decide ((X e.1).2 > t₁ ∧ t₁ > (X e.2).2) (Classical.propDecidable _)) := by
        apply List.find?_congr
        intro e he
        obtain ⟨he1, he2⟩ := heVerts e he
        apply dec_congr
        change (s < (X e.1).2 ∧ (X e.2).2 < s) = (t₁ < (X e.1).2 ∧ (X e.2).2 < t₁)
        rw [hGtEq e.1 he1, hLtEq e.2 he2]
      have hFindOut :
          ([(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] : List (ℕ × ℕ)).find?
            (fun e => @decide ((X e.1).2 < s ∧ s < (X e.2).2) (Classical.propDecidable _)) =
          ([(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] : List (ℕ × ℕ)).find?
            (fun e => @decide ((X e.1).2 < t₁ ∧ t₁ < (X e.2).2) (Classical.propDecidable _)) := by
        apply List.find?_congr
        intro e he
        obtain ⟨he1, he2⟩ := heVerts e he
        apply dec_congr
        rw [hLtEq e.1 he1, hGtEq e.2 he2]
      dsimp only
      rw [hFindIn, hFindOut]
    have hEdsEq : activeMeshEdges R X s = activeMeshEdges R X t₁ := by
      unfold activeMeshEdges
      rw [hPairs]
    have hNxtEq : nextActiveEdge R X s = nextActiveEdge R X t₁ := by
      funext e
      unfold nextActiveEdge
      rw [hPairs]
    have hCycsEq : rawSliceEdgeCycles R X s = rawSliceEdgeCycles R X t₁ := by
      unfold rawSliceEdgeCycles
      rw [hEdsEq, hNxtEq]
    have hScsEq : rawSliceSurfComps R X s = rawSliceSurfComps R X t₁ := by
      unfold rawSliceSurfComps
      rw [hCycsEq, hComp]
    exact ⟨hCycsEq, hScsEq, hNum⟩


theorem c2_star_arcs_and_sublevel_bijection (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ : ℕ) (δ_win : ℝ)
    (hR : 2 ≤ R)
    (hBdy : ∀ w, hexPolarNumIntVerts R ≤ w → w < hexPolarNumVerts R → (X w).2 = 0)
    (hTriV : ∀ T ∈ hexPolarTriangles R,
      T.1 < hexPolarNumVerts R ∧ T.2.1 < hexPolarNumVerts R ∧
      T.2.2 < hexPolarNumVerts R ∧ List.Nodup [T.1, T.2.1, T.2.2])
    (hDirNd : (hexPolarDirEdges R).Nodup)
    (hv₀ : v₀ < hexPolarNumIntVerts R)
    (hLink6 : (hexPolarLink R v₀).length = 6 ∧ (hexPolarLink R v₀).Nodup)
    (hLinkTri : ∀ k < 6,
      let u₁ := (hexPolarLink R v₀).getD k 0
      let u₂ := (hexPolarLink R v₀).getD ((k + 1) % 6) 0
      (v₀, u₁, u₂) ∈ hexPolarTriangles R ∨
      (u₂, v₀, u₁) ∈ hexPolarTriangles R ∨
      (u₁, u₂, v₀) ∈ hexPolarTriangles R)
    (hc : plSignChanges R X v₀ = 2)
    (hδ_pos : 0 < δ_win) (hδ_lt : δ_win < (X v₀).2)
    (h_sep : ∀ u < hexPolarNumIntVerts R, u ≠ v₀ → δ_win < |(X u).2 - (X v₀).2|) :
    ∃ (k₀ L : ℕ),
      k₀ < 6 ∧
      L ∈ Set.Icc 1 5 ∧
      let w := fun m => (hexPolarLink R v₀).getD ((k₀ + m) % 6) 0
      ((List.range 6).map w).Nodup ∧
      (∀ m < 6, w m < hexPolarNumVerts R ∧ w m ≠ v₀) ∧
      (∀ m < L, (X (w m)).2 < (X v₀).2 - δ_win) ∧
      (∀ m, L ≤ m → m < 6 → (X v₀).2 + δ_win < (X (w m)).2) ∧
      (∀ m < 6,
        (v₀, w m, w ((m + 1) % 6)) ∈ hexPolarTriangles R ∨
        (w ((m + 1) % 6), v₀, w m) ∈ hexPolarTriangles R ∨
        (w m, w ((m + 1) % 6), v₀) ∈ hexPolarTriangles R) ∧
      (∀ T ∈ hexPolarTriangles R,
        v₀ ∈ [T.1, T.2.1, T.2.2] ↔
          ∃ m < 6,
            T = (v₀, w m, w ((m + 1) % 6)) ∨
            T = (w ((m + 1) % 6), v₀, w m) ∨
            T = (w m, w ((m + 1) % 6), v₀)) ∧
      (∀ (t : ℝ) (p : (ℕ × ℕ) × (ℕ × ℕ)),
        p ∈ activeTransitionPairs R X t →
        sublevelCompIdx R X t p.1.2 = sublevelCompIdx R X t p.2.2) ∧
      (∀ η ∈ Set.Ioo (0 : ℝ) δ_win,
        let t_m := (X v₀).2 - η
        let t_p := (X v₀).2 + η
        rawSliceNumSecond R X t_m = rawSliceNumSecond R X t_p ∧
        ∃ τ_inv : ℕ → ℕ,
          τ_inv 0 = 0 ∧
          Set.BijOn τ_inv (Set.Icc 1 (rawSliceNumSecond R X t_p))
            (Set.Icc 1 (rawSliceNumSecond R X t_p)) ∧
          (∀ u < hexPolarNumVerts R, u ≠ v₀ → (X u).2 < (X v₀).2 →
            τ_inv (sublevelCompIdx R X t_p u) = sublevelCompIdx R X t_m u) ∧
          τ_inv (sublevelCompIdx R X t_p v₀) = sublevelCompIdx R X t_m (w 0)) :=
by
  
  have hVint_lt_V : hexPolarNumIntVerts R < hexPolarNumVerts R := by
    unfold hexPolarNumIntVerts hexPolarNumVerts
    have h1 : R - 1 < R + 1 := by omega
    have h2 : 3 * R * (R - 1) < 3 * R * (R + 1) :=
      Nat.mul_lt_mul_of_pos_left h1 (by omega)
    omega
  have hv₀_V : v₀ < hexPolarNumVerts R := Nat.lt_trans hv₀ hVint_lt_V
  have hVint_ne_v₀ : hexPolarNumIntVerts R ≠ v₀ := Nat.ne_of_gt hv₀

  have h_dichot : ∀ u < hexPolarNumVerts R, u ≠ v₀ →
      (X u).2 < (X v₀).2 - δ_win ∨ (X v₀).2 + δ_win < (X u).2 := by
    intro u hu hne
    by_cases hu_int : u < hexPolarNumIntVerts R
    · rcases lt_abs.mp (h_sep u hu_int hne) with hpos | hneg
      · right; linarith
      · left; linarith
    · have h0 : (X u).2 = 0 := hBdy u (by omega) hu
      left; linarith

  
  have h_bool6 : ∀ b₀ b₁ b₂ b₃ b₄ b₅ : Bool,
      let b : ℕ → Bool := fun k =>
        match k % 6 with
        | 0 => b₀ | 1 => b₁ | 2 => b₂ | 3 => b₃ | 4 => b₄ | _ => b₅
      ((List.range 6).filter (fun k => b k != b ((k + 1) % 6))).length = 2 →
      ∃ k₀ : Fin 6, ∃ d : Fin 5,
        (∀ m : Fin 6, m.val < d.val + 1 → b ((k₀.val + m.val) % 6) = false) ∧
        (∀ m : Fin 6, d.val + 1 ≤ m.val → b ((k₀.val + m.val) % 6) = true) := by
    decide

  let lk := hexPolarLink R v₀
  have hlk_len : lk.length = 6 := hLink6.1
  have hlk_nd : lk.Nodup := hLink6.2
  let b_raw : ℕ → Bool := fun k =>
    @decide ((X v₀).2 < (X (lk.getD k 0)).2) (Classical.propDecidable _)
  let b_cyc : ℕ → Bool := fun k =>
    match k % 6 with
    | 0 => b_raw 0 | 1 => b_raw 1 | 2 => b_raw 2
    | 3 => b_raw 3 | 4 => b_raw 4 | _ => b_raw 5
  have hb_eq : ∀ n < 6, b_cyc n = b_raw n := by
    intro n hn
    have hmod : n % 6 = n := Nat.mod_eq_of_lt hn
    dsimp only [b_cyc]
    rw [hmod]
    match n, hn with
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
    | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
    | n + 6, hn => omega
  have hc_cyc : ((List.range 6).filter (fun k => b_cyc k != b_cyc ((k + 1) % 6))).length = 2 := by
    have h1 : plSignChanges R X v₀ =
        ((List.range 6).filter (fun k => b_raw k != b_raw ((k + 1) % 6))).length := by
      unfold plSignChanges
      dsimp only
      rw [hlk_len]
    have hflt : (List.range 6).filter (fun k => b_cyc k != b_cyc ((k + 1) % 6)) =
        (List.range 6).filter (fun k => b_raw k != b_raw ((k + 1) % 6)) := by
      apply List.filter_congr
      intro k hk
      have hk6 : k < 6 := List.mem_range.mp hk
      rw [hb_eq k hk6, hb_eq ((k + 1) % 6) (Nat.mod_lt _ (by omega))]
    rw [hflt, ← h1, hc]

  obtain ⟨k₀_fin, d_fin, hb_lo_fin, hb_hi_fin⟩ :=
    h_bool6 (b_raw 0) (b_raw 1) (b_raw 2) (b_raw 3) (b_raw 4) (b_raw 5) hc_cyc
  let k₀ : ℕ := k₀_fin.val
  let L : ℕ := d_fin.val + 1
  have hk₀ : k₀ < 6 := k₀_fin.isLt
  have hL : L ∈ Set.Icc 1 5 := ⟨by omega, by have := d_fin.isLt; omega⟩
  let w : ℕ → ℕ := fun m => (hexPolarLink R v₀).getD ((k₀ + m) % 6) 0

  have hw_le_raw : ∀ m < L, (X (w m)).2 ≤ (X v₀).2 := by
    intro m hmL
    have hm6 : m < 6 := by have := d_fin.isLt; omega
    have hbf : b_cyc ((k₀ + m) % 6) = false := hb_lo_fin ⟨m, hm6⟩ hmL
    rw [hb_eq ((k₀ + m) % 6) (Nat.mod_lt _ (by omega))] at hbf
    exact not_lt.mp (decide_eq_false_iff_not.mp hbf)

  have hw_gt_raw : ∀ m, L ≤ m → m < 6 → (X v₀).2 < (X (w m)).2 := by
    intro m hLm hm6
    have hbt : b_cyc ((k₀ + m) % 6) = true := hb_hi_fin ⟨m, hm6⟩ hLm
    rw [hb_eq ((k₀ + m) % 6) (Nat.mod_lt _ (by omega))] at hbt
    exact @of_decide_eq_true _ (Classical.propDecidable _) hbt

  
  have hw_inj : ∀ m₁ < 6, ∀ m₂ < 6, w m₁ = w m₂ → m₁ = m₂ := by
    intro m₁ hm₁ m₂ hm₂ heq
    have hi₁ : (k₀ + m₁) % 6 < lk.length := by rw [hlk_len]; exact Nat.mod_lt _ (by omega)
    have hi₂ : (k₀ + m₂) % 6 < lk.length := by rw [hlk_len]; exact Nat.mod_lt _ (by omega)
    have hget : lk[(k₀ + m₁) % 6]'hi₁ = lk[(k₀ + m₂) % 6]'hi₂ := by
      rw [← List.getD_eq_getElem lk 0 hi₁, ← List.getD_eq_getElem lk 0 hi₂]
      exact heq
    have hmod_eq : (k₀ + m₁) % 6 = (k₀ + m₂) % 6 :=
      (List.Nodup.getElem_inj_iff hlk_nd).mp hget
    omega

  have hw_nd : ((List.range 6).map w).Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro m₁ hm₁ m₂ hm₂ heq
    exact hw_inj m₁ (List.mem_range.mp hm₁) m₂ (List.mem_range.mp hm₂) heq

  have hStarMem : ∀ m < 6,
      (v₀, w m, w ((m + 1) % 6)) ∈ hexPolarTriangles R ∨
      (w ((m + 1) % 6), v₀, w m) ∈ hexPolarTriangles R ∨
      (w m, w ((m + 1) % 6), v₀) ∈ hexPolarTriangles R := by
    intro m hm
    let idx := (k₀ + m) % 6
    have hidx : idx < 6 := Nat.mod_lt _ (by omega)
    have hidx1 : (idx + 1) % 6 = (k₀ + (m + 1) % 6) % 6 := by omega
    have htri := hLinkTri idx hidx
    dsimp only at htri
    rwa [hidx1] at htri

  have hw_lt : ∀ m < 6, w m < hexPolarNumVerts R ∧ w m ≠ v₀ := by
    intro m hm
    rcases hStarMem m hm with hT | hT | hT
    · rcases hTriV _ hT with ⟨_, hwV, _, hnd⟩
      refine ⟨hwV, ?_⟩
      intro heq
      have hmem : v₀ ∈ [w m, w ((m + 1) % 6)] := by simp [heq]
      exact (List.nodup_cons.mp hnd).1 hmem
    · rcases hTriV _ hT with ⟨_, _, hwV, hnd⟩
      refine ⟨hwV, ?_⟩
      intro heq
      have hnd2 := (List.nodup_cons.mp hnd).2
      have hmem : v₀ ∈ [w m] := by simp [heq]
      exact (List.nodup_cons.mp hnd2).1 hmem
    · rcases hTriV _ hT with ⟨hwV, _, _, hnd⟩
      refine ⟨hwV, ?_⟩
      intro heq
      have hmem : w m ∈ [w ((m + 1) % 6), v₀] := by simp [heq]
      exact (List.nodup_cons.mp hnd).1 hmem

  have hw_lo : ∀ m < L, (X (w m)).2 < (X v₀).2 - δ_win := by
    intro m hmL
    have hm6 : m < 6 := by have := hL.2; omega
    have hle := hw_le_raw m hmL
    rcases h_dichot (w m) (hw_lt m hm6).1 (hw_lt m hm6).2 with hlo | hhi
    · exact hlo
    · linarith

  have hw_hi : ∀ m, L ≤ m → m < 6 → (X v₀).2 + δ_win < (X (w m)).2 := by
    intro m hLm hm6
    have hgt := hw_gt_raw m hLm hm6
    rcases h_dichot (w m) (hw_lt m hm6).1 (hw_lt m hm6).2 with hlo | hhi
    · linarith
    · exact hhi

  have hStarChar : ∀ T ∈ hexPolarTriangles R,
      v₀ ∈ [T.1, T.2.1, T.2.2] ↔
        ∃ m < 6,
          T = (v₀, w m, w ((m + 1) % 6)) ∨
          T = (w ((m + 1) % 6), v₀, w m) ∨
          T = (w m, w ((m + 1) % 6), v₀) := by
    let f_star : ℕ × ℕ × ℕ → Option (ℕ × ℕ) := fun t =>
      if t.1 == v₀ then some (t.2.1, t.2.2)
      else if t.2.1 == v₀ then some (t.2.2, t.1)
      else if t.2.2 == v₀ then some (t.1, t.2.1)
      else none
    let pairs := (hexPolarTriangles R).filterMap f_star
    let starTris := (hexPolarTriangles R).filter (fun t => decide (v₀ ∈ [t.1, t.2.1, t.2.2]))
    have hwalk_len : ∀ (ps : List (ℕ × ℕ)) (n cur : ℕ), (hexPolarLinkWalk ps n cur).length = n := by
      intro ps n
      induction n with
      | zero => intro _; rfl
      | succ n ih => intro cur; simp [hexPolarLinkWalk, ih]
    have hpairs_len : pairs.length = 6 := by
      have hlen := hlk_len
      unfold lk hexPolarLink at hlen
      dsimp only at hlen
      change (match (hexPolarTriangles R).filterMap f_star with
        | [] => []
        | p0 :: _ => hexPolarLinkWalk ((hexPolarTriangles R).filterMap f_star)
            ((hexPolarTriangles R).filterMap f_star).length p0.1).length = 6 at hlen
      change ((hexPolarTriangles R).filterMap f_star).length = 6
      rcases hp : (hexPolarTriangles R).filterMap f_star with _ | ⟨p0, rest⟩
      · rw [hp] at hlen; simp at hlen
      · rw [hp] at hlen
        dsimp only at hlen
        rwa [hwalk_len] at hlen
    have hf_isSome : ∀ t : ℕ × ℕ × ℕ, (f_star t).isSome = decide (v₀ ∈ [t.1, t.2.1, t.2.2]) := by
      rintro ⟨t1, t2, t3⟩
      by_cases h1 : t1 = v₀
      · subst h1; simp [f_star]
      · by_cases h2 : t2 = v₀
          <;> [ (subst h2; simp [f_star, h1]);
                (by_cases h3 : t3 = v₀
                  <;> [ (subst h3; simp [f_star, h1, h2]);
                        simp [f_star, h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3] ]) ]
    have hfm_len : ∀ ts : List (ℕ × ℕ × ℕ),
        (ts.filterMap f_star).length = (ts.filter (fun t => (f_star t).isSome)).length := by
      intro ts
      induction ts with
      | nil => rfl
      | cons hd tl ih =>
          cases hf : f_star hd with
          | none => simp [List.filterMap, List.filter, hf, ih]
          | some val => simp [List.filterMap, List.filter, hf, ih]
    have hstar_len : starTris.length = 6 := by
      have hflt : starTris = (hexPolarTriangles R).filter (fun t => (f_star t).isSome) := by
        apply List.filter_congr
        intro t _
        exact (hf_isSome t).symm
      rw [hflt, ← hfm_len]
      exact hpairs_len
    have htris_nd_aux : ∀ ts : List (ℕ × ℕ × ℕ),
        (ts.flatMap (fun T => [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)])).Nodup → ts.Nodup := by
      intro ts
      induction ts with
      | nil => intro _; exact List.nodup_nil
      | cons T rest ih =>
          intro hnd
          simp only [List.flatMap_cons, List.cons_append, List.nil_append] at hnd
          rcases List.nodup_cons.mp hnd with ⟨h_not_in, h1⟩
          rcases List.nodup_cons.mp h1 with ⟨_, h2⟩
          rcases List.nodup_cons.mp h2 with ⟨_, hrest⟩
          refine List.nodup_cons.mpr ⟨?_, ih hrest⟩
          intro hT_mem
          apply h_not_in
          apply List.mem_cons_of_mem
          apply List.mem_cons_of_mem
          exact List.mem_flatMap.mpr ⟨T, hT_mem, by simp⟩
    have hstar_nd : starTris.Nodup :=
      (htris_nd_aux (hexPolarTriangles R) hDirNd).filter _
    have hEx : ∀ m : Fin 6, ∃ T : ℕ × ℕ × ℕ,
        T ∈ hexPolarTriangles R ∧
        (T = (v₀, w m.val, w ((m.val + 1) % 6)) ∨
         T = (w ((m.val + 1) % 6), v₀, w m.val) ∨
         T = (w m.val, w ((m.val + 1) % 6), v₀)) := by
      intro m
      rcases hStarMem m.val m.isLt with h1 | h2 | h3
      · exact ⟨_, h1, Or.inl rfl⟩
      · exact ⟨_, h2, Or.inr (Or.inl rfl)⟩
      · exact ⟨_, h3, Or.inr (Or.inr rfl)⟩
    let T_fn : Fin 6 → ℕ × ℕ × ℕ := fun m => Classical.choose (hEx m)
    have hT_spec : ∀ m : Fin 6,
        T_fn m ∈ hexPolarTriangles R ∧
        (T_fn m = (v₀, w m.val, w ((m.val + 1) % 6)) ∨
         T_fn m = (w ((m.val + 1) % 6), v₀, w m.val) ∨
         T_fn m = (w m.val, w ((m.val + 1) % 6), v₀)) :=
      fun m => Classical.choose_spec (hEx m)
    have hf_T : ∀ m : Fin 6, f_star (T_fn m) = some (w m.val, w ((m.val + 1) % 6)) := by
      intro m
      have ha : w m.val ≠ v₀ := (hw_lt m.val m.isLt).2
      have hb : w ((m.val + 1) % 6) ≠ v₀ := (hw_lt ((m.val + 1) % 6) (Nat.mod_lt _ (by omega))).2
      rcases (hT_spec m).2 with heq | heq | heq
      · rw [heq]; simp [f_star]
      · rw [heq]; simp [f_star, hb]
      · rw [heq]; simp [f_star, ha, hb]
    have hT_inj : Function.Injective T_fn := by
      intro m₁ m₂ heq
      have hf := congrArg f_star heq
      rw [hf_T m₁, hf_T m₂] at hf
      have hw_eq : w m₁.val = w m₂.val := (Prod.mk.inj (Option.some.inj hf)).1
      exact Fin.ext (hw_inj m₁.val m₁.isLt m₂.val m₂.isLt hw_eq)
    let candTris : List (ℕ × ℕ × ℕ) := (List.finRange 6).map T_fn
    have hcand_nd : candTris.Nodup := List.Nodup.map hT_inj (List.nodup_finRange 6)
    have hcand_len : candTris.length = 6 := by simp [candTris]
    have hcand_sub : candTris ⊆ starTris := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨m, _, rfl⟩
      refine List.mem_filter.mpr ⟨(hT_spec m).1, decide_eq_true_eq.mpr ?_⟩
      rcases (hT_spec m).2 with heq | heq | heq <;> rw [heq] <;> simp
    have hperm : candTris.Perm starTris :=
      (hcand_nd.subperm hcand_sub).perm_of_length_le (by omega)
    intro T hT
    constructor
    · intro hv₀_in
      have hT_star : T ∈ starTris := List.mem_filter.mpr ⟨hT, decide_eq_true_eq.mpr hv₀_in⟩
      have hT_cand : T ∈ candTris := hperm.mem_iff.mpr hT_star
      rcases List.mem_map.mp hT_cand with ⟨m, _, rfl⟩
      exact ⟨m.val, m.isLt, (hT_spec m).2⟩
    · rintro ⟨m, _, rfl | rfl | rfl⟩ <;> simp

  
  have hStep_symm : ∀ (t : ℝ) {u₁ u₂ : ℕ}, SublevelStep R X t u₁ u₂ → SublevelStep R X t u₂ u₁ := by
    intro t u₁ u₂ ⟨h1, h2, h3, h4, T, hT, hm1, hm2⟩
    exact ⟨h2, h1, h4, h3, T, hT, hm2, hm1⟩

  have hRTG_symm : ∀ (t : ℝ) {u₁ u₂ : ℕ},
      Relation.ReflTransGen (SublevelStep R X t) u₁ u₂ →
      Relation.ReflTransGen (SublevelStep R X t) u₂ u₁ := by
    intro t u₁ u₂ h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
        exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (hStep_symm t hbc)) ih

  have hComp_congr : ∀ (t : ℝ) {u₁ u₂ : ℕ},
      Relation.ReflTransGen (SublevelStep R X t) u₁ u₂ →
      sublevelCompIdx R X t u₁ = sublevelCompIdx R X t u₂ := by
    intro t u₁ u₂ h
    have hdec : ∀ z : ℕ,
        @decide (Relation.ReflTransGen (SublevelStep R X t) u₁ z) (Classical.propDecidable _) =
        @decide (Relation.ReflTransGen (SublevelStep R X t) u₂ z) (Classical.propDecidable _) := by
      intro z
      exact decide_eq_decide.mpr
        ⟨fun h1 => Relation.ReflTransGen.trans (hRTG_symm t h) h1,
         fun h2 => Relation.ReflTransGen.trans h h2⟩
    unfold sublevelCompIdx
    dsimp only
    have hfn : (fun idx => @decide
          (Relation.ReflTransGen (SublevelStep R X t) u₁ ((sublevelNonRootReps R X t).getD idx 0))
          (Classical.propDecidable _)) =
        (fun idx => @decide
          (Relation.ReflTransGen (SublevelStep R X t) u₂ ((sublevelNonRootReps R X t).getD idx 0))
          (Classical.propDecidable _)) := by
      funext idx
      exact hdec _
    rw [hdec (hexPolarNumIntVerts R), hfn]

  have hTransComp : ∀ (t : ℝ) (p : (ℕ × ℕ) × (ℕ × ℕ)),
      p ∈ activeTransitionPairs R X t →
      sublevelCompIdx R X t p.1.2 = sublevelCompIdx R X t p.2.2 := by
    intro t p hp
    unfold activeTransitionPairs at hp
    rcases List.mem_filterMap.mp hp with ⟨T, hT, hm⟩
    dsimp only at hm
    let eds : List (ℕ × ℕ) := [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)]
    cases heIn : eds.find? (fun e =>
        @decide ((X e.1).2 > t ∧ t > (X e.2).2) (Classical.propDecidable _)) with
    | none =>
        change (match eds.find? _, eds.find? _ with | some (x, y), some (z, w) => _ | _, _ => none) = some p at hm
        rw [heIn] at hm; simp at hm
    | some e₁ =>
        rcases e₁ with ⟨x, y⟩
        cases heOut : eds.find? (fun e =>
            @decide ((X e.1).2 < t ∧ t < (X e.2).2) (Classical.propDecidable _)) with
        | none =>
            change (match eds.find? _, eds.find? _ with | some (x, y), some (z, w) => _ | _, _ => none) = some p at hm
            rw [heIn, heOut] at hm; simp at hm
        | some e₂ =>
            rcases e₂ with ⟨z, w'⟩
            change (match eds.find? _, eds.find? _ with | some (x, y), some (z, w) => _ | _, _ => none) = some p at hm
            rw [heIn, heOut] at hm
            have hp_eq : ((x, y), (w', z)) = p := Option.some.inj hm
            subst hp_eq
            have hy_ed : (x, y) ∈ eds := List.mem_of_find?_eq_some heIn
            have hz_ed : (z, w') ∈ eds := List.mem_of_find?_eq_some heOut
            have hy_dec := List.find?_some heIn
            dsimp only at hy_dec
            have hz_dec := List.find?_some heOut
            dsimp only at hz_dec
            have hy_lt_t : (X y).2 < t :=
              (@of_decide_eq_true _ (Classical.propDecidable _) hy_dec).2
            have hz_lt_t : (X z).2 < t :=
              (@of_decide_eq_true _ (Classical.propDecidable _) hz_dec).1
            rcases hTriV T hT with ⟨hT1, hT2, hT3, _⟩
            have hy_mem : y = T.1 ∨ y = T.2.1 ∨ y = T.2.2 := by
              simp only [eds, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hy_ed
              rcases hy_ed with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · exact Or.inl rfl
            have hz_mem : z = T.1 ∨ z = T.2.1 ∨ z = T.2.2 := by
              simp only [eds, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hz_ed
              rcases hz_ed with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
            have hy_V : y < hexPolarNumVerts R := by
              rcases hy_mem with rfl | rfl | rfl <;> assumption
            have hz_V : z < hexPolarNumVerts R := by
              rcases hz_mem with rfl | rfl | rfl <;> assumption
            have hStep_yz : SublevelStep R X t y z :=
              ⟨hy_V, hz_V, hy_lt_t, hz_lt_t, T, hT, hy_mem, hz_mem⟩
            exact hComp_congr t (Relation.ReflTransGen.single hStep_yz)

  have hLow_iff : ∀ (t : ℝ) (u : ℕ),
      u ∈ sublevelLowVerts R X t ↔ u < hexPolarNumVerts R ∧ (X u).2 < t := by
    intro t u
    unfold sublevelLowVerts
    rw [List.mem_filter, List.mem_range]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, @of_decide_eq_true _ (Classical.propDecidable _) h2⟩,
           fun ⟨h1, h2⟩ => ⟨h1, @decide_eq_true _ (Classical.propDecidable _) h2⟩⟩

  have hReps_iff : ∀ (t : ℝ) (r : ℕ),
      r ∈ sublevelNonRootReps R X t ↔
        r ∈ sublevelLowVerts R X t ∧
        ¬ Relation.ReflTransGen (SublevelStep R X t) r (hexPolarNumIntVerts R) ∧
        ∀ u' ∈ sublevelLowVerts R X t,
          Relation.ReflTransGen (SublevelStep R X t) r u' → r ≤ u' := by
    intro t r
    unfold sublevelNonRootReps
    rw [List.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ =>
             let hp := @of_decide_eq_true _ (Classical.propDecidable _) h2
             ⟨h1, hp.1, hp.2⟩,
           fun ⟨h1, h2, h3⟩ =>
             ⟨h1, @decide_eq_true _ (Classical.propDecidable _) ⟨h2, h3⟩⟩⟩

  have hReps_nd : ∀ t : ℝ, (sublevelNonRootReps R X t).Nodup := by
    intro t
    exact ((List.nodup_range).filter _).filter _

  have hReps_eq : ∀ (t : ℝ) {r₁ r₂ : ℕ},
      r₁ ∈ sublevelNonRootReps R X t →
      r₂ ∈ sublevelNonRootReps R X t →
      Relation.ReflTransGen (SublevelStep R X t) r₁ r₂ →
      r₁ = r₂ := by
    intro t r₁ r₂ hr₁ hr₂ hrel
    rcases (hReps_iff t r₁).mp hr₁ with ⟨hlow₁, _, hmin₁⟩
    rcases (hReps_iff t r₂).mp hr₂ with ⟨hlow₂, _, hmin₂⟩
    exact Nat.le_antisymm (hmin₁ r₂ hlow₂ hrel) (hmin₂ r₁ hlow₁ (hRTG_symm t hrel))

  have hComp_root : ∀ (t : ℝ) {u : ℕ},
      Relation.ReflTransGen (SublevelStep R X t) u (hexPolarNumIntVerts R) →
      sublevelCompIdx R X t u = 0 := by
    intro t u hrt
    unfold sublevelCompIdx
    have hdec_t : @decide (Relation.ReflTransGen (SublevelStep R X t) u (hexPolarNumIntVerts R))
        (Classical.propDecidable _) = true :=
      @decide_eq_true _ (Classical.propDecidable _) hrt
    simp only [hdec_t, ↓reduceIte]

  have hComp_rep : ∀ (t : ℝ) (idx : ℕ) (hidx : idx < (sublevelNonRootReps R X t).length),
      sublevelCompIdx R X t ((sublevelNonRootReps R X t)[idx]'hidx) = idx + 1 := by
    intro t idx hidx
    let reps := sublevelNonRootReps R X t
    let r := reps[idx]'hidx
    have hr_mem : r ∈ reps := List.getElem_mem hidx
    rcases (hReps_iff t r).mp hr_mem with ⟨_, hnroot, _⟩
    unfold sublevelCompIdx
    have hdec_f : @decide (Relation.ReflTransGen (SublevelStep R X t) r (hexPolarNumIntVerts R))
        (Classical.propDecidable _) = false :=
      decide_eq_false_iff_not.mpr hnroot
    rw [show (sublevelNonRootReps R X t)[idx]'hidx = r from rfl, hdec_f]
    simp only [Bool.false_eq_true, ↓reduceIte]
    let p_fn : ℕ → Bool := fun j =>
      @decide (Relation.ReflTransGen (SublevelStep R X t) r (reps.getD j 0))
        (Classical.propDecidable _)
    change (match (List.range reps.length).find? p_fn with | some j => j + 1 | none => 0) = idx + 1
    cases hfind : (List.range reps.length).find? p_fn with
    | none =>
        exfalso
        have hnone := (List.find?_eq_none.mp hfind) idx (List.mem_range.mpr hidx)
        apply hnone
        dsimp only [p_fn]
        rw [List.getD_eq_getElem reps 0 hidx]
        exact @decide_eq_true _ (Classical.propDecidable _) Relation.ReflTransGen.refl
    | some j =>
        have hj : j < reps.length := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
        have hfind_t := List.find?_some hfind
        dsimp only [p_fn] at hfind_t
        have hrel_getD : Relation.ReflTransGen (SublevelStep R X t) r (reps.getD j 0) :=
          @of_decide_eq_true _ (Classical.propDecidable _) hfind_t
        rw [List.getD_eq_getElem reps 0 hj] at hrel_getD
        have hr_eq : reps[idx]'hidx = reps[j]'hj :=
          hReps_eq t hr_mem (List.getElem_mem hj) hrel_getD
        have hidx_eq : idx = j := (List.Nodup.getElem_inj_iff (hReps_nd t)).mp hr_eq
        exact congrArg (· + 1) hidx_eq.symm

  have hComp_nonroot : ∀ (t : ℝ) (u : ℕ),
      u ∈ sublevelLowVerts R X t →
      ¬ Relation.ReflTransGen (SublevelStep R X t) u (hexPolarNumIntVerts R) →
      ∃ (idx : ℕ) (hidx : idx < (sublevelNonRootReps R X t).length),
        Relation.ReflTransGen (SublevelStep R X t) u ((sublevelNonRootReps R X t)[idx]'hidx) ∧
        sublevelCompIdx R X t u = idx + 1 := by
    intro t u hu_low hnroot
    let low := sublevelLowVerts R X t
    let F : Finset ℕ := (low.filter (fun z =>
      @decide (Relation.ReflTransGen (SublevelStep R X t) u z) (Classical.propDecidable _))).toFinset
    have hu_F : u ∈ F := by
      simp only [F, List.mem_toFinset, List.mem_filter]
      exact ⟨hu_low, @decide_eq_true _ (Classical.propDecidable _) Relation.ReflTransGen.refl⟩
    let r := F.min' ⟨u, hu_F⟩
    have hr_F : r ∈ F := Finset.min'_mem F ⟨u, hu_F⟩
    simp only [F, List.mem_toFinset, List.mem_filter] at hr_F
    have hr_low : r ∈ low := hr_F.1
    have hur : Relation.ReflTransGen (SublevelStep R X t) u r :=
      @of_decide_eq_true _ (Classical.propDecidable _) hr_F.2
    have hr_nroot : ¬ Relation.ReflTransGen (SublevelStep R X t) r (hexPolarNumIntVerts R) :=
      fun hrr => hnroot (Relation.ReflTransGen.trans hur hrr)
    have hr_min : ∀ u' ∈ low, Relation.ReflTransGen (SublevelStep R X t) r u' → r ≤ u' := by
      intro u' hu'_low hru'
      have hu'_F : u' ∈ F := by
        simp only [F, List.mem_toFinset, List.mem_filter]
        exact ⟨hu'_low, @decide_eq_true _ (Classical.propDecidable _)
          (Relation.ReflTransGen.trans hur hru')⟩
      exact Finset.min'_le F u' hu'_F
    have hr_reps : r ∈ sublevelNonRootReps R X t :=
      (hReps_iff t r).mpr ⟨hr_low, hr_nroot, hr_min⟩
    rcases List.mem_iff_getElem.mp hr_reps with ⟨idx, hidx, hget⟩
    refine ⟨idx, hidx, ?_, ?_⟩
    · rwa [hget]
    · rw [hComp_congr t hur, ← hget, hComp_rep t idx hidx]

  
  refine ⟨k₀, L, hk₀, hL, hw_nd, hw_lt, hw_lo, hw_hi, hStarMem, hStarChar, hTransComp, ?_⟩
  intro η hη
  rcases hη with ⟨hη_pos, hη_lt⟩
  let t_m : ℝ := (X v₀).2 - η
  let t_p : ℝ := (X v₀).2 + η
  let π : ℕ → ℕ := fun x => if x = v₀ then w 0 else x

  have hw0_V : w 0 < hexPolarNumVerts R := (hw_lt 0 (by omega)).1
  have hw0_ne : w 0 ≠ v₀ := (hw_lt 0 (by omega)).2
  have hw0_lo : (X (w 0)).2 < (X v₀).2 - δ_win := hw_lo 0 (by have := hL.1; omega)
  have hw0_lt_tm : (X (w 0)).2 < t_m := by dsimp [t_m]; linarith
  have hw0_lt_tp : (X (w 0)).2 < t_p := by dsimp [t_p]; linarith
  have hv₀_lt_tp : (X v₀).2 < t_p := by dsimp [t_p]; linarith

  have hπ_root : π (hexPolarNumIntVerts R) = hexPolarNumIntVerts R := by simp [π, hVint_ne_v₀]
  have hπ_v₀ : π v₀ = w 0 := by simp [π]

  have hu_tp_tm : ∀ u < hexPolarNumVerts R, u ≠ v₀ → (X u).2 < t_p → (X u).2 < t_m := by
    intro u hu hne hlt
    rcases h_dichot u hu hne with hlo | hhi
    · dsimp [t_m]; linarith
    · dsimp [t_p] at hlt; linarith

  have hLow_p_to_m : ∀ z ∈ sublevelLowVerts R X t_p, π z ∈ sublevelLowVerts R X t_m := by
    intro z hz
    rcases (hLow_iff t_p z).mp hz with ⟨hz_V, hz_lt⟩
    by_cases hzv : z = v₀
    · subst hzv
      rw [hπ_v₀]
      exact (hLow_iff t_m (w 0)).mpr ⟨hw0_V, hw0_lt_tm⟩
    · simp only [π, hzv, ↓reduceIte]
      exact (hLow_iff t_m z).mpr ⟨hz_V, hu_tp_tm z hz_V hzv hz_lt⟩

  have hLow_m_sub : ∀ z ∈ sublevelLowVerts R X t_m,
      z ∈ sublevelLowVerts R X t_p ∧ z ≠ v₀ := by
    intro z hz
    rcases (hLow_iff t_m z).mp hz with ⟨hz_V, hz_lt⟩
    refine ⟨(hLow_iff t_p z).mpr ⟨hz_V, by dsimp [t_m, t_p] at hz_lt ⊢; linarith⟩, ?_⟩
    intro hzv
    subst hzv
    dsimp [t_m] at hz_lt
    linarith

  have hArc_m : ∀ m < L, Relation.ReflTransGen (SublevelStep R X t_m) (w 0) (w m) := by
    intro m
    induction m with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ m ih =>
        intro hm1
        have hmL : m < L := by omega
        have hm6 : m < 6 := by have := hL.2; omega
        have hm1_6 : m + 1 < 6 := by have := hL.2; omega
        have hmod : (m + 1) % 6 = m + 1 := Nat.mod_eq_of_lt hm1_6
        have hStep : SublevelStep R X t_m (w m) (w (m + 1)) := by
          have h1 := hw_lo m hmL
          have h2 := hw_lo (m + 1) hm1
          refine ⟨(hw_lt m hm6).1, (hw_lt (m + 1) hm1_6).1,
            by dsimp [t_m]; linarith, by dsimp [t_m]; linarith, ?_⟩
          have hsm := hStarMem m hm6
          rw [hmod] at hsm
          rcases hsm with hT | hT | hT
          · exact ⟨_, hT, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
          · exact ⟨_, hT, Or.inr (Or.inr rfl), Or.inl rfl⟩
          · exact ⟨_, hT, Or.inl rfl, Or.inr (Or.inl rfl)⟩
        exact Relation.ReflTransGen.tail (ih hmL) hStep

  have hStep_p_v0_w0 : SublevelStep R X t_p v₀ (w 0) := by
    refine ⟨hv₀_V, hw0_V, hv₀_lt_tp, hw0_lt_tp, ?_⟩
    rcases hStarMem 0 (by omega) with hT | hT | hT
    · exact ⟨_, hT, Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨_, hT, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
    · exact ⟨_, hT, Or.inr (Or.inr rfl), Or.inl rfl⟩

  have hRp_pi : ∀ z : ℕ,
      Relation.ReflTransGen (SublevelStep R X t_p) z (π z) ∧
      Relation.ReflTransGen (SublevelStep R X t_p) (π z) z := by
    intro z
    by_cases hzv : z = v₀
    · subst hzv
      rw [hπ_v₀]
      exact ⟨Relation.ReflTransGen.single hStep_p_v0_w0,
             Relation.ReflTransGen.single (hStep_symm t_p hStep_p_v0_w0)⟩
    · simp only [π, hzv, ↓reduceIte]
      exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

  have hSp_from_v0 : ∀ b : ℕ,
      SublevelStep R X t_p v₀ b →
      Relation.ReflTransGen (SublevelStep R X t_m) (w 0) (π b) := by
    intro b hSp
    by_cases hbv : b = v₀
    · subst hbv; rw [hπ_v₀]
    · simp only [π, hbv, ↓reduceIte]
      rcases hSp with ⟨_, _, _, hb_lt, T, hT, hv_mem, hb_mem⟩
      have hv_list : v₀ ∈ [T.1, T.2.1, T.2.2] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact hv_mem
      rcases (hStarChar T hT).mp hv_list with ⟨m, hm6, hT_eq⟩
      have hb_w : ∃ r < 6, b = w r := by
        rcases hT_eq with rfl | rfl | rfl
        · rcases hb_mem with rfl | rfl | rfl
          · exact False.elim (hbv rfl)
          · exact ⟨m, hm6, rfl⟩
          · exact ⟨(m + 1) % 6, Nat.mod_lt _ (by omega), rfl⟩
        · rcases hb_mem with rfl | rfl | rfl
          · exact ⟨(m + 1) % 6, Nat.mod_lt _ (by omega), rfl⟩
          · exact False.elim (hbv rfl)
          · exact ⟨m, hm6, rfl⟩
        · rcases hb_mem with rfl | rfl | rfl
          · exact ⟨m, hm6, rfl⟩
          · exact ⟨(m + 1) % 6, Nat.mod_lt _ (by omega), rfl⟩
          · exact False.elim (hbv rfl)
      rcases hb_w with ⟨r, hr6, rfl⟩
      have hrL : r < L := by
        by_contra hge
        have hhi := hw_hi r (by omega) hr6
        dsimp [t_p] at hb_lt
        linarith
      exact hArc_m r hrL

  have hSp_proj : ∀ {a b : ℕ},
      SublevelStep R X t_p a b →
      Relation.ReflTransGen (SublevelStep R X t_m) (π a) (π b) := by
    intro a b hSp
    by_cases ha : a = v₀
    · subst ha; rw [hπ_v₀]; exact hSp_from_v0 b hSp
    · by_cases hb : b = v₀
      · subst hb; rw [hπ_v₀]
        exact hRTG_symm t_m (hSp_from_v0 a (hStep_symm t_p hSp))
      · simp only [π, ha, hb, ↓reduceIte]
        rcases hSp with ⟨ha_V, hb_V, ha_lt, hb_lt, T, hT, hm1, hm2⟩
        exact Relation.ReflTransGen.single
          ⟨ha_V, hb_V, hu_tp_tm a ha_V ha ha_lt, hu_tp_tm b hb_V hb hb_lt, T, hT, hm1, hm2⟩

  have hRTG_mono : ∀ {a b : ℕ},
      Relation.ReflTransGen (SublevelStep R X t_m) a b →
      Relation.ReflTransGen (SublevelStep R X t_p) a b := by
    intro a b hm
    induction hm with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih =>
        rcases hs with ⟨h1, h2, h3, h4, T, hT, hm1, hm2⟩
        exact Relation.ReflTransGen.tail ih
          ⟨h1, h2, by dsimp [t_m, t_p] at h3 ⊢; linarith,
           by dsimp [t_m, t_p] at h4 ⊢; linarith, T, hT, hm1, hm2⟩

  have hProj_iff : ∀ x y : ℕ,
      Relation.ReflTransGen (SublevelStep R X t_p) x y ↔
      Relation.ReflTransGen (SublevelStep R X t_m) (π x) (π y) := by
    intro x y
    constructor
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih => exact Relation.ReflTransGen.trans ih (hSp_proj hbc)
    · intro h
      exact Relation.ReflTransGen.trans (hRp_pi x).1
        (Relation.ReflTransGen.trans (hRTG_mono h) (hRp_pi y).2)

  have hRoot_iff : ∀ x : ℕ,
      Relation.ReflTransGen (SublevelStep R X t_p) x (hexPolarNumIntVerts R) ↔
      Relation.ReflTransGen (SublevelStep R X t_m) (π x) (hexPolarNumIntVerts R) := by
    intro x
    simpa [hπ_root] using hProj_iff x (hexPolarNumIntVerts R)

  let τ_inv : ℕ → ℕ := fun α =>
    if h : 1 ≤ α ∧ α ≤ (sublevelNonRootReps R X t_p).length then
      sublevelCompIdx R X t_m (π ((sublevelNonRootReps R X t_p)[α - 1]'(by omega)))
    else 0
  let τ_fwd : ℕ → ℕ := fun β =>
    if h : 1 ≤ β ∧ β ≤ (sublevelNonRootReps R X t_m).length then
      sublevelCompIdx R X t_p ((sublevelNonRootReps R X t_m)[β - 1]'(by omega))
    else 0

  have hτ0 : τ_inv 0 = 0 := by simp [τ_inv]

  have hMaster : ∀ z ∈ sublevelLowVerts R X t_p,
      τ_inv (sublevelCompIdx R X t_p z) = sublevelCompIdx R X t_m (π z) := by
    intro z hz
    by_cases hrt : Relation.ReflTransGen (SublevelStep R X t_p) z (hexPolarNumIntVerts R)
    · have hrt_m := (hRoot_iff z).mp hrt
      rw [hComp_root t_p hrt, hComp_root t_m hrt_m, hτ0]
    · obtain ⟨idx, hidx, hrel, hcomp_eq⟩ := hComp_nonroot t_p z hz hrt
      rw [hcomp_eq]
      have hcond : 1 ≤ idx + 1 ∧ idx + 1 ≤ (sublevelNonRootReps R X t_p).length :=
        ⟨by omega, by omega⟩
      simp only [τ_inv, hcond, and_self, ↓reduceDIte, Nat.add_sub_cancel]
      exact hComp_congr t_m (hRTG_symm t_m
        ((hProj_iff z ((sublevelNonRootReps R X t_p)[idx]'hidx)).mp hrel))

  have hInv_spec : ∀ α ∈ Set.Icc 1 (sublevelNonRootReps R X t_p).length,
      τ_inv α ∈ Set.Icc 1 (sublevelNonRootReps R X t_m).length ∧ τ_fwd (τ_inv α) = α := by
    intro α hα
    rcases hα with ⟨hα1, hα2⟩
    have hcond : 1 ≤ α ∧ α ≤ (sublevelNonRootReps R X t_p).length := ⟨hα1, hα2⟩
    have hidx_p : α - 1 < (sublevelNonRootReps R X t_p).length := by omega
    let r_p := (sublevelNonRootReps R X t_p)[α - 1]'hidx_p
    have hrp_mem : r_p ∈ sublevelNonRootReps R X t_p := List.getElem_mem hidx_p
    rcases (hReps_iff t_p r_p).mp hrp_mem with ⟨hrp_low, hrp_nroot, _⟩
    have hpi_low : π r_p ∈ sublevelLowVerts R X t_m := hLow_p_to_m r_p hrp_low
    have hpi_nroot : ¬ Relation.ReflTransGen (SublevelStep R X t_m) (π r_p) (hexPolarNumIntVerts R) :=
      fun hm => hrp_nroot ((hRoot_iff r_p).mpr hm)
    obtain ⟨idx_m, hidx_m, hrel_m, hcomp_m⟩ := hComp_nonroot t_m (π r_p) hpi_low hpi_nroot
    have hτ_eq : τ_inv α = idx_m + 1 := by
      simp only [τ_inv, hcond, and_self, ↓reduceDIte]
      exact hcomp_m
    refine ⟨by rw [hτ_eq]; exact ⟨by omega, by omega⟩, ?_⟩
    rw [hτ_eq]
    have hcond_m : 1 ≤ idx_m + 1 ∧ idx_m + 1 ≤ (sublevelNonRootReps R X t_m).length :=
      ⟨by omega, by omega⟩
    simp only [τ_fwd, hcond_m, and_self, ↓reduceDIte, Nat.add_sub_cancel]
    let r_m := (sublevelNonRootReps R X t_m)[idx_m]'hidx_m
    have hrm_low : r_m ∈ sublevelLowVerts R X t_m :=
      ((hReps_iff t_m r_m).mp (List.getElem_mem hidx_m)).1
    have hrm_ne : r_m ≠ v₀ := (hLow_m_sub r_m hrm_low).2
    have hπ_rm : π r_m = r_m := by simp [π, hrm_ne]
    have hrel_m' : Relation.ReflTransGen (SublevelStep R X t_m) (π r_p) (π r_m) := by
      rwa [hπ_rm]
    have hrel_p : Relation.ReflTransGen (SublevelStep R X t_p) r_p r_m :=
      (hProj_iff r_p r_m).mpr hrel_m'
    change sublevelCompIdx R X t_p r_m = α
    rw [hComp_congr t_p (hRTG_symm t_p hrel_p), hComp_rep t_p (α - 1) hidx_p]
    omega

  have hFwd_spec : ∀ β ∈ Set.Icc 1 (sublevelNonRootReps R X t_m).length,
      τ_fwd β ∈ Set.Icc 1 (sublevelNonRootReps R X t_p).length ∧ τ_inv (τ_fwd β) = β := by
    intro β hβ
    rcases hβ with ⟨hβ1, hβ2⟩
    have hcond : 1 ≤ β ∧ β ≤ (sublevelNonRootReps R X t_m).length := ⟨hβ1, hβ2⟩
    have hidx_m : β - 1 < (sublevelNonRootReps R X t_m).length := by omega
    let r_m := (sublevelNonRootReps R X t_m)[β - 1]'hidx_m
    have hrm_mem : r_m ∈ sublevelNonRootReps R X t_m := List.getElem_mem hidx_m
    rcases (hReps_iff t_m r_m).mp hrm_mem with ⟨hrm_low, hrm_nroot, _⟩
    obtain ⟨hrm_lowp, hrm_ne⟩ := hLow_m_sub r_m hrm_low
    have hπ_rm : π r_m = r_m := by simp [π, hrm_ne]
    have hrm_nrootp : ¬ Relation.ReflTransGen (SublevelStep R X t_p) r_m (hexPolarNumIntVerts R) := by
      intro hp
      have hm := (hRoot_iff r_m).mp hp
      rw [hπ_rm] at hm
      exact hrm_nroot hm
    obtain ⟨idx_p, hidx_p, _, hcomp_p⟩ := hComp_nonroot t_p r_m hrm_lowp hrm_nrootp
    have hτf_eq : τ_fwd β = sublevelCompIdx R X t_p r_m := by
      simp only [τ_fwd, hcond, and_self, ↓reduceDIte]
      rfl
    refine ⟨by rw [hτf_eq, hcomp_p]; exact ⟨by omega, by omega⟩, ?_⟩
    rw [hτf_eq, hMaster r_m hrm_lowp, hπ_rm, hComp_rep t_m (β - 1) hidx_m]
    omega

  have hq_eq : rawSliceNumSecond R X t_m = rawSliceNumSecond R X t_p := by
    unfold rawSliceNumSecond
    have hle1 : (Finset.Icc 1 (sublevelNonRootReps R X t_p).length).card ≤
        (Finset.Icc 1 (sublevelNonRootReps R X t_m).length).card := by
      apply Finset.card_le_card_of_injOn τ_inv
      · intro α hα
        simp only [Finset.mem_coe, Finset.mem_Icc] at hα ⊢
        exact (hInv_spec α hα).1
      · intro α₁ hα₁ α₂ hα₂ heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at hα₁ hα₂
        rw [← (hInv_spec α₁ hα₁).2, ← (hInv_spec α₂ hα₂).2, heq]
    have hle2 : (Finset.Icc 1 (sublevelNonRootReps R X t_m).length).card ≤
        (Finset.Icc 1 (sublevelNonRootReps R X t_p).length).card := by
      apply Finset.card_le_card_of_injOn τ_fwd
      · intro β hβ
        simp only [Finset.mem_coe, Finset.mem_Icc] at hβ ⊢
        exact (hFwd_spec β hβ).1
      · intro β₁ hβ₁ β₂ hβ₂ heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at hβ₁ hβ₂
        rw [← (hFwd_spec β₁ hβ₁).2, ← (hFwd_spec β₂ hβ₂).2, heq]
    simp only [Nat.card_Icc] at hle1 hle2
    omega

  refine ⟨hq_eq, τ_inv, hτ0, ?_, ?_, ?_⟩
  · have hlen_eq : (sublevelNonRootReps R X t_m).length =
        (sublevelNonRootReps R X t_p).length := hq_eq
    change Set.BijOn τ_inv
      (Set.Icc 1 (sublevelNonRootReps R X t_p).length)
      (Set.Icc 1 (sublevelNonRootReps R X t_p).length)
    refine ⟨?_, ?_, ?_⟩
    · intro α hα
      rw [← hlen_eq]
      exact (hInv_spec α hα).1
    · intro α₁ hα₁ α₂ hα₂ heq
      rw [← (hInv_spec α₁ hα₁).2, ← (hInv_spec α₂ hα₂).2, heq]
    · intro β hβ
      have hβ_m : β ∈ Set.Icc 1 (sublevelNonRootReps R X t_m).length := by rwa [hlen_eq]
      exact ⟨τ_fwd β, (hFwd_spec β hβ_m).1, (hFwd_spec β hβ_m).2⟩
  · intro u hu_V hne hu_lt
    have hu_lowp : u ∈ sublevelLowVerts R X t_p :=
      (hLow_iff t_p u).mpr ⟨hu_V, by dsimp [t_p]; linarith⟩
    have h := hMaster u hu_lowp
    simp only [π, hne, ↓reduceIte] at h
    exact h
  · have hv₀_lowp : v₀ ∈ sublevelLowVerts R X t_p :=
      (hLow_iff t_p v₀).mpr ⟨hv₀_V, hv₀_lt_tp⟩
    have h := hMaster v₀ hv₀_lowp
    rw [hπ_v₀] at h
    exact h


theorem permuted_cyclic_rot_embedded_and_isotopic (polys₁ polys₂ : List (List R3))
    (hEmb₁ : IsEmbeddedPolygonalLink polys₁)
    (hLen : polys₂.length = polys₁.length)
    (σ : Equiv.Perm (Fin polys₁.length))
    (hRot : ∀ i : Fin polys₁.length,
      ∃ A B : List R3,
        polys₁[(σ i).val]'(σ i).isLt = A ++ B ∧
        polys₂[i.val]'(Nat.lt_of_lt_of_eq i.isLt hLen.symm) = B ++ A) :
    IsEmbeddedPolygonalLink polys₂ ∧
    PLLinkIsotopic
      (List.ofFn (fun i : Fin polys₁.length => polys₁[(σ i).val]'(σ i).isLt))
      polys₂ :=
by
  let polys_perm : List (List R3) :=
    List.ofFn (fun i : Fin polys₁.length => polys₁[(σ i).val]'(σ i).isLt)

  have hEmb_perm : IsEmbeddedPolygonalLink polys_perm := by
    rcases hEmb₁ with ⟨h1, hSimple, hDisj⟩
    refine ⟨by simp [polys_perm, h1], ?_, ?_⟩
    · intro P hP
      rw [List.mem_iff_getElem] at hP
      rcases hP with ⟨k, hk, rfl⟩
      simp only [polys_perm, List.getElem_ofFn]
      exact hSimple _ (List.getElem_mem _)
    · intro i j hij
      have hi_m : i.val < polys₁.length := by simpa [polys_perm] using i.isLt
      have hj_m : j.val < polys₁.length := by simpa [polys_perm] using j.isLt
      let i' : Fin polys₁.length := ⟨i.val, hi_m⟩
      let j' : Fin polys₁.length := ⟨j.val, hj_m⟩
      have hσ_ne : σ i' ≠ σ j' := by
        intro heq
        have hfin : i' = j' := σ.injective heq
        have hv : i.val = j.val := congrArg (fun x : Fin polys₁.length => x.val) hfin
        exact hij (Fin.ext hv)
      simpa [polys_perm, i', j'] using hDisj (σ i') (σ j') hσ_ne

  have getD_cyclicShift_mod : ∀ (v : R3) (vs : List R3) (q : ℕ),
      let n := vs.length + 1
      (vs ++ [v]).getD (q % n) 0 = (v :: vs).getD ((q + 1) % n) 0 := by
    intro v vs q
    dsimp only
    set n : ℕ := vs.length + 1
    have hn_pos : 0 < n := Nat.succ_pos vs.length
    have hmod_step : (q + 1) % n = (q % n + 1) % n := (Nat.mod_add_mod q n 1).symm
    by_cases hr : q % n < vs.length
    · have hr1_lt : q % n + 1 < n := Nat.succ_lt_succ hr
      have hidx_R : (q + 1) % n = q % n + 1 := by
        rw [hmod_step, Nat.mod_eq_of_lt hr1_lt]
      have hlt_L : q % n < (vs ++ [v]).length := by
        simp
        omega
      have hlt_R : q % n + 1 < (v :: vs).length := hr1_lt
      rw [hidx_R,
          List.getD_eq_getElem (vs ++ [v]) 0 hlt_L,
          List.getD_eq_getElem (v :: vs) 0 hlt_R,
          List.getElem_append_left hr]
      simp
    · have hr_eq : q % n = vs.length := by
        have := Nat.mod_lt q hn_pos
        omega
      have hidx_R : (q + 1) % n = 0 := by
        rw [hmod_step, hr_eq]
        exact Nat.mod_self n
      have hlt_L : vs.length < (vs ++ [v]).length := by simp
      have hlt_R : 0 < (v :: vs).length := hn_pos
      rw [hidx_R, hr_eq,
          List.getD_eq_getElem (vs ++ [v]) 0 hlt_L,
          List.getD_eq_getElem (v :: vs) 0 hlt_R,
          List.getElem_append_right (le_refl vs.length)]
      simp

  have plCurve_Ico_eq : ∀ (V : List R3) (h0 : V.length ≠ 0) (t : ℝ),
      t ∈ Set.Ico (0 : ℝ) (V.length : ℝ) →
      let n := V.length
      let k := (Int.floor t).toNat
      plCurve V t =
        (1 - (t - (k : ℝ))) • V.getD (k % n) 0 +
          (t - (k : ℝ)) • V.getD ((k + 1) % n) 0 := by
    intro V h0 t ht
    have hn_pos_nat : 0 < V.length := Nat.pos_of_ne_zero h0
    have hn_pos : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr hn_pos_nat
    have hdiv_nonneg : 0 ≤ t / (V.length : ℝ) := div_nonneg ht.1 (le_of_lt hn_pos)
    have hdiv_lt : t / (V.length : ℝ) < 1 := (div_lt_one hn_pos).mpr ht.2
    have hfl_div : Int.floor (t / (V.length : ℝ)) = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨hdiv_nonneg, hdiv_lt⟩
    have hs_eq : t - (V.length : ℝ) * (Int.floor (t / (V.length : ℝ)) : ℝ) = t := by
      rw [hfl_div]
      simp
    unfold plCurve
    rw [dif_neg h0]
    dsimp only
    rw [← List.getD_eq_getElem V 0 (Nat.mod_lt _ hn_pos_nat),
        ← List.getD_eq_getElem V 0 (Nat.mod_lt _ hn_pos_nat),
        hs_eq]

  have cyclicShift_preserves : ∀ {V₁ V₂ : List R3},
      IsSimplePoly V₁ → CyclicShiftStep V₁ V₂ →
      IsSimplePoly V₂ ∧ plPolyImage V₂ = plPolyImage V₁ := by
    intro V₁ V₂ hSimp₁ hShift
    rcases hShift with ⟨v, vs, rfl, rfl⟩
    rcases hSimp₁ with ⟨hLen3, hInj₁⟩
    set n : ℕ := vs.length + 1
    have hLen₁ : (v :: vs).length = n := rfl
    have hLen₂ : (vs ++ [v]).length = n := by simp [n]
    have hn3 : 3 ≤ n := by simpa [hLen₁] using hLen3
    have hn_ne0 : n ≠ 0 := by omega
    have hLen₁_ne0 : (v :: vs).length ≠ 0 := by rw [hLen₁]; exact hn_ne0
    have hLen₂_ne0 : (vs ++ [v]).length ≠ 0 := by rw [hLen₂]; exact hn_ne0
    have hn_ge1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    let φ : ℝ → ℝ := fun s => if s + 1 < (n : ℝ) then s + 1 else s + 1 - (n : ℝ)
    let ψ : ℝ → ℝ := fun u => if (1 : ℝ) ≤ u then u - 1 else u - 1 + (n : ℝ)
    have hφ_mem : ∀ s ∈ Set.Ico (0 : ℝ) (n : ℝ), φ s ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
      intro s ⟨hs0, hsn⟩
      dsimp only [φ]
      split_ifs with hlt
      · exact ⟨by linarith, hlt⟩
      · exact ⟨by linarith, by linarith⟩
    have hψ_φ : ∀ s ∈ Set.Ico (0 : ℝ) (n : ℝ), ψ (φ s) = s := by
      intro s ⟨hs0, hsn⟩
      by_cases hlt : s + 1 < (n : ℝ)
      · have hφ : φ s = s + 1 := if_pos hlt
        rw [hφ]
        dsimp only [ψ]
        rw [if_pos (by linarith)]
        ring
      · have hφ : φ s = s + 1 - (n : ℝ) := if_neg hlt
        rw [hφ]
        dsimp only [ψ]
        rw [if_neg (by linarith)]
        ring
    have hψ_mem : ∀ u ∈ Set.Ico (0 : ℝ) (n : ℝ), ψ u ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
      intro u ⟨hu0, hun⟩
      dsimp only [ψ]
      split_ifs with hge
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    have hφ_ψ : ∀ u ∈ Set.Ico (0 : ℝ) (n : ℝ), φ (ψ u) = u := by
      intro u ⟨hu0, hun⟩
      by_cases hge : (1 : ℝ) ≤ u
      · have hψ : ψ u = u - 1 := if_pos hge
        rw [hψ]
        dsimp only [φ]
        rw [if_pos (by linarith)]
        ring
      · have hψ : ψ u = u - 1 + (n : ℝ) := if_neg hge
        rw [hψ]
        dsimp only [φ]
        rw [if_neg (by linarith)]
        ring
    have hCurve_shift : ∀ s ∈ Set.Ico (0 : ℝ) (n : ℝ),
        plCurve (vs ++ [v]) s = plCurve (v :: vs) (φ s) := by
      intro s hs
      have hs₂ : s ∈ Set.Ico (0 : ℝ) ((vs ++ [v]).length : ℝ) := by rwa [hLen₂]
      have hφ₁ : φ s ∈ Set.Ico (0 : ℝ) ((v :: vs).length : ℝ) := by
        rw [hLen₁]
        exact hφ_mem s hs
      rw [plCurve_Ico_eq (vs ++ [v]) hLen₂_ne0 s hs₂,
          plCurve_Ico_eq (v :: vs) hLen₁_ne0 (φ s) hφ₁,
          hLen₂, hLen₁]
      set k : ℕ := (Int.floor s).toNat
      have hfl_nonneg : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs.1
      have hfl_lt : Int.floor s < (n : ℤ) := Int.floor_lt.mpr hs.2
      have hk_int : (k : ℤ) = Int.floor s := Int.toNat_of_nonneg hfl_nonneg
      have hk_real : (k : ℝ) = (Int.floor s : ℝ) := by exact_mod_cast hk_int
      have hk_lt : k < n := by omega
      have hs_lt_k1 : s < (k : ℝ) + 1 := by
        rw [hk_real]
        exact Int.lt_floor_add_one s
      by_cases hlt : s + 1 < (n : ℝ)
      · have hφ_eq : φ s = s + 1 := if_pos hlt
        have hfl_φ : Int.floor (φ s) = ((k + 1 : ℕ) : ℤ) := by
          rw [hφ_eq, Int.floor_add_one, ← hk_int]
          push_cast
          rfl
        have htoNat_φ : (Int.floor (φ s)).toNat = k + 1 := by
          rw [hfl_φ, Int.toNat_natCast]
        rw [htoNat_φ, hφ_eq]
        have hα_eq : s + 1 - ((k + 1 : ℕ) : ℝ) = s - (k : ℝ) := by
          push_cast
          ring
        rw [hα_eq, getD_cyclicShift_mod v vs k, getD_cyclicShift_mod v vs (k + 1)]
      · have hφ_eq : φ s = s + 1 - (n : ℝ) := if_neg hlt
        have hn_lt_k2_real : (n : ℝ) < ((k + 2 : ℕ) : ℝ) := by
          push_cast
          linarith
        have hn_lt_k2 : n < k + 2 := Nat.cast_lt.mp hn_lt_k2_real
        have hk1_eq_n : k + 1 = n := by omega
        have hn_real : (n : ℝ) = (k : ℝ) + 1 := by
          rw [← hk1_eq_n]
          push_cast
          rfl
        have hφ_Ico01 : φ s ∈ Set.Ico (0 : ℝ) 1 := by
          rw [hφ_eq]
          exact ⟨by linarith, by linarith [hs.2]⟩
        have hfl_φ : Int.floor (φ s) = 0 := Int.floor_eq_zero_iff.mpr hφ_Ico01
        have htoNat_φ : (Int.floor (φ s)).toNat = 0 := by
          rw [hfl_φ]
          rfl
        rw [htoNat_φ, hφ_eq]
        have hα_eq : s + 1 - (n : ℝ) - ((0 : ℕ) : ℝ) = s - (k : ℝ) := by
          rw [hn_real]
          push_cast
          ring
        have hmod_k1 : (k + 1) % n = 0 % n := by
          rw [hk1_eq_n, Nat.mod_self, Nat.zero_mod]
        have hv0 : (vs ++ [v]).getD (k % n) 0 = (v :: vs).getD (0 % n) 0 := by
          rw [getD_cyclicShift_mod v vs k, hmod_k1]
        have hv1 : (vs ++ [v]).getD ((k + 1) % n) 0 = (v :: vs).getD ((0 + 1) % n) 0 := by
          rw [hmod_k1, getD_cyclicShift_mod v vs 0]
        rw [hα_eq, hv0, hv1]
    refine ⟨⟨by rw [hLen₂]; exact hn3, ?_⟩, ?_⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      rw [hLen₂] at hs₁ hs₂
      have heq₁ : plCurve (v :: vs) (φ s₁) = plCurve (v :: vs) (φ s₂) := by
        rw [← hCurve_shift s₁ hs₁, ← hCurve_shift s₂ hs₂, heq]
      have hφ_eq : φ s₁ = φ s₂ :=
        hInj₁ (φ s₁) (by rw [hLen₁]; exact hφ_mem s₁ hs₁)
              (φ s₂) (by rw [hLen₁]; exact hφ_mem s₂ hs₂) heq₁
      calc s₁ = ψ (φ s₁) := (hψ_φ s₁ hs₁).symm
        _ = ψ (φ s₂) := congrArg ψ hφ_eq
        _ = s₂ := hψ_φ s₂ hs₂
    · ext x
      simp only [plPolyImage, Set.mem_image, hLen₂, hLen₁]
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨φ s, hφ_mem s hs, (hCurve_shift s hs).symm⟩
      · rintro ⟨u, hu, rfl⟩
        refine ⟨ψ u, hψ_mem u hu, ?_⟩
        rw [hCurve_shift (ψ u) (hψ_mem u hu), hφ_ψ u hu]

  have singleShift_step : ∀ (L : List (List R3)) (c : ℕ) (hc : c < L.length) (P' : List R3),
      IsEmbeddedPolygonalLink L →
      CyclicShiftStep (L[c]'hc) P' →
      IsEmbeddedPolygonalLink (L.set c P') ∧ ElementaryLinkStep L (L.set c P') := by
    intro L c hc P' hEmb hShift
    have hSimp_c : IsSimplePoly (L[c]'hc) := hEmb.2.1 _ (List.getElem_mem hc)
    obtain ⟨hSimp_P', hImg_P'⟩ := cyclicShift_preserves hSimp_c hShift
    let L' := L.set c P'
    have hlen : L.length = L'.length := (List.length_set).symm
    have hComp : ∀ (j : ℕ) (hj : j < L.length) (hj' : j < L'.length),
        IsSimplePoly (L'[j]'hj') ∧ plPolyImage (L'[j]'hj') = plPolyImage (L[j]'hj) := by
      intro j hj hj'
      by_cases hjc : j = c
      · subst hjc
        have hget : L'[j]'hj' = P' := by simp [L']
        rw [hget]
        exact ⟨hSimp_P', hImg_P'⟩
      · have hget : L'[j]'hj' = L[j]'hj := by
          dsimp only [L']
          rw [List.getElem_set_ne (Ne.symm hjc)]
        rw [hget]
        exact ⟨hEmb.2.1 _ (List.getElem_mem hj), rfl⟩
    have hEmb' : IsEmbeddedPolygonalLink L' := by
      refine ⟨by rw [← hlen]; exact hEmb.1, ?_, ?_⟩
      · intro Q hQ
        rw [List.mem_iff_getElem] at hQ
        rcases hQ with ⟨j, hj', rfl⟩
        exact (hComp j (hlen.symm ▸ hj') hj').1
      · intro a b hab
        have ha : a.val < L.length := hlen.symm ▸ a.isLt
        have hb : b.val < L.length := hlen.symm ▸ b.isLt
        rw [(hComp a.val ha a.isLt).2, (hComp b.val hb b.isLt).2]
        have hab_L : (⟨a.val, ha⟩ : Fin L.length) ≠ ⟨b.val, hb⟩ := by
          intro heq
          have hv : a.val = b.val := congrArg (fun x : Fin L.length => x.val) heq
          exact hab (Fin.ext hv)
        exact hEmb.2.2 ⟨a.val, ha⟩ ⟨b.val, hb⟩ hab_L
    refine ⟨hEmb', hEmb, hEmb', hlen, ⟨c, hc⟩, ?_, ?_⟩
    · intro j hj
      have hjc : j.val ≠ c := by
        intro heq
        exact hj (Fin.ext heq)
      have hget : L'[j.val]'(hlen ▸ j.isLt) = L[j.val]'j.isLt := by
        dsimp only [L']
        rw [List.getElem_set_ne (Ne.symm hjc)]
      exact hget.symm
    · dsimp only
      have hget : L'[c]'(hlen ▸ hc) = P' := by
        simp [L']
      rw [hget]
      exact Or.inl hShift

  have rot_split : ∀ (A : List R3) (L : List (List R3)) (B : List R3)
      (c : ℕ) (hc : c < L.length),
      IsEmbeddedPolygonalLink L →
      L[c]'hc = A ++ B →
      IsEmbeddedPolygonalLink (L.set c (B ++ A)) ∧
        PLLinkIsotopic L (L.set c (B ++ A)) := by
    intro A
    induction A with
    | nil =>
        intro L B c hc hEmb hLc
        have hB : B ++ [] = L[c]'hc := by
          rw [List.append_nil, hLc, List.nil_append]
        have hset : L.set c (B ++ []) = L := by
          rw [hB, List.set_getElem_self]
        rw [hset]
        exact ⟨hEmb, Relation.ReflTransGen.refl⟩
    | cons v A' ih =>
        intro L B c hc hEmb hLc
        let P₁ : List R3 := (A' ++ B) ++ [v]
        let L₁ : List (List R3) := L.set c P₁
        have hShift : CyclicShiftStep (L[c]'hc) P₁ :=
          ⟨v, A' ++ B, by simpa only [List.cons_append] using hLc, rfl⟩
        obtain ⟨hEmb₁, hStep₁⟩ := singleShift_step L c hc P₁ hEmb hShift
        have hc₁ : c < L₁.length := by simp [L₁, hc]
        have hL₁c : L₁[c]'hc₁ = A' ++ (B ++ [v]) := by
          have hget : L₁[c]'hc₁ = P₁ := by simp [L₁]
          rw [hget]
          exact List.append_assoc A' B [v]
        obtain ⟨hEmb₂, hIso₂⟩ := ih L₁ (B ++ [v]) c hc₁ hEmb₁ hL₁c
        have hset_eq : L₁.set c ((B ++ [v]) ++ A') = L.set c (B ++ (v :: A')) := by
          dsimp only [L₁]
          rw [List.set_set, List.append_assoc]
          rfl
        rw [hset_eq] at hEmb₂ hIso₂
        exact ⟨hEmb₂, Relation.ReflTransGen.head hStep₁ hIso₂⟩

  let stage : ℕ → List (List R3) := fun k =>
    List.ofFn (fun i : Fin polys₁.length =>
      if i.val < k then
        polys₂[i.val]'(Nat.lt_of_lt_of_eq i.isLt hLen.symm)
      else
        polys₁[(σ i).val]'(σ i).isLt)

  have hStage0 : stage 0 = polys_perm := by
    apply List.ext_getElem (by simp [stage, polys_perm])
    intro j hj₁ hj₂
    simp [stage, polys_perm]

  have hStageM : stage polys₁.length = polys₂ := by
    apply List.ext_getElem (by simp [stage, hLen])
    intro j hj₁ hj₂
    simp [stage]

  have hSweep : ∀ k : ℕ, k ≤ polys₁.length →
      IsEmbeddedPolygonalLink (stage k) ∧ PLLinkIsotopic polys_perm (stage k) := by
    intro k
    induction k with
    | zero =>
        intro _
        rw [hStage0]
        exact ⟨hEmb_perm, Relation.ReflTransGen.refl⟩
    | succ k ih =>
        intro hk1
        have hk_lt : k < polys₁.length := by omega
        have hk_le : k ≤ polys₁.length := by omega
        obtain ⟨hEmb_k, hIso_k⟩ := ih hk_le
        let ik : Fin polys₁.length := ⟨k, hk_lt⟩
        obtain ⟨A, B, hAB, hBA⟩ := hRot ik
        have hk_st : k < (stage k).length := by simp [stage, hk_lt]
        have hStage_k_get : (stage k)[k]'hk_st = A ++ B := by
          have hget : (stage k)[k]'hk_st = polys₁[(σ ik).val]'(σ ik).isLt := by
            simp [stage, ik]
          rw [hget, hAB]
        obtain ⟨hEmb_next, hIso_step⟩ := rot_split A (stage k) B k hk_st hEmb_k hStage_k_get
        have hSet_stage : (stage k).set k (B ++ A) = stage (k + 1) := by
          apply List.ext_getElem (by simp [stage])
          intro j hj₁ hj₂
          by_cases hjk : j = k
          · subst hjk
            simp only [List.getElem_set_self, stage, List.getElem_ofFn, Nat.lt_succ_self, ↓reduceIte]
            exact hBA.symm
          · have hne : k ≠ j := Ne.symm hjk
            rw [List.getElem_set_ne hne]
            simp only [stage, List.getElem_ofFn]
            have hiff : (j < k) ↔ (j < k + 1) := by omega
            by_cases hlt : j < k
            · rw [if_pos hlt, if_pos (hiff.mp hlt)]
            · rw [if_neg hlt, if_neg (fun h => hlt (hiff.mpr h))]
        rw [hSet_stage] at hEmb_next hIso_step
        exact ⟨hEmb_next, Relation.ReflTransGen.trans hIso_k hIso_step⟩

  have hFinal := hSweep polys₁.length le_rfl
  rwa [hStageM] at hFinal

